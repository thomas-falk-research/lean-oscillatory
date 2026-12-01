# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of `oscint_cert.worker`: a worker failure (deadline, memory, crash) is never a verdict."""
import hashlib
import json
import os
import sys
import tempfile
import time
import unittest
from unittest import mock

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from oscint_cert import api as A          # noqa: E402
from oscint_cert import worker as W       # noqa: E402

STATEMENTS = os.path.join(os.path.dirname(__file__), "..", "..", "stamps", "statements.json")


@unittest.skipUnless(os.name == "posix", "the worker uses POSIX resource limits")
class WorkerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        reg = A.PinnedRegistry.from_file(STATEMENTS, None)
        cert = A.make_certificate("lattice-envelope", {"d": 1, "t": "2"}, reg)
        cls.cert = os.path.join(cls.tmp.name, "le.json")
        with open(cls.cert, "wb") as f:
            f.write(cert)
        with open(STATEMENTS, "rb") as f:
            cls.digest = hashlib.sha256(f.read()).hexdigest()

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_a_verdict_is_a_verdict(self):
        o = W.check_in_worker(self.cert, STATEMENTS, extra_args=("--expect-statements-sha256", self.digest))
        self.assertEqual(o.kind, "verdict")
        self.assertEqual(o.exit_code, 0)
        self.assertEqual(o.verdict["status"], "CERTIFIED")
        self.assertTrue(o.verdict["statements_pinned"])

    def test_a_wrong_pin_is_a_transport_error_not_a_verdict(self):
        o = W.check_in_worker(self.cert, STATEMENTS, extra_args=("--expect-statements-sha256", "0" * 64))
        self.assertEqual(o.kind, "transport")
        self.assertIsNone(o.verdict)

    def test_a_fifo_with_no_writer_times_out_and_gives_no_verdict(self):
        fifo = os.path.join(self.tmp.name, "stalled")
        os.mkfifo(fifo)
        t0 = time.monotonic()
        o = W.check_in_worker(fifo, STATEMENTS, timeout_s=2.0)
        self.assertEqual(o.kind, "timeout")
        self.assertIsNone(o.verdict)
        self.assertIsNone(o.exit_code)
        self.assertLess(time.monotonic() - t0, 20.0)

    def test_too_little_memory_gives_no_verdict(self):
        o = W.check_in_worker(self.cert, STATEMENTS, memory_bytes=8 << 20)
        self.assertIn(o.kind, ("memory", "crash"))
        self.assertIsNone(o.verdict)

    def test_standard_input_is_refused(self):
        with self.assertRaises(ValueError):
            W.check_in_worker("-", STATEMENTS)

    def test_bad_limits_are_refused(self):
        with self.assertRaises(ValueError):
            W.check_in_worker(self.cert, STATEMENTS, timeout_s=0)


FAKE_MAIN = """
import json, os, resource, sys, time
def main(argv):
    mode = os.environ.get("FAKE_WORKER_MODE", "")
    if mode == "flood":                         # 2 MiB on standard output, then it never ends
        sys.stdout.write("x" * (2 << 20))
        sys.stdout.flush()
        time.sleep(3600)
    if mode == "limits":                        # the limits the child runs under, as a verdict-shaped object
        print(json.dumps({"status": "CERTIFIED", "rlimit_as": resource.getrlimit(resource.RLIMIT_AS)[0],
                          "rlimit_cpu": resource.getrlimit(resource.RLIMIT_CPU)[0], "pgid": os.getpgid(0),
                          "pid": os.getpid()}))
        return 0
    if mode == "mismatch":                      # a verdict whose status is not its exit code's
        print(json.dumps({"status": "CERTIFIED"}))
        return 1
    if mode == "memory":                        # a MemoryError that the command line does not catch
        raise MemoryError()
    if mode == "transport-memory":              # a MemoryError that the checker reports as a transport error
        sys.stderr.write("oscint_cert: error: transport: certificate (contract 0.3, section 2, step 9): the verdict "
                         "format could not be chosen (internal failure of the checker: MemoryError: )\\n")
        return 3
    if mode == "transport":                     # an ordinary transport error
        sys.stderr.write("oscint_cert: error: transport: certificate: longer than 1048576 bytes\\n")
        return 3
    return 3
"""


@unittest.skipUnless(os.name == "posix", "the worker uses POSIX resource limits")
class WorkerBootstrapTest(unittest.TestCase):
    """Review round 2, F2 to F4: real child processes running a stand-in for the checker's command line (a package
    `oscint_cert` whose `__main__.main` misbehaves on purpose), started exactly as the worker starts the checker."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        pkg = os.path.join(cls.tmp.name, "oscint_cert")
        os.mkdir(pkg)
        for name, text in (("__init__.py", ""), ("__main__.py", FAKE_MAIN)):
            with open(os.path.join(pkg, name), "w") as f:
                f.write(text)
        cls.cert = os.path.join(cls.tmp.name, "c.json")
        with open(cls.cert, "wb") as f:
            f.write(b"{}")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_fake(self, mode, **kw):
        with mock.patch.object(W, "_PACKAGE_PARENT", self.tmp.name), \
                mock.patch.dict(os.environ, {"FAKE_WORKER_MODE": mode}):
            return W.check_in_worker(self.cert, STATEMENTS, **kw)

    def test_limits_are_set_inside_the_child_without_preexec_fn(self):
        """F3: the bootstrap sets RLIMIT_AS and RLIMIT_CPU in the child; the child has its own process group; the
        parent passes no preexec_fn (unsafe in a multi-threaded parent)."""
        real = W.subprocess.Popen
        seen = {}

        def popen(*a, **kw):
            seen.update(kw)
            return real(*a, **kw)
        with mock.patch.object(W.subprocess, "Popen", popen):
            o = self.run_fake("limits", memory_bytes=256 << 20, timeout_s=7.5)
        self.assertNotIn("preexec_fn", seen)
        self.assertIs(seen.get("start_new_session"), True)
        self.assertEqual(o.kind, "verdict")
        v = json.loads(o.stdout)
        self.assertEqual((v["rlimit_as"], v["rlimit_cpu"]), (256 << 20, 8))
        self.assertEqual(v["pgid"], v["pid"])

    def test_standard_output_is_bounded_while_the_child_runs(self):
        """F2: a child whose output passes the cap is killed at once, long before the deadline, and nothing beyond
        the cap is kept (a reader that checks the cap only after the child ends would wait for the deadline)."""
        t0 = time.monotonic()
        with mock.patch.object(W, "STDOUT_CAP", 1 << 20):
            o = self.run_fake("flood", timeout_s=15.0)
        self.assertLess(time.monotonic() - t0, 10.0)
        self.assertEqual(o.kind, "crash")
        self.assertIsNone(o.stdout)
        self.assertIsNone(o.verdict)
        self.assertIn("standard output longer than", o.stderr)

    def test_the_exit_code_must_be_the_statuss(self):
        """F4: a verdict printed with an exit code that is not its status's is not a verdict."""
        o = self.run_fake("mismatch")
        self.assertEqual((o.kind, o.exit_code, o.verdict), ("crash", 1, None))

    def test_a_memory_error_outside_the_checker_is_memory(self):
        o = self.run_fake("memory")
        self.assertEqual((o.kind, o.exit_code, o.verdict), ("memory", W.BOOT_MEMORY_EXIT, None))

    def test_a_memory_error_reported_with_exit_3_is_memory(self):
        """Round 3, N1: an exit 3 whose standard error names a MemoryError (the checker reports one while it chooses
        the verdict format under contract 0.3 pins as a transport error) is "memory"; another exit 3 is "transport"."""
        o = self.run_fake("transport-memory")
        self.assertEqual((o.kind, o.exit_code, o.verdict), ("memory", 3, None))
        self.assertIn("internal failure of the checker: MemoryError", o.stderr)
        o = self.run_fake("transport")
        self.assertEqual((o.kind, o.exit_code, o.verdict), ("transport", 3, None))

    def test_a_real_memory_limit_at_start_up_is_memory(self):
        """A REAL limit far too small for the interpreter to import the checker: "memory" (the bootstrap catches the
        MemoryError), never "crash" and never a verdict. (Close to the interpreter's footprint, CPython 3.12.3 was
        observed to report some of these failures as SystemError: "crash", still no verdict.)"""
        for mib in (1, 4, 8):
            o = W.check_in_worker(os.devnull, STATEMENTS, memory_bytes=mib << 20)
            self.assertEqual((o.kind, o.verdict), ("memory", None), mib)

    def test_the_raw_verdict_bytes_are_returned(self):
        reg = A.PinnedRegistry.from_file(STATEMENTS, None)
        cert = A.make_certificate("lattice-envelope", {"d": 1, "t": "2"}, reg)
        p = os.path.join(self.tmp.name, "le.json")
        with open(p, "wb") as f:
            f.write(cert)
        o = W.check_in_worker(p, STATEMENTS)
        self.assertEqual(o.stdout, A.verify_bytes(cert, reg).verdict_json.encode())
        self.assertEqual(W.WorkerOutcome("timeout", None, None, "").stdout, None)  # the new field has a default


if __name__ == "__main__":
    unittest.main()
