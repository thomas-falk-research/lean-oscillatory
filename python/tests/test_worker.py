# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of `oscint_cert.worker`: a worker failure (deadline, memory, crash) is never a verdict."""
import hashlib
import os
import sys
import tempfile
import time
import unittest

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


if __name__ == "__main__":
    unittest.main()
