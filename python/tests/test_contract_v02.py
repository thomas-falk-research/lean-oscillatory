# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of the amendments of contract 0.2 revision 1 (docs/contract/certificate-v0.2.md), one class per section,
and of finding E-6 (a PinnedRegistry built directly with altered contents).

Run from the python/ directory:  python3 -m unittest -v tests.test_contract_v02
"""
import contextlib
import copy
import dataclasses
import io
import json
import os
import pickle
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import oscint_cert
from oscint_cert import api, kernels
from oscint_cert import cert as C
from oscint_cert import rational as R
from oscint_cert.__main__ import main

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.join(HERE, "..")
STATEMENTS_PATH = os.path.join(HERE, "..", "..", "stamps", "statements.json")
with open(STATEMENTS_PATH, "rb") as _f:
    STATEMENTS_RAW = _f.read()
STATEMENTS, SHA = C.parse_statements(STATEMENTS_RAW)

CERT_LIMIT = 1048576
STATEMENTS_LIMIT = 8388608
TERM = {"amp": "1", "freq": 1, "fn": "cos"}


def base_cert(kind="bessel-j", fmt="oscint-certificate/0.2", **inputs):
    """A well-formed certificate of `kind` with a wide claim; keyword arguments replace inputs."""
    label, asm = C.KINDS[kind]
    stmt = None if label is None else {k: STATEMENTS[label][k] for k in ("label", "name", "commitment")}
    inp = {"bessel-j": {"n": 0, "x": "0"}, "lattice-population": {"n": 0, "t": "1"},
           "lattice-envelope": {"d": 1, "t": "2"},
           "vdc-hypothesis": {"phase": [dict(TERM)], "order": 2, "a": "-1/2", "b": "1/2", "mu": "4/5",
                              "t": "100"},
           "hop-entry": {"d": 0, "hops": [], "t": "1", "degree": 0, "source": [], "target": [],
                         "domain": {"type": "infinite"}, "digits": 10}}[kind]
    inp.update(inputs)
    box = {"lo": "-1000000", "hi": "1000000"}
    claim = {"holds": True, "bound": box} if kind == "vdc-hypothesis" else box
    if kind == "hop-entry":
        claim = {k: dict(box) for k in ("re", "im", "amplitude", "probability")}
    return {"format": fmt, "kind": kind, "statement": stmt, "inputs": inp, "claim": claim,
            "assumptions": list(asm), "producer": "test"}


def set_claim(c, **kw):
    (c["claim"]["bound"] if c["kind"] == "vdc-hypothesis" else c["claim"]).update(kw)
    return c


def verdict(c):
    return C._check(c, STATEMENTS, SHA)


def status_of_bytes(raw):
    return C._check_bytes(raw, STATEMENTS, SHA)["status"]


def tmpfile(data, suffix=".json"):
    f = tempfile.NamedTemporaryFile(suffix=suffix, delete=False)
    f.write(data)
    f.close()
    return f.name


def cli(argv):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = main(argv)
        except SystemExit as e:
            rc = e.code
    return rc, out.getvalue(), err.getvalue()


def run_module(args, stdin=None, input_bytes=None, timeout=120):
    """`python -m oscint_cert ARGS` in a fresh interpreter (the same optimisation flags as this one)."""
    flags = ["-O"] if sys.flags.optimize == 1 else (["-OO"] if sys.flags.optimize >= 2 else [])
    kw = {"preexec_fn": _limit_memory} if sys.platform.startswith("linux") else {}
    return subprocess.run([sys.executable, *flags, "-m", "oscint_cert", *args], cwd=PKG, stdin=stdin,
                          input=input_bytes, capture_output=True, timeout=timeout, **kw)


def _limit_memory():  # pragma: no cover (runs in the child): an unbounded read fails instead of exhausting memory
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))


GOOD = json.dumps(base_cert()).encode()


# ---- section 1: Unicode scalar values ----

class UnicodeScalarValues(unittest.TestCase):
    def test_lone_surrogates_in_producer_are_rejected(self):
        for esc in [b"\\ud800", b"\\udbff", b"\\udc00", b"\\udfff", b"\\uDC00\\uD800", b"\\ud800\\u0041",
                    b"\\ud800x", b"x\\ud800", b"\\ud800\\ud800", b"\\udc00\\udc00", b"\\ud83d\\ude00\\ud800"]:
            raw = GOOD.replace(b'"producer": "test"', b'"producer": "' + esc + b'"')
            self.assertNotEqual(raw, GOOD)
            v = C._check_bytes(raw, STATEMENTS, SHA)
            self.assertEqual(v["status"], "REJECTED", esc)
            self.assertIsNone(v["kind"], esc)  # not a JSON value under contract 0.2: kind null (section 3, L-2)
            self.assertTrue(any("scalar" in r for r in v["reasons"]), v["reasons"])
            rc, out, err = cli(["check", tmpfile(raw), "--statements", STATEMENTS_PATH])
            self.assertEqual((rc, json.loads(out)["status"]), (1, "REJECTED"), esc)

    def test_scalar_values_are_accepted(self):
        for s in [b"\\ud83d\\ude00", b"\\uD83D\\uDE00", b"\\u00e9", b"\\ud7ff\\ue000", b"\\\\ud800",
                  "café \U0001F600".encode("utf-8")]:
            raw = GOOD.replace(b'"producer": "test"', b'"producer": "' + s + b'"')
            self.assertEqual(status_of_bytes(raw), "CERTIFIED", s)

    def test_raw_surrogate_bytes_are_invalid_utf8(self):
        raw = GOOD.replace(b'"producer": "test"', b'"producer": "\xed\xa0\x80"')
        self.assertEqual(status_of_bytes(raw), "REJECTED")

    def test_lone_surrogate_in_a_key_or_a_value_anywhere(self):
        for old, new in [(b'"producer": "test"', b'"producer": "test", "\\ud800": 1'),
                         (b'"x": "0"', b'"x": "0", "\\udc00": "1"'), (b'"x": "0"', b'"x\\ud800": "0"'),
                         (b'"lo": "-1000000"', b'"lo": "-1000000\\ud800"')]:
            raw = GOOD.replace(old, new)
            self.assertNotEqual(raw, GOOD)
            self.assertEqual(status_of_bytes(raw), "REJECTED", new)

    def test_python_objects_handed_to_check(self):
        c = base_cert()
        c["producer"] = "\ud800"
        self.assertEqual(verdict(c)["status"], "REJECTED")
        c = base_cert()
        c["producer"] = "\U0001F600"
        self.assertEqual(verdict(c)["status"], "CERTIFIED")

    def statement_list(self, extra_entry_text):
        data = json.loads(STATEMENTS_RAW)
        text = json.dumps(data)
        i = text.index('"label": "S1.1"')
        return (text[:i] + extra_entry_text + text[i:]).encode()

    def test_lone_surrogate_in_a_statement_list_is_unusable(self):
        cert = tmpfile(json.dumps(C.make("lattice-envelope", {"d": 1, "t": "2"}, STATEMENTS)).encode())
        for extra, usable in [('"summary2": "\\ud800", ', False), ('"\\udfff": "x", ', False),
                              ('"notes": ["a", {"b": "\\ud800\\u0041"}], ', False),
                              ('"summary2": "\\ud83d\\ude00", ', True), ('"\\u00e9": "\\\\ud800", ', True)]:
            raw = self.statement_list(extra)
            rc, out, err = cli(["check", cert, "--statements", tmpfile(raw)])
            if usable:
                self.assertEqual(rc, 0, (extra, err))
                api.PinnedRegistry.from_bytes(raw, None)
            else:
                self.assertEqual((rc, out), (3, ""), extra)
                self.assertIn("scalar", err)
                with self.assertRaises(api.RegistryError):
                    api.PinnedRegistry.from_bytes(raw, None)
                with self.assertRaises(C.CertError):
                    C.parse_statements(raw)
            rc, out, err = cli(["make", "lattice-envelope", "--inputs", '{"d": 1, "t": "2"}', "--statements",
                                tmpfile(raw)])
            self.assertEqual(rc, 0 if usable else 3, extra)


# ---- section 2: conditions between two numerals ----

class TwoNumerals(unittest.TestCase):
    def claim(self, lo, hi):
        return verdict(set_claim(base_cert(), lo=lo, hi=hi))["status"]

    def interval(self, a, b):
        return verdict(base_cert("vdc-hypothesis", a=a, b=b))["status"]

    def test_compare_numerals_unit(self):
        L = 4000
        cases = [("2" + "0" * L, "1" + "0" * L, 1), ("1" + "0" * L, "2" + "0" * L, -1),
                 ("0" * L + "2", "1", 1), ("0" * L + "1", "1", 0), ("1.5" + "0" * L, "1.5", 0),
                 ("1.5" + "0" * (L - 1) + "1", "1.5", 1), ("1.5", "1.5" + "0" * (L - 1) + "1", -1),
                 ("2" + "0" * L, "-1", 1), ("-1" + "0" * L, "-2" + "0" * L, 1), ("-2" + "0" * L, "-1" + "0" * L, -1),
                 ("-0" + "0" * L, "0." + "0" * L, 0), ("0" * (L + 1), "-1", 1), ("-" + "0" * L + ".0", "0", 0),
                 ("1/" + "1" * L, "-1/" + "1" * L, 1), ("-0/" + "1" * L, "-1/3", 1), ("0/" + "7" * L, "0", 0),
                 ("1/" + "3" * L, "1/" + "7" * L, None), ("1" + "0" * L, "1/2", None),
                 ("-1" + "0" * L, "-1/2", None), ("3/" + "1" * (L - 2), "2/" + "1" * (L - 2), 1),
                 ("3/" + "1" * (L - 1), "2/" + "1" * (L - 1), None), ("10" + "0" * L + ".5", "9" * (L + 1), 1),
                 ("0.0" + "0" * L + "1", "0.1", -1), ("-0.0" + "0" * L + "1", "-0.1", 1)]
        for s, t, want in cases:
            self.assertEqual(R.compare_numerals(s, t), want, (s[:12], len(s), t[:12], len(t)))

    def test_claims_between_long_numerals(self):
        L = 4000
        rejected = [("2" + "0" * L, "1" + "0" * L), ("0" * L + "2", "1"), ("1.5" + "0" * (L - 1) + "1", "1.5"),
                    ("2" + "0" * L, "-1"), ("-1" + "0" * L, "-2" + "0" * L), ("0" * (L + 1), "-1"),
                    ("1/" + "1" * L, "-1/" + "1" * L), ("-0/" + "1" * L, "-1/3"),
                    ("2" + "0" * (L - 1), "1" + "0" * (L - 1)),              # exactly 4000 characters: exact
                    ("3/" + "1" * (L - 2), "2/" + "1" * (L - 2)),            # fractions of exactly 4000 characters
                    ("2", "1." + "9" * 5000)]
        unresolved = [("1" + "0" * L, "2" + "0" * L), ("0" * L + "1", "1"), ("1.5" + "0" * L, "1.5"),
                      ("-1" + "0" * L, "1" * (L + 1)), ("-0" + "0" * L, "-0." + "0" * L),
                      ("1/" + "3" * L, "1/" + "7" * L),                      # undecided: rule 2
                      ("3/" + "1" * (L - 1), "2/" + "1" * (L - 1)),          # fractions of 4001 characters
                      ("1" + "0" * L, "1/2")]                                # a long integer and a short fraction
        for lo, hi in rejected:
            self.assertEqual(self.claim(lo, hi), "REJECTED", (lo[:10], len(lo), hi[:10], len(hi)))
        for lo, hi in unresolved:
            self.assertEqual(self.claim(lo, hi), "UNRESOLVED", (lo[:10], len(lo), hi[:10], len(hi)))

    def test_interval_ends_between_long_numerals(self):
        L = 4000
        for a, b in [("1" + "0" * L, "1"), ("1" * 101, "2"), ("-1" + "0" * L, "-2" + "0" * L),
                     ("0.5" + "0" * L + "1", "0.5"), ("0" * L + "1", "-0.5")]:
            self.assertEqual(self.interval(a, b), "REJECTED", (a[:10], len(a), b[:10], len(b)))
        for a, b in [("0", "1" * (L + 1)), ("1/" + "3" * L, "1/" + "7" * L), ("-1" + "0" * L, "-1/2"),
                     ("0.5" + "0" * L, "0.5"), ("-" + "1" * 101, "-" + "1" * 101)]:
            self.assertEqual(self.interval(a, b), "UNRESOLVED", (a[:10], len(a), b[:10], len(b)))

    def test_one_numeral_conditions_from_the_text(self):
        self.assertEqual(verdict(base_cert("vdc-hypothesis", mu="-0." + "0" * 5000 + "1"))["status"], "REJECTED")
        self.assertEqual(verdict(base_cert("vdc-hypothesis", t="0/" + "3" * 5000))["status"], "REJECTED")
        self.assertEqual(verdict(base_cert("lattice-envelope", t="-0" * 1 + "0" * 5000))["status"], "REJECTED")


# ---- section 3: the echoed kind ----

class EchoedKind(unittest.TestCase):
    def test_unknown_kinds_echo_null(self):
        for kind in ["no-such-kind", "", "BESSEL-J", "bessel-j ", "k" * 10**5, 7, None, True, ["bessel-j"],
                     {"kind": "bessel-j"}]:
            c = base_cert()
            c["kind"] = kind
            v = verdict(c)
            self.assertEqual((v["status"], v["kind"]), ("REJECTED", None), repr(kind)[:40])
            raw = json.dumps(c).encode()
            v = C._check_bytes(raw, STATEMENTS, SHA)
            self.assertEqual((v["status"], v["kind"]), ("REJECTED", None), repr(kind)[:40])
            rc, out, err = cli(["check", tmpfile(raw), "--statements", STATEMENTS_PATH])
            self.assertEqual((rc, json.loads(out)["kind"]), (1, None))
        c = base_cert()
        del c["kind"]
        self.assertIsNone(verdict(c)["kind"])

    def test_known_kinds_are_echoed_also_when_rejected(self):
        for kind in C.KINDS:
            c = base_cert(kind)
            c["assumptions"] = ["x"]
            self.assertEqual((verdict(c)["status"], verdict(c)["kind"]), ("REJECTED", kind))
            self.assertEqual(verdict(base_cert(kind))["kind"], kind)


# ---- section 4: a computation that cannot complete after rule 1 ----

class ComputationFailure(unittest.TestCase):
    FAILURES = [ValueError("Exceeds the limit (4300 digits) for integer string conversion"), TypeError("bug"),
                KeyError("k"), IndexError("i"), AttributeError("a"), ZeroDivisionError("z"), OverflowError("o"),
                MemoryError(), RuntimeError("r"), ArithmeticError("x"), R.Unresolved("budget")]

    def raising(self, exc):
        def f(*args, **kw):
            raise exc
        return f

    def test_forced_failure_in_every_kind_is_unresolved(self):
        targets = {"bessel-j": (kernels, "bessel_j"), "lattice-population": (kernels, "population"),
                   "lattice-envelope": (kernels, "ls_d_envelope"), "vdc-hypothesis": (C.phase, "check_lower_bound")}
        for kind, (mod, name) in targets.items():
            for exc in self.FAILURES:
                with mock.patch.object(mod, name, self.raising(exc)):
                    v = verdict(base_cert(kind))
                    rc, out, err = cli(["check", tmpfile(json.dumps(base_cert(kind)).encode()), "--statements",
                                        STATEMENTS_PATH])
                self.assertEqual(v["status"], "UNRESOLVED", (kind, exc))
                self.assertEqual((rc, json.loads(out)["status"], err), (2, "UNRESOLVED", ""), (kind, exc))
                if not isinstance(exc, R.Unresolved):
                    self.assertIn("could not be completed", v["reasons"][0])

    def test_failure_while_converting_or_printing_is_unresolved(self):
        for mod, name in [(C, "_values"), (C, "_enc"), (R, "fmt"), (R, "round_out"), (C, "_inputs_range")]:
            for exc in [TypeError("t"), ValueError("v"), MemoryError()]:
                with mock.patch.object(mod, name, self.raising(exc)):
                    v = verdict(base_cert())
                self.assertEqual(v["status"], "UNRESOLVED", (name, exc))
                self.assertIsNone(v["recomputed"])

    def test_an_unprintable_hypothesis_detail_is_unresolved(self):
        real = C.phase.check_lower_bound
        with mock.patch.object(C.phase, "check_lower_bound",
                               lambda *a, **k: (real(*a, **k)[0], {"x": float("nan")})):
            v = verdict(base_cert("vdc-hypothesis"))
        self.assertEqual(v["status"], "UNRESOLVED")
        json.dumps(v, allow_nan=False)

    def test_a_malformed_certificate_is_rejected_before_any_computation(self):
        with mock.patch.object(kernels, "bessel_j", self.raising(TypeError("never reached"))):
            for c in [set_claim(base_cert(), lo="2", hi="1"), set_claim(base_cert(), lo="x"), base_cert(n=1.5)]:
                self.assertEqual(verdict(c)["status"], "REJECTED")


# ---- section 5: transport limits ----

class _EndlessStream:
    """A binary source that never ends; counts what was handed out and refuses an unbounded read."""

    def __init__(self, chunk=b" "):
        self.chunk, self.given = chunk, 0

    def read(self, n=-1):
        if n is None or n < 0:
            raise AssertionError("an unbounded read of a source that never ends")
        if self.given > 4 * STATEMENTS_LIMIT:
            raise AssertionError("read far beyond the limit")
        n = min(n, 65536)
        self.given += n
        return (self.chunk * (n // len(self.chunk) + 1))[:n]

    def close(self):
        pass

    def __enter__(self):
        return self

    def __exit__(self, *a):
        return False


def padded(raw, size):
    """`raw` followed by spaces (valid JSON whitespace) to exactly `size` bytes."""
    assert len(raw) <= size
    return raw + b" " * (size - len(raw))


class TransportLimits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.at = padded(GOOD, CERT_LIMIT)
        cls.over = padded(GOOD, CERT_LIMIT + 1)
        cls.at_path, cls.over_path = tmpfile(cls.at), tmpfile(cls.over)
        cls.list_at = padded(STATEMENTS_RAW, STATEMENTS_LIMIT)
        cls.list_over = padded(STATEMENTS_RAW, STATEMENTS_LIMIT + 1)
        cls.list_at_path, cls.list_over_path = tmpfile(cls.list_at), tmpfile(cls.list_over)
        cls.cert_path = tmpfile(json.dumps(C.make("lattice-envelope", {"d": 1, "t": "2"}, STATEMENTS)).encode())

    @classmethod
    def tearDownClass(cls):
        for p in (cls.at_path, cls.over_path, cls.list_at_path, cls.list_over_path, cls.cert_path):
            os.unlink(p)

    def test_limits_are_the_contract_values(self):
        self.assertEqual((C.CERT_LIMIT, C.STATEMENTS_LIMIT, C.MAX_DEPTH, C.MAX_REASONS, C.MAX_REASON_LEN),
                         (CERT_LIMIT, STATEMENTS_LIMIT, 32, 64, 512))
        self.assertEqual((len(self.at), len(self.over)), (CERT_LIMIT, CERT_LIMIT + 1))

    def assert_transport(self, rc, out, err):
        self.assertEqual((rc, out), (3, type(out)()))  # exit code 3, nothing (no verdict, no hash) on stdout
        self.assertIn("transport", err if isinstance(err, str) else err.decode())

    # -- certificate: 1 MiB --
    def test_certificate_from_a_file(self):
        rc, out, err = cli(["check", self.at_path, "--statements", STATEMENTS_PATH])
        self.assertEqual((rc, json.loads(out)["status"]), (0, "CERTIFIED"))
        self.assert_transport(*cli(["check", self.over_path, "--statements", STATEMENTS_PATH]))

    def test_certificate_from_standard_input(self):
        p = run_module(["check", "-", "--statements", STATEMENTS_PATH], input_bytes=self.at)
        self.assertEqual((p.returncode, json.loads(p.stdout)["status"]), (0, "CERTIFIED"), p.stderr)
        p = run_module(["check", "-", "--statements", STATEMENTS_PATH], input_bytes=self.over)
        self.assert_transport(p.returncode, p.stdout, p.stderr)

    def test_certificate_from_memory(self):
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, SHA)
        for conv in (bytes, bytearray, memoryview):
            self.assertEqual(api.verify_bytes(conv(self.at), reg).status, "CERTIFIED")
            with self.assertRaises(api.TransportError):
                api.verify_bytes(conv(self.over), reg)
        self.assertEqual(api.verify_file(self.at_path, reg).status, "CERTIFIED")
        with self.assertRaises(api.TransportError):
            api.verify_file(self.over_path, reg)
        self.assertEqual(C._check_bytes(self.at, STATEMENTS, SHA)["status"], "CERTIFIED")
        with self.assertRaises(C.TransportError):
            C._check_bytes(self.over, STATEMENTS, SHA)
        self.assertFalse(issubclass(api.TransportError, (api.UsageError, api.RegistryError)))
        with self.assertRaises(api.TransportError):
            api.verify_file(HERE, reg)  # a directory: a read that fails

    def test_bytes_over_the_limit_are_not_parsed(self):
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None)
        with mock.patch.object(C, "loads_certificate", side_effect=AssertionError("parsed")), \
                mock.patch.object(C.hashlib, "sha256", side_effect=AssertionError("hashed")):
            with self.assertRaises(api.TransportError):
                api.verify_bytes(self.over, reg)
            with self.assertRaises(C.TransportError):
                C._check_bytes(b"{" * (CERT_LIMIT + 1), STATEMENTS, SHA)

    def test_certificate_reads_stop_at_limit_plus_one(self):
        src = _EndlessStream()
        with mock.patch.object(sys, "stdin", mock.Mock(buffer=src)):
            rc, out, err = cli(["check", "-", "--statements", STATEMENTS_PATH])
        self.assert_transport(rc, out, err)
        self.assertEqual(src.given, CERT_LIMIT + 1)
        real_open, src = open, _EndlessStream()

        def fake_open(path, *a, **k):
            return src if path == "/endless/certificate" else real_open(path, *a, **k)

        with mock.patch("builtins.open", fake_open):
            rc, out, err = cli(["check", "/endless/certificate", "--statements", STATEMENTS_PATH])
            self.assert_transport(rc, out, err)
            self.assertEqual(src.given, CERT_LIMIT + 1)
            src.given = 0
            with self.assertRaises(api.TransportError):
                api.verify_file("/endless/certificate", api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None))
            self.assertEqual(src.given, CERT_LIMIT + 1)

    def endless_writer(self):
        code = "import sys\nb = b' ' * 65536\ntry:\n    while True: sys.stdout.buffer.write(b)\nexcept OSError: pass\n"
        return subprocess.Popen([sys.executable, "-c", code], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)

    def run_on_endless_pipe(self, args):
        w = self.endless_writer()
        try:
            flags = ["-O"] if sys.flags.optimize == 1 else (["-OO"] if sys.flags.optimize >= 2 else [])
            kw = {"preexec_fn": _limit_memory} if sys.platform.startswith("linux") else {}
            p = subprocess.run([sys.executable, *flags, "-m", "oscint_cert", *args], cwd=PKG, stdin=w.stdout,
                               capture_output=True, timeout=60, **kw)
        finally:
            w.stdout.close()
            w.kill()
            w.wait()
        return p

    def test_certificate_from_an_endless_pipe(self):
        p = self.run_on_endless_pipe(["check", "-", "--statements", STATEMENTS_PATH])
        self.assert_transport(p.returncode, p.stdout, p.stderr)

    @unittest.skipUnless(os.path.exists("/dev/zero"), "no /dev/zero")
    def test_certificate_from_a_device_that_never_ends(self):
        p = run_module(["check", "/dev/zero", "--statements", STATEMENTS_PATH], timeout=60)
        self.assert_transport(p.returncode, p.stdout, p.stderr)

    # -- statement list: 8 MiB --
    def test_statement_list_from_a_file(self):
        rc, out, err = cli(["check", self.cert_path, "--statements", self.list_at_path])
        self.assertEqual((rc, json.loads(out)["status"]), (0, "CERTIFIED"), err)
        self.assert_transport(*cli(["check", self.cert_path, "--statements", self.list_over_path]))
        self.assert_transport(*cli(["make", "bessel-j", "--inputs", '{"n": 0, "x": "1"}', "--statements",
                                    self.list_over_path]))
        rc, out, err = cli(["make", "bessel-j", "--inputs", '{"n": 0, "x": "1"}', "--statements", self.list_at_path])
        self.assertEqual(rc, 0)

    @unittest.skipUnless(os.path.exists("/dev/stdin"), "no /dev/stdin")
    def test_statement_list_from_standard_input(self):
        p = run_module(["check", self.cert_path, "--statements", "/dev/stdin"], input_bytes=self.list_at)
        self.assertEqual((p.returncode, json.loads(p.stdout)["status"]), (0, "CERTIFIED"), p.stderr)
        p = run_module(["check", self.cert_path, "--statements", "/dev/stdin"], input_bytes=self.list_over)
        self.assert_transport(p.returncode, p.stdout, p.stderr)

    @unittest.skipUnless(os.path.exists("/dev/stdin"), "no /dev/stdin")
    def test_statement_list_from_an_endless_pipe(self):
        p = self.run_on_endless_pipe(["check", self.cert_path, "--statements", "/dev/stdin"])
        self.assert_transport(p.returncode, p.stdout, p.stderr)

    def test_statement_list_from_memory(self):
        reg = api.PinnedRegistry.from_bytes(self.list_at, None)
        self.assertEqual(api.verify_file(self.cert_path, reg).status, "CERTIFIED")
        api.PinnedRegistry.from_file(self.list_at_path, None)
        for make in (lambda: api.PinnedRegistry.from_bytes(self.list_over, None),
                     lambda: api.PinnedRegistry.from_bytes(memoryview(self.list_over), None),
                     lambda: api.PinnedRegistry.from_file(self.list_over_path, None),
                     lambda: api.PinnedRegistry.from_file("/nonexistent/statements.json", None)):
            with self.assertRaises(api.RegistryTransportError):
                make()
        self.assertTrue(issubclass(api.RegistryTransportError, api.TransportError))
        self.assertTrue(issubclass(api.RegistryTransportError, api.RegistryError))
        C.parse_statements(self.list_at)
        with self.assertRaises(C.TransportError):
            C.parse_statements(self.list_over)

    def test_statement_list_reads_stop_at_limit_plus_one(self):
        real_open, src = open, _EndlessStream()

        def fake_open(path, *a, **k):
            return src if path == "/endless/statements" else real_open(path, *a, **k)

        with mock.patch("builtins.open", fake_open):
            self.assert_transport(*cli(["check", self.cert_path, "--statements", "/endless/statements"]))
            self.assertEqual(src.given, STATEMENTS_LIMIT + 1)
            src.given = 0
            with self.assertRaises(api.RegistryTransportError):
                api.PinnedRegistry.from_file("/endless/statements", None)
            self.assertEqual(src.given, STATEMENTS_LIMIT + 1)

    def test_read_limited_unit(self):
        for n in (0, 1, 5, 6, 7, 100):
            data = b"x" * n
            src = io.BufferedReader(io.BytesIO(data), buffer_size=2)
            if n <= 6:
                self.assertEqual(C.read_limited(src, 6), data)
            else:
                with self.assertRaises(C.TransportError):
                    C.read_limited(src, 6)
                self.assertEqual(src.tell(), 7)  # limit + 1 bytes consumed, not one more


# ---- section 5: depth ----

class Depth(unittest.TestCase):
    def test_depth_32_parses_and_33_is_rejected_without_building_it(self):
        for opener, closer, inner in [("[", "]", ""), ('{"a":', "}", "1"), ('[{"a":', "}]", "1")]:
            def nest(k):
                return opener * k + inner + closer * k
            per = 2 if opener == '[{"a":' else 1
            ok, deep = nest(32 // per), nest(32 // per + 1)
            self.assertIsNone(C.depth_error(ok))
            self.assertIsNotNone(C.depth_error(deep))
            C.loads_certificate(ok)
            with mock.patch.object(C.json, "loads", side_effect=AssertionError("a value was built")):
                with self.assertRaises(C.CertError):
                    C.loads_certificate(deep)
                with self.assertRaises(C.CertError):
                    C.loads_strict(deep)
                v = C._check_bytes(deep.encode(), STATEMENTS, SHA)
            self.assertEqual(v["status"], "REJECTED")
            self.assertIn("deeper than 32", v["reasons"][0])
            self.assertNotIn("deeper", C._check_bytes(ok.encode(), STATEMENTS, SHA)["reasons"][0])

    def test_brackets_inside_strings_do_not_count(self):
        for s in ['["' + "[" * 40 + '"]', '["\\"' + "[" * 40 + '"]', '["\\\\", ' + '"' + "{" * 40 + '"]',
                  '{"' + "[" * 40 + '": 1}']:
            self.assertIsNone(C.depth_error(s), s)
            C.loads_certificate(s)
        self.assertIsNotNone(C.depth_error('["\\\\"' + ", [" * 33 + "]" * 34))
        self.assertIsNone(C.depth_error('["' + "[" * 100))  # unterminated string: the parser stops there

    def test_a_deep_certificate_in_a_valid_place(self):
        raw = GOOD.replace(b'"producer": "test"', b'"producer": "test", "z": ' + b"[" * 31 + b"]" * 31)
        v = C._check_bytes(raw, STATEMENTS, SHA)
        self.assertEqual(v["status"], "REJECTED")  # an extra key, at depth 32: structure, not depth
        raw = GOOD.replace(b'"producer": "test"', b'"producer": "test", "z": ' + b"[" * 32 + b"]" * 32)
        self.assertIn("deeper than 32", C._check_bytes(raw, STATEMENTS, SHA)["reasons"][0])

    def test_python_objects_and_cycles(self):
        c = base_cert()
        c["inputs"]["x"] = c  # a cycle: terminates through the depth
        self.assertEqual(verdict(c)["status"], "REJECTED")

    def test_statement_list_depth(self):
        cert = tmpfile(json.dumps(C.make("lattice-envelope", {"d": 1, "t": "2"}, STATEMENTS)).encode())
        text = STATEMENTS_RAW.decode()
        i = text.index('"label": "S1.1"')
        # list object (1), "statements" array (2), entry object (3), then k more levels
        for k, usable in [(29, True), (30, False), (2000, False)]:
            raw = (text[:i] + '"deep": ' + "[" * k + "]" * k + ", " + text[i:]).encode()
            rc, out, err = cli(["check", cert, "--statements", tmpfile(raw)])
            self.assertEqual(rc, 0 if usable else 3, (k, err))
            if usable:
                api.PinnedRegistry.from_bytes(raw, None)
            else:
                self.assertEqual(out, "")
                with self.assertRaises(api.RegistryError):
                    api.PinnedRegistry.from_bytes(raw, None)


# ---- section 5: reasons ----

class Reasons(unittest.TestCase):
    def test_cap_reasons_unit(self):
        for n in (0, 1, 63, 64):
            self.assertEqual(C.cap_reasons([str(i) for i in range(n)]), [str(i) for i in range(n)])
        for n in (65, 66, 1000):
            out = C.cap_reasons([str(i) for i in range(n)])
            self.assertEqual(len(out), 64)
            self.assertEqual(out[:63], [str(i) for i in range(63)])
            self.assertIn(f"{n - 63} further reasons omitted", out[63])
        for s, want in [("a" * 511, "a" * 511), ("a" * 512, "a" * 512), ("a" * 513, "a" * 511 + "…"),
                        ("é" * 513, "é" * 511 + "…"), ("\U0001F600" * 512, "\U0001F600" * 512),
                        ("\U0001F600" * 600, "\U0001F600" * 511 + "…")]:
            self.assertEqual(C.cap_reasons([s]), [want])
            self.assertLessEqual(len(C.cap_reasons([s])[0]), 512)

    def test_verdicts_are_capped(self):
        many = [f"finding {i}: " + "x" * 600 for i in range(100)]
        with mock.patch.object(C, "_structure", lambda cert, st: list(many)):
            v = verdict(base_cert())
            rc, out, err = cli(["check", tmpfile(GOOD), "--statements", STATEMENTS_PATH])
        for vv in (v, json.loads(out)):
            self.assertEqual(vv["status"], "REJECTED")
            self.assertEqual(len(vv["reasons"]), 64)
            self.assertTrue(all(len(r) <= 512 for r in vv["reasons"]))
            self.assertTrue(vv["reasons"][0].endswith("…"))
            self.assertIn("37 further reasons omitted", vv["reasons"][63])

    def test_a_long_failure_message_is_cut(self):
        with mock.patch.object(kernels, "bessel_j", side_effect=ValueError("y" * 10000)):
            v = verdict(base_cert())
        self.assertEqual((v["status"], len(v["reasons"][0])), ("UNRESOLVED", 512))
        self.assertTrue(v["reasons"][0].endswith("…"))


# ---- section 6: formats ----

class Formats(unittest.TestCase):
    def test_both_certificate_formats_are_accepted_identically(self):
        for kind in ("bessel-j", "lattice-population", "lattice-envelope", "vdc-hypothesis"):  # the kinds of rev 3
            v1 = verdict(base_cert(kind, fmt="oscint-certificate/0.1"))
            v2 = verdict(base_cert(kind, fmt="oscint-certificate/0.2"))
            self.assertEqual(v1, v2)
            self.assertEqual(v1["status"], "CERTIFIED")
            self.assertEqual(v1["format"], "oscint-verdict/0.2")
        for fmt in ["oscint-certificate/0.3", "oscint-certificate/0.10", "oscint-certificate/0", "", None,
                    ["oscint-certificate/0.2"], 0.2]:
            self.assertEqual(verdict(base_cert(fmt=fmt))["status"], "REJECTED", fmt)

    def test_make_writes_format_0_2(self):
        self.assertEqual(oscint_cert.CERT_FORMAT, "oscint-certificate/0.2")
        self.assertEqual(oscint_cert.VERDICT_FORMAT, "oscint-verdict/0.2")
        rc, out, err = cli(["make", "bessel-j", "--inputs", '{"n": 1, "x": "1"}', "--statements", STATEMENTS_PATH])
        self.assertEqual((rc, json.loads(out)["format"]), (0, "oscint-certificate/0.2"))
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None)
        made = api.make_certificate("bessel-j", {"n": 1, "x": "1"}, reg)
        self.assertEqual(json.loads(made)["format"], "oscint-certificate/0.2")
        res = api.verify_bytes(made, reg)
        self.assertEqual((res.status, res.verdict["format"]), ("CERTIFIED", "oscint-verdict/0.2"))
        old = json.loads(made)
        old["format"] = "oscint-certificate/0.1"
        self.assertEqual(api.verify_bytes(json.dumps(old).encode(), reg).status, "CERTIFIED")
        self.assertEqual(oscint_cert.__version__, "0.4.0")


# ---- finding E-6: a registry with contents that differ from its hashed bytes ----

def altered_list():
    """The statement list with the commitment of LS-D changed, as bytes, and the certificate that matches it."""
    data = json.loads(STATEMENTS_RAW)
    for s in data["statements"]:
        if s["label"] == "LS-D":
            s["commitment"] = "f" * 64
    raw = json.dumps(data).encode()
    st, _sha = C.parse_statements(raw)
    cert = C.make("lattice-envelope", {"d": 1, "t": "2"}, st)
    return raw, st, json.dumps(cert).encode()


class RegistryCannotBeForged(unittest.TestCase):
    def setUp(self):
        self.reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, SHA)
        self.alt_raw, self.alt_st, self.alt_cert = altered_list()

    def assert_genuine(self, reg):
        """`reg` still holds exactly the genuine bytes: the forged certificate is not CERTIFIED."""
        res = api.verify_bytes(self.alt_cert, reg)
        self.assertEqual(res.status, "REJECTED")
        self.assertEqual(res.statements_sha256, SHA)

    def test_the_e6_attack_on_the_class(self):
        """The finding: a direct call with altered entries and the genuine hash gave a pinned CERTIFIED."""
        frozen = {k: dict(v) for k, v in self.alt_st.items()}
        for args, kw in [((), {"sha256": SHA, "pinned": True, "_statements": frozen}),
                         ((SHA, True, frozen), {}), ((), {})]:
            with self.assertRaises(TypeError):
                api.PinnedRegistry(*args, **kw)
        with self.assertRaises(TypeError):
            api.PinnedRegistry.__new__(api.PinnedRegistry)

    def test_attribute_assignment_and_deletion(self):
        for name, value in [("_statements", self.alt_st), ("_raw", self.alt_raw), ("_expected", None),
                            ("sha256", SHA), ("pinned", True), ("new", 1)]:
            with self.assertRaises(AttributeError):
                setattr(self.reg, name, value)
            with self.assertRaises(dataclasses.FrozenInstanceError):
                setattr(self.reg, name, value)
        for name in ("_raw", "_expected", "sha256"):
            with self.assertRaises(AttributeError):
                delattr(self.reg, name)
        self.assertFalse(hasattr(self.reg, "__dict__"))
        with self.assertRaises(TypeError):
            vars(self.reg)
        self.assert_genuine(self.reg)

    def test_entries_are_read_only_at_every_depth(self):
        with self.assertRaises(TypeError):
            self.reg.entry("LS-D")["commitment"] = "f" * 64
        for v in self.reg.entry("LS-D").values():
            self.assertIsInstance(v, (str, int, float, bool, type(None), tuple, type(self.reg.entry("LS-D"))))
        self.assert_genuine(self.reg)

    def test_replace_copy_and_subclassing(self):
        with self.assertRaises(TypeError):
            dataclasses.replace(self.reg, _statements=self.alt_st)
        if hasattr(copy, "replace"):  # Python 3.13
            with self.assertRaises(TypeError):
                copy.replace(self.reg, pinned=True)
        self.assertIs(copy.copy(self.reg), self.reg)
        self.assertIs(copy.deepcopy(self.reg), self.reg)
        self.assertIs(copy.deepcopy({"r": self.reg})["r"], self.reg)
        with self.assertRaises(TypeError):
            class Sub(api.PinnedRegistry):  # noqa: F841
                pass

    def test_pickle_hashes_the_bytes_again(self):
        for proto in range(pickle.HIGHEST_PROTOCOL + 1):
            back = pickle.loads(pickle.dumps(self.reg, proto))
            self.assertEqual((back.sha256, back.pinned), (SHA, True))
            self.assertEqual(back, self.reg)
            self.assert_genuine(back)
        old = STATEMENTS_RAW[STATEMENTS_RAW.index(b'"LS-D"'):]
        i = old.index(b'"commitment": "') + len(b'"commitment": "')
        genuine_commitment = old[i:i + 64]
        blob = pickle.dumps(self.reg)
        self.assertEqual(blob.count(genuine_commitment), 1)
        edited = blob.replace(genuine_commitment, b"f" * 64)
        with self.assertRaises(api.RegistryError):  # pinned: the edited bytes do not have the expected hash
            pickle.loads(edited)
        blob = pickle.dumps(api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None))
        back = pickle.loads(blob.replace(genuine_commitment, b"f" * 64))
        # unpinned: the registry is that of the edited bytes, and says so by its hash
        self.assertEqual((back.sha256, back.pinned), (C.hashlib.sha256(
            STATEMENTS_RAW.replace(genuine_commitment, b"f" * 64)).hexdigest(), False))
        self.assertNotEqual(back.sha256, SHA)

    def test_objects_not_made_by_the_constructors_are_refused(self):
        bare = object.__new__(api.PinnedRegistry)
        with self.assertRaises(api.UsageError):
            api.verify_bytes(self.alt_cert, bare)
        with self.assertRaises(api.UsageError):
            api.make_certificate("bessel-j", {"n": 0, "x": "1"}, bare)
        with self.assertRaises(api.UsageError):
            api.verify_bytes(self.alt_cert, mock.Mock(spec=api.PinnedRegistry, sha256=SHA, pinned=True))
        self.assertEqual(repr(bare), "PinnedRegistry(<not usable>)")

    def test_circumventing_the_guard_cannot_split_contents_from_hash(self):
        """object.__setattr__ goes around the guard. Even so, the entries are always those of the bytes held, and the
        bytes are hashed again at every use: a pinned registry with other bytes is refused, and an unpinned one
        reports the hash of the bytes it really used."""
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, SHA)
        object.__setattr__(reg, "_raw", self.alt_raw)
        with self.assertRaises(api.UsageError):
            api.verify_bytes(self.alt_cert, reg)
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None)
        object.__setattr__(reg, "_raw", self.alt_raw)
        res = api.verify_bytes(self.alt_cert, reg)
        self.assertEqual((res.status, res.statements_pinned), ("CERTIFIED", False))
        self.assertEqual(res.statements_sha256, C.hashlib.sha256(self.alt_raw).hexdigest())
        object.__setattr__(reg, "_raw", bytearray(STATEMENTS_RAW))
        with self.assertRaises(api.UsageError):
            api.verify_bytes(self.alt_cert, reg)

    def test_the_trust_boundary_is_stated_not_enforced(self):
        """Documents the limit stated in the docstring and README: code in the same process that edits the module's
        private state defeats the guard. Python offers no way to stop it; the claim is only that ordinary use
        cannot."""
        doc = api.PinnedRegistry.__doc__ or ""
        if sys.flags.optimize < 2:
            self.assertIn("cannot resist malicious code running in the same process", doc)
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, SHA)
        saved = dict(api._PARSED)
        try:
            api._PARSED[SHA] = api._parsed(self.alt_raw)[0]
            self.assertEqual(api.verify_bytes(self.alt_cert, reg).status, "CERTIFIED")  # defeated, as documented
        finally:
            api._PARSED.clear()
            api._PARSED.update(saved)
        self.assert_genuine(reg)


if __name__ == "__main__":
    unittest.main()
