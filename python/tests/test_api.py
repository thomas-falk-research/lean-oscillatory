# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of the typed API (oscint_cert.api, experimental): its verdicts are those of the command line, byte for byte.

Run from the python/ directory:  python3 -m unittest -v tests.test_api
"""
import contextlib
import copy
import dataclasses
import io
import json
import os
import tempfile
import unittest

import oscint_cert
from oscint_cert import api
from oscint_cert import cert as C
from oscint_cert.__main__ import main

HERE = os.path.dirname(os.path.abspath(__file__))
STATEMENTS_PATH = os.path.join(HERE, "..", "..", "stamps", "statements.json")
with open(STATEMENTS_PATH, "rb") as _f:
    STATEMENTS_RAW = _f.read()
STATEMENTS, SHA = C.parse_statements(STATEMENTS_RAW)

EXAMPLES = [
    ("bessel-j", {"n": 3, "x": "4.64"}),
    ("bessel-j", {"n": -7, "x": "-12/5"}),
    ("lattice-population", {"n": 1, "t": "1"}),
    ("lattice-population", {"n": 0, "t": "0"}),
    ("lattice-envelope", {"d": 1, "t": "2"}),
    ("lattice-envelope", {"d": 3, "t": "-1/1000"}),
    ("vdc-hypothesis", {"phase": [{"amp": "1", "freq": 1, "fn": "cos"}], "order": 2, "a": "-1/2", "b": "1/2",
                        "mu": "4/5", "t": "100"}),
    ("vdc-hypothesis", {"phase": [{"amp": "1", "freq": 1, "fn": "sin"}, {"amp": "1/10", "freq": 2, "fn": "cos"}],
                        "order": 3, "a": "-0.25", "b": "0.25", "mu": "1/2", "t": "7"}),
]
# 0.4.0: the gated kind (contract 0.2, section 8): its honest certificates are UNRESOLVED, never CERTIFIED
HOP_EXAMPLE = ("hop-entry", {"d": 1, "hops": [{"z": [1], "re": "1/2", "im": "1/3"}, {"z": [-1], "re": "1/2", "im": "-1/3"}],
                   "t": "1/2", "degree": 6, "source": [0], "target": [1], "domain": {"type": "infinite"}, "digits": 12})


def cli(argv, stdin=None):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = main(argv)
        except SystemExit as e:
            rc = e.code
    return rc, out.getvalue(), err.getvalue()


def tmpfile(data):
    f = tempfile.NamedTemporaryFile(suffix=".json", delete=False)
    f.write(data)
    f.close()
    return f.name


def corpus():
    """Certificates of every kind and every status, and bytes that are not certificates."""
    out = []
    for kind, inputs in EXAMPLES:
        c = C.make(kind, inputs, STATEMENTS, 20)
        out.append(json.dumps(c).encode())
        out.append(json.dumps(c, indent=1, sort_keys=True).encode())
        box = c["claim"]["bound"] if kind == "vdc-hypothesis" else c["claim"]
        m = copy.deepcopy(c)
        mb = m["claim"]["bound"] if kind == "vdc-hypothesis" else m["claim"]
        mb["lo"], mb["hi"] = "1000", "1001"
        out.append(json.dumps(m).encode())                                  # REJECTED (disjoint)
        m = copy.deepcopy(c)
        mb = m["claim"]["bound"] if kind == "vdc-hypothesis" else m["claim"]
        mb["hi"] = mb["lo"]
        out.append(json.dumps(m).encode())                                  # point claim
        m = copy.deepcopy(c)
        m["inputs"][sorted(m["inputs"])[-1]] = "1" * 101
        out.append(json.dumps(m).encode())                                  # UNRESOLVED or REJECTED
        m = copy.deepcopy(c)
        m["assumptions"] = ["x"]
        out.append(json.dumps(m).encode())                                  # REJECTED (structure)
        del box
    h = C.make(*HOP_EXAMPLE, STATEMENTS, 20)
    out.append(json.dumps(h).encode())                                      # UNRESOLVED (rule 5 and the gate)
    m = copy.deepcopy(h)
    m["claim"]["re"] = {"lo": "1000", "hi": "1001"}
    out.append(json.dumps(m).encode())                                      # REJECTED (disjoint)
    m = copy.deepcopy(h)
    m["format"] = "oscint-certificate/0.1"
    out.append(json.dumps(m).encode())                                      # REJECTED (format 0.2 required)
    m = C.make(*EXAMPLES[6], STATEMENTS, 20)
    m["inputs"]["mu"] = "9/10"
    out.append(json.dumps(m).encode())                                      # hypothesis FAIL
    m["inputs"]["b"] = "100"
    out.append(json.dumps(m).encode())                                      # hypothesis UNRESOLVED
    out += [b"", b"null", b"[]", b"\xff", b"\xef\xbb\xbf{}", b"[" * 5000, b'{"a": 1, "a": 2}', b'{"a": NaN}']
    return out


class ApiAgreesWithCommandLine(unittest.TestCase):
    def test_verdicts_identical_to_the_command_line(self):
        regs = [(api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None), []),
                (api.PinnedRegistry.from_file(STATEMENTS_PATH, SHA.upper()), ["--expect-statements-sha256",
                                                                             SHA.upper()])]
        statuses = set()
        kinds_seen = set()
        for raw in corpus():
            path = tmpfile(raw)
            try:
                for reg, extra in regs:
                    for digits in (30, 12):
                        rc, out, err = cli(["check", path, "--statements", STATEMENTS_PATH, "--digits", str(digits),
                                            *extra])
                        res = api.verify_bytes(raw, reg, digits=digits)
                        self.assertEqual(res.verdict_json, out, raw[:80])          # byte for byte
                        self.assertEqual(res.verdict, json.loads(out), raw[:80])   # as dicts
                        self.assertEqual(res.exit_code, rc)
                        self.assertEqual(api.verify_file(path, reg, digits=digits).verdict_json, out)
                        self.assertEqual((res.status, list(res.reasons)), (res.verdict["status"],
                                                                           res.verdict["reasons"]))
                        self.assertEqual(res.certificate_sha256, res.verdict["certificate_sha256"])
                        self.assertEqual((res.statements_sha256, res.statements_pinned), (SHA, bool(extra)))
                        statuses.add(res.status)
                        kinds_seen.add(res.verdict["kind"])
            finally:
                os.unlink(path)
        self.assertEqual(statuses, {"CERTIFIED", "REJECTED", "UNRESOLVED"})
        self.assertTrue(set(C.KINDS) <= kinds_seen)

    def test_make_certificate_is_the_command_line_make(self):
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, SHA)
        for kind, inputs in EXAMPLES:
            for digits in (30, 15):
                rc, out, err = cli(["make", kind, "--inputs", json.dumps(inputs), "--statements", STATEMENTS_PATH,
                                    "--digits", str(digits)])
                self.assertEqual(rc, 0)
                made = api.make_certificate(kind, inputs, reg, digits=digits)
                self.assertIsInstance(made, bytes)
                self.assertEqual(made, out.encode("utf-8"))
                self.assertEqual(api.verify_bytes(made, reg, digits=digits).status, "CERTIFIED")
        for digits in (30, 15):  # the gated kind: same bytes from both producers, never CERTIFIED
            rc, out, err = cli(["make", HOP_EXAMPLE[0], "--inputs", json.dumps(HOP_EXAMPLE[1]), "--statements",
                                STATEMENTS_PATH, "--digits", str(digits)])
            self.assertEqual(rc, 0)
            self.assertIn("gated", err)
            made = api.make_certificate(*HOP_EXAMPLE, reg, digits=digits)
            self.assertEqual(made, out.encode("utf-8"))
            self.assertEqual(api.verify_bytes(made, reg, digits=digits).status, "UNRESOLVED")

    def test_kinds(self):
        rc, out, err = cli(["kinds"])
        self.assertEqual((rc, api.kinds()), (0, json.loads(out)))
        self.assertEqual(set(api.kinds()), set(C.KINDS))


class ApiTypes(unittest.TestCase):
    def setUp(self):
        self.reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None)
        self.res = api.verify_bytes(api.make_certificate(*EXAMPLES[4], self.reg), self.reg)

    def test_no_truth_value(self):
        with self.assertRaises(TypeError):
            bool(self.res)
        with self.assertRaises(TypeError):
            if self.res:
                pass
        with self.assertRaises(TypeError):
            not self.res  # noqa: B015
        self.assertEqual(self.res.status, "CERTIFIED")

    def test_frozen(self):
        with self.assertRaises(dataclasses.FrozenInstanceError):
            self.res.status = "REJECTED"
        with self.assertRaises(dataclasses.FrozenInstanceError):
            self.reg.pinned = True
        v = self.res.verdict
        v["status"] = "CERTIFIED-BY-ME"
        self.assertEqual(self.res.verdict["status"], "CERTIFIED")
        with self.assertRaises(TypeError):
            self.reg.entry("LS-D")["proved_by"] = "me"

    def test_exit_codes(self):
        reg = self.reg
        self.assertEqual(api.verify_bytes(b"null", reg).exit_code, 1)
        c = C.make(*EXAMPLES[0], STATEMENTS)
        c["inputs"]["n"] = 10001
        self.assertEqual(api.verify_bytes(json.dumps(c).encode(), reg).exit_code, 2)

    def test_registry_errors_are_exit_3(self):
        with self.assertRaises(api.RegistryError):
            api.PinnedRegistry.from_bytes(STATEMENTS_RAW, "0" * 64)
        with self.assertRaises(api.RegistryError):
            api.PinnedRegistry.from_file("/nonexistent/statements.json", None)
        entry = '{"label": "LS-D", "name": "n", "commitment": "c", "proved_by": "trust me"}'
        for bad in ["[]", "{}", '{"format": "oscint-statements 1"}',
                    '{"format": "oscint-statements 1", "statements": [%s, %s]}' % (entry, entry),
                    '{"format": "oscint-statements 1", "statements": [{"label": "LS-D"}]}', "not json", "[" * 10**5]:
            with self.assertRaises(api.RegistryError, msg=bad[:40]):
                api.PinnedRegistry.from_bytes(bad.encode(), None)
            self.assertEqual(cli(["check", "-", "--statements", tmpfile(bad.encode())])[0], 3)
        self.assertEqual(api.RegistryError.exit_code, 3)
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, SHA.upper())
        self.assertEqual((reg.sha256, reg.pinned), (SHA, True))
        self.assertIn("LS-K", reg.labels)

    def test_usage_errors(self):
        with self.assertRaises(api.UsageError):
            api.verify_bytes("{}", self.reg)
        with self.assertRaises(api.UsageError):
            api.verify_bytes(b"{}", self.reg, digits=9)
        with self.assertRaises(api.UsageError):
            api.verify_bytes(b"{}", self.reg, digits=201)
        with self.assertRaises(api.UsageError):
            api.verify_bytes(b"{}", STATEMENTS)
        with self.assertRaises(api.TransportError):  # contract 0.2, section 5: a failed read is a transport error
            api.verify_file("/nonexistent/cert.json", self.reg)
        with self.assertRaises(TypeError):
            api.verify_bytes(b"{}", self.reg, 30)  # digits is keyword-only

    def test_make_certificate_refuses_floats_and_bad_inputs(self):
        for kind, inputs in [("bessel-j", {"n": 1, "x": 0.5}), ("bessel-j", {"n": 1.0, "x": "1"}),
                             ("vdc-hypothesis", dict(EXAMPLES[6][1], phase=[{"amp": 1.0, "freq": 1, "fn": "cos"}])),
                             ("lattice-envelope", {"d": 1, "t": float("inf")})]:
            with self.assertRaises(api.FloatInputError):
                api.make_certificate(kind, inputs, self.reg)
            with self.assertRaises(TypeError):
                api.make_certificate(kind, inputs, self.reg)
        for kind, inputs in [("vdc-hypothesis", dict(EXAMPLES[6][1], mu="9/10")),
                             ("vdc-hypothesis", dict(EXAMPLES[6][1], b="100")), ("bessel-j", {"n": 0, "x": "401"}),
                             ("lattice-envelope", {"d": 1, "t": "0"}), ("no-such-kind", {}),
                             ("bessel-j", {"n": 10**300, "x": "1"}), ("bessel-j", {"n": 10**5000, "x": "1"}),
                             ("bessel-j", []), ("bessel-j", {"n": 1, "x": "1", "y": "2"})]:
            with self.assertRaises(api.ProducerError, msg=kind):
                api.make_certificate(kind, inputs, self.reg)

    def test_public_names(self):
        for name in ["PinnedRegistry", "CheckResult", "verify_bytes", "verify_file", "make_certificate", "kinds",
                     "RegistryError", "ProducerError", "UsageError", "FloatInputError", "OscIntError"]:
            self.assertIs(getattr(oscint_cert, name), getattr(api, name))
        for mod in (oscint_cert, api, C):
            self.assertFalse(hasattr(mod, "certify"))
        self.assertTrue(os.path.exists(os.path.join(os.path.dirname(api.__file__), "py.typed")))
        self.assertEqual(oscint_cert.__version__, "0.5.0")
        self.assertEqual(C.PRODUCER, "oscint-cert 0.5.0")
        self.assertEqual(self.res.verdict["checker"], "oscint-cert 0.5.0")


if __name__ == "__main__":
    unittest.main()


class ReprLimits(unittest.TestCase):
    """Regression (session 21): `reprlib.Repr(maxlevel=...)` needs Python 3.12; the package declares 3.11."""

    def test_repr_is_built_without_keyword_arguments(self):
        import ast
        import inspect
        from oscint_cert import rational
        calls = [n for n in ast.walk(ast.parse(inspect.getsource(rational)))
                 if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr == "Repr"]
        self.assertEqual(len(calls), 1)
        self.assertEqual((calls[0].args, calls[0].keywords), ([], []))

    def test_limits_are_in_force(self):
        from oscint_cert import rational
        r = rational._REPR
        self.assertEqual((r.maxlevel, r.maxlist, r.maxdict, r.maxstring, r.maxother, r.maxlong), (3, 6, 6, 60, 60, 60))
        self.assertLess(len(rational.show("x" * 10000)), 200)
