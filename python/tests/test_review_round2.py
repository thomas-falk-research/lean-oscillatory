# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests for the engineering review of 0.3.0 (2026-11-29): findings M-1, M-2, L-1, L-2, L-4, L-5, L-7 and N-2, and
the errata of contract 0.2 sections 3, 4 and 5 (docs/contract/certificate-v0.2.md).

Run from the python/ directory:  python3 -m unittest -v tests.test_review_round2
"""
import contextlib
import copy
import dataclasses
import hashlib
import inspect
import io
import json
import os
import pickle
import tempfile
import time
import unittest
from fractions import Fraction as F
from unittest import mock

import oscint_cert
from oscint_cert import api, kernels, phase
from oscint_cert import cert as C
from oscint_cert import rational as R
from oscint_cert.__main__ import main

HERE = os.path.dirname(os.path.abspath(__file__))
STATEMENTS_PATH = os.path.join(HERE, "..", "..", "stamps", "statements.json")
README = os.path.join(HERE, "..", "README.md")
with open(STATEMENTS_PATH, "rb") as _f:
    STATEMENTS_RAW = _f.read()
STATEMENTS, SHA = C.parse_statements(STATEMENTS_RAW)
TERM = {"amp": "1", "freq": 1, "fn": "cos"}


def base_cert(kind="bessel-j", **inputs):
    label, asm = C.KINDS[kind]
    stmt = None if label is None else {k: STATEMENTS[label][k] for k in ("label", "name", "commitment")}
    inp = {"bessel-j": {"n": 0, "x": "0"}, "lattice-population": {"n": 0, "t": "1"},
           "lattice-envelope": {"d": 1, "t": "2"},
           "vdc-hypothesis": {"phase": [dict(TERM)], "order": 2, "a": "-1/2", "b": "1/2", "mu": "4/5",
                              "t": "100"}}[kind]
    inp.update(inputs)
    box = {"lo": "-1000000", "hi": "1000000"}
    claim = {"holds": True, "bound": box} if kind == "vdc-hypothesis" else box
    return {"format": "oscint-certificate/0.2", "kind": kind, "statement": stmt, "inputs": inp, "claim": claim,
            "assumptions": list(asm), "producer": "test"}


def tmpfile(data):
    f = tempfile.NamedTemporaryFile(suffix=".json", delete=False)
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


def altered():
    """The statement list with LS-D's commitment changed (bytes, mapping) and a certificate that matches it."""
    data = json.loads(STATEMENTS_RAW)
    for s in data["statements"]:
        if s["label"] == "LS-D":
            s["commitment"] = "f" * 64
    raw = json.dumps(data).encode()
    st, _ = C.parse_statements(raw)
    return raw, st, json.dumps(C.make("lattice-envelope", {"d": 1, "t": "2"}, st)).encode()


GOOD = json.dumps(base_cert()).encode()


# ---- M-1: no public function takes a statement mapping with a caller-supplied hash or pin ----

class M1NoPublicMappingWithHash(unittest.TestCase):
    def test_the_m1_attack(self):
        """The finding: cert.check_bytes(raw, made_up_mapping, genuine_sha, pinned=True) gave a pinned CERTIFIED."""
        _raw, st, cert = altered()
        with self.assertRaises(TypeError):
            C.check_bytes(cert, st, SHA, pinned=True)
        with self.assertRaises(TypeError):
            C.check_bytes(cert, st, SHA, 30, True)
        with self.assertRaises(TypeError):
            C.check_bytes(cert, st)
        self.assertFalse(hasattr(C, "check"))

    def test_public_check_bytes_hashes_the_list_itself(self):
        alt_raw, _st, cert = altered()
        with self.assertRaises(C.CertError):
            C.check_bytes(cert, alt_raw, expected_sha256=SHA)            # the pin refers to the bytes given
        v = C.check_bytes(cert, alt_raw)
        self.assertEqual((v["status"], v["statements_pinned"], v["statements_sha256"]),
                         ("CERTIFIED", False, hashlib.sha256(alt_raw).hexdigest()))
        self.assertEqual(C.check_bytes(cert, STATEMENTS_RAW, expected_sha256=SHA.upper())["status"], "REJECTED")
        good = json.dumps(C.make("lattice-envelope", {"d": 1, "t": "2"}, STATEMENTS)).encode()
        for lst in (STATEMENTS_RAW, bytearray(STATEMENTS_RAW), memoryview(STATEMENTS_RAW)):
            v = C.check_bytes(good, lst, expected_sha256=SHA)
            self.assertEqual((v["status"], v["statements_pinned"], v["statements_sha256"]), ("CERTIFIED", True, SHA))
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, SHA)
        self.assertEqual(C.check_bytes(good, reg)["statements_pinned"], True)
        with self.assertRaises(TypeError):
            C.check_bytes(good, reg, expected_sha256=SHA)
        with self.assertRaises(TypeError):
            C.check_bytes(good, dict(STATEMENTS))
        with self.assertRaises(TypeError):
            C.check_bytes(good, mock.Mock(spec=api.PinnedRegistry))
        with self.assertRaises(C.TransportError):
            C.check_bytes(b" " * (C.CERT_LIMIT + 1), STATEMENTS_RAW)
        with self.assertRaises(C.TransportError):
            C.check_bytes(good, b" " * (C.STATEMENTS_LIMIT + 1))

    def test_public_check_bytes_is_the_command_line(self):
        good = json.dumps(C.make("bessel-j", {"n": 3, "x": "1/7"}, STATEMENTS)).encode()
        for cert in (good, GOOD, b"null", b'{"kind": "bessel-j"}'):
            rc, out, err = cli(["check", tmpfile(cert), "--statements", STATEMENTS_PATH, "--expect-statements-sha256",
                                SHA])
            self.assertEqual(json.dumps(C.check_bytes(cert, STATEMENTS_RAW, expected_sha256=SHA), indent=1,
                                        sort_keys=True) + "\n", out)

    def test_no_public_signature_pairs_a_mapping_with_a_hash_or_pin(self):
        """Every public function and public method of the package: none has a statement-mapping parameter together
        with a hash or pin parameter."""
        mapping_names = {"statements"}
        trust_names = {"statements_sha256", "sha", "sha256", "pinned", "pin"}
        found = []
        for mod in (oscint_cert, api, C, phase, kernels, R):
            for name, obj in vars(mod).items():
                if name.startswith("_"):
                    continue
                cands = [(name, obj)]
                if inspect.isclass(obj) and obj.__module__.startswith("oscint_cert"):
                    cands += [(f"{name}.{n}", getattr(obj, n)) for n in vars(obj) if not n.startswith("_")]
                for qual, fn in cands:
                    if not callable(fn):
                        continue
                    try:
                        params = set(inspect.signature(fn).parameters)
                    except (TypeError, ValueError):
                        continue
                    if params & mapping_names and params & trust_names:
                        found.append(f"{mod.__name__}.{qual}{sorted(params)}")
        self.assertEqual(found, [])

    def test_api_docstring_names_the_internal_function(self):
        if api.__doc__:  # absent under -OO
            self.assertIn("cert._check_bytes", api.__doc__)
            self.assertNotIn("comes from `cert.check_bytes`", api.__doc__)


# ---- M-2: a CheckResult is made only by verify_bytes / verify_file ----

class M2CheckResultCannotBeForged(unittest.TestCase):
    def setUp(self):
        self.reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None)
        self.rej = api.verify_bytes(GOOD.replace(b'"lo": "-1000000"', b'"lo": "x"'), self.reg)
        self.assertEqual((self.rej.status, self.rej.statements_pinned), ("REJECTED", False))

    def test_the_m2_attacks(self):
        with self.assertRaises(TypeError):
            api.CheckResult(status="CERTIFIED", reasons=(), certificate_sha256="0" * 64, statements_sha256=SHA,
                            statements_pinned=True, verdict_json="{}")
        with self.assertRaises(TypeError):
            api.CheckResult()
        with self.assertRaises(TypeError):
            dataclasses.replace(self.rej, statements_pinned=True)
        with self.assertRaises(TypeError):
            dataclasses.replace(self.rej, status="CERTIFIED")
        if hasattr(copy, "replace"):
            with self.assertRaises(TypeError):
                copy.replace(self.rej, status="CERTIFIED")
        for name, value in [("status", "CERTIFIED"), ("statements_pinned", True), ("verdict_json", "{}"),
                            ("_text", '{"status": "CERTIFIED"}'), ("new", 1)]:
            with self.assertRaises(dataclasses.FrozenInstanceError):
                setattr(self.rej, name, value)
        with self.assertRaises(dataclasses.FrozenInstanceError):
            del self.rej._text
        with self.assertRaises(TypeError):
            class Sub(api.CheckResult):  # noqa: F841
                pass
        self.assertIs(copy.copy(self.rej), self.rej)
        self.assertIs(copy.deepcopy(self.rej), self.rej)
        for proto in range(pickle.HIGHEST_PROTOCOL + 1):
            with self.assertRaises(TypeError):
                pickle.dumps(self.rej, proto)
        self.assertFalse(hasattr(self.rej, "__dict__"))
        self.assertEqual(self.rej.status, "REJECTED")

    def test_every_field_is_derived_from_the_verdict_text(self):
        good = api.make_certificate("lattice-envelope", {"d": 1, "t": "2"}, self.reg)
        for res in (self.rej, api.verify_bytes(good, self.reg),
                    api.verify_bytes(good, api.PinnedRegistry.from_bytes(STATEMENTS_RAW, SHA))):
            v = json.loads(res.verdict_json)
            self.assertEqual((res.status, list(res.reasons), res.certificate_sha256, res.statements_sha256,
                              res.statements_pinned, res.exit_code, res.verdict),
                             (v["status"], v["reasons"], v["certificate_sha256"], v["statements_sha256"],
                              v["statements_pinned"], {"CERTIFIED": 0, "REJECTED": 1, "UNRESOLVED": 2}[v["status"]], v))

    def test_objects_not_made_by_verify_are_unusable(self):
        bare = object.__new__(api.CheckResult)
        for attr in ("status", "verdict_json", "statements_pinned", "verdict"):
            with self.assertRaises(api.UsageError):
                getattr(bare, attr)
        self.assertEqual(repr(bare), "CheckResult(<not usable>)")


# ---- L-5: the documented trust boundary of PinnedRegistry says exactly what holds ----

class L5PickleAndSetattrAreDocumentedExactly(unittest.TestCase):
    def test_a_pickle_edited_in_bytes_and_hash_gives_a_pinned_registry_over_the_edited_bytes(self):
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, SHA)
        i = STATEMENTS_RAW.index(b'"commitment": "', STATEMENTS_RAW.index(b'"LS-D"')) + len(b'"commitment": "')
        genuine = STATEMENTS_RAW[i:i + 64]
        edited_raw = STATEMENTS_RAW.replace(genuine, b"f" * 64)
        edited_sha = hashlib.sha256(edited_raw).hexdigest()
        blob = pickle.dumps(reg).replace(genuine, b"f" * 64).replace(SHA.encode(), edited_sha.encode())
        back = pickle.loads(blob)
        self.assertEqual((back.sha256, back.pinned), (edited_sha, True))  # as the docstring now says

    def test_setattr_on_expected_pins_an_unpinned_registry(self):
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None)
        object.__setattr__(reg, "_expected", reg.sha256)
        self.assertTrue(reg.pinned)  # in-process tampering, outside the boundary, as documented

    def test_the_docstring_and_readme_state_it(self):
        with open(README, encoding="utf-8") as f:
            readme = " ".join(f.read().split())
        texts = [readme] + ([" ".join(api.PinnedRegistry.__doc__.split())] if api.PinnedRegistry.__doc__ else [])
        for text in texts:
            self.assertIn("re-parses and re-hashes the pickled bytes", text)
            self.assertIn("edited in both the bytes and the stored expected hash", text)
            self.assertIn("object.__setattr__", text)
            self.assertIn("pins an unpinned registry", text)
            self.assertNotIn("an edited pickle gives a `RegistryError` when it was pinned and otherwise", text)


# ---- L-1: the shape of a statement list and its numbers ----

class L1StatementListShapeAndNumbers(unittest.TestCase):
    def variant(self, old, new):
        raw = STATEMENTS_RAW.replace(old, new, 1)
        self.assertNotEqual(raw, STATEMENTS_RAW)
        return raw

    def assert_unusable(self, raw, msg):
        with self.assertRaises(api.RegistryError, msg=msg):
            api.PinnedRegistry.from_bytes(raw, None)
        with self.assertRaises(C.CertError, msg=msg):
            C.parse_statements(raw)
        rc, out, err = cli(["check", tmpfile(GOOD), "--statements", tmpfile(raw)])
        self.assertEqual((rc, out), (3, ""), msg)
        rc, out, err = cli(["make", "bessel-j", "--inputs", '{"n": 0, "x": "1"}', "--statements", tmpfile(raw)])
        self.assertEqual((rc, out), (3, ""), msg)

    def assert_usable(self, raw, msg):
        api.PinnedRegistry.from_bytes(raw, None)
        rc, out, err = cli(["check", tmpfile(GOOD), "--statements", tmpfile(raw)])
        self.assertEqual(rc, 0, (msg, err))

    def test_statements_must_be_an_array_of_objects(self):
        for st in ['""', "{}", '{"label": "LS-D"}', "1", "null", "true", "[1]", '["x"]', "[[]]", "[null]"]:
            self.assert_unusable(json.dumps({"format": "oscint-statements 1", "statements": "@"}).replace(
                '"@"', st).encode(), st)
        self.assert_usable(b'{"format": "oscint-statements 1", "statements": []}', "empty array")
        # an array with one good entry and a non-object
        data = json.loads(STATEMENTS_RAW)
        data["statements"].append(3)
        self.assert_unusable(json.dumps(data).encode(), "trailing 3")

    def test_every_number_is_an_integer_of_at_most_300_digits(self):
        site = b'"format": "oscint-statements 1"'
        for num in [b"1e400", b"1.5", b"1E2", b"-0.0", b"0.0", b"2e0", b"1" * 301, b"-" + b"1" * 301,
                    b"1" + b"0" * 400]:
            self.assert_unusable(self.variant(site, site + b', "n": ' + num), num[:20])
            data = STATEMENTS_RAW.replace(b'"label": "S1.1"', b'"n": [' + num + b'], "label": "S1.1"', 1)
            self.assert_unusable(data, num[:20])
        for num in [b"1" * 300, b"-" + b"9" * 300, b"0", b"-0"]:
            self.assert_usable(self.variant(site, site + b', "n": ' + num), num[:20])


# ---- L-2: a text that is not a JSON value under contract 0.2 gives kind null ----

class L2KindNullForTextsThatAreNotJsonValues(unittest.TestCase):
    def test_kind_is_null(self):
        cases = {
            "lone surrogate in producer": GOOD.replace(b'"producer": "test"', b'"producer": "\\ud800"'),
            "lone surrogate in a key": GOOD.replace(b'"producer": "test"', b'"producer": "test", "\\udc00": 1'),
            "invalid UTF-8": GOOD.replace(b'"producer": "test"', b'"producer": "\xff"'),
            "depth 33": GOOD.replace(b'"producer": "test"', b'"producer": "test", "z": ' + b"[" * 32 + b"]" * 32),
            "duplicate key": GOOD.replace(b'"producer": "test"', b'"producer": "test", "producer": "test"'),
            "grammar error": GOOD.replace(b'"producer": "test"', b'"producer": "test",'),
        }
        for name, raw in cases.items():
            self.assertIn(b'"kind": "bessel-j"', raw)
            v = C._check_bytes(raw, STATEMENTS, SHA)
            self.assertEqual((v["status"], v["kind"]), ("REJECTED", None), name)
            rc, out, err = cli(["check", tmpfile(raw), "--statements", STATEMENTS_PATH])
            self.assertEqual((rc, json.loads(out)["kind"]), (1, None), name)
        c = base_cert()
        c["producer"] = "\udfff"
        self.assertIsNone(C._check(c, STATEMENTS, SHA)["kind"])
        # a JSON value with a known kind but a structural defect still echoes the kind
        self.assertEqual(C._check_bytes(GOOD.replace(b'"lo": "-1000000"', b'"lo": "x"'), STATEMENTS, SHA)["kind"],
                         "bessel-j")


# ---- L-7: an internal failure outside the computation is UNRESOLVED ----

class L7InternalFailureIsUnresolved(unittest.TestCase):
    SITES = [(C, "_structure"), (C, "_inputs_finding"), (C, "_claim_finding"), (C, "_statement_finding"),
             (C, "text_defect"), (phase, "phase_error"), (R, "numeral_error"), (R, "compare_numerals"),
             (C, "loads_certificate"), (C, "depth_error")]

    LIST_PARSING = {"text_defect", "depth_error"}  # also used to parse the statement list (then exit 3 is right)

    def test_injected_exceptions(self):
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None)
        cert = json.dumps(base_cert("vdc-hypothesis")).encode()
        path = tmpfile(cert)
        for mod, name in self.SITES:
            for exc in [TypeError("injected"), ValueError("injected"), KeyError("injected"), RuntimeError("x"),
                        MemoryError()]:
                with mock.patch.object(mod, name, side_effect=exc):
                    v = C._check_bytes(cert, STATEMENTS, SHA)
                    res = api.verify_bytes(cert, reg)
                    if name not in self.LIST_PARSING:
                        rc, out, err = cli(["check", path, "--statements", STATEMENTS_PATH])
                        self.assertEqual((rc, json.loads(out)["status"], err), (2, "UNRESOLVED", ""), (name, exc))
                self.assertEqual(v["status"], "UNRESOLVED", (name, exc))
                self.assertIn("internal failure", v["reasons"][0], (name, exc))
                self.assertEqual(res.status, "UNRESOLVED")
                self.assertEqual(set(v), set(C._verdict("REJECTED", {}, [])))

    def test_python_objects(self):
        with mock.patch.object(C, "_structure", side_effect=ValueError("injected")):
            v = C._check(base_cert(), STATEMENTS, SHA)
        self.assertEqual((v["status"], v["kind"]), ("UNRESOLVED", "bessel-j"))

    def test_without_injection_the_verdicts_are_unchanged(self):
        self.assertEqual(C._check_bytes(GOOD, STATEMENTS, SHA)["status"], "CERTIFIED")
        self.assertEqual(C._check_bytes(b"[1,]", STATEMENTS, SHA)["status"], "REJECTED")


# ---- L-4: a hypothesis that fails at an end point or at a zero of the derivative ----

def failing_cases():
    return [([("1", 64, "cos")], "1"), ([("1", 1000, "cos")], "1/16"), ([("1", 64, "sin")], "1"),
            ([("1", 1000, "sin")], "1/16"), ([("3/2", 64, "cos"), ("-1/3", 32, "sin")], "1")]


class L4ViolationSearch(unittest.TestCase):
    def certify_point(self, terms, order, k, mu):
        """An independent check at 150 digits that |omega^(order)(k)| < mu."""
        d = phase.derivative(terms, order)
        return R.iabs(phase.eval_point(d, k, 150))[1] < mu

    def test_the_l4_cases_are_rejected_with_a_point(self):
        for amps, b in failing_cases():
            phase_terms = [{"amp": a, "freq": f, "fn": fn} for a, f, fn in amps]
            c = base_cert("vdc-hypothesis", phase=phase_terms, order=16, a="0", b=b, mu="1")
            v = C._check(c, STATEMENTS, SHA)
            self.assertEqual((v["status"], v["hypothesis"]["status"]), ("REJECTED", "FAIL"), (amps, b))
            k = R.parse_rational(v["hypothesis"]["detail"]["point"])
            terms = [(R.parse_rational(a), f, fn) for a, f, fn in amps]
            self.assertTrue(0 <= k <= R.parse_rational(b))
            self.assertTrue(self.certify_point(terms, 16, k, F(1)), (amps, b, k))
            rc, out, err = cli(["make", "vdc-hypothesis", "--statements", STATEMENTS_PATH, "--inputs",
                                json.dumps(c["inputs"])])
            self.assertEqual((rc, out), (3, ""))
            self.assertIn("FAIL", err)

    def test_decided_outcomes_are_unchanged(self):
        cos = [(F(1), 1, "cos")]
        st, det = phase.check_lower_bound(cos, 2, F(-1, 2), F(1, 2), F(9, 10))
        self.assertEqual((st, det["point"]), ("FAIL", "15/32"))  # the README's example point
        self.assertEqual(phase.check_lower_bound(cos, 2, F(-1, 2), F(1, 2), F(4, 5))[0], "PASS")
        self.assertEqual(phase.check_lower_bound(cos, 2, F(0), F(100), F(1, 2))[0], "UNRESOLVED")  # beyond 64

    def test_the_search_never_fails_a_true_hypothesis(self):
        """|cos''| = cos >= cos(1/2) on [-1/2, 1/2]: with mu just below the minimum the bisection may stay
        UNRESOLVED, and the search must not turn that into FAIL; likewise a single sign-definite term of high
        order whose bisection runs out of budget."""
        cos_half = F("0.87758256189037271611628158260382965199164519710974")
        for mu in [cos_half - F(1, 10**12), cos_half - F(1, 10**20)]:
            self.assertIn(phase.check_lower_bound([(F(1), 1, "cos")], 2, F(-1, 2), F(1, 2), mu)[0],
                          ("PASS", "UNRESOLVED"))
        # 64^16 cos(64k) >= 64^16 cos(1/2) on [-1/128, 1/128]: true for mu up to about 7e28
        st = phase.check_lower_bound([(F(1), 64, "cos")], 16, F(-1, 128), F(1, 128), F(64**16 * 87, 100))[0]
        self.assertIn(st, ("PASS", "UNRESOLVED"))
        with mock.patch.object(phase, "SEARCH_GRID", 4):
            st = phase.check_lower_bound([(F(1), 64, "cos")], 16, F(-1, 128), F(1, 128), F(64**16 * 87, 100),
                                         max_pieces=2)[0]
        self.assertEqual(st, "UNRESOLVED")

    def test_random_failures_exhibit_certified_points(self):
        import random
        rng = random.Random(20261129)
        fails = 0
        for _ in range(60):
            terms = [(F(rng.randint(-30, 30), 10), rng.randint(1, 64), rng.choice(["cos", "sin"]))
                     for _ in range(rng.randint(1, 3))]
            order = rng.randint(8, 16)
            fmax = max(f for _, f, _ in terms)
            b = F(rng.randint(1, 64), fmax)
            mu = F(rng.randint(1, 1000))
            st, det = phase.check_lower_bound(terms, order, F(0), b, mu, max_pieces=64)
            if st == "FAIL":
                fails += 1
                k = R.parse_rational(det["point"])
                self.assertTrue(0 <= k <= b)
                self.assertTrue(self.certify_point(terms, order, k, mu), (terms, order, b, mu, k))
        self.assertGreater(fails, 10)

    def test_the_search_is_bounded(self):
        """The search's own work, on inputs that use its whole budget (no sign change, no small value): the end
        points and the grid at the highest starting precision allowed, with 1 and with 64 terms."""
        a = R.parse_rational("0." + "1234567" * 14)  # end points of 100 characters: the costliest arguments
        b = R.parse_rational("0." + "9876543" * 14)
        cases = [([(F(10**300), 64, "cos")], a, b, F(1, 10**60)),                       # start near 400 digits
                 ([(F(10**60), 64 - (j % 3), "cos") for j in range(64)], a, b, F(1, 10**30)),
                 ([(F(1, 10**40 + 7), 64, "cos")], a, b, F(1, 10**200)),
                 ([(F(1), 1, "cos")], F(-1, 2), F(1, 2), F(1, 10**15))]
        for terms, a, b, mu in cases:
            d = phase.derivative(terms, 16)
            t0 = time.time()
            self.assertIsNone(phase._search_violation(d, a, b, mu, 24))
            self.assertLess(time.time() - t0, 30)
        budget = phase._Budget(10)
        self.assertFalse(budget.spend([1] * 11, 24))
        self.assertEqual(budget.left, 10)
        self.assertTrue(budget.spend([1] * 2, 48))  # (48/24)^2 = 4 units per term
        self.assertEqual(budget.left, 2)


# ---- N-2: comments and docstrings describe step 3 as corrected ----

class N2StaleComments(unittest.TestCase):
    def test_no_pre_erratum_description_of_step_3(self):
        for path in (C.__file__, R.__file__):
            with open(path, encoding="utf-8") as f:
                src = f.read()
            self.assertNotIn("only for a fraction longer than 4000 characters", src)
            self.assertNotIn("only when a fraction longer than `budget` characters is involved", src)


if __name__ == "__main__":
    unittest.main()
