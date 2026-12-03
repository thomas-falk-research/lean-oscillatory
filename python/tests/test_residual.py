# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of the development residual evaluator `oscint_cert.residual` (docs/dev/residual-evaluator-spec.md).

FixtureMatrix: the frozen matrix docs/dev/residual-fixtures-v0, read relative to the repository root. The files are
first verified against SHA256SUMS and the manifest; then every stored and derived case is run through the library
entry point, through `main` on standard input and through `main` with a PATH (in process), and a sample of each
class through a real subprocess. Exit code, error class and the exact bytes of standard output are compared.

Properties: tests that do not use the fixtures. A dense reference written here (Gaussian rationals as pairs, the
double sum of the Gram formula term by term, no zero dropping) is compared with the evaluator on seeded random
inputs; exact Taylor candidates, invariances, the conjugation symmetry, the minimality of `up`, the lexical rules,
the validation order and the integer formatting under a lowered interpreter digit limit.

Every check is a unittest assertion (the same under `python3 -O`). No floating point.

Run from the python/ directory:  python3 -m unittest -v tests.test_residual
"""
import ast
import hashlib
import io
import json
import os
import random
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
from unittest import mock

import oscint_cert
from oscint_cert import residual as R

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "docs" / "dev" / "residual-fixtures-v0"
PYTHON_DIR = ROOT / "python"
ERROR_SHA = {c: hashlib.sha256(('{"format":"oscint-residual-error/0","error":"%s"}\n' % c).encode()).hexdigest()
             for c in ("input-syntax", "input-schema", "input-range", "input-duplicate", "input-not-hermitian",
                       "resource-limit")}
PREFIX_CLASS = {"e": "input-syntax", "s": "input-schema", "r": "input-range", "u": "input-duplicate",
                "h": "input-not-hermitian", "c": "resource-limit", "v": None}
EXIT_OF = {None: 0, "input-syntax": 1, "input-schema": 1, "input-range": 1, "input-duplicate": 1,
           "input-not-hermitian": 1, "resource-limit": 2}


def sha(b):
    return hashlib.sha256(b).hexdigest()


class _Std:
    """A stand-in for sys.stdin / sys.stdout with a binary buffer."""

    def __init__(self, data=b""):
        self.buffer = io.BytesIO(data)

    def write(self, s):
        self.buffer.write(s.encode("utf-8"))

    def flush(self):
        pass


def run_main(argv, stdin=b""):
    """(exit code, standard output bytes) of residual.main(argv) with the given standard input."""
    out, err = _Std(), io.StringIO()
    with mock.patch.object(sys, "stdin", _Std(stdin)), mock.patch.object(sys, "stdout", out), \
            mock.patch.object(sys, "stderr", err):
        code = R.main(argv)
    return code, out.buffer.getvalue()


def run_subprocess(argv, stdin=b""):
    flags = ["-O"] if sys.flags.optimize else []
    p = subprocess.run([sys.executable, *flags, "-m", "oscint_cert.residual", *argv], input=stdin,
                       capture_output=True, cwd=str(PYTHON_DIR), timeout=600)
    return p.returncode, p.stdout


class FixtureMatrix(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = json.loads((FIXTURES / "manifest.json").read_bytes())
        cls.cases = cls.manifest["cases"]
        cls.derived = cls.manifest["derived"]
        cls.tmp = tempfile.TemporaryDirectory()

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_00_files_match_sha256sums_and_manifest(self):
        listed = {}
        for line in (FIXTURES / "SHA256SUMS").read_text(encoding="ascii").splitlines():
            digest, name = line.split("  ", 1)
            self.assertNotIn(name, listed)
            listed[name] = digest
        present = sorted(p.name for p in FIXTURES.iterdir())
        self.assertEqual(sorted(list(listed) + ["SHA256SUMS"]), present)
        for name, digest in listed.items():
            self.assertEqual(sha((FIXTURES / name).read_bytes()), digest, name)
        self.assertEqual(self.manifest["format"], "oscint-residual-fixtures/0")
        self.assertEqual(len(self.cases), 144)
        self.assertEqual(len(self.derived), 2)
        ids = [c["id"] for c in self.cases] + [c["id"] for c in self.derived]
        self.assertEqual(len(ids), len(set(ids)))
        referenced = {"manifest.json"}
        for c in self.cases:
            self.assertEqual(c["input"], c["id"] + ".json")
            self.assertEqual(sha((FIXTURES / c["input"]).read_bytes()), c["input_sha256"], c["id"])
            self.assertEqual(c["error"], PREFIX_CLASS[c["id"][0]], c["id"])
            self.assertEqual(c["exit"], EXIT_OF[c["error"]], c["id"])
            referenced.add(c["input"])
            if c["error"] is None:
                self.assertEqual(c["expected"], c["id"] + ".expected.json")
                self.assertEqual(sha((FIXTURES / c["expected"]).read_bytes()), c["expected_sha256"], c["id"])
                referenced.add(c["expected"])
            else:
                self.assertIsNone(c["expected"])
                self.assertEqual(c["expected_sha256"], ERROR_SHA[c["error"]], c["id"])
            if "same_output_as" in c:
                other = next(o for o in self.cases if o["id"] == c["same_output_as"])
                self.assertEqual(other["expected_sha256"], c["expected_sha256"], c["id"])
        self.assertEqual(referenced, set(listed))

    def expected_stdout(self, case):
        if case["error"] is None:
            return (FIXTURES / case["expected"]).read_bytes()
        return ('{"format":"oscint-residual-error/0","error":"%s"}\n' % case["error"]).encode("ascii")

    def check(self, case, raw, path):
        cid = case["id"]
        want = self.expected_stdout(case)
        self.assertEqual(sha(want), case["expected_sha256"], cid)
        outcome = R.evaluate(raw)
        self.assertEqual((outcome.exit_code, outcome.error), (case["exit"], case["error"]), cid)
        self.assertEqual(outcome.stdout, want, cid)
        self.assertEqual(run_main([], raw), (case["exit"], want), cid)
        self.assertEqual(run_main(["-"], raw), (case["exit"], want), cid)
        self.assertEqual(run_main([str(path)]), (case["exit"], want), cid)

    def test_10_every_stored_case(self):
        passed = 0
        for case in self.cases:
            with self.subTest(case=case["id"]):
                path = FIXTURES / case["input"]
                self.check(case, path.read_bytes(), path)
                passed += 1
        self.assertEqual(passed, 144)

    def derived_input(self, case):
        spec = case["derive"]
        base = (FIXTURES / spec["from"]).read_bytes()
        raw = base + bytes([spec["append_byte"]]) * (spec["total_bytes"] - len(base))
        self.assertEqual(len(raw), spec["total_bytes"])
        self.assertEqual(sha(raw), case["input_sha256"], case["id"])
        return raw

    def test_20_derived_byte_cap_cases(self):
        self.assertEqual([c["derive"]["total_bytes"] for c in self.derived], [1048576, 1048577])
        self.assertEqual([(c["exit"], c["error"]) for c in self.derived], [(0, None), (2, "resource-limit")])
        for case in self.derived:
            with self.subTest(case=case["id"]):
                raw = self.derived_input(case)
                path = Path(self.tmp.name) / (case["id"] + ".json")
                path.write_bytes(raw)
                self.check(case, raw, path)

    def test_21_over_the_byte_cap_precedes_parsing(self):
        # one byte above the cap is resource-limit whatever the bytes are, and reading stops at 1048577 bytes
        for raw in (b"\xff" * 1048577, b"[" * 1048577, b" " * 3000000):
            self.assertEqual(R.evaluate(raw).error, "resource-limit")
            code, out = run_main([], raw)
            self.assertEqual((code, sha(out)), (2, ERROR_SHA["resource-limit"]))
        stdin = _Std(b" " * 3000000)
        with mock.patch.object(sys, "stdin", stdin), mock.patch.object(sys, "stdout", _Std()), \
                mock.patch.object(sys, "stderr", io.StringIO()):
            R.main([])
        self.assertEqual(stdin.buffer.tell(), 1048577)
        self.assertEqual(R.evaluate(b"\xff" * 1048576).error, "input-syntax")

    def test_30_subprocess_sample(self):
        # the real command line, standard input and PATH: the first two cases of every class, and the derived cases
        sample, seen = [], {}
        for case in self.cases:
            k = case["id"][0]
            seen[k] = seen.get(k, 0) + 1
            if seen[k] <= 2:
                sample.append((case, FIXTURES / case["input"]))
        for case in self.derived:
            path = Path(self.tmp.name) / (case["id"] + ".sub.json")
            path.write_bytes(self.derived_input(case))
            sample.append((case, path))
        self.assertEqual(len(sample), 16)
        for case, path in sample:
            with self.subTest(case=case["id"]):
                want = (case["exit"], self.expected_stdout(case))
                self.assertEqual(run_subprocess([], path.read_bytes()), want)
                self.assertEqual(run_subprocess([str(path)]), want)


# ---------------------------------------------------------------------------------------------------------------
# a dense reference, written from section 1 of the specification, independent of the module
# ---------------------------------------------------------------------------------------------------------------

def gadd(p, q):
    return (p[0] + q[0], p[1] + q[1])


def gmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def gconj(p):
    return (p[0], -p[1])


def gscale(c, p):
    return (c * p[0], c * p[1])


def apply_h(hops, g):
    """(H g)(x) = sum_z h(z) g(x - z), on dictionaries, zeros kept."""
    out = {}
    for y, val in g.items():
        for z, h in hops.items():
            x = tuple(a + b for a, b in zip(y, z))
            out[x] = gadd(out.get(x, (F(0), F(0))), gmul(h, val))
    return out


def inner(a, b):
    total = (F(0), F(0))
    for x in a.keys() & b.keys():
        total = gadd(total, gmul(gconj(a[x]), b[x]))
    return total


def isqrt_up_search(x, digits):
    """The least k >= 0 with k^2 >= x 10^(2 digits), by bisection on the definition."""
    target = x * 10 ** (2 * digits)
    lo, hi = 0, 1
    while hi * hi < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def reference(d, hops, t, datum, cand, digits):
    """The output object of section 6 as a dict of exact values, from the definitions."""
    n = len(cand) - 1
    zero = (F(0), F(0))
    r = []
    for j in range(n + 1):
        nxt = cand[j + 1] if j < n else {}
        hv = apply_h(hops, cand[j])
        rj = {}
        for x in nxt.keys() | hv.keys():
            a = gscale(F(j + 1), nxt.get(x, zero))
            b = gmul((F(0), t), hv.get(x, zero))  # i t (H v_j)(x)
            rj[x] = (a[0] - b[0], a[1] - b[1])
        r.append(rj)
    diff = {x: (datum.get(x, zero)[0] - cand[0].get(x, zero)[0], datum.get(x, zero)[1] - cand[0].get(x, zero)[1])
            for x in datum.keys() | cand[0].keys()}
    e = (F(0), F(0))
    for j in range(n + 1):
        for k in range(n + 1):
            e = gadd(e, gscale(F(1, j + k + 1), inner(r[j], r[k])))
    bern = []
    for i in range(n + 1):
        b = {}
        for k in range(i + 1):
            for x, val in r[k].items():
                b[x] = gadd(b.get(x, zero), gscale(F(comb(i, k), comb(n, k)), val))
        bern.append(inner(b, b))
    nonzero = {x for rj in r for x, val in rj.items() if val != zero}
    support = {x for v in cand for x, val in v.items() if val != zero}

    def up(x):
        return F(isqrt_up_search(x, digits), 10 ** digits)

    return {
        "d": d, "degree": n, "digits": digits, "residual_sites": len(nonzero),
        "exterior_sites": len(nonzero - support),
        "e0sq": inner(diff, diff), "residual_sq": [inner(rj, rj) for rj in r], "E": e,
        "bernstein_sq": bern, "B2": sum((b[0] for b in bern), F(0)) / (n + 1),
        "up_e0": up(inner(diff, diff)[0]), "up_E": up(e[0]), "up_bernstein": [up(b[0]) for b in bern],
        "radius_gram": up(inner(diff, diff)[0]) + up(e[0]),
        "radius_l1": up(inner(diff, diff)[0]) + sum((up(b[0]) for b in bern), F(0)) / (n + 1),
    }


def numeral(q, rng=None):
    """A numeral for q; with rng, one of the equivalent written forms."""
    if rng is None or rng.random() < 0.5:
        return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"
    m = rng.choice((1, 2, 3, 10))
    sign = "-" if q < 0 else ""
    return f"{sign}{'0' * rng.randrange(3)}{abs(q.numerator) * m}/{'0' * rng.randrange(2)}{q.denominator * m}"


def entries(table, key, rng=None):
    out = [{key: list(x), "re": numeral(v[0], rng), "im": numeral(v[1], rng)} for x, v in table.items()]
    if rng is not None:
        rng.shuffle(out)
    return out


def document(d, hops, t, datum, cand, digits, rng=None):
    return {"format": "oscint-residual-input/0", "d": d, "hops": entries(hops, "z", rng), "t": numeral(t, rng),
            "datum": entries(datum, "x", rng), "candidate": [entries(v, "x", rng) for v in cand], "digits": digits}


def encode(doc):
    return json.dumps(doc).encode("utf-8")


def decode_output(line):
    """The output line as a dict with exact values; checks the byte-level form of section 6 on the way."""
    text = line.decode("ascii")
    if not text.endswith("\n") or text.count("\n") != 1 or " " in text:
        raise AssertionError("not one line without whitespace")
    obj = json.loads(text)
    if json.dumps(obj, separators=(",", ":")) + "\n" != text:
        raise AssertionError("not the canonical byte form")
    keys = ["format", "development_only", "d", "degree", "digits", "residual_sites", "exterior_sites", "e0sq",
            "residual_sq", "E", "bernstein_sq", "B2", "up_e0", "up_E", "up_bernstein", "radius_gram", "radius_l1"]
    if list(obj) != keys or obj["format"] != "oscint-residual-output/0" or obj["development_only"] is not True:
        raise AssertionError("wrong keys")

    def rat(s):
        q = F(s)
        canonical = str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"
        if s != canonical or q < 0:
            raise AssertionError(f"not a canonical nonnegative numeral: {s}")
        return q

    out = {}
    for k in keys[2:7]:
        out[k] = obj[k]
    for k in keys[7:]:
        out[k] = [rat(s) for s in obj[k]] if isinstance(obj[k], list) else rat(obj[k])
    return out


def rand_gauss(rng, den=4, real=False):
    return (F(rng.randint(-6, 6), rng.randint(1, den)), F(0) if real else F(rng.randint(-6, 6), rng.randint(1, den)))


def rand_hops(rng, d, pairs):
    hops = {}
    if rng.random() < 0.6:
        hops[(0,) * d] = rand_gauss(rng, real=True)
    if d > 0:
        for _ in range(pairs):
            z = tuple(rng.randint(-2, 2) for _ in range(d))
            if any(z) and z not in hops:
                h = rand_gauss(rng)
                hops[z] = h
                hops[tuple(-c for c in z)] = gconj(h)
    return hops


def rand_field(rng, d, count):
    out = {}
    for _ in range(count):
        out[tuple(rng.randint(-3, 3) for _ in range(d))] = rand_gauss(rng)
    return out


def rand_problem(rng):
    d = rng.randint(0, 3)
    hops = rand_hops(rng, d, rng.randint(0, 3))
    t = F(rng.randint(-9, 9), rng.randint(1, 5))
    datum = rand_field(rng, d, rng.randint(0, 4))
    cand = [rand_field(rng, d, rng.randint(0, 4)) for _ in range(rng.randint(1, 5))]
    return d, hops, t, datum, cand, rng.randint(0, 12)


def taylor(hops, t, f, n):
    """v_j = (i t)^j H^j f / j!, j = 0..n."""
    out, cur = [], dict(f)
    for j in range(n + 1):
        out.append({x: v for x, v in cur.items()})
        cur = {x: gscale(F(1, j + 1), gmul((F(0), t), v)) for x, v in apply_h(hops, cur).items()}
    return out


def evaluate_ok(test, doc):
    outcome = R.evaluate(encode(doc))
    test.assertEqual((outcome.exit_code, outcome.error), (0, None), outcome.reason)
    return outcome.stdout


class Properties(unittest.TestCase):
    def test_reference_agreement_and_inequalities(self):
        rng = random.Random(20261202)
        both_orders = set()
        for n in range(150):
            d, hops, t, datum, cand, digits = rand_problem(rng)
            want = reference(d, hops, t, datum, cand, digits)
            got = decode_output(evaluate_ok(self, document(d, hops, t, datum, cand, digits, rng)))
            # the double sum is real, and so are all squared norms
            self.assertEqual(want["E"][1], 0)
            for key in ("e0sq", "E"):
                self.assertEqual(got[key], want[key][0], (n, key))
            for key in ("residual_sq", "bernstein_sq"):
                self.assertEqual([q[1] for q in want[key]], [0] * len(want[key]))
                self.assertEqual(got[key], [q[0] for q in want[key]], (n, key))
            for key in ("d", "degree", "digits", "residual_sites", "exterior_sites", "B2", "up_e0", "up_E",
                        "up_bernstein", "radius_gram", "radius_l1"):
                self.assertEqual(got[key], want[key], (n, key))
            self.assertGreaterEqual(got["E"], 0)
            self.assertLessEqual(got["E"], got["B2"])
            self.assertLessEqual(got["exterior_sites"], got["residual_sites"])
            mean = sum(got["up_bernstein"], F(0)) / (got["degree"] + 1)
            both_orders.add(got["up_E"] <= mean)
            self.assertEqual(got["radius_gram"], got["up_e0"] + got["up_E"])
            self.assertEqual(got["radius_l1"], got["up_e0"] + mean)
        self.assertEqual(both_orders, {True, False})

    def test_taylor_candidates(self):
        rng = random.Random(7)
        for _ in range(40):
            d = rng.randint(0, 2)
            hops = rand_hops(rng, d, rng.randint(1, 2))
            t = F(rng.randint(-5, 5), rng.randint(1, 3))
            f = rand_field(rng, d, rng.randint(1, 3))
            n = rng.randint(0, 4)
            cand = taylor(hops, t, f, n)
            got = decode_output(evaluate_ok(self, document(d, hops, t, f, cand, 8)))
            self.assertEqual(got["e0sq"], 0)
            self.assertEqual(got["residual_sq"][:n], [0] * n)
            self.assertEqual(got["bernstein_sq"][:n], [0] * n)
            power = dict(f)
            for _ in range(n + 1):
                power = apply_h(hops, power)
            norm = inner(power, power)[0]
            e = t ** (2 * n + 2) * norm / (factorial(n) ** 2 * (2 * n + 1))
            self.assertEqual(got["residual_sq"][n], t ** (2 * n + 2) * norm / factorial(n) ** 2)
            self.assertEqual(got["bernstein_sq"][n], got["residual_sq"][n])
            self.assertEqual(got["E"], e)
            self.assertEqual(got["B2"], (2 * n + 1) * e / (n + 1))

    def test_nearest_neighbour_closed_form(self):
        # d = 1, h(+-1) = 1, f the unit vector at 0: ||H^m f||^2 = C(2m, m)
        hops = {(1,): (F(1), F(0)), (-1,): (F(1), F(0))}
        f = {(0,): (F(1), F(0))}
        for n in range(6):
            t = F(3, 7)
            got = decode_output(evaluate_ok(self, document(1, hops, t, f, taylor(hops, t, f, n), 5)))
            m = n + 1
            self.assertEqual(got["E"], t ** (2 * m) * comb(2 * m, m) / (factorial(n) ** 2 * (2 * n + 1)))
            self.assertEqual(got["residual_sites"], m + 1)
            self.assertEqual(got["exterior_sites"], 2)

    def test_exterior_sites_enter(self):
        hops = {(1,): (F(1), F(0)), (-1,): (F(1), F(0))}
        f = {(0,): (F(1), F(0))}
        got = decode_output(evaluate_ok(self, document(1, hops, F(1), f, [f], 6)))
        self.assertEqual((got["residual_sites"], got["exterior_sites"], got["E"]), (2, 2, 2))
        self.assertEqual(got["up_E"], F(707107, 500000))

    def test_invariances(self):
        rng = random.Random(99)
        for _ in range(40):
            d, hops, t, datum, cand, digits = rand_problem(rng)
            base = evaluate_ok(self, document(d, hops, t, datum, cand, digits))
            # written forms and order
            self.assertEqual(evaluate_ok(self, document(d, hops, t, datum, cand, digits, rng)), base)
            # explicit zeros: in the datum, in every coefficient, and a Hermitian pair of zero hops
            zero = (F(0), F(0))
            far = tuple(rng.randint(50, 60) for _ in range(d))
            datum2 = dict(datum)
            cand2 = [dict(v) for v in cand]
            hops2 = dict(hops)
            if d > 0:
                datum2.setdefault(far, zero)
                for v in cand2:
                    v.setdefault(tuple(c + 1 for c in far), zero)
                    v.setdefault((0,) * d, zero)
                hops2[(7,) * d] = zero
                hops2[(-7,) * d] = zero
            else:
                datum2.setdefault((), zero)
                for v in cand2:
                    v.setdefault((), zero)
                hops2.setdefault((), zero)
            doc = document(d, hops2, t, datum2, cand2, digits)
            self.assertEqual(evaluate_ok(self, doc), base)
            # -0 as a coordinate and "-0" as a numeral change nothing
            text = json.dumps(doc).replace('"re": "0"', '"re": "-0.00"')
            if d > 0:
                text = text.replace('"x": [0', '"x": [-0')
            self.assertEqual(R.evaluate(text.encode()).stdout, base)

    def test_conjugation_symmetry(self):
        rng = random.Random(5)
        differs = 0
        for _ in range(40):
            d, hops, t, datum, cand, digits = rand_problem(rng)
            base = evaluate_ok(self, document(d, hops, t, datum, cand, digits))
            conj = evaluate_ok(self, document(
                d, {z: gconj(h) for z, h in hops.items()}, -t, {x: gconj(v) for x, v in datum.items()},
                [{x: gconj(v) for x, v in c.items()} for c in cand], digits))
            self.assertEqual(conj, base)
            differs += evaluate_ok(self, document(d, hops, -t, datum, cand, digits)) != base
        self.assertGreater(differs, 0)  # t -> -t alone changes the output in general

    def test_up_minimal(self):
        rng = random.Random(11)
        for _ in range(400):
            digits = rng.randint(0, 60)
            x = F(rng.randint(0, 10 ** rng.randint(0, 40)), rng.randint(1, 10 ** rng.randint(0, 40)))
            u = R.up(x, digits)
            k = u * 10 ** digits
            self.assertEqual(k.denominator, 1)
            self.assertGreaterEqual(k, 0)
            self.assertGreaterEqual(u * u, x)
            if k > 0:
                self.assertLess((u - F(1, 10 ** digits)) ** 2, x)
            self.assertEqual(int(k), isqrt_up_search(x, digits))
        for digits in (0, 1, 6, 60):
            self.assertEqual(R.up(F(0), digits), 0)
            for m in (1, 5, 123456789):
                exact = F(m, 10 ** digits)
                self.assertEqual(R.up(exact * exact, digits), exact)
                self.assertEqual(R.up(exact * exact + F(1, 10 ** 200), digits), exact + F(1, 10 ** digits))
                self.assertEqual(R.up(exact * exact - F(1, 10 ** 200), digits), exact)
        self.assertEqual(R.up(F(2), 6), F(707107, 500000))

    def test_int_to_digits_under_the_interpreter_limit(self):
        rng = random.Random(3)
        cases = [(10 ** 5000 + 7, "1" + "0" * 4999 + "7"), (10 ** 6000 - 1, "9" * 6000), (0, "0"), (7, "7"),
                 (10 ** 391, "1" + "0" * 391), (10 ** 392, "1" + "0" * 392), (10 ** 400 - 1, "9" * 400),
                 (10 ** 400, "1" + "0" * 400), (10 ** 801, "1" + "0" * 801)]
        for length in (393, 640, 641, 4300, 4301, 9999):
            digits = str(rng.randint(1, 9)) + "".join(rng.choice("0123456789") for _ in range(length - 1))
            value = 0
            for pos in range(0, length, 100):
                chunk = digits[pos:pos + 100]
                value = value * 10 ** len(chunk) + int(chunk)
            cases.append((value, digits))
        old = sys.get_int_max_str_digits()
        for limit in (old, 640, 0):
            sys.set_int_max_str_digits(limit)
            try:
                got = [R.int_to_digits(value) for value, _ in cases]
                line = R.format_rational(F(10 ** 5000 + 7, 10 ** 5000 + 9))
                after = sys.get_int_max_str_digits()
            finally:
                sys.set_int_max_str_digits(old)
            self.assertEqual(got, [digits for _, digits in cases])
            self.assertEqual(line, "1" + "0" * 4999 + "7/1" + "0" * 4999 + "9")
            self.assertEqual(after, limit)  # the module does not touch the interpreter's limit

    def test_long_output_integers(self):
        # an output denominator of more than 4300 digits, inside the caps, under the default interpreter limit
        primes = [p for p in range(10 ** 5, 10 ** 5 + 3000) if all(p % q for q in range(2, 330))][:120]
        cand = [{(n,): (F(1, primes[n] ** 9), F(0)) for n in range(len(primes))}]
        line = evaluate_ok(self, document(1, {}, F(1), {}, cand, 3))
        self.assertGreater(len(line), 2 * 4300)
        e0sq = sum((F(1, p ** 18) for p in primes), F(0))
        head, _, rest = line.decode("ascii").partition('"e0sq":"')
        num, _, den = rest.partition('"')[0].partition("/")
        self.assertGreater(len(den), 4300)
        self.assertEqual(R.int_to_digits(e0sq.numerator), num)
        self.assertEqual(pow(10, len(den) - 1) <= e0sq.denominator < pow(10, len(den)), True)
        self.assertEqual(sum(int(c) for c in den) % 9, e0sq.denominator % 9)
        self.assertEqual(int(den[-18:]), e0sq.denominator % 10 ** 18)


BASE = {"format": "oscint-residual-input/0", "d": 1,
        "hops": [{"z": [1], "re": "1", "im": "0"}, {"z": [-1], "re": "1", "im": "0"}], "t": "1",
        "datum": [{"x": [0], "re": "1", "im": "0"}], "candidate": [[{"x": [0], "re": "1", "im": "0"}]], "digits": 6}


def variant(**changes):
    doc = json.loads(json.dumps(BASE))
    doc.update(changes)
    return doc


class Rules(unittest.TestCase):
    def cls(self, raw):
        outcome = R.evaluate(raw if isinstance(raw, bytes) else encode(raw))
        self.assertEqual(outcome.exit_code, EXIT_OF[outcome.error])
        if outcome.error is not None:
            self.assertEqual(sha(outcome.stdout), ERROR_SHA[outcome.error])
        return outcome.error

    def test_json_subset(self):
        good = encode(BASE)
        self.assertIsNone(self.cls(good))
        self.assertIsNone(self.cls(b" \t\r\n" + good + b"\n\r\t "))
        text = good.decode()
        for bad in (b"", b" ", b"\xef\xbb\xbf" + good, good + b"x", good + good, good + b"\x00", good + b"\x0c",
                    good.decode().encode("utf-16"), good[:-1], b"NaN", b"Infinity", b"-Infinity", b"[1.0]",
                    b"[1e2]", b"[1E2]", b"[01]", b"[+1]", b"[-]", b"[--1]", b"[.5]", b"[1.]", b"[0x10]",
                    b"[1,]", b"[,1]", b'{"a":1,}', b'{"a":1,"a":1}', b'{"a":1,"\\u0061":2}', b'{a:1}', b"{'a':1}",
                    b'["\\ud800"]', b'["\\udc00"]', b'["\\ud800\\u0041"]', b'["\\udc00\\ud800"]',
                    b'["\\ud800x\\udc00"]', b'["a\x01b"]', b'["a\nb"]', b'["\\x41"]', b'["\\u12g4"]', b'["abc]',
                    b'["\xed\xa0\x80"]', b'["\xc0\xaf"]', b"[True]", b"[nul]", b"tru", b"[1 2]", b'{"a" 1}',
                    b"[" * 33 + b"]" * 33, b'{"a":' * 32 + b"[]" + b"}" * 32,
                    b"[" + b"1" * 301 + b"]", b"[-" + b"1" * 301 + b"]",
                    text.replace('"digits": 6', '"digits": 6.0').encode(),
                    text.replace('"digits": 6', '"digits": 6, "extra": 1e1, "d": true').encode()):
            self.assertEqual(self.cls(bad), "input-syntax", bad[:40])
        # valid JSON of the subset that is not the schema: input-schema, not input-syntax
        for ok in (b"[" * 32 + b"]" * 32, b'{"a":' * 31 + b"[]" + b"}" * 31, b"[" + b"1" * 300 + b"]",
                   b"[-" + b"1" * 300 + b"]", b"[-0]", b"true", b"null", b'"x"', b"0", b'["\\ud83d\\ude00"]',
                   b'["\\u0000\\/\\b\\f\\n\\r\\t\\"\\\\"]', '["é\U0001f600\x7f"]'.encode(), b"{}", b"[]"):
            self.assertEqual(self.cls(ok), "input-schema", ok[:40])
        # keys are compared after decoding; a key written with escapes is the key
        self.assertIsNone(self.cls(text.replace('"digits"', '"\\u0064igits"').encode()))
        self.assertEqual(R.parse_json(b'["\\ud83d\\ude00\\u00e9"]'), ["\U0001f600é"])
        self.assertEqual(R.parse_json(b" [ -0 , 12 , { } , [ ] ] "), [0, 12, {}, []])

    def test_numerals(self):
        for s in ("0", "-0", "007", "1/2", "-3/06", "0/5", "1.5", "-0.50", "00.00", "10/000100"):
            self.assertTrue(R.numeral_well_formed(s), s)
            self.assertIsNone(self.cls(variant(t=s)), s)
        for s in ("", "-", "+1", "1/0", "1/000", "1/-2", "1/+2", ".5", "5.", "1e3", " 1", "1 ", "1\n", "1/2/3",
                  "1.2.3", "1./2", "--1", "１", "١", "1_0", "0x1", "1/2.5", "1.5/2", "1/0" + "0" * 300):
            self.assertFalse(R.numeral_well_formed(s), s)
            self.assertEqual(self.cls(variant(t=s)), "input-schema", s)
        for v in (1, True, None, [], {}):
            self.assertFalse(R.numeral_well_formed(v))
            self.assertEqual(self.cls(variant(t=v)), "input-schema")
        self.assertEqual(R.numeral_value("-012.50"), F(-25, 2))
        self.assertEqual(R.numeral_value("-6/4"), F(-3, 2))
        self.assertEqual(R.numeral_value("-0"), 0)

    def test_caps_at_and_above(self):
        def site(n, re="0"):
            return {"x": [n], "re": re, "im": "0"}

        top = 2 ** 256 - 1
        at = [variant(digits=60), variant(d=4, hops=[], datum=[], candidate=[[]]),
              variant(candidate=[[]] * 65), variant(datum=[site(n) for n in range(2048)], candidate=[[]]),
              variant(hops=[], candidate=[[site(n) for n in range(1024)]] * 2),
              variant(datum=[site(10 ** 6), site(-10 ** 6)]),
              variant(hops=[{"z": [s * 1000], "re": "0", "im": "0"} for s in (1, -1)]),
              variant(hops=[{"z": [s * n], "re": "0", "im": "0"} for n in range(1, 33) for s in (1, -1)]),
              variant(t="0" * 199 + "7"), variant(t="-" + "0" * 196 + "7/1"), variant(t=str(top)),
              variant(t=f"1/{top}"), variant(t="0." + "0" * 76 + "1"), variant(t=f"-{top}/{top}"),
              variant(hops=[{"z": [s * n], "re": "0", "im": "0"} for n in range(1, 8) for s in (1, -1)] +
                      [{"z": [0], "re": "0", "im": "0"}],
                      datum=[], candidate=[[site(n) for n in range(2048)]])]
        for doc in at:
            self.assertIsNone(self.cls(doc))
        above = [variant(digits=61), variant(digits=10 ** 300 - 1), variant(d=5, hops=[], datum=[], candidate=[[]]),
                 variant(candidate=[[]] * 66), variant(datum=[site(n) for n in range(2049)], candidate=[[]]),
                 variant(hops=[], candidate=[[site(n) for n in range(1024)], [site(n) for n in range(1025)]]),
                 variant(datum=[site(10 ** 6 + 1)]), variant(datum=[site(-10 ** 6 - 1)]),
                 variant(candidate=[[site(-10 ** 299)]]),
                 variant(hops=[{"z": [s * 1001], "re": "0", "im": "0"} for s in (1, -1)]),
                 variant(hops=[{"z": [n], "re": "0", "im": "0"} for n in range(-32, 33)]),
                 variant(t="0" * 200 + "7"), variant(t=str(top + 1)), variant(t=f"1/{top + 1}"),
                 variant(t="0." + "0" * 77 + "1"), variant(t=f"{top + 1}/{top + 1}"),
                 variant(datum=[site(0, "0" * 201)]), variant(candidate=[[site(0, f"1/{top + 1}")]]),
                 variant(hops=[{"z": [0], "re": "1", "im": "0." + "0" * 78}]),
                 variant(hops=[{"z": [s * n], "re": "0", "im": "0"} for n in range(1, 8) for s in (1, -1)] +
                         [{"z": [0], "re": "0", "im": "0"}],
                         datum=[site(0)], candidate=[[site(n) for n in range(2048)]])]
        for doc in above:
            self.assertEqual(self.cls(doc), "resource-limit")

    def test_validation_order(self):
        dup = [{"x": [0], "re": "1", "im": "0"}, {"x": [-0], "re": "0", "im": "0"}]
        lone = [{"z": [1], "re": "1", "im": "0"}]
        two = [{"z": [1], "re": "1", "im": "0"}, {"z": [1], "re": "1", "im": "0"}]
        bad_num = [{"x": [0], "re": "1/0", "im": "0"}]
        long_site = [{"x": [0, 0], "re": "1", "im": "0"}]
        table = [
            (variant(d=True, digits=-1), "input-schema"),              # 3 before 4
            (variant(datum=bad_num, digits=-1), "input-schema"),       # 3 before 4
            (variant(datum=bad_num, candidate=[[]] * 70), "input-schema"),   # 3 before 6
            (variant(d=-1), "input-range"),                            # 4 before 5
            (variant(digits=-1, datum=long_site), "input-range"),      # 4 before 5
            (variant(candidate=[], digits=99), "input-range"),         # 4 before 6
            (variant(d=-10 ** 299), "input-range"),
            (variant(d=5), "input-schema"),                            # 5 before 6 (the tuples have one element)
            (variant(digits=61, datum=long_site), "input-schema"),     # 5 before 6
            (variant(digits=61, datum=dup), "resource-limit"),         # 6 before 7
            (variant(digits=61, hops=lone), "resource-limit"),         # 6 before 8
            (variant(t="1" * 201, datum=dup, hops=lone), "resource-limit"),
            (variant(datum=dup, hops=lone), "input-duplicate"),        # 7 before 8
            (variant(hops=two), "input-duplicate"),                    # 7 before 8
            (variant(hops=lone), "input-not-hermitian"),
        ]
        for doc, want in table:
            self.assertEqual(self.cls(doc), want, json.dumps(doc)[:120])

    def test_shape(self):
        for doc in ([BASE], variant(format="oscint-residual-input/1"), variant(format=0), variant(d="1"),
                    variant(d=None), variant(digits=True), variant(hops={}), variant(datum=None),
                    variant(candidate={}), variant(candidate=[{"x": [0], "re": "1", "im": "0"}]),
                    variant(candidate=[[[]]]), variant(datum=[{"x": 0, "re": "1", "im": "0"}]),
                    variant(datum=[{"x": [True], "re": "1", "im": "0"}]),
                    variant(datum=[{"x": ["0"], "re": "1", "im": "0"}]),
                    variant(datum=[{"x": [0], "re": "1"}]), variant(datum=[{"z": [0], "re": "1", "im": "0"}]),
                    variant(hops=[{"x": [0], "re": "1", "im": "0"}]),
                    variant(datum=[{"x": [0], "re": "1", "im": "0", "w": "0"}]),
                    variant(datum=[{"x": [0], "re": 1, "im": "0"}]), variant(extra=1),
                    {k: v for k, v in BASE.items() if k != "t"},
                    variant(d=0), variant(datum=[{"x": [], "re": "1", "im": "0"}])):
            self.assertEqual(self.cls(doc), "input-schema", json.dumps(doc)[:100])

    def test_duplicates_and_hermitian_by_value(self):
        def hop(z, re, im):
            return {"z": z, "re": re, "im": im}

        self.assertIsNone(self.cls(variant(hops=[hop([1], "1/2", "0.25"), hop([-1], "2/4", "-1/4")])))
        self.assertIsNone(self.cls(variant(hops=[hop([0], "3", "-0.0")])))
        self.assertIsNone(self.cls(variant(d=0, hops=[hop([], "3", "0")], datum=[], candidate=[[]])))
        self.assertIsNone(self.cls(variant(hops=[hop([3], "0", "0"), hop([-3], "0", "0")])))
        for hops in ([hop([1], "1", "1"), hop([-1], "1", "1")], [hop([0], "1", "1/1000")],
                     [hop([3], "0", "0")], [hop([1], "1", "0"), hop([-1], "2", "0")]):
            self.assertEqual(self.cls(variant(hops=hops)), "input-not-hermitian")
        self.assertEqual(self.cls(variant(d=0, hops=[hop([], "3", "1")], datum=[], candidate=[[]])),
                         "input-not-hermitian")
        self.assertEqual(self.cls(variant(hops=[hop([0], "1", "0"), hop([-0], "1", "0")])), "input-duplicate")
        same = {"x": [2], "re": "1", "im": "0"}
        self.assertEqual(self.cls(variant(candidate=[[same, same]])), "input-duplicate")
        self.assertIsNone(self.cls(variant(datum=[same], candidate=[[same], [same]])))


class CommandLine(unittest.TestCase):
    def test_usage_help_transport(self):
        good = encode(BASE)
        for argv in (["a", "b"], ["-x"], ["--version"], ["-h", "x"], ["--", "x"], ["-", "-"], ["--helpx"]):
            self.assertEqual(run_main(argv, good), (3, b""), argv)
        for argv in (["-h"], ["--help"]):
            code, out = run_main(argv, good)
            self.assertEqual(code, 0)
            self.assertIn(b"development only", out)
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(run_main([os.path.join(tmp, "missing.json")]), (3, b""))
            self.assertEqual(run_main([tmp]), (3, b""))
            self.assertEqual(run_main([""]), (3, b""))

    def test_internal_failure_writes_nothing(self):
        for failure in (MemoryError(), RecursionError(), RuntimeError("x"), ZeroDivisionError()):
            with mock.patch.object(R, "quantities", side_effect=failure):
                self.assertEqual(run_main([], encode(BASE)), (4, b""))
        with mock.patch.object(R, "quantities", side_effect=RuntimeError("x")):
            with self.assertRaises(RuntimeError):
                R.evaluate(encode(BASE))

    def test_development_only_and_no_verdict(self):
        source = Path(R.__file__).read_text(encoding="utf-8")
        outputs = [R.USAGE, R.evaluate(encode(BASE)).stdout.decode(), R.evaluate(b"").stdout.decode(), source]
        for text in outputs:
            for word in ("CERTIFIED", "REJECTED", "UNRESOLVED"):
                self.assertNotIn(word, text)
        self.assertIn('"development_only":true', outputs[1])
        self.assertFalse(any("residual" in kind for kind in oscint_cert.kinds()))
        self.assertNotIn("residual", " ".join(oscint_cert.__all__))
        # the module shares no code with the certificate checker
        self.assertNotIn("from . import", source)
        for name in ("cert", "rational", "api", "hop", "workflow", "worker"):
            self.assertNotIn(f"import {name}", source)
            self.assertNotIn(f"from .{name}", source)
        # no floating point and no assert statement in the module
        tree = ast.parse(source)
        self.assertFalse([n for n in ast.walk(tree) if isinstance(n, ast.Assert)])
        self.assertFalse([n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)])
        self.assertFalse([n for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == "float"])


if __name__ == "__main__":
    unittest.main()
