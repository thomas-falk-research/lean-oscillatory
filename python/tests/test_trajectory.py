# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of the typed front end `oscint_cert.trajectory` over the development residual evaluator.

Regeneration: typed data rebuilds frozen fixture inputs of docs/dev/residual-fixtures-v0 byte for byte (five by hand,
the rest by a generic conversion), and every representable success case evaluates to its expected output bytes.
Seed: h(+-1) = 1, t = 1/10, f = delta_0, V(s) = delta_0 + s (i/10)(delta_-1 + delta_1): residual_sq = (0, 3/5000),
E = 1/5000, radius_gram = 3/200 at digits 3, probability interval at site 1 [289/40000, 529/40000]. Tolerance checks,
refusals (floats in physical inputs, NaN, bools, duplicates, ambiguous shapes), float-conversion modes, the
exterior-support control, outward bounds of an irrational |c|, and NumPy inputs (skipped without NumPy).

Every check is a unittest assertion (the same under `python3 -O`).

Run from the python/ directory:  python3 -m unittest -v tests.test_trajectory
"""
import ast
import hashlib
import json
import math
import os
import subprocess
import sys
import unittest
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path

from oscint_cert import model as M
from oscint_cert import residual as R
from oscint_cert import trajectory as T

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "docs" / "dev" / "residual-fixtures-v0"
MANIFEST = {c["id"]: c for c in json.loads((FIXTURES / "manifest.json").read_bytes())["cases"]}

# fixtures whose stored input bytes the generic typed conversion regenerates exactly (the others differ only in entry
# order, non-canonical numerals, zero entries or whitespace, or have d = 0 or numerals beyond the model's caps)
REGENERATED = ("v004 v005 v006 v007 v008 v009 v010 v011 v012 v013 v014 v015 v016 v017 v019 v020 v021 v022 v023 v024 "
               "v025 v026 v031 v032 v033 v034 v035 v041 v042 v043 v044 v045 v050 v051 v052 v055 v058 v059 "
               "v060").split()

NN = M.InfiniteStencil.of(1, [((1,), "1", "0"), ((-1,), "1", "0")])  # h(+-1) = 1


def fixture(cid):
    raw = (FIXTURES / f"{cid}.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == MANIFEST[cid]["input_sha256"]
    return raw


def expected(cid):
    return (FIXTURES / f"{cid}.expected.json").read_bytes()


def seed_request(digits=3, **kw):
    i10 = (0, F(1, 10))
    return T.build_request(NN, "1/10", {0: 1}, {0: [1], -1: [0, i10], 1: [0, i10]}, digits=digits, **kw)


def typed_from_fixture(raw):
    """The typed data of a fixture input (d >= 1): a stencil, datum pairs, site-first candidate pairs."""
    o = json.loads(raw)
    stencil = M.InfiniteStencil.of(o["d"], [(tuple(h["z"]), h["re"], h["im"]) for h in o["hops"]])
    datum = [(tuple(e["x"]), (e["re"], e["im"])) for e in o["datum"]]
    n = len(o["candidate"]) - 1
    rows = {}
    for j, coefficient in enumerate(o["candidate"]):
        for e in coefficient:
            rows.setdefault(tuple(e["x"]), [0] * (n + 1))[j] = (e["re"], e["im"])
    return stencil, o["t"], datum, list(rows.items()), o["digits"], n


class Regeneration(unittest.TestCase):
    def test_five_fixtures_by_hand(self):
        lap3 = M.InfiniteStencil.of(1, [((0,), "3", "0"), ((1,), "1", "0"), ((-1,), "1", "0")])
        lap_m2 = M.InfiniteStencil.of(1, [((0,), "-2", "0"), ((1,), "1", "0"), ((-1,), "1", "0")])
        empty = M.InfiniteStencil.of(1, [])
        cases = {
            "v006": T.build_request(NN, 1, {0: 1}, {0: [1]}),
            "v007": T.build_request(lap3, F(1, 2), {(0,): 1}, {(0,): [1]}),
            "v010": T.build_request(NN, "-5/7", {0: "1"}, {-1: [0, (0, F(-5, 7))], 1: [0, (0, "-5/7")]} | {0: [1]}),
            "v021": T.build_request(
                lap_m2, "3/5", {0: (1, F(1, 2)), 1: ("1/10", "1/3")},
                {0: [(1, "1/2"), ("1/5", -1)], 1: [(0, "1/3"), 0, ("-1/2", 0)], 2: [0, (2, 1)],
                 -1: [0, 0, ("1/7", "1/9")]}),
            "v024": T.build_request(empty, 0, {0: (1, 1)}, {M.Site((0,)): [(1, 1), (0, 2), (1, 1)], 1: [0, (1, -1)]}),
        }
        for cid, req in cases.items():
            with self.subTest(cid):
                self.assertEqual(req.to_bytes(), fixture(cid))
                self.assertEqual(T.evaluate_trajectory(req).evaluator_output, expected(cid))

    def test_generic_regeneration_and_outputs(self):
        regenerated, evaluated = [], 0
        for cid, case in sorted(MANIFEST.items()):
            if not cid.startswith("v"):
                continue
            raw = fixture(cid)
            o = json.loads(raw)
            if o["d"] == 0:
                continue  # the model has 1 <= d <= 4
            try:
                stencil, t, datum, cand, digits, n = typed_from_fixture(raw)
            except M.ModelError:
                continue  # v046: numerals beyond the model's 100-character cap
            req = T.build_request(stencil, t, datum, cand, digits=digits, degree=n)
            if req.to_bytes() == raw:
                regenerated.append(cid)
            # the same problem, whatever the entry order or numeral form: the same output bytes
            res = T.evaluate_trajectory(req)
            self.assertEqual(res.evaluator_output, expected(cid), cid)
            evaluated += 1
        self.assertEqual(regenerated, REGENERATED)
        self.assertGreaterEqual(evaluated, 50)

    def test_physical_sign_conversion(self):
        phys = M.from_physical_hamiltonian(1, [((1,), "-1", "0"), ((-1,), "-1", "0")])  # H_phys = -h
        self.assertEqual(T.build_request(phys, 1, {0: 1}, {0: [1]}).to_bytes(), fixture("v006"))


class Seed(unittest.TestCase):
    def test_seed_quantities_and_probability_interval(self):
        res = T.evaluate_trajectory(seed_request(), site=1)
        self.assertEqual((res.input_validity, res.calculation, res.evaluator_exit_code),
                         ("valid", "development-calculation", 0))
        q = res.quantities
        self.assertEqual(q.residual_sq, (0, F(3, 5000)))
        self.assertEqual(q.E, F(1, 5000))
        self.assertEqual((q.residual_sites, q.exterior_sites), (3, 2))
        self.assertEqual((q.up_E, q.radius_gram, q.radius_l1), (F(3, 200), F(3, 200), F(1, 80)))
        a = res.amplitude
        self.assertEqual(a.center, (0, F(1, 10)))
        self.assertTrue(a.abs_exact)
        self.assertEqual((a.abs_lower, a.abs_upper), (F(1, 10), F(1, 10)))
        self.assertEqual((a.amplitude_lower, a.amplitude_upper), (F(17, 200), F(23, 200)))
        self.assertEqual((a.probability_lower, a.probability_upper), (F(289, 40000), F(529, 40000)))
        self.assertEqual(a.status, "development-calculation")

    def test_seed_matches_frozen_family(self):
        # v010 is the same candidate family at t = -5/7: residual_sq[1] = 6 t^4 and E = 2 t^4 in both
        q10 = T.evaluate_trajectory(T.build_request(*typed_from_fixture(fixture("v010"))[:4], digits=6)).quantities
        self.assertEqual((q10.residual_sq[1], q10.E), (6 * F(5, 7) ** 4, 2 * F(5, 7) ** 4))
        q = T.evaluate_trajectory(seed_request()).quantities
        self.assertEqual((q.residual_sq[1], q.E), (6 * F(1, 10) ** 4, 2 * F(1, 10) ** 4))

    def test_radius_l1_and_digits(self):
        a = T.evaluate_trajectory(seed_request(), site=1, radius="l1").amplitude
        self.assertEqual((a.radius_kind, a.radius), ("l1", F(1, 80)))
        q6 = T.evaluate_trajectory(seed_request(digits=6)).quantities
        self.assertEqual(q6.up_E, F(14143, 1000000))  # ceil(sqrt(1/5000) * 10^6) = 14143

    def test_no_certification_vocabulary(self):
        res = T.evaluate_trajectory(seed_request(), site=1, tolerance=T.Tolerance("amplitude-radius", "1/10"))
        text = repr(res) + T.BASIS
        self.assertNotIn("CERTIFIED", text)
        self.assertNotIn("certif", text.lower())
        self.assertNotIn("verif", text.lower())
        self.assertIn("RES-G", T.BASIS)
        self.assertIn("unproved", T.BASIS)


class Tolerances(unittest.TestCase):
    def test_probability_width(self):
        req = seed_request()
        met = T.evaluate_trajectory(req, site=1, tolerance=T.Tolerance("probability-width", "3/500"))
        self.assertEqual((met.tolerance.achieved, met.tolerance.outcome), (F(3, 500), "met"))
        unmet = T.evaluate_trajectory(req, site=1, tolerance=T.Tolerance("probability-width", F(1, 1000)))
        self.assertEqual(unmet.tolerance.outcome, "not-met")
        self.assertEqual(unmet.input_validity, "valid")  # validity is a separate field

    def test_amplitude_radius(self):
        req = seed_request()
        self.assertEqual(T.evaluate_trajectory(req, tolerance=T.Tolerance("amplitude-radius", "0.015")).tolerance
                         .outcome, "met")
        self.assertEqual(T.evaluate_trajectory(req, tolerance=T.Tolerance("amplitude-radius", "0.0149")).tolerance
                         .outcome, "not-met")
        self.assertEqual(T.evaluate_trajectory(req, radius="l1", tolerance=T.Tolerance("amplitude-radius", "0.0149"))
                         .tolerance.outcome, "met")  # radius_l1 = 1/80

    def test_not_applicable(self):
        req = seed_request()
        no_site = T.evaluate_trajectory(req, tolerance=T.Tolerance("probability-width", 1))
        self.assertEqual(no_site.tolerance.outcome, "not-applicable")
        unnormalized = T.build_request(NN, "1/10", {0: 2}, {0: [2]}, digits=3)
        res = T.evaluate_trajectory(unnormalized, site=0, tolerance=T.Tolerance("probability-width", 1))
        self.assertIsNone(res.amplitude.probability_lower)
        self.assertEqual(res.tolerance.outcome, "not-applicable")
        self.assertIsNotNone(res.amplitude.amplitude_upper)

    def test_tolerance_must_be_exact_and_positive(self):
        with self.assertRaises(M.InexactNumberError):
            T.Tolerance("amplitude-radius", 0.01)
        with self.assertRaises(T.TrajectoryInputError):
            T.Tolerance("amplitude-radius", 0)
        with self.assertRaises(T.TrajectoryInputError):
            T.Tolerance("relative", 1)


class Refusals(unittest.TestCase):
    def test_float_physical_inputs(self):
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, 0.1, {0: 1}, {0: [1]})
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, "1/10", {0: 1.0}, {0: [1]})
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, "1/10", {0: 1 + 0j}, {0: [1]})
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, Decimal("0.1"), {0: 1}, {0: [1]})
        with self.assertRaises(M.InexactNumberError):
            M.InfiniteStencil.of(1, [((1,), 1.0, "0"), ((-1,), 1.0, "0")])
        # explicitly allowed: the exact binary value, never rounded
        req = T.build_request(NN, 0.1, {0: 1.0}, {0: [1]}, allow_binary_float=True)
        self.assertEqual(req.t, F(0.1))
        self.assertNotEqual(req.t, F(1, 10))
        self.assertEqual(req.candidate_conversion, "exact")  # the flag does not touch the candidate
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, 0.1, {0: 1}, {0: [0.5]}, allow_binary_float=True)

    def test_nan_and_infinity(self):
        mode = T.FloatConversion.exact_binary()
        for bad in (math.nan, math.inf, -math.inf, complex(math.nan, 0)):
            with self.subTest(bad=bad), self.assertRaises(M.InexactNumberError):
                T.build_request(NN, 1, {0: 1}, {0: [bad]}, float_conversion=mode)
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, math.nan, {0: 1}, {0: [1]}, allow_binary_float=True)

    def test_bools(self):
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, True, {0: 1}, {0: [1]})
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, 1, {0: False}, {0: [1]})
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, 1, {0: 1}, {0: [True]}, float_conversion=T.FloatConversion.exact_binary())
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {True: 1}, {0: [1]})

    def test_duplicate_sites(self):
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {0: 1}, {M.Site((0,)): [1], (0,): [1]})
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {0: 1, (0,): 1}, {0: [1]})
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, [(0, 1)], [(1, [1]), (1, [2])])

    def test_ambiguous_shapes(self):
        for cand in ({0: (1, 2)}, {0: 1}, {0: [[1, 2]]}, {0: [(1, 2, 3)]}):
            with self.subTest(cand=cand), self.assertRaises(T.TrajectoryInputError):
                T.build_request(NN, 1, {0: 1}, cand)
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {0: [1]}, {0: [1]})  # a list as a datum value
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {(0, 0): 1}, {0: [1]})  # wrong dimension
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {0: 1}, {})  # no degree to infer
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {0: 1}, {0: [1, 2]}, degree=0)
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, "1e-3", {0: 1}, {0: [1]})
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {0: 1}, {0: [1]}, digits=61)

    def test_evaluator_revalidates(self):
        # a request built around build_request is validated again by the evaluator itself
        dup = T.TrajectoryRequest(NN, F(1), (((0,), (F(1), F(0))), ((0,), (F(1), F(0)))), ((((0,), (F(1), F(0))),),),
                                  6)
        res = T.evaluate_trajectory(dup, site=0, tolerance=T.Tolerance("amplitude-radius", 1))
        self.assertEqual((res.input_validity, res.input_error, res.calculation),
                         ("invalid", "input-duplicate", "not-evaluated"))
        self.assertIsNone(res.quantities)
        self.assertIsNone(res.amplitude)
        self.assertEqual(res.tolerance.outcome, "not-applicable")
        big = T.build_request(NN, 1, {0: 1}, {0: [F(2) ** 300]})  # a numeral beyond the evaluator's 256-bit cap
        res = T.evaluate_trajectory(big)
        self.assertEqual((res.input_validity, res.input_error, res.evaluator_exit_code),
                         ("over-cap", "resource-limit", 2))


class FloatModes(unittest.TestCase):
    def test_exact_binary_and_rational_approx(self):
        exact = T.build_request(NN, "1/10", {0: 1}, {0: [1.0], 1: [0, 0.1j], -1: [0, complex(0, 0.1)]},
                                float_conversion=T.FloatConversion.exact_binary())
        self.assertEqual(exact.candidate[1][0][1], (0, F(0.1)))
        self.assertEqual((exact.candidate_conversion, exact.float_values, exact.approximated_values),
                         ("exact-binary", 5, 0))  # 1.0, and re and im of the two complex values
        approx = T.build_request(NN, "1/10", {0: 1}, {0: [1.0], 1: [0, 0.1j], -1: [0, complex(0, 0.1)]},
                                 digits=3, float_conversion=T.FloatConversion.rational_approx(1000))
        self.assertEqual(str(T.FloatConversion.rational_approx(1000)), "rational-approx(max_denominator=1000)")
        self.assertEqual(approx.approximated_values, 2)  # the two imaginary parts 0.1
        self.assertEqual(approx.to_bytes(), seed_request().to_bytes())
        # rounding the candidate is legitimate: the residual is recomputed for the candidate as rounded
        self.assertEqual(T.evaluate_trajectory(exact).input_validity, "valid")
        self.assertNotEqual(T.evaluate_trajectory(exact).quantities.E, F(1, 5000))

    def test_floats_need_a_mode(self):
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, 1, {0: 1}, {0: [0.5]})
        with self.assertRaises(T.TrajectoryInputError):
            T.FloatConversion("rational-approx")
        with self.assertRaises(T.TrajectoryInputError):
            T.FloatConversion.rational_approx(0)
        with self.assertRaises(T.TrajectoryInputError):
            T.FloatConversion("nearest")


class ExteriorSupport(unittest.TestCase):
    def test_exterior_sites_are_never_dropped(self):
        req = seed_request()
        res = T.evaluate_trajectory(req, site=2)
        support = {x for coefficient in req.candidate for x, _ in coefficient}
        self.assertEqual(support, {(-1,), (0,), (1,)})
        self.assertEqual(res.quantities.exterior_sites, 2)  # the sites +-2, one hop outside the support
        # the mutant: the residual restricted to the candidate's support (the wrong evaluator of fixtures v006/v007)
        problem = R.validate(res.request_bytes)
        coefficients = R.residual_coefficients(problem)
        n = problem.candidate.__len__() - 1

        def energy(sites):
            total = F(0)
            for x in sites:
                cells = coefficients[x]
                for j, (a, b) in cells.items():
                    for k, (c, s) in cells.items():
                        total += (a * c + b * s) / (j + k + 1)
            return total
        self.assertEqual(n, 1)
        full, interior = energy(coefficients), energy([x for x in coefficients if x in support])
        self.assertEqual(full, res.quantities.E)
        self.assertEqual((full, interior), (F(1, 5000), F(1, 7500)))
        self.assertLess(interior, full)
        # a query at an exterior site: the centre is 0 and the disk is the radius itself
        a = res.amplitude
        self.assertEqual((a.center, a.amplitude_lower, a.amplitude_upper), ((0, 0), 0, F(3, 200)))
        self.assertEqual((a.probability_lower, a.probability_upper), (0, F(9, 40000)))


class OutwardMagnitude(unittest.TestCase):
    def test_irrational_modulus(self):
        third = (F(1, 3), F(1, 3))
        req = T.build_request(NN, 0, {0: third}, {0: [third]}, digits=4)  # t = 0: the residual is 0
        res = T.evaluate_trajectory(req, site=0, sqrt_digits=20)
        a = res.amplitude
        self.assertFalse(a.abs_exact)
        self.assertEqual(a.center_abs_sq, F(2, 9))
        self.assertLessEqual(a.abs_lower ** 2, F(2, 9))
        self.assertGreaterEqual(a.abs_upper ** 2, F(2, 9))
        self.assertLessEqual(a.abs_upper - a.abs_lower, F(1, 10 ** 20))
        self.assertEqual(a.radius, 0)
        self.assertIsNone(a.probability_lower)  # ||f||^2 = 2/9

    def test_probability_upper_capped_at_one(self):
        req = T.build_request(NN, 1, {0: 1}, {0: [1]}, digits=2)  # radius about 1.42 at t = 1
        a = T.evaluate_trajectory(req, site=0).amplitude
        self.assertEqual((a.probability_lower, a.probability_upper), (0, 1))


class NumPyInputs(unittest.TestCase):
    def setUp(self):
        try:
            import numpy
        except ImportError:
            self.skipTest("NumPy is not installed")
        self.np = numpy

    def test_numpy_candidate(self):
        np = self.np
        row = np.array([0.0, 0.1j])
        req = T.build_request(NN, "1/10", {0: 1}, {0: np.array([1.0]), 1: row, -1: row}, digits=3,
                              float_conversion=T.FloatConversion.rational_approx(100))
        self.assertEqual(req.to_bytes(), seed_request().to_bytes())
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, "1/10", {0: 1}, {0: np.array([1.0])})
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, np.float64(0.1), {0: 1}, {0: [1]})
        self.assertEqual(T.build_request(NN, np.int64(1), {0: 1}, {0: [np.int64(1)]}).to_bytes(), fixture("v006"))
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, 1, {0: 1}, {0: [np.bool_(True)]}, float_conversion=T.FloatConversion.exact_binary())
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, 1, {0: 1}, {0: np.array([np.nan])}, float_conversion=T.FloatConversion.exact_binary())
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {0: 1}, {0: np.zeros((2, 2))}, float_conversion=T.FloatConversion.exact_binary())
        with self.assertRaises(T.TrajectoryInputError):
            T.build_request(NN, 1, {0: 1}, {0: [np.array(1.0)]}, float_conversion=T.FloatConversion.exact_binary())

    def test_long_double_not_rounded_silently(self):
        np = self.np
        x = np.longdouble(1) / np.longdouble(3)
        if float(x) == x:
            self.skipTest("long double is binary64 on this platform")
        with self.assertRaises(M.InexactNumberError):
            T.build_request(NN, 1, {0: 1}, {0: np.array([x])}, float_conversion=T.FloatConversion.exact_binary())


class ModuleShape(unittest.TestCase):
    def test_no_numpy_import_and_evaluator_reused(self):
        source = (ROOT / "python" / "oscint_cert" / "trajectory.py").read_text(encoding="utf-8")
        tree = ast.parse(source)
        imported = {a.name for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names}
        imported |= {n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom) and n.module}
        self.assertFalse({m for m in imported if m and m.split(".")[0] == "numpy"})
        self.assertIn("_R.evaluate(raw)", source)

    def test_example_script(self):
        script = ROOT / "examples" / "python" / "trajectory_seed.py"
        env = dict(os.environ, PYTHONPATH=str(ROOT / "python"))
        p = subprocess.run([sys.executable, str(script)], capture_output=True, env=env, timeout=120, check=False)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIn(b"development probability interval: [289/40000, 529/40000]", p.stdout)
        self.assertNotIn(b"CERTIFIED", p.stdout)


if __name__ == "__main__":
    unittest.main()
