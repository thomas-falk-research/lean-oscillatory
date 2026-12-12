# SPDX-License-Identifier: Apache-2.0
import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from flint import arb as R, acb as C, ctx, arb_mat as M
from oscint_field.inputs import read, problem, number, readjson
from oscint_field.proof import (
    Spectral,
    Direct,
    expansion,
    decision,
    cover,
    real,
    objective,
    loading,
    directional_loading,
)
from oscint_field.fit import suggest
from oscint_field.workflow import analyze, design_grid, write, verify, model
from oscint_field.screen import classify
from itertools import product


def spec(bands=None, fixed=None):
    return {
        "period_bands": bands or [[7, 9]],
        "axis_unit": "us",
        "value_unit": "V",
        "gap": "1e-8",
        "fixed_periods": fixed or [],
    }


def rows(n=20):
    return [(2 * i, [1, 0, -1, 0][i % 4], 1, "train") for i in range(n)]


def known():
    return read("examples/optics.json", "examples/optics.csv")


class Inputs(unittest.TestCase):
    def test_numeric(self):
        for v in ("1/0", "1e9999", 1.3, True, None, "-nan", "inf", "0x20", " 3", "1" * 120):
            with self.assertRaises((ValueError, ArithmeticError)):
                number(v)
        self.assertEqual(number("2.50E-1"), Q(1, 4))

    def test_bad_rows(self):
        for data in [
            rows()[::-1],
            rows() + [rows()[-1]],
            rows() + [(40, 1, 0, "train")],
            rows(2),
            [(i, 1, 1, "train") for i in range(12)],
            rows() + [(50, 1, 1, "hold")],
        ]:
            with self.assertRaises(ValueError):
                problem(spec(), data)

    def test_headers(self):
        with tempfile.TemporaryDirectory() as b:
            f = Path(b) / "bad"
            f.write_text('{"a":1,"a":2}')
            with self.assertRaises(ValueError):
                readjson(f)
            f.write_text("axis,sigma,value,role\n")
            with self.assertRaises(ValueError):
                read("examples/peg.json", f)

    def test_degenerate_spec(self):
        for cfg in [
            spec([[0, 1]]),
            spec([[5, 5]]),
            spec([[7, 9], [9, 10]]),
            spec(fixed=[8]),
            spec(fixed=[6, 6]),
        ]:
            with self.assertRaises(ValueError):
                problem(cfg, rows())

    def test_holdout_bypass(self):
        p = known()
        alt = problem(
            spec([[4, 10]]) | {"axis_unit": "V", "value_unit": "power fraction", "gap": "1e-9"},
            [(x, y if role == "train" else 600, s, role) for x, y, s, role in p.rows],
        )
        self.assertEqual(alt.identifier, p.identifier)
        self.assertEqual(suggest(alt)[0], suggest(p)[0])


class Solver(unittest.TestCase):
    def test_exact_and_shifted_clock(self):
        for a, b in [(0, 1), (2450000, 4)]:
            p = problem(spec([[7 * b, 9 * b]]), [(a + b * t, y, s, r) for t, y, s, r in rows()])
            z = analyze(p)
            self.assertEqual(z["status"], "isolated")
            self.assertIn(8 * b, R(z["root"]["period"][0]))
            for (_, v), (_, y, *_) in zip(model(p, z, [x[0] for x in p.rows]), rows()):
                self.assertIn(y, R(v))

    def test_boundary_and_bad_band(self):
        p = problem(spec([[6, 8]]), rows())
        r = analyze(p)
        self.assertEqual(r["status"], "bounded")
        self.assertIn("boundary", r["root"]["reason"])
        with self.assertRaises(ValueError):
            model(p, r, [Q(1)])
        with self.assertRaises(ValueError):
            cover(p, [Q(1, 9)])

    def test_alias_and_rank(self):
        # Both cos(2π*1/4*t) and cos(2π*3/4*t) fit. 1/2 is singular.
        p = problem(spec([["1.2", "4.1"]]), [(i, y, s, r) for i, (_, y, s, r) in enumerate(rows())])
        self.assertEqual(analyze(p, budget=1500)["status"], "unresolved")
        for f in (Q(1, 4), Q(3, 4)):
            with ctx.workprec(144):
                self.assertIn(0, objective(Direct(p).gram((f,))))

    def test_budget_and_bad_proposal(self):
        p = known()
        for kind in ("spectral", "direct"):
            self.assertEqual(cover(p, suggest(p)[0], kind, 1)["status"], "unresolved")
            self.assertEqual(cover(p, [Q(1, 4)], kind, 400)["status"], "unresolved")

    def test_chebyshev(self):
        with ctx.workprec(180):
            from flint import acb_poly as P

            c, e = expansion()
            for i in range(-40, 41):
                x = R(i) / 40
                self.assertLess(abs(P(c)(x) - C(0, 2 * x).exp()), e)
            self.assertGreater(abs(P(c[:-1])(1) - C(0, 2).exp()), e)

    def test_cross_terms_and_bounds(self):
        rng = np.random.default_rng(20261212)
        cfg = spec([[10, 14], [4, 6]], [17])
        p = problem(
            cfg,
            [
                (i * i + 3 * i, int(y), s + 1, "train")
                for i, (y, s) in enumerate(
                    zip(rng.integers(-10, 11, 15).tolist(), rng.integers(0, 5, 15).tolist())
                )
            ],
        )
        with ctx.workprec(185):
            a, b = Spectral(p), Direct(p)
            for _ in range(12):
                f = p.fixed + tuple(Q(1, int(rng.integers(j, k))) for j, k in ((10, 15), (4, 7)))
                self.assertTrue(a.gram(f).overlaps(b.gram(f)))
                w = (Q(0), Q(1, 4000), Q(1, 3000))
                diag = loading(a, w)
                self.assertTrue(all(u.overlaps(v) for u, v in zip(diag, directional_loading(b, w))))
                h = M(8, 8)
                for signs in product([-1, 1], repeat=2):
                    g = p.fixed + tuple(x + u * d / 2 for x, u, d in zip(f[1:], signs, w[1:]))
                    h += a.gram(g) / 4
                # Check signed matrix inequality in random directions at midpoints.
                for k in range(20):
                    z = M([rng.integers(-20, 21, 8).tolist()])
                    diff = (z * (h - b.gram(f)) * z.transpose())[0, 0]
                    self.assertLess(
                        abs(diff), sum(q * z[0, j] * z[0, j] for j, q in enumerate(diag))
                    )

    def test_psd(self):
        for method in ["spectral", "direct"]:
            self.assertIsNone(decision(M([[0, 1], [1, 1]]), [R(0)] * 2, method))
            self.assertIsNone(decision(M([[-1, 0], [0, -1]]), [R(0)] * 2, method))
            self.assertLess(decision(M([[1, 2], [2, 1]]), [R(0)] * 2, method), 0)
            self.assertIn(3, decision(M([[1, 2], [2, 7]]), [R(0)] * 2, method))

    def test_guard_challenge(self):
        p = known()
        r = analyze(p, guard=Q(1, 4))
        v = r["sensitivity"]
        self.assertEqual(v["status"], "separated")
        d = Q(v["strict_weighted_rms_limit"]) * Q(99, 100)
        # Three hostile patterns below the weighted RMS limit.
        for mode in range(3):
            y = [
                (t, x + d * (-1) ** (j // (mode + 1)), s, u)
                for j, (t, x, s, u) in enumerate(p.rows)
            ]
            a = problem(spec([[4, 10]]), y)
            alt = analyze(a)
            self.assertEqual(alt["status"], "isolated")
            f = 1 / R(alt["root"]["period"][0])
            self.assertLess(abs(f - real(Q(r["trial"][0]))), real(Q(v["frequency_radius"])))


class Replay(unittest.TestCase):
    def test_grid_refusals(self):
        optical = known()
        folder = Path("evidence/optics")
        pressure = read("examples/enso.json", "examples/enso.csv")
        with tempfile.TemporaryDirectory() as d:
            axis = Path(d) / "axis.csv"
            for entries in ("1\n2", "1\n1\n2", "3\n2\n1", "1\n2,3\n4"):
                axis.write_text(f"axis\n{entries}\n")
                with self.assertRaises(ValueError):
                    design_grid(optical, folder, optical, folder, axis, "1e-10")
            axis.write_text("axis\n0\n1\n2\n")
            with self.assertRaisesRegex(ValueError, "units"):
                design_grid(optical, folder, pressure, "evidence/enso", axis, "1e-10")
            with self.assertRaisesRegex(ValueError, "rounding budget insufficient"):
                design_grid(optical, folder, optical, folder, axis, "1e-30")
            with self.assertRaisesRegex(ValueError, "wrong data"):
                design_grid(optical, folder, optical, "evidence/enso", axis, "1e-10")
            rows = design_grid(optical, folder, optical, folder, axis, "1e-10")
            self.assertEqual(len(rows), 3)
            for _, first, second, base, scale in rows:
                self.assertEqual(first, second)
                self.assertEqual(Q(base), Q("2e-10"))
                self.assertEqual(scale, "1")

    def test_modified_files(self):
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "report"
            p = known()
            write(p, f, Q(1, 4))
            self.assertEqual(verify(p, f)["status"], "isolated")
            for file in ("report.json", "rows.csv", "metrics.json"):
                t = f / file
                raw = t.read_bytes()
                if file == "rows.csv":
                    t.write_bytes(raw + b"x")
                else:
                    v = readjson(t)
                    if file == "report.json":
                        v["root"]["period"] = ["6"]
                    else:
                        v["test"]["rmse"] = 0
                    t.write_text(json.dumps(v))
                with self.assertRaises(ValueError):
                    verify(p, f)
                t.write_bytes(raw)
            with self.assertRaises(ValueError):
                write(p, f)
            with self.assertRaises(ValueError):
                verify(problem(spec(), rows()), f)

    def test_screen(self):
        for key, b in [("inside", Q(0)), ("uncertain", Q(1, 50))]:
            self.assertEqual(
                key,
                classify([Q(1, 5)] * 2 + [Q(1, 100)] * 3, b, Q(1, 5), Q(1, 20), Q(1, 25))["status"],
            )
        self.assertEqual(
            classify([Q(0)] * 5, Q("0.001"), Q(".15"), Q(".1"), Q(".1"))["status"], "excluded"
        )


if __name__ == "__main__":
    unittest.main()
