# SPDX-License-Identifier: Apache-2.0
"""Exact boundary controls for the gain and missing-reading model."""

from fractions import Fraction as Q
import unittest

from oscint_field import gains


class GainTests(unittest.TestCase):
    def test_four_needed(self):
        rows = [gains.Row(*map(Q, r)) for r in zip(range(4), [0, 0, 3, 9], [0, 0, 3, 11], [0] * 4)]
        for row in rows:
            self.assertIn("overlap", gains.test([x for x in rows if x != row], Q(1, 4)))
        for delta in (0, -Q(1, 10**24)):
            case = [r._replace(error=2 * (Q(3, 32) + delta)) for r in rows]
            result = gains.test(case, Q(1, 4))
            self.assertEqual("overlap" in result, delta == 0)
            if delta:
                self.assertEqual(len(result["separation"]), 4)
                self.assertIsNone(gains.schedule(case, Q(1, 4), True))

    def test_exact_gain_polygons(self):
        # Independent oracle. Clip the 2-D gain rectangle by ALL triples.
        # Check every small subset, including every possible lost reading.
        from itertools import combinations
        import random

        rng = random.Random(20261212)
        for n in range(120):
            g = Q(rng.randrange(6), 6)
            low, high = 1 - g, 1 + g
            ts = sorted(rng.sample(range(25), 3 + n % 6))
            rows = [
                gains.Row(
                    Q(t),
                    Q(rng.randrange(-7, 8)),
                    Q(rng.randrange(-7, 8)),
                    Q(rng.randrange(9), 4) + Q(rng.randrange(1, 6), 4),
                )
                for t in ts
            ]

            def excluded(part):
                poly = [(low, low), (low, high), (high, high), (high, low)]
                for x, y, z in combinations(part, 3):
                    w = (y.t - x.t) / (z.t - x.t)
                    e = y.error + (1 - w) * x.error + w * z.error
                    for sign in (-1, 1):

                        def slack(pt):
                            def f(r):
                                return pt[0] * r.a - pt[1] * r.b

                            return e - sign * (f(y) - (1 - w) * f(x) - w * f(z))

                        out = []
                        for p, q in zip(poly, poly[1:] + poly[:1]):
                            a, b = slack(p), slack(q)
                            if a >= 0:
                                out.append(p)
                            if a * b < 0:
                                out.append(tuple(u + (v - u) * a / (a - b) for u, v in zip(p, q)))
                        poly = out
                        if not poly:
                            return True
                return False

            bad = set()
            for k in range(3, len(rows) + 1):
                for part in combinations(rows, k):
                    if excluded(part):
                        bad.add(part)
            for loss in (False, True):
                spans = [
                    p[-1].t - p[0].t
                    for p in bad
                    if not loss or all(q in bad for q in combinations(p, len(p) - 1))
                ]
                plan = gains.schedule(rows, g, loss)
                self.assertEqual(min(spans, default=None), Q(plan["span"]) if plan else None)
                if plan:
                    self.assertLessEqual(len(plan["axis"]), 9 if loss else 4)
            self.assertEqual("separation" in gains.test(rows, g), tuple(rows) in bad)

    def test_affine_invariance(self):
        rows = [
            gains.Row(Q(t), Q(a), Q(b), Q(1, 8))
            for t, a, b in zip(range(4), [0, 0, 3, 9], [0, 0, 3, 11])
        ]
        changed = [
            gains.Row(10**18 + r.t / Q(10**24), -r.b + 10**10 * r.t, r.a * (-1) + 9, r.error)
            for r in rows
        ]
        for case in (rows, changed):
            self.assertEqual(len(gains.test(case, Q(1, 4))["separation"]), 4)

    def test_optical_and_peg(self):
        from pathlib import Path
        import check_gains
        from copy import deepcopy

        root = Path(__file__).resolve().parents[1] / "evidence"
        for name, r, g, loss, span in (
            ("peg-rival", "20", ".1", True, "116.652014"),
            ("peg-literature", "2", "0", False, "2.034676"),
            ("optics-neighbors", ".002", ".1", False, "3.2"),
            ("optics-neighbors", ".002", ".4", True, None),
        ):
            grid = root / (name + ".csv")
            obs = root / (name + "-short.csv")
            report = gains.plan(grid, r, g, one_loss=loss, observed=obs)

            def verify(obj):
                check_gains.verify(grid, deepcopy(obj), Q(r), Q(g), loss, obs)

            verify(report)
            if span is None:
                self.assertIn("no_schedule", report)
                continue
            self.assertEqual(Q(report["schedule"]["span"]), Q(span))
            if name == "peg-literature":
                for key in ("first", "second"):
                    self.assertIn("separation", report["observations"][key])
            changed = deepcopy(report)
            changed["schedule"]["contrasts"][0][0][1] = "0"
            with self.assertRaisesRegex(ValueError, "support"):
                verify(changed)
            changed = deepcopy(report)
            changed["schedule"]["span"] = str(Q(span) + Q(1, 10**24))
            with self.assertRaisesRegex(ValueError, "wrong span"):
                verify(changed)
            changed = deepcopy(report)
            changed["shorter_windows"].pop()
            with self.assertRaisesRegex(ValueError, "block start"):
                verify(changed)
            if loss:
                changed = deepcopy(report)
                changed["one_loss"] = False
                with self.assertRaisesRegex(ValueError, "request mismatch"):
                    verify(changed)
                changed = deepcopy(report)
                changed["shorter_windows"][0]["overlap"]["intercept"] = "1000000"
                with self.assertRaisesRegex(ValueError, "infeasible line"):
                    verify(changed)

    def test_float_can_manufacture_a_strict_contrast(self):
        import check_gains
        from pathlib import Path
        import tempfile

        with tempfile.TemporaryDirectory() as work:
            grid = Path(work) / "grid.csv"
            grid.write_text(
                "axis,first,second,base,scale\n"
                "0,10000000000000001,10000000000000003,3/4,1\n"
                "1,0,0,3/4,1\n2,0,0,3/4,1\n"
            )
            # The exact contrast has magnitude 2 against allowance 3.
            # Rounding its projections separately can produce 4.
            report = {
                "gain": "0",
                "radius": "0",
                "one_loss": False,
                "schedule": {
                    "axis": ["0", "1", "2"],
                    "span": "2",
                    "contrasts": [[["0", "1"], ["1", "-2"], ["2", "1"]]],
                },
                "shorter_windows": [],
            }
            with self.assertRaisesRegex(ValueError, "nonseparating"):
                check_gains.verify(grid, report, 0, Q(0))
            for r, g in ((0, 0.0), (0.0, 0), (False, 0)):
                with self.assertRaisesRegex(ValueError, "exact"):
                    check_gains.verify(grid, report, r, g)

            with self.assertRaisesRegex(ValueError, "boolean"):
                check_gains.verify(grid, dict(report, one_loss=2), 0, 0, 2)

    def test_integer_gain_is_exact(self):
        rows = [gains.Row(0, 10**16 + 1, 10**16, 0), gains.Row(1, 0, 0, 0), gains.Row(2, 0, 0, 0)]
        self.assertIn("separation", gains.test(rows, 0))
        with self.assertRaisesRegex(ValueError, "exact"):
            gains.test([rows[0]._replace(a=0.0), *rows[1:]], 0)

    def test_helper_guards(self):
        import check_gains

        rows = [gains.Row(i, i * i, 0, 0) for i in range(4)]
        weights = [["0", "1"], ["1", "-2"], ["2", "1"]]
        with self.assertRaisesRegex(ValueError, "boolean"):
            gains.schedule(rows, 0, 2)
        with self.assertRaisesRegex(ValueError, "exact"):
            gains.separating(rows, 0.0, False)
        with self.assertRaisesRegex(ValueError, "exact"):
            check_gains.dual({r.t: r[1:] for r in rows}, weights, 0.0)

    def test_invalid_and_limits(self):
        from pathlib import Path
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "test.csv"
            p.write_text(
                "axis,first,second,base,scale\n" + "".join(f"{i},0,1,0,1\n" for i in range(513))
            )
            with self.assertRaisesRegex(ValueError, "512"):
                gains.plan(p, "1", "0")
            for g in ("-1", "1", "nan", 0.5):
                with self.assertRaises(ValueError):
                    gains.plan(p, "1", g)
            p.write_text("axis,first,second,base,scale\n0,0,1,0,1\n1,0,1,0,1\n2,0,1,0,1\n")
            obs = p.with_name("obs.csv")
            obs.write_text("axis,value\n0,0\n1,1\n3,2\n")
            with self.assertRaisesRegex(ValueError, "ordered subset"):
                gains.plan(p, "1", "0", observed=obs)


if __name__ == "__main__":
    unittest.main()
