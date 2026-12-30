# SPDX-License-Identifier: Apache-2.0
from datetime import datetime, timedelta
from pathlib import Path
from fractions import Fraction as Q
import random
import csv
import tempfile
import unittest
from itertools import combinations
from oscint_field.design import read_grid, solve, shortest
from oscint_field.tides import predict
from oscint_field.inputs import readjson
from plans import audit


class Design(unittest.TestCase):
    def test_heterogeneous(self):
        gen = random.Random(93844)
        for group in range(60):
            grid = [
                (
                    Q(t) + 10**12,
                    Q(gen.randrange(-15, 16), 7),
                    Q(gen.randrange(0, 9), 9),
                    Q(gen.randrange(1, 11), 3),
                )
                for t in sorted(gen.sample(range(43), 3 + group % 10))
            ]
            out = solve(grid)
            audit(grid, out)
            # Verify by every middle point's departure from the line joining the two endpoints.
            threshold = Q(0)
            for (x, a, b, c), (y, d, e, f), (z, g, h, j) in combinations(grid, 3):
                w = (y - x) / (z - x)
                threshold = max(
                    threshold,
                    (abs(d - a - w * (g - a)) - e - b - w * (h - b)) / (2 * (f + c + w * (j - c))),
                )
            self.assertEqual(Q(out["threshold"]), threshold)
            shifted = [(t, d - 88 + 17 * t, e, s) for t, d, e, s in grid]
            self.assertEqual(out["threshold"], solve(shifted)["threshold"])

    def test_shortest(self):
        gen = random.Random(822)
        for _ in range(40):
            grid = [
                (
                    Q(t),
                    Q(gen.randrange(-12, 13)),
                    Q(gen.randrange(0, 8), 5),
                    Q(gen.randrange(1, 8), 4),
                )
                for t in sorted(gen.sample(range(48), 9))
            ]
            limit = Q(gen.randrange(0, 8), 2)
            result = shortest(grid, limit)
            sizes = []
            for triple in combinations(grid, 3):
                (x, a, b, c), (y, d, e, f), (z, g, h, j) = triple
                w = (y - x) / (z - x)
                if abs(d - a - w * (g - a)) > e + b + w * (h - b) + 2 * limit * (
                    f + c + w * (j - c)
                ):
                    sizes.append(z - x)
            if sizes:
                self.assertEqual(Q(result["span"]), min(sizes))
                self.assertGreater(Q(result["threshold"]), limit)
            else:
                self.assertEqual(result["status"], "no_disjoint_window")
            self.assertEqual(
                shortest(grid, Q(solve(grid)["threshold"]))["status"], "no_disjoint_window"
            )

    def test_degenerate(self):
        for vals, answer in [([1, 2, 3], 0), ([0, 8, 0], 2), ([2, 4, 0, 2, 4, 0], 1)]:
            grid = [(Q(i), Q(d), Q(0), Q(1)) for i, d in enumerate(vals)]
            out = solve(grid)
            self.assertEqual(Q(out["threshold"]), answer)
            audit(grid, out)
        for name, out in readjson("evidence/designs.json").items():
            grid = read_grid(f"evidence/{name}.csv")
            audit(grid, out)
            out["affine_at_threshold"]["intercept"] = "4000000"
            with self.assertRaises(ValueError):
                audit(grid, out)

    def test_no_zero_scale(self):
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "input.csv"
            f.write_text("axis,first,second,base,scale\n0,1,1,0,1\n1,1,1,0,0\n2,3,4,0,1\n")
            with self.assertRaises(ValueError):
                read_grid(f)


class Stations(unittest.TestCase):
    def test_84_origins(self):
        for st in ("9414290", "9447130", "8518750"):
            root = Path("data/stations") / st
            with open(f"evidence/{st}.csv") as f:
                recorded = list(csv.DictReader(f))
            for j in range(28):
                date = (datetime(2025, 9, 11) + timedelta(days=j)).strftime("%Y-%m-%d")
                out = predict(root.with_suffix(".csv"), root.with_suffix(".json"), date)
                self.assertEqual(len(out), 24)
                for i, row in enumerate(out):
                    ref = recorded[24 * j + i]
                    self.assertEqual(row["utc"], ref["utc"])
                    for name in ("all", "all_adjusted", "five", "five_adjusted", "yesterday"):
                        self.assertAlmostEqual(row[name], float(ref[name]), delta=2e-8)

    def test_no_future_and_flag(self):
        p = Path("data/stations/9414290.csv")
        args = (p.with_suffix(".json"), "2025-09-11")
        expected = predict(p, *args)
        rows = p.read_text().splitlines()
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "short.csv"
            f.write_text("\n".join(rows[:1441]))
            self.assertEqual(predict(f, *args), expected)
            f.write_text("\n".join(rows[:1441] + ["2025-09-11 00:00,999999,0,0,0"]))
            self.assertEqual(predict(f, *args), expected)
            for bad in [
                rows[:1440],
                rows[:1441] + [rows[1]],
                rows[:1440] + [rows[1440][:-1] + "1"],
                rows[:1] + rows[75:1441],
            ]:
                f.write_text("\n".join(bad))
                with self.assertRaises(ValueError):
                    predict(f, *args)

    def test_held_back_curve(self):
        with open("evidence/frozen.csv") as f:
            a = list(csv.DictReader(f))[24:48]
        with open("evidence/future.csv") as f:
            b = list(csv.DictReader(f))
        self.assertEqual(len(b), 24)
        for i, (r, s) in enumerate(zip(a, b)):
            self.assertEqual(int(s["axis"]), 1776 + i)
            self.assertAlmostEqual(float(r["estimated"]), float(s["model"]), delta=1e-6)
