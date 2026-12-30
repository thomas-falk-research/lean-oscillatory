# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Independent comparisons for the scalar planner. No external data or packages."""

from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import budget


def example(**changes):
    return dict(phase="monotone", length="6", omega="-1", floor="1", curvature="1",
                allowance="1/10", tolerance="2.4", panels="1") | changes


def oracle(kind, d, k, c, e, n, b=Q("0.3819370331")):
    # Normalize to k=1. Maximize the split quadratic directly, clamping the apex.
    x = k * d / n
    terms = [x*x / 8, b*x, 2 + x/4]
    if x >= 2:
        terms.append((x-1)/2)
    if x > 1:
        t = x - Q(1, 2)
        u = max(0, Q(1, 2) - 1/t)
        terms.append((1-u)*(2+t*u))
    if kind == "affine":
        terms.extend((2, x * Q("0.362306")))
    return e + c * min(terms) / (k*k)


class Tests(unittest.TestCase):
    def test_grid(self):
        for kind, d, k, c, e, tol in product(
            ("monotone", "affine"), map(Q, ("1", "3/2", "6", "24")), map(Q, ("1/10", "1", "7")),
            map(Q, ("0", "1", "7/3")), map(Q, ("0", "1/10")),
            map(Q, ("0", "1/10", "3/20", "1", "12/5", "8"))
        ):
            args = example(phase=kind, length=str(d), omega=str(-k/2), floor="2",
                           curvature=str(c), allowance=str(e), tolerance=str(tol))
            result = budget.plan(**args)
            self.assertEqual(result["requested"], budget.plan(**(args | {"omega": str(k/2)}))["requested"])

            def bound(n):
                return oracle(kind, d, k, c, e, n)

            self.assertEqual(Q(result["requested"]["total"]), bound(1))
            first = next((i for i in range(1, 65) if bound(i) <= tol), None)
            choice = result["least_sufficient"]
            if choice is None:
                self.assertIsNone(first)
                self.assertGreater(bound(10**12), tol)
                self.assertEqual(result["search"], "no_count_by_bound")
            else:
                n = choice["panels"]
                self.assertEqual(n if n <= 64 else None, first)
                self.assertLessEqual(bound(n), tol)
                self.assertEqual(Q(choice["total"]), bound(n))
                if n > 1:
                    self.assertGreater(bound(n-1), tol)

    def test_comparisons(self):
        result = budget.plan(**example())
        self.assertEqual(result["least_sufficient"]["panels"], 1)
        self.assertEqual(Q(result["requested"]["total"]), Q("2.3916221986"))
        old = [oracle("monotone", Q(6), Q(1), Q(1), Q(".1"), n, Q(".384665")) for n in (1, 2)]
        self.assertGreater(old[0], Q("2.4"))
        self.assertLessEqual(old[1], Q("2.4"))
        for changes, n in [
            (dict(phase="affine", tolerance="2.1"), 1),
            (dict(tolerance="2.39162219859999999999"), 2),
            (dict(length="24", allowance="0", tolerance="8"), 1),
            (dict(length="1", tolerance="3/20"), 2),
            (dict(curvature="0", tolerance="0.1"), 1),
        ]:
            self.assertEqual(budget.plan(**example(**changes))["least_sufficient"]["panels"], n)
        self.assertEqual(budget.plan(**example(length="1", tolerance="3/20",
                         allowance="0.2", panels="2"))["search"], "no_count_by_bound")

    def test_cap(self):
        for n in (10**12, 10**12+1):
            result = budget.plan(**example(length="1", allowance="0", tolerance=f"1/{8*n*n}"))
            if n == 10**12:
                self.assertEqual(result["least_sufficient"]["panels"], n)
            else:
                self.assertEqual(result["search"], "beyond_limit")
                self.assertIsNone(result["least_sufficient"])

    def test_admission(self):
        for change in (dict(phase="positive"), dict(length=1.5), dict(panels=True),
                       dict(omega="0"), dict(curvature="-1"), dict(floor="0"),
                       dict(length="0"), dict(allowance="-1"), dict(tolerance="-1"),
                       dict(omega="NaN"), dict(omega="1e99"), dict(omega="2/0"),
                       dict(panels="1000000000001"), dict(tolerance="1"*41)):
            with self.assertRaises(ValueError):
                budget.plan(**example(**change))

    def test_requested_count_and_inclusive_threshold(self):
        for count in (1, 2):
            p = subprocess.run(
                [sys.executable, "-IBS", str(HERE / "budget.py"), "phase=affine", "length=2",
                 "omega=-2", "floor=1", "curvature=1", "allowance=0", "tolerance=1/8", f"panels={count}"],
                capture_output=True, text=True, timeout=10, check=True,
            )
            result = json.loads(p.stdout)
            self.assertEqual(result["search"], "found")
            first = result["least_sufficient"]
            self.assertEqual((first["panels"], first["status"], first["total"]), (2, "sufficient", "1/8"))
            current = result["requested"]
            self.assertEqual(current["panels"], count)
            if count == 2:
                self.assertEqual(current, first)
            else:
                self.assertEqual((current["status"], current["total"]), ("inconclusive", "181153/500000"))

    def test_cli(self):
        args = [f"{k}={v}" for k, v in example().items()]
        for values, reason in [(args, ""), (args[:-1], "missing"), (args + ["panels=2"], "duplicate"),
                               (args + ["count=1"], "unknown"), (args[:-1] + ["panels=1.5"], "integer")]:
            p = subprocess.run([sys.executable, "-IBS", str(HERE / "budget.py"), *values],
                               capture_output=True, text=True, timeout=10)
            self.assertEqual(p.returncode, 2 if reason else 0)
            if reason:
                self.assertIn(reason, p.stderr)
                self.assertEqual(p.stdout, "")
            else:
                self.assertEqual(json.loads(p.stdout), budget.plan(**example()))


if __name__ == "__main__":
    unittest.main()
