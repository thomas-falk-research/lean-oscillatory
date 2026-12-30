# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Small real-grid oracle, sign, width, budget and exact-boundary regressions."""

from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import sys
import unittest

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
import flat
import quintic


class TestQuintic(unittest.TestCase):
    def compare_real(self, a, b, n):
        out = quintic.enclose(a, b, n)
        lo, hi = out["amplitude"]
        self.assertLessEqual(hi-lo, 10**6)
        self.assertGreaterEqual(hi-lo, 260000)
        # Truncate the real exponential at degree m-1. All retained Fourier
        # modes after modulation have magnitude < k, so only the tails cost.
        m = 4*ceil(abs(a)+abs(b))+80
        k = 2*m+abs(n)
        with ctx.workprec(192):
            A, B = arb(str(a)), arb(str(b))
            total = arb(0)
            for j in range(k):
                x = 2*arb.pi()*j/k
                total += (A*x.sin()+B*(2*x).sin()-n*x).cos()
            err = 2*(abs(A)+abs(B))**m/arb.fac_ui(m)
            value = (total/k + arb(0, 1)*err)*10**18
            self.assertTrue(value.rad() < arb("1e-10"))
            self.assertTrue(value > lo and value < hi)
        return out

    def test_signed(self):
        for d in (Q(-2, 25), Q(0), Q(2, 25)):
            b = -4+d
            for n in (23, 24, 25):
                base = self.compare_real(32, b, n)
                self.assertEqual(self.compare_real(-32, -b, -n)["amplitude"], base["amplitude"])
                lo, hi = base["amplitude"]
                expected = [-hi, -lo] if n % 2 else [lo, hi]
                self.assertEqual(self.compare_real(-32, b, n)["amplitude"], expected)
                self.assertEqual(self.compare_real(32, -b, -n)["amplitude"], expected)
        for n in (22, 26):
            self.compare_real(32, -4, n)
        self.compare_real(Q(225, 7), Q(-4), 24)

    def test_ceilings(self):
        self.assertEqual(quintic.plan(32, Q(-98, 25), 24), (22, 57, "1.10"))
        for i, den in enumerate((Q(1, 5), Q(37, 100), Q(9, 20), Q(1, 2))):
            a = den**-5
            for s in (-1, 0, 1):
                x = a+Q(s, 10**6)
                if x < 32:
                    continue
                out = quintic.enclose(x, -x/8, round(3*x/4))
                self.assertEqual(out["samples"], 19+i+(s < 0))
        for delta, k in ((0, 587), (1, 588)):
            a = 20**5+delta
            out = quintic.enclose(a, Q(-a, 8), 2400000)
            self.assertEqual(out["grid"], k)
        self.assertEqual(quintic.enclose(10**12, -125000000000, 750000000000)["samples"], 19)

    def test_budget(self):
        self.assertEqual(quintic.enclose("32", "-4", 24, cap=22)["samples"], 22)
        with self.assertRaisesRegex(flat.Budget, "need 22"):
            quintic.enclose(32, -4, 24, cap=21)
        for args in ((32, -4, 27), (32, -4, 21), (32, "-3.919", 24), (31, -4, 24)):
            with self.assertRaisesRegex(flat.Budget, "outside"):
                quintic.enclose(*args)
        for x in (False, 32.0, "4/0", "1e1000000000", "2"*65, Q(1, 10**25), 10**12+1):
            with self.assertRaises(ValueError):
                quintic.enclose(x, -4, 24)
        with self.assertRaises(ValueError):
            quintic.enclose(32, -4, True)
        with self.assertRaises(ValueError):
            quintic.enclose(32, -4, 24, cap=True)

    def test_other_coordinates(self):
        # The m=2 primitive coordinates in flat.py are a+8b and -6b.
        a, b, n = 131072, -16384, 98304
        lo, hi = quintic.enclose(a, b, n)["amplitude"]
        x, y = flat.enclose([a+8*b, -6*b], n)["amplitude"]
        self.assertTrue(lo <= x <= y <= hi)


if __name__ == "__main__":
    unittest.main()
