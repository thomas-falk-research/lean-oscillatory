# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Integer boundaries, signs, analytic caps and independent numerical references."""

from fractions import Fraction as Q
import math
from pathlib import Path
import sys
import unittest

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
import flat


class TestFront(unittest.TestCase):
    def test_orders(self):
        for m in range(1, 9):
            c = flat.harmonics([0]*(m-1)+[1])
            for i in range(m+1):
                moment = sum(k**(2*i+1)*v for k, v in enumerate(c, 1))
                if i < m:
                    self.assertEqual(moment, int(i == 0))
                else:
                    self.assertEqual(moment, (-1)**(m+1)*math.factorial(m)**2)

    def test_edges(self):
        for m in range(1, 9):
            for lead, extra in ((1, 0), (Q(1001, 1000), 1)):
                for flag in (True, False):
                    a = [0]*(m-1)+[lead]
                    out = flat.enclose(a, 1, compact=flag)
                    k = (51 if flag else 76)*m + extra
                    self.assertEqual(out["grid"], k)
                    self.assertEqual(out["samples"], k//2+1)
                    self.assertEqual(out["amplitude"],
                                     flat.enclose([-v for v in a], -1, compact=flag)["amplitude"])

    def test_detuning(self):
        for m in range(2, 9):
            top = 4**(2*m+1)
            a = [-4]+[0]*(m-2)+[top]
            for n in (top, top-4, top-8):
                out = flat.enclose(a, n)
                self.assertLess(out["samples"], out["grid"]//2+1)
                wide = flat.enclose(a, n, compact=False)
                lower, upper = out["amplitude"]
                self.assertLessEqual(max(lower, wide["amplitude"][0]),
                                     min(upper, wide["amplitude"][1]))
            with self.assertRaisesRegex(ValueError, "order outside"):
                flat.enclose(a, top+1)
            a[0] = Q(-4)-Q(1, 10**24)
            with self.assertRaisesRegex(ValueError, "detuning outside"):
                flat.enclose(a, top-4)
            a[0] += Q(2, 10**24)
            flat.enclose(a, top-4)

    def test_combined(self):
        flat.enclose([-2, 32, 4**7], 4**7+30)
        with self.assertRaisesRegex(flat.Budget, "detuning"):
            flat.enclose([-2, 33, 4**7], 4**7+31)

    def test_nondyadic_equality(self):
        # Both detunings spend exactly half of the total at R = 4/3.
        # The lower dyadic approximation cannot certify equality.
        r = Q(4, 3)
        a = [r**3/32, r**5/32, r**7]
        with self.assertRaisesRegex(flat.Budget, "detuning window unconfirmed"):
            flat.enclose(a, 8)
        a[0] -= Q(1, 10**12)
        flat.enclose(a, 8)

    def test_bessel(self):
        with ctx.workprec(2048):  # J_1000(1000) is unresolved at 256 bits here.
            for n in (0, 1, 2, 40, 1000):
                a = max(n, 1)
                lo, hi = flat.enclose([a], n)["amplitude"]
                ref = arb(a).bessel_j(n)*10**18
                self.assertTrue(lo < ref and ref < hi)

    def test_midpoint(self):
        # A separate real grid. An order-100 Taylor polynomial in the
        # harmonics has frequencies through 100*m before modulation.
        with ctx.workprec(256):
            for m in range(1, 9):
                a = [0]*(m-1)+[8]
                # Recover the sine coefficients by Laurent multiplication.
                d = {0: 1}
                for j in range(1, m+1):
                    d = {k: 2*d.get(k, 0) - d.get(k-1, 0) - d.get(k+1, 0)
                         for k in range(-j, j+1)}
                c = [Q(-16*d[k], k*d[0]) for k in range(1, m+1)]
                self.assertEqual(c, flat.harmonics(a))
                size = sum(map(abs, c))
                # Select L so both real Taylor tails together cost < 1e-18.
                length = 101
                while 2*size**length * 10**18 >= math.factorial(length):
                    length += 1
                grid = (length-1)*m + 9
                total = arb(0)
                for j in range(grid):
                    x = arb(2*j+1)/grid
                    phase = 8*arb.pi()*x
                    for k, v in enumerate(c, 1):
                        phase -= arb(str(v))*(k*x).sin_pi()
                    total += phase.cos()
                ref = total/grid*10**18 + arb(0, 1)
                lo, hi = flat.enclose(a, 8)["amplitude"]
                self.assertTrue(lo < ref and ref < hi)

    def test_detuned_real_grid(self):
        # h_r = -i*c_r/(2t). This comparison also exercises negative time.
        sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"ring-lab"))
        import ring

        for sign in (-1, 1):
            t = sign*2048
            for m in (3, 5, 8):
                a = [-sign*Q(1, 16)]+[0]*(m-2)+[t]
                hops = [(0, -c/(2*t)) for c in flat.harmonics(a)]
                ref = ring.enclose(t, t, hops, digits=15)
                lo, hi = flat.enclose(a, t)["amplitude"]
                scale = Q(ref["unit"])*10**18
                self.assertTrue(lo <= ref["real"][0]*scale <= ref["real"][1]*scale <= hi)
                self.assertTrue(ref["imag"][0] <= 0 <= ref["imag"][1])

    def test_reject(self):
        out = flat.enclose([0, 0, 8192], 8192)
        with self.assertRaisesRegex(flat.Budget, "need 153"):
            flat.enclose([0, 0, 8192], 8192, cap=152)
        self.assertEqual(out, flat.enclose([0, 0, 8192], 8192, cap=153))
        for a, n, why in (([], 1, "one to eight"), ([0]*9, 0, "one to eight"),
                          ([0], 0, "leading"), ([1.0], 1, "exact"), ([True], 1, "exact"),
                          (["1/0"], 0, "zero denominator"), ([1], 0.1, "integer"),
                          ([1], True, "integer"), (["nan"], 1, "integer"),
                          ([10**12+1], 1, "coefficient range"),
                          ([Q(1, 10**25), 3], 3, "coefficient range")):
            with self.assertRaisesRegex(ValueError, why):
                flat.enclose(a, n)
        for option in (dict(cap=True), dict(cap=-1), dict(compact=0)):
            with self.assertRaisesRegex(ValueError, "option"):
                flat.enclose([1], 1, **option)


if __name__ == "__main__":
    unittest.main()
