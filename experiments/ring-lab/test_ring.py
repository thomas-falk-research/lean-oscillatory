# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Independent line convolution and signed alias checks."""

from fractions import Fraction as Q
import math
import random
import unittest

from flint import arb, ctx

import ring


def taylor(t, n, hops, diagonal, degree=64):
    if type(n) is not int or any(
        type(v) not in (int, Q) for v in (t, diagonal, *(z for hop in hops for z in hop))
    ):
        raise ValueError("exact Taylor inputs required")
    t = Q(t)
    # Gaussian integers with denominator d. Expand the convolution on the
    # infinite line, growing the support at every step. No cyclic folding.
    d = math.lcm(diagonal.denominator, *(x.denominator for pair in hops for x in pair))
    h = {0: (int(d * diagonal), 0)}
    for j, (a, b) in enumerate(hops, 1):
        h[j] = int(d * a), int(d * b)
        h[-j] = int(d * a), -int(d * b)
    column = {0: (1, 0)}
    factor = Q(1)
    re, im = Q(int(n == 0)), Q(0)
    for k in range(1, degree + 1):
        out = {}
        for i, (a, b) in column.items():
            for j, (c, e) in h.items():
                x, y = out.get(i + j, (0, 0))
                # Multiply by iH.
                out[i + j] = x - a * e - b * c, y + a * c - b * e
        column = out
        factor *= t / (k * d)
        x, y = column.get(n, (0, 0))
        re += x * factor
        im += y * factor
    mass = Q(sum(abs(a) + abs(b) for a, b in h.values()), d)
    tail = (abs(t) * mass) ** (degree + 1) / math.factorial(degree + 1)
    return re, im, tail


class RingTest(unittest.TestCase):
    def compare(self, t, n, hops, diagonal=Q(0), digits=12):
        actual = ring.enclose(t, n, hops, diagonal=diagonal, digits=digits)
        x, y, e = taylor(t, n, hops, diagonal)
        self.assertLess(e, Q(1, 10 ** (digits + 3)))
        for key, v in (("real", x), ("imag", y)):
            a, b = (j * Q(actual["unit"]) for j in actual[key])
            self.assertLessEqual(b - a, Q(1, 10**digits))
            self.assertLessEqual(a, v + e)
            self.assertGreaterEqual(b, v - e)
        return actual

    def test_signed(self):
        for t in (0, -1, 1):
            for n in (-2, -1, 0, 1, 2):
                self.compare(Q(t), n, [(1, -Q(1, 2))], -Q(1, 3))
        self.compare(Q(1), 0, [], Q(-1, 3))
        self.compare(Q(-1), 7, [(0, 0), (1, 0)])
        self.compare(Q(1), 0, [(1, 0), (-Q(1, 2), 0)])
        for k in (-1, 1):
            v = self.compare(Q(k, 4), 1, [(1, 0)])
            self.assertTrue(all(k * i > 0 for i in v["imag"]))

    def test_irregular(self):
        rng = random.Random(20261212)
        for _ in range(50):
            hops = [
                tuple(Q(rng.randrange(-3, 4), 8) for j in range(2))
                for i in range(rng.randrange(1, 5))
            ]
            self.compare(
                Q(rng.randrange(-8, 9), 8), rng.randrange(-11, 12), hops, Q(rng.randrange(-2, 3), 7)
            )

    def test_alias_and_exterior(self):
        with ctx.workprec(176):
            # At t=0 a ring reading at n=2K equals the source, not a line sample.
            self.assertTrue(ring.ring(arb(0), 16, arb(0), [], 8).real > arb("0.99"))
        self.assertEqual(ring.enclose(0, 16, [(1, 0)])["real"], [0, 0])
        v = self.compare(Q(1), 100, [(1, 0)])
        self.assertEqual(v["method"], "tail")
        self.assertLess(v["real"][0], 0)
        self.assertGreater(v["real"][1], 0)

    def test_gauge_and_direction(self):
        for n in (-3, -2, 1, 2):
            # w=(−1−i)/sqrt(2). Squaring it takes a real hop to an imaginary hop.
            answer = self.compare(Q(-1), n, [(Q(1, 2), Q(1, 2)), (Q(1, 4), 0)], Q(1, 3))
            self.assertTrue(answer["paired"])
            perturbed = self.compare(Q(-1), n, [(Q(1, 2), Q(1, 2)), (Q(1, 4), Q(1, 10**24))])
            self.assertFalse(perturbed["paired"])
        for j in (1, -1):
            ans = ring.enclose(2000 * j, 1000 * j, [(1, 0), (0, "1/4")], cap=3000)
            self.assertEqual(ans["samples"], 2616)
            self.assertEqual(ans["grid"], 5231)
            with self.assertRaisesRegex(ArithmeticError, "sample cap"):
                ring.enclose(2000 * j, -1000 * j, [(1, 0), (0, "1/4")], cap=3000)

    def test_taylor_exact_inputs(self):
        self.assertTrue(all(type(x) is Q for x in taylor(1, 1, [(1, 0)], 0)))
        self.assertEqual(taylor(1, 1, [(1, 0)], 0), taylor(Q(1), 1, [(1, 0)], 0))
        with self.assertRaises(ValueError):
            taylor(1.0, 1, [(1, 0)], 0)

    def test_reference_input(self):
        import references

        with ctx.workprec(220):
            for t, n in ((1, 1), (200000, 223607)):
                self.assertTrue(references.bessel(t, n).overlaps(references.bessel(arb(t), n)))
            for t, n in ((1.0, 1), (1, 0.5), (arb(0, 1), 1)):
                with self.assertRaises(ArithmeticError):
                    references.bessel(t, n)
            with self.assertRaises(ArithmeticError):
                references.midpoint(1, 0.5)

    def test_caps(self):
        prec = ctx.prec
        with self.assertRaisesRegex(ArithmeticError, "sample cap"):
            ring.enclose(-1, 1, [(1, 0)], cap=1)
        self.assertEqual(ctx.prec, prec)
        for param in (dict(digits=31), dict(cap=-1), dict(diagonal=0.1)):
            with self.assertRaises(ValueError):
                ring.enclose(1, 1, [(1, 0)], **param)
        with self.assertRaises(ValueError):
            ring.enclose(1, 1, [(1, 0, 0)])
        with self.assertRaises(ValueError):
            ring.enclose(1, 1, [(1, 0)] * 9)


if __name__ == "__main__":
    unittest.main()
