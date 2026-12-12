# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Comparison against independent lattice walks, discrete grids and symmetries."""

from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt, sqrt
import unittest

from flint import acb

from probe import direct, line, weights
from sites import SCALE, enclose


def walk():
    """Taylor polynomial for t=8 and alpha=-1/3, common denominator 3^89 89!."""
    # P_k = (3t Phi)^k. Accumulate k! 3^k times the partial exponential.
    power = {(0, 0): 1}
    sums = {}
    denominator = 1
    for k in range(90):
        if k:
            shifted = {}
            for (x, y), v in power.items():
                for a, b, w in ((1, 0, 12), (0, 1, 12), (1, 1, -4)):
                    for sign in (-1, 1):
                        p = x + a * sign, y + b * sign
                        shifted[p] = shifted.get(p, 0) + v * w
            power = shifted
            denominator *= 3 * k
            for z in sums.values():
                z[0] *= 3 * k
                z[1] *= 3 * k
        for (x, y), v in power.items():
            sums.setdefault((-x, -y), [0, 0])[k % 2] += (-1)**(k // 2) * v
    # Integral remainder for a purely imaginary exponent, uniform on real angles.
    if 56**90 * SCALE >= factorial(90) * 3**90:
        raise ArithmeticError("Taylor remainder")
    return sums, denominator


def intersects(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


class TestSites(unittest.TestCase):
    def test_integer_walk(self):
        coeff, den = walk()
        floors = {p: isqrt((x*x + y*y) * SCALE**2) // den for p, (x, y) in coeff.items()}
        top = max(floors.values())
        self.assertGreater(top - 1, 1)  # includes the entire unvisited exterior
        contenders = sorted(list(p) for p, v in floors.items() if v + 2 >= top - 1)
        result = enclose(8, "-1/3")
        self.assertEqual(contenders, [[-4, 4], [4, -4]])
        self.assertEqual(result["candidates"], contenders)
        self.assertTrue(intersects(result["peak"], [top - 1, top + 2]))
        rows = enclose(8, "-1/3", contenders + [[1, 0], [1, 1], [1, -1], [0, 0]])["rows"]
        for row in rows:
            for field, value in zip(("real", "imag"), coeff[tuple(row["site"])], strict=True):
                floor = value * SCALE // den
                self.assertTrue(intersects(row[field], [floor - 1, floor + 2]))

    def test_global(self):
        for t, center, shift in [(t, 1, 0) for t in (0, 1, 8, 64)] + [(8, 0, Q(-1, 3))]:
            answer = enclose(t, shift, center=center)
            self.assertLess(answer["exterior_upper"], answer["peak"][0])
            self.assertTrue(answer["candidates"])
            if t == 64:
                self.assertEqual(answer["candidates"], [[-43, 43], [43, -43]])
            rows = enclose(t, shift, answer["candidates"], center=center)["rows"]
            grid = direct(t, center / sqrt(8) + float(shift), max(64, 16 * t))
            self.assertAlmostEqual(float(abs(grid).max()), answer["peak"][0] / SCALE, delta=1e-10)
            for row in rows:
                self.assertTrue(intersects(row["magnitude"], answer["peak"]))
                l, r = row["site"]
                z = grid[l, r]
                self.assertLess(abs(complex(row["real"][0], row["imag"][0]) / SCALE - z), 1e-10)

    def test_rounding_ties(self):
        # The true maximum can be unique even if several rounded intervals touch.
        for time, corners in (("1434695650819562881/1000000000000000000", False),
                              ("358673912704890721/250000000000000000", True)):
            sites = list(product((-1, 0, 1), repeat=2))
            expected = [list(p) for p in sites if corners or 0 in p]
            answer = enclose(time, 0)
            rows = enclose(time, 0, sites)["rows"]
            self.assertEqual(expected, [r["site"] for r in rows
                                        if r["magnitude"][1] >= answer["peak"][0]])
            self.assertEqual(answer["candidates"], expected)

    def test_conventions(self):
        impulse = acb.dft([1, -1j, -1, 1j], inverse=True)
        self.assertEqual(impulse, [0, 1, 0, 0])
        pairs = [(1, 0), (1, 1), (1, -1)]
        forward = enclose("1/64", "1/3", pairs)["rows"]
        backward = enclose("-1/64", "1/3", pairs)["rows"]
        reflected = enclose("1/64", "-1/3", pairs)["rows"]
        t = Q(1, 64)
        radius = (7 * t / 3)**3 / 6
        expected = [(-t*t/12, t/2), (-t*t/4, t/6), (-t*t/4, 0)]
        for a, b, c, z in zip(forward, backward, reflected, expected, strict=True):
            for field, component in zip(("real", "imag"), z, strict=True):
                self.assertTrue(intersects(a[field], [(component-radius)*SCALE,
                                                       (component+radius)*SCALE]))
                signs = 1 if field == "real" else -1
                self.assertTrue(intersects(a[field], sorted(signs * x for x in b[field])))
                self.assertTrue(intersects(a[field], sorted(signs * (-1)**sum(a["site"]) * x
                                                             for x in c[field])))

    def test_detunings(self):
        for t, s, sign in product((512, 4096), (-1, 1), (-1, 1)):
            shift = Q(sign, 8 if t == 512 else 16)
            alpha = s / sqrt(8) + float(shift)
            m = round(t * sqrt(1 - 4 * alpha**2))
            self.assertEqual(m, {512: (455, 148), 4096: (3331, 2272)}[t][s == sign])
            self.check_line(t, s, shift, m, [-2, -1, 0, 1, 2])
        for sign in (-1, 1):
            self.check_line(2048, 0, Q(sign, 3), 1526, [-3, 0, 3])

    def check_line(self, t, s, shift, m, offsets):
        rows = enclose(t, shift, [(m + j, -m + j) for j in offsets], center=s)["rows"]
        alpha = s / sqrt(8) + float(shift)
        for j, row, mirror in zip(offsets, rows, reversed(rows), strict=True):
            approx = line(t, alpha, m, j, 16 * t)
            z = complex(row["real"][0], row["imag"][0]) / SCALE
            self.assertLess(abs(z - approx), 1e-10)
            for field in ("real", "imag"):
                self.assertTrue(intersects(row[field], mirror[field]))
        if t == 4096 and m == 2272:
            self.assertGreater(rows[2]["magnitude"][0], 0)
            self.assertGreater(100 * rows[4]["magnitude"][0], 134 * rows[2]["magnitude"][1])

    def test_tail_and_caps(self):
        for row in enclose(0, 1, [(256, 0), (0, 0)])["rows"]:
            expected = 0 if row["site"][0] else SCALE
            self.assertTrue(intersects(row["magnitude"], [expected, expected]))
        with self.assertRaisesRegex(ArithmeticError, "square grid cap"):
            enclose(8, "-1/3", cap=16)
        with self.assertRaisesRegex(ArithmeticError, "one-dimensional grid cap"):
            enclose(-160, 1, [(0, 0)], cap=161)
        with self.assertRaisesRegex(ArithmeticError, "square grid cap"):
            enclose(4096, 0)
        for args in [(True, 1), (1.0, 0), (1, "1e2"), (1, 0, []), (1, 0, [(3, False)]),
                     (1, 0, [(3, 1.1)]), (1, 0, [[1]]), (1, 0, [(0, 0)] * 257)]:
            with self.assertRaises(ValueError):
                enclose(*args)
        for kwargs in ({"center": True}, {"center": 2}, {"cap": 513}, {"cap": -1}):
            with self.assertRaises(ValueError):
                enclose(8, 0, **kwargs)

    def test_window(self):
        for n in range(1, 33):
            w = weights(n)
            self.assertEqual(len(w), 4 * n - 3)
            self.assertAlmostEqual(sum(w), 1)
            self.assertTrue(min(w) > 0)
            self.assertLessEqual(max(w), 1 / n)
            self.assertAlmostEqual(max(w), (2*n*n + 1) / (3*n**3))


if __name__ == "__main__":
    unittest.main()
