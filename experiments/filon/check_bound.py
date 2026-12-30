# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Exact finite part of the argument in BOUND.md. No math library trigonometry."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budget import AFFINE, MONOTONE

SCALE = 10**22
DEGREE = 52
FACT = factorial(DEGREE)
MARGIN = Q(1, 10**17)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


@lru_cache(maxsize=16384)
def sincos(x):
    """Integer Taylor sum with denominator 52! times the 52nd power of x's denominator."""
    require(abs(x) <= 7, "Taylor range")
    p, q = x.as_integer_ratio()
    denom = FACT * q**DEGREE
    term = denom
    values = [0, 0]
    for j in range(DEGREE + 1):
        values[j % 2] += -term if j % 4 >= 2 else term
        if j != DEGREE:
            term = term * p // ((j+1) * q)
    return tuple(Q(v*SCALE // denom, SCALE) for v in reversed(values))


def local_checks():
    require(Q(7**53, factorial(53)) < Q(1, SCALE), "Taylor tail")
    require(AFFINE == Q(".362306") and MONOTONE == Q(".3819370331"), "planner constants")
    x = Q("2.33112")
    s, c = sincos(x/2)
    require(c > MARGIN and x*c - s > MARGIN and x/(1+x*x) < AFFINE, "affine rounding")
    s, c = sincos(Q(2))
    require(2-s > Q("1.08")+MARGIN and 1-c < Q("1.5")-MARGIN, "short interval")
    for gap, target in [(".473", ".66"), (".41", ".54")]:
        require(256*Q(gap)**3 < 63*Q(target)**2, "cubic maximum")
    c, z, u = map(Q, ("4.143683145", "1.403725030", ".458120196"))
    a = c - z
    g, v = c - sincos(c)[0], z - sincos(z)[0]
    projection = u*((1-u)*g-v)/a
    require(0 < z < c and 0 < u < 1 and a/u > c, "cutoff placement")
    require(projection-MARGIN > Q(".3819370330")+Q("1e-12"), "lower witness")
    # Smooth, positive but nonmonotone speed. See README.md for the lost hypothesis.
    require(23 * 9 > 384 * MONOTONE, "speed counterexample")


def cover(bound):
    """Bisect the longer dimension. The stack covers [2,7] times [2/5,4]."""
    todo = [(Q(2), Q(7), Q("0.4"), Q(4), 0)]
    proved = outside = depth = 0
    area = Q(0)
    while todo:
        left, right, bottom, top, level = todo.pop()
        require(level < 80 and proved + outside < 50000, "subdivision limit")
        depth = max(level, depth)
        c, a = (left+right)/2, (bottom+top)/2
        h, k = right-c, top-a
        if bottom > right:
            outside += 1
        else:
            s, u = sincos(c)
            t, v = sincos(c-a)
            g, diff = c-s, a-s+t
            value = 4*bound*a*g - diff**2
            dc = 4*bound*a*(1-u) - 2*diff*(v-u)
            da = 4*bound*g - 2*diff*(1-v)
            if value <= abs(dc)*h + abs(da)*k + 20*(h+k)**2 + MARGIN:
                if h >= k:
                    todo.extend((l, r, bottom, top, level+1) for l, r in ((left, c), (c, right)))
                else:
                    todo.extend((left, right, b, t, level+1) for b, t in ((bottom, a), (a, top)))
                continue
            proved += 1
        area += 4*h*k
    require(area == 18, "rectangle area")
    print(f"Positive on {proved} boxes, {outside} outside, area {area}, maximum depth {depth}")


if __name__ == "__main__":
    local_checks()
    cover(MONOTONE)
