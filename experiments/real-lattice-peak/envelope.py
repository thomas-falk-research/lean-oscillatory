# SPDX-License-Identifier: Apache-2.0
"""All-frequency sufficient thresholds in dimensionless t. Uses exact fractions."""
from fractions import Fraction as Q
from math import isqrt

from certify import A, WIDTH
from spectrum import PI_LO


def thresholds(epsilon):
    if not isinstance(epsilon, (int, Q)) or not 0 < epsilon < 1:
        raise ValueError("amplitude limit must be rational and strictly between zero and one")
    old = 4*(1+Q(isqrt(7*10**60)+1, 10**30))/(3*PI_LO)

    def first(start, ok):
        lo, hi = start-1, start
        while not ok(hi):
            hi *= 2
        while hi-lo > 1:
            mid = (lo+hi)//2
            if ok(mid):
                hi = mid
            else:
                lo = mid
        return hi

    def constant(c):
        return first(1, lambda t: c**3 <= t*epsilon**3)

    def long_time(t):
        rhs = epsilon-Q(59, 100*t)
        return rhs > 0 and Q(675, 1000)**3 <= t*rhs**3

    return constant(old), constant(A+WIDTH), first(64, long_time)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("epsilon", type=Q, help="amplitude as a fraction of the unmodulated peak")
    args = parser.parse_args()
    try:
        old, uniform, late = thresholds(args.epsilon)
    except ValueError as exc:
        parser.error(str(exc))
    print("Sufficient integer thresholds for the ideal normalized amplitude at every real frequency")
    print(f"T0E' {old}   global peak {uniform}   long-time {late}   combined {min(uniform, late)}")
