# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Check the small-time part of the Hadamard walk bounds by exact arithmetic."""

from argparse import ArgumentParser
from fractions import Fraction


def column(left, right):
    """Multiply by sqrt(2) times the coin and move left and right."""
    return ([a + b for a, b in zip(left, right, strict=True)] + [0],
            [0] + [a - b for a, b in zip(left, right, strict=True)])


def kernel(previous, row):
    """H(t+1) on -t, -t+2, ..., t from two consecutive scaled rows."""
    return [l - r + 2 * p for l, r, p in
            zip(row + [0], [0] + row, [0] + previous + [0], strict=True)]


def check(limit=4095):
    if type(limit) is not int or not 1 <= limit <= 4096:
        raise ValueError("use an integer time limit from 1 through 4096")
    first, second = ([1], [0]), ([0], [1])
    previous, row = [], [1]
    peaks = [(Fraction(0), 0), (Fraction(0), 0)]
    for t in range(1, limit + 1):
        first, second = column(*first), column(*second)
        a, c = first
        b, d = second
        if b != row + [0] or c != [0] + row:
            raise ArithmeticError(f"off-diagonal mismatch at {t}")
        if any(j * l != (t - j) * r
               for j, (l, r) in enumerate(zip(a, d, strict=True))):
            raise ArithmeticError(f"diagonal mismatch at {t}")
        for i, (values, power) in enumerate(((row, t-1), (a+b+c+d, t))):
            # Sixth power of t^(1/3) times the largest absolute amplitude.
            scaled = Fraction(t*t * max(map(abs, values))**6, 1 << (3*power))
            if i == 0 and not (scaled == 1 if t == 1 else scaled < 1):
                raise ArithmeticError(f"scalar check failed at {t}")
            if i == 1 and 1000**6 * scaled >= 1623**6:
                raise ArithmeticError(f"entry check failed at {t}")
            if scaled > peaks[i][0]:
                peaks[i] = scaled, t
        previous, row = row, kernel(previous, row)
    return peaks


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=4095)
    args = parser.parse_args()
    peaks = check(args.through)
    print(f"Exact checks passed through t={args.through}. Approximate scaled maxima")
    for label, (sixth, t) in zip(("scalar", "entry"), peaks, strict=True):
        print(f"{label} {float(sixth)**(1/6):.9f} at t={t}")
