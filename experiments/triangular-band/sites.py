# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Bound normalized triangular lattice amplitudes or the whole-lattice peak."""

import argparse
from fractions import Fraction
import json
import re

from flint import acb, arb, ctx


SCALE = 10**18
LENGTHS = sorted(3**a * 5**b for a in range(10) for b in range(7) if 3**a * 5**b <= 32768)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rational(value):
    if type(value) is str:
        require(len(value) <= 64 and re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", value),
                "use an integer or a fraction")
    else:
        require(type(value) in (int, Fraction), "exact rational required")
    value = Fraction(value)
    require(abs(value) <= 10**6 and value.denominator <= 10**30, "input size")
    return value


def interval(x):
    """Outward integer endpoints in units 1/SCALE."""
    y = x * SCALE
    if not y.is_finite():
        raise ArithmeticError("nonfinite enclosure")
    lo = int(y.lower().floor().unique_fmpz())
    hi = int(y.upper().ceil().unique_fmpz())
    if not 0 <= hi - lo < 10**6:
        raise ArithmeticError("width unresolved")
    return [lo, hi]


def widen(z, error):
    pad = arb(0, 1) * error
    return z + acb(pad, pad)


def samples(x, n):
    return [acb(0, x * (arb(2 * k) / n).cos_pi()).exp() for k in range(n)]


def polynomial(x, cap):
    """Retain every signed mode -Q,...,Q of an odd inverse transform."""
    s = arb(1) / 2
    for n in LENGTHS:
        if n > cap:
            break
        q = n // 2
        tail = 2 * (abs(x) * s.sinh() - s * (q + 1)).exp() / (1 - (-s).exp())
        if tail * 10**21 < 1:
            return acb.dft(samples(x, n), inverse=True), 2 * tail
    raise ArithmeticError("one-dimensional grid cap")


def selected(t, alpha, sites, cap):
    axis, e = polynomial(t, cap)
    diag, f = polynomial(t * alpha, cap)
    a, b = len(axis) // 2, len(diag) // 2
    error = (2 * e + e * e) * (1 + f) + f
    rows = []
    for l, r in sites:
        lo, hi = max(-b, l - a, r - a), min(b, l + a, r + a)
        z = sum((diag[k] * axis[l - k] * axis[r - k] for k in range(lo, hi + 1)), acb(0))
        z = widen(z, error)
        rows.append(dict(site=[l, r], real=interval(z.real), imag=interval(z.imag),
                         magnitude=interval(abs(z))))
    return dict(grids=[len(axis), len(diag)], rows=rows)


def square_plan(t, alpha, cap):
    s = arb(1) / 2
    edge = abs(t) * (1 + abs(alpha)) * s.sinh()
    n = 2
    while n <= cap:
        outside = (edge - s * (n // 2)).exp()
        error = 4 * outside / (1 - (-s * n).exp())
        if error * 10**21 < 1:
            return n, error, outside
        n *= 2
    raise ArithmeticError("square grid cap")


def global_peak(t, alpha, cap):
    n, error, outside = square_plan(t, alpha, cap)
    axis, diag = samples(t, n), samples(t * alpha, n)
    rows = [acb.dft([x * y * diag[(i + j) % n] for j, y in enumerate(axis)], inverse=True)
            for i, x in enumerate(axis)]
    best = [0, 0]
    possible = []
    for j in range(1 - n // 2, n // 2):
        column = acb.dft([row[j] for row in rows], inverse=True)
        for i in range(1 - n // 2, n // 2):
            z = abs(widen(column[i], error))
            lo, hi = interval(z)
            best = [max(best[0], lo), max(best[1], hi)]
            possible.append((i, j, hi))
    exterior = interval(outside)[1]
    if best[0] <= exterior:
        raise ArithmeticError("exterior unresolved")
    candidates = sorted([i, j] for i, j, hi in possible if hi >= best[0])
    return dict(grid=n, peak=best, candidates=candidates, exterior_upper=exterior)


def enclose(time, shift, sites=None, *, center=0, cap=None):
    """alpha = shift + center/(2 sqrt(2)). Omit sites for the global peak."""
    time, shift = rational(time), rational(shift)
    require(type(center) is int and center in (-1, 0, 1), "center")
    limit = 512 if sites is None else 32768
    if cap is None:
        cap = limit
    require(type(cap) is int and 0 <= cap <= limit, "cap")
    if sites is not None:
        require(type(sites) in (tuple, list) and 1 <= len(sites) <= 256, "site count")
        for pair in sites:
            require(type(pair) in (tuple, list) and len(pair) == 2 and
                    all(type(x) is int and abs(x) <= 10**8 for x in pair), "site")
    with ctx.workprec(176):
        t = arb(str(time))
        alpha = arb(str(shift)) + center / arb(8).sqrt()
        result = (global_peak(t, alpha, cap) if sites is None else
                  selected(t, alpha, sites, cap))
    return dict(time=str(time), shift=str(shift), center=center, scale=SCALE, **result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", required=True, help="integer or fraction")
    parser.add_argument("--shift", required=True, help="rational offset from center")
    parser.add_argument("--center", type=int, default=0, help="multiple of 1/sqrt(8)")
    parser.add_argument("--cap", type=int, help="maximum grid length per transform")
    parser.add_argument("--site", type=int, nargs=2, action="append", help="repeat for more sites")
    args = parser.parse_args()
    try:
        print(json.dumps(enclose(args.time, args.shift, args.site, center=args.center, cap=args.cap)))
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))
