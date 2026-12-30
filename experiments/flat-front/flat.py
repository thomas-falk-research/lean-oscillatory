# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""A real Fourier coefficient near an odd-order front. Absolute width 1e-12."""

from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from math import comb
import re
import sys

from flint import arb, ctx


class Budget(ArithmeticError):
    """No conclusion with this quadrature budget."""


def parse(value):
    if type(value) is str:
        if len(value) > 64 or not re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+|\.[0-9]+)?", value):
            raise ValueError("use an integer, fraction or decimal with leading digit")
    elif type(value) not in (int, Q):
        raise ValueError("exact coefficients required")
    try:
        x = Q(value)
    except ZeroDivisionError as exc:
        raise ValueError("zero denominator") from exc
    if abs(x) > 10**12 or x.denominator > 10**24:
        raise ValueError("coefficient range")
    return x


def ceiling_root(x, p):
    """Smallest nonnegative integer k with k**p >= x, for x positive."""
    lo, hi = 0, 1
    while hi**p < x:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**p < x:
            lo = mid
        else:
            hi = mid
    return hi


def harmonics(coeffs):
    """Sine amplitudes in increasing harmonic order."""
    return [sum(Q(2*(-1)**(r+1)*comb(2*j, j-r), r*comb(2*j, j))*a
                for j, a in enumerate(coeffs, 1) if j >= r)
            for r in range(1, len(coeffs)+1)]


def in_budget(coeffs, n):
    m = len(coeffs)
    p = 2*m+1
    a = coeffs[-1]
    if abs(n-sum(coeffs))**p > a:
        raise ValueError("order outside window")
    terms = [(2*j+1, 16*abs(v)) for j, v in enumerate(coeffs[:-1], 1) if v]
    if len(terms) == 1:
        k, x = terms[0]
        if x**p > a**k:
            raise ValueError("detuning outside window")
    elif terms:
        # A lower bound on R suffices. Equality is recognized when R lies on this dyadic grid.
        scale = 2**128
        top = ceiling_root(a*scale**p, p)
        low = Q(top if top**p == a*scale**p else top-1, scale)
        if sum(x/low**k for k, x in terms) > 1:
            raise Budget("detuning window unconfirmed")


def plan(a, m, compact):
    p = 2*m+1
    speed, cutoff = (51, 66) if compact else (76, 160)
    grid = ceiling_root(a*(speed*m)**p, p)
    threshold = cutoff*m*comb(2*m, m)
    # Strictly inside the cutoff. Exponentiate before rounding so equality
    # at an omitted node or integral grid size does not cost another sample.
    power = 2*m*p
    stop = ceiling_root(Q(grid, 4)**power*threshold**p/a**(2*m), power)
    samples = min(grid//2+1, stop)
    bound = ceiling_root(Q(speed*m+1, 4)**(2*m)*threshold, 2*m)
    if samples > bound:
        raise ArithmeticError("count inequality failed")
    return grid, samples, bound


def evaluate(a, n, grid, samples, compact):
    m = len(a)
    scale = arb(str(a[-1])).root(2*m+1)
    shift = (2/(3*m*scale)) if compact else (1/(2*m*scale))
    terms = []
    for r, v in enumerate(harmonics(a), 1):
        if v:
            c = arb(str(v))
            terms.append((r, c*(r*shift).cosh(), c*(r*shift).sinh()))
    total = arb(0)
    for j in range(samples):
        x = arb(2*j)/grid
        amplitude = -n*shift
        phase = n*arb.pi()*x
        for r, even, odd in terms:
            sn, cs = (r*x).sin_cos_pi()
            phase -= even*sn
            amplitude += odd*cs
        weight = 1 if j == 0 or 2*j == grid else 2
        total += weight*amplitude.exp()*phase.cos()
    return total/grid


def enclose(coeffs, n, *, cap=1000, compact=True):
    """Return inclusive decimal endpoints in units of 1e-18."""
    if type(coeffs) not in (tuple, list) or not 1 <= len(coeffs) <= 8:
        raise ValueError("use one to eight coefficients")
    if type(n) is not int or abs(n) > 2*10**12:
        raise ValueError("integer order range")
    if type(compact) is not bool or type(cap) is not int or not 0 <= cap <= 10**6:
        raise ValueError("grid option or cap")
    a = [parse(v) for v in coeffs]
    if abs(a[-1]) < 1:
        raise ValueError("leading magnitude below one")
    original, site = list(map(str, a)), n
    if a[-1] < 0:
        a, n = [-v for v in a], -n
    in_budget(a, n)
    grid, samples, limit = plan(a[-1], len(a), compact)
    if samples > cap:
        raise Budget(f"need {samples} paired samples, cap {cap}")
    with ctx.workprec(256):
        total = evaluate(a, n, grid, samples, compact)
        if not total.is_finite():
            raise Budget("nonfinite quadrature")
        # Use an exactly integral error allowance in the output unit.
        scaled = total*10**18
        lo = int(scaled.lower().floor().unique_fmpz()) - 40000
        hi = int(scaled.upper().ceil().unique_fmpz()) + 40000
        if not 0 <= hi-lo <= 10**6:
            raise Budget("unresolved component width")
    return dict(coefficients=original, site=site, compact=compact, grid=grid,
                samples=samples, limit=limit, unit="1/1000000000000000000",
                amplitude=[lo, hi])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cap", type=int, default=1000)
    parser.add_argument("--wide", action="store_true", help="compare the wider truncation rule")
    parser.add_argument("site", type=int)
    parser.add_argument("coefficients", nargs="+")
    args = parser.parse_args()
    try:
        print(json.dumps(enclose(args.coefficients, args.site, cap=args.cap, compact=not args.wide)))
    except (ValueError, Budget) as exc:
        print(str(exc), file=sys.stderr)
        return 3 if isinstance(exc, Budget) else 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
