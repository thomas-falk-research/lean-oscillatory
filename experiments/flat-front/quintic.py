# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""A two-sine Fourier amplitude at a fifth-order front, width at most 1e-12."""

from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

from flint import ctx, arb

sys.path.insert(0, str(Path(__file__).resolve().parent))
from flat import Budget, ceiling_root, parse

# Maximum h, retained pairs, deeper contour, scaled grid, sampling contour.
# The tier certificate in check_quintic.py checks these exact parameters.
TIERS = (("0.2", 19, "2.73", "29.35", "1.055"),
         ("0.37", 20, "2.84", "28.80", "1.073"),
         ("0.45", 21, "2.88", "28.35", "1.09"),
         ("0.5", 22, "2.90", "28.10", "1.10"))
RADIUS = 130000  # units of 10^-18


def plan(a, b, n):
    """Window and ceilings for normalized, validated int or Fraction a, b and integer n."""
    d = b + Q(a, 8)
    if a < 32 or (100*abs(d))**5 > a**3 or abs(n-Q(3*a, 4)-2*d)**5 > a:
        raise Budget("outside fifth-order window")
    for limit, count, _, tau, shift in TIERS:
        if a*Q(limit)**5 >= 1:
            grid = ceiling_root(a*Q(tau)**5, 5)
            if 2*count >= grid:
                raise Budget("unexpected small grid")
            return count, grid, shift
    raise Budget("no applicable tier")


def evaluate(a, b, n, count, grid, shift):
    """Average of the retained midpoint pairs on a downward shifted contour."""
    A, B = arb(str(a)), arb(str(b))
    s = arb(shift)/A.root(5)
    p, q = A*s.cosh(), B*(2*s).cosh()
    u, v = A*s.sinh(), B*(2*s).sinh()
    total = arb(0)
    for j in range(count):
        f = arb(2*j+1)/grid
        si, co = f.sin_cos_pi()
        phase = p*si + 2*q*si*co - n*arb.pi()*f
        power = u*co + v*(2*co**2-1) - n*s
        total += power.exp()*phase.cos()
    return 2*total/grid


def enclose(a, b, n, *, cap=22):
    """Return inclusive decimal endpoints in units of 1e-18."""
    if type(n) is not int or abs(n) > 10**12:
        raise ValueError("integer order range")
    if type(cap) is not int or not 0 <= cap <= 10**6:
        raise ValueError("integer sample cap")
    a, b = parse(a), parse(b)
    original, site = [str(a), str(b)], n
    if n < 0:
        a, b, n = -a, -b, -n
    sign = -1 if a < 0 and n % 2 else 1
    a = abs(a)
    count, grid, shift = plan(a, b, n)
    if count > cap:
        raise Budget(f"need {count} paired samples, cap {cap}")
    with ctx.workprec(176):
        scaled = sign*evaluate(a, b, n, count, grid, shift)*10**18
        if not scaled.is_finite():
            raise Budget("nonfinite quadrature")
        lo = int(scaled.lower().floor().unique_fmpz()) - RADIUS
        hi = int(scaled.upper().ceil().unique_fmpz()) + RADIUS
        if not 0 <= hi-lo <= 10**6:
            raise Budget("unresolved component width")
    return dict(sines=original, site=site, grid=grid, samples=count,
                unit="1/1000000000000000000", amplitude=[lo, hi])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cap", type=int, default=22)
    parser.add_argument("site", type=int)
    parser.add_argument("a")
    parser.add_argument("b")
    args = parser.parse_args()
    try:
        print(json.dumps(enclose(args.a, args.b, args.site, cap=args.cap)))
    except (ValueError, Budget) as exc:
        print(str(exc), file=sys.stderr)
        return 3 if isinstance(exc, Budget) else 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
