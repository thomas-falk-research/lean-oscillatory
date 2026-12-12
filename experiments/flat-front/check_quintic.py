# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Enclose the analytical error across each complete tier in quintic.py."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from pathlib import Path
import sys

from flint import ctx, arb

sys.path.insert(0, str(Path(__file__).resolve().parent))
from quintic import TIERS, RADIUS


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


@lru_cache(None)
def series(rate, precision):
    # Coefficients of T, (T-2r)/t, (T/2-S)/t, -(S-T/8-3r/4)/t².
    # Cache by both shift and working precision.
    r = arb(rate)
    require(r > 0 and r <= 3, "series range")
    terms = []
    for j in range(19):
        u = (2*r)**(2*j+1)/factorial(2*j+1)
        v = r**(2*j+3)/factorial(2*j+3)
        w = r**(2*j+5)/factorial(2*j+5)
        terms.append((u, 2**(2*j+3)*v, (4**(j+1)-1)*v, (4**(j+1)-1)*w))
    return terms


def curves(rate, t):
    terms = series(rate, ctx.prec)
    # First omitted coefficient times two bounds the tail after factoring out t^18.
    out = [arb(0, 1)*2*v for v in terms[-1]]
    for layer in reversed(terms[:-1]):
        out = [s+t*w for s, w in zip(layer, out)]
    T, A, B, C = out
    for D in (arb("-0.01"), arb("0.01")):
        p = T*(arb(1)/4-2*t*D)
        q = B-4*D*T
        r = arb(rate)+D*A-C
        require(p > 0, "unresolved curvature")
        yield p, q, r


def estimate(row, lo, hi):
    _, m, beta, tau, lam = row
    f = arb(tau)
    top = arb(str(hi))
    t = arb(str(lo**2)).union(top**2)
    peak = max((r+q*q/(4*p)).upper() for p, q, r in curves(beta, t))
    back = 1/((f*arb(lam)).exp()-1)
    ahead = peak.exp()/((f*(arb(beta)-arb(lam))).exp()-1)
    omission = arb(0)
    sides = list(curves(lam, t))
    for j in range(m, m+5):
        edge = (2*j+1)*arb.pi()/(f+top)
        require(edge*top < arb.pi(), "cutoff range")
        z = (1-(edge*top).cos())/top**2
        peaks = []
        for p, q, r in sides:
            require(2*p*z > q, "vertex on omitted arc")
            peaks.append((r+z*(q-z*p)).upper())
        omission += (2*top/f if j < m+4 else 1)*max(peaks).exp()
    return (back+ahead+omission).upper()


def proof(row, start):
    end = Q(row[0])
    _, m, beta, tau, lam = row
    require(0 <= start < end <= Q(1, 2), "tier range")
    require(0 < Q(lam) < Q(beta) <= 3, "strip range")
    require(0 < m <= 22 and 2*m*end < Q(tau), "sample count")
    todo = [(start, end, 0)]
    accepted = []
    while todo:
        lo, hi, depth = todo.pop()
        total = estimate(row, lo, hi)
        if total*10**18 < RADIUS:
            accepted.append((lo, hi, total))
        else:
            require(depth < 16, ("inconclusive", row, lo, hi, total))
            mid = (lo+hi)/2
            todo.extend([(mid, hi, depth+1), (lo, mid, depth+1)])
    require(accepted[0][0] == start and accepted[-1][1] == end and
            all(r[1] == s[0] for r, s in zip(accepted, accepted[1:])), "gap")
    print(m, "pairs,", len(accepted), "intervals, largest bound",
          max(v[2] for v in accepted).str(10))


def check():
    require(RADIUS == 130000, "analytical budget")
    with ctx.workprec(196):
        start = Q(0)
        for tier in TIERS:
            proof(tier, start)
            start = Q(tier[0])
        require(start == Q(1, 2), "missing range")


if __name__ == "__main__":
    check()
