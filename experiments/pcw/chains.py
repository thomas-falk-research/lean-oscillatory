#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""The anisotropic sparse chain examples of the external PCW packet (research/06-PCW-REPAIR.md). The parameters
below are taken from the packet's reference code (read, not run); the arithmetic is this directory's own checker
(pcw.py), checked against an exact dense-elimination oracle. Development only; standard library only.

Chain of size n: B[i][i+1] = 2 for even i, 1/8 for odd i (i < n - 1); last row zero. ||B||_inf = 2, B nilpotent.
Primal weight a = (4, 1, 4, 1, ...): (B a)_i / a_i <= 1/2. Dual weight a_d = (1, 4, 1, 4, ...) for B^T.
Manufactured solution x_i = (-1)^i (i + 1)/(n + 1); A = I - B; b = A x; candidate v = x rounded to the nearest
multiple of 1/64 (no ties occur: n + 1 is odd); r = b - A v; g = |r|.
  primal: Y = repair(B, a, g, y=0)                    -> alpha, Y >= |x - v|
  signed: c = e_0, z = (1, 2, 0, ...)                 -> C = c.v + z.r, radius |c - A^T z| . Y
  dual:   y = repair(B^T, a_d, c, seed |z|)           -> beta, bound y . g >= |(x - v)_0|
  exact:  ((I - B)^{-1} g)_0 by the dense oracle.
"""
from fractions import Fraction

import pcw


def chain(n):
    return [({i + 1: Fraction(2) if i % 2 == 0 else Fraction(1, 8)} if i < n - 1 else {}) for i in range(n)]


def nearest(q, den):
    """Nearest multiple of 1/den; refuses ties (none occur in the chain family)."""
    t = q * den
    f = t.numerator // t.denominator
    frac = t - f
    if frac == Fraction(1, 2):
        raise ValueError("tie in rounding")
    return Fraction(f + (1 if frac > Fraction(1, 2) else 0), den)


def run_chain(n):
    B = chain(n)
    A = pcw.i_minus(B)
    a = [Fraction(4) if i % 2 == 0 else Fraction(1) for i in range(n)]
    ad = [Fraction(1) if i % 2 == 0 else Fraction(4) for i in range(n)]
    x = [Fraction((-1) ** i * (i + 1), n + 1) for i in range(n)]
    v = [nearest(xi, 64) for xi in x]
    b = pcw.matvec(A, x)
    err = [xi - vi for xi, vi in zip(x, v)]
    r =[bi - ai for bi, ai in zip(b, pcw.matvec(A, v))]
    g = [abs(t) for t in r]
    P = pcw.repair(B, a, g, [0] * n)
    Y = P["Y"]
    assert all(abs(t) <= Yi for t, Yi in zip(err, Y))
    c = [Fraction(1)] + [Fraction(0)] * (n - 1)
    z = [Fraction(0)] * n
    z[0] = Fraction(1)
    if n > 1:
        z[1] = Fraction(2)
    G = pcw.goal_correction(A, b, v, c, z, Y)
    assert G["r"] == r
    D = pcw.repair(B, ad, c, [abs(t) for t in z], transpose=True)
    cmp_ = pcw.check_comparison(B, g, c, D["Y"], e=[abs(t) for t in err])
    exact = pcw.solve(A, g)  # (I - B)^{-1} |r|
    cmp_exact = pcw.check_comparison(B, g, c, D["Y"], e=exact)
    assert cmp_exact["gap"] == cmp_exact["bound"] - exact[0]
    ex = pcw.dot(c, x)
    assert abs(ex - G["C"]) <= G["R"]
    return {
        "actual_corrected_error": ex - G["C"],
        "alpha": P["alpha"],
        "beta": D["alpha"],
        "exact_comparison_first": exact[0],
        "exact_error": err[0],
        "global_inf_contracts": max((sum(row.values(), Fraction(0)) for row in B), default=Fraction(0)) < 1,
        "n": n,
        "nnz": sum(len(row) for row in B),
        "positive_dual": cmp_["bound"],
        "primal_first": Y[0],
        "signed_dual_center": G["C"],
        "signed_dual_radius": G["R"],
        # extra, not in the packet fixture
        "_Y": Y,
        "_exact": exact,
        "_dual_y": D["Y"],
    }
