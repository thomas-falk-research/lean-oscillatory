#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Exact controls for the evolution-convention translation of session 23
(review/2026-12-05-session23-convention-answers.md).

The repository's pinned convention (OscInt/Statements/FiniteRange.lean): u' = i H u, (H g)(x) = sum_{z in S} h(z) g(x - z),
Taylor polynomial sum_k (i t)^k / k! H^k f (hopTaylor), numerators A_k = (b D k) A_{k-1} + (i a)^k W_k (gaussTaylorNum).
The research convention of revision 5: i psi' = H_phys psi, on a normalised cell x in [0, 1] with A = -i t H_phys, inner
product conjugate-linear in its first argument. The translation under test: H = -H_phys (h = -h_phys, c = -c_phys), or
equivalently the time t -> -t with H_phys kept; never both.

Every identity below is checked in exact Gaussian-rational arithmetic (standard library only). Each "pass" check must
hold, and each planted wrong translation ("plant") must fail on the same data. Exit 0 only if all of that is so.
Usage: python3 -I -B convention_controls.py
"""
import json
import sys
from fractions import Fraction as Q
from math import factorial


class G:
    """Gaussian rational re + i im, exact."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re, self.im = Q(re), Q(im)

    def __add__(s, o): o = g(o); return G(s.re + o.re, s.im + o.im)
    __radd__ = __add__
    def __neg__(s): return G(-s.re, -s.im)
    def __sub__(s, o): return s + (-g(o))
    def __rsub__(s, o): return g(o) - s
    def __mul__(s, o): o = g(o); return G(s.re * o.re - s.im * o.im, s.re * o.im + s.im * o.re)
    __rmul__ = __mul__
    def __truediv__(s, q): q = Q(q); return G(s.re / q, s.im / q)
    def __eq__(s, o): o = g(o); return s.re == o.re and s.im == o.im
    def __hash__(s): return hash((s.re, s.im))
    def conj(s): return G(s.re, -s.im)
    def __repr__(s): return f"{s.re}+{s.im}i"


def g(v): return v if isinstance(v, G) else G(v)


I = G(0, 1)
ZERO = G(0)


# ---- finite linear algebra -------------------------------------------------------------------------------------
def mv(M, v): return [sum((M[i][j] * v[j] for j in range(len(v))), ZERO) for i in range(len(M))]
def neg(M): return [[-x for x in r] for r in M]
def tr(M): return [list(c) for c in zip(*M)]
def adj(M): return [[x.conj() for x in r] for r in tr(M)]
def sc(c, v): return [c * x for x in v]
def vadd(a, b): return [x + y for x, y in zip(a, b)]
def vsub(a, b): return [x - y for x, y in zip(a, b)]
def ip(a, b): return sum((x.conj() * y for x, y in zip(a, b)), ZERO)        # conjugate-linear in the first argument
def ip_wrong(a, b): return sum((x * y.conj() for x, y in zip(a, b)), ZERO)  # plant: conjugate-linear in the second
def is_herm(M): return all(M[i][j] == M[j][i].conj() for i in range(len(M)) for j in range(len(M)))


def taylor(A, f, N):
    """Coefficient vectors c_k = A^k f / k! of sum_k s^k c_k (the variable s is time, or the cell coordinate)."""
    out, v = [], f
    for k in range(N + 1):
        out.append([x / factorial(k) for x in v])
        v = mv(A, v)
    return out


def peval(cs, s):
    s = g(s); acc = [ZERO] * len(cs[0]); p = G(1)
    for c in cs:
        acc = vadd(acc, sc(p, c)); p = p * s
    return acc


# ---- polynomials in x with vector coefficients -----------------------------------------------------------------
def pderiv(P): return [sc(G(k), P[k]) for k in range(1, len(P))] or [[ZERO] * len(P[0])]
def papply(M, P): return [mv(M, c) for c in P]
def padd(P, R):
    n = max(len(P), len(R)); d = len((P or R)[0]); z = [ZERO] * d
    return [vadd(P[k] if k < len(P) else z, R[k] if k < len(R) else z) for k in range(n)]
def pneg(P): return [sc(G(-1), c) for c in P]
def pip(P, R, inner=ip):
    """Scalar polynomial x -> inner(P(x), R(x)), coefficientwise (conjugation acts on coefficients; x is real)."""
    out = [ZERO] * (len(P) + len(R) - 1)
    for i, a in enumerate(P):
        for j, b in enumerate(R):
            out[i + j] = out[i + j] + inner(a, b)
    return out
def sderiv(p): return [G(k) * p[k] for k in range(1, len(p))] or [ZERO]
def seq(p, q):
    n = max(len(p), len(q))
    return all((p[k] if k < len(p) else ZERO) == (q[k] if k < len(q) else ZERO) for k in range(n))


# ---- the pinned lattice recurrences, transcribed literally (FiniteRangePropagation.lean) --------------------------
def gauss_walk(S, c, y, k, x):
    if k == 0: return G(1) if x == y else ZERO
    return sum((c[z] * gauss_walk(S, c, y, k - 1, x - z) for z in S), ZERO)


def gauss_taylor_num(S, c, D, a, b, y, k, x):
    if k == 0: return G(1) if x == y else ZERO
    return (G(b * D * k) * gauss_taylor_num(S, c, D, a, b, y, k - 1, x)
            + ipow(G(0, a), k) * gauss_walk(S, c, y, k, x))


def ipow(z, k):
    r = G(1)
    for _ in range(k): r = r * z
    return r


def hop_matrix(S, h, lo, hi):
    """(H g)(x) = sum_{z in S} h(z) g(x - z) on the window lo..hi (exact for data whose support stays inside)."""
    n = hi - lo + 1
    M = [[ZERO] * n for _ in range(n)]
    for x in range(lo, hi + 1):
        for z in S:
            if lo <= x - z <= hi: M[x - lo][x - z - lo] = M[x - lo][x - z - lo] + h[z]
    return M


CHECKS = []


def check(name, kind, ok):
    CHECKS.append({"name": name, "kind": kind, "holds": bool(ok)})


def main():
    # A generic complex Hermitian H_phys (4x4): complex off-diagonals, distinct nonzero diagonal.
    Hp = [[G(2), G(1, 2), G(Q(-1, 3), 1), G(0, Q(1, 2))],
          [G(1, -2), G(-1), G(3, Q(1, 5)), G(Q(2, 7))],
          [G(Q(-1, 3), -1), G(3, Q(-1, 5)), G(Q(1, 2)), G(1, 1)],
          [G(0, Q(-1, 2)), G(Q(2, 7)), G(1, -1), G(-3)]]
    assert is_herm(Hp) and not is_herm([[I * x for x in r] for r in Hp])
    f = [G(1, Q(1, 3)), G(Q(-2, 5)), G(0, 1), G(Q(3, 4), Q(-1, 2))]     # not normalised, complex
    t = Q(-3, 7)                                                          # signed, nonzero
    N = 7
    H = neg(Hp)                                                           # the translation: H = -H_phys

    # T1 primal Taylor coefficients: research sum (-i t)^k/k! H_phys^k f = repository sum (i t)^k/k! H^k f.
    res = taylor([[(-I) * x for x in r] for r in Hp], f, N)              # coefficients of t^k with generator -i H_phys
    rep = taylor([[I * x for x in r] for r in H], f, N)                  # generator i H
    check("T1 Taylor coefficients, H = -H_phys", "pass", res == rep)
    check("T1 plant: H = +H_phys", "plant", res == taylor([[I * x for x in r] for r in Hp], f, N))
    check("T1 plant: H = -H_phys^T (transpose for adjoint)", "plant",
          res == taylor([[I * x for x in r] for r in neg(tr(Hp))], f, N))
    # T2 time reversal: H_phys kept, t -> -t; and both flips together (identity map) must fail.
    check("T2 H_phys kept with t -> -t", "pass", peval(res, t) == peval(taylor([[I * x for x in r] for r in Hp], f, N), -t))
    check("T2 plant: both H -> -H and t -> -t", "plant", peval(res, t) == peval(rep, -t))

    # T3 lattice numerators: c = -c_phys in gaussTaylorNum equals c_phys with a -> -a, and equals the Taylor value.
    S = [-1, 0, 1]
    c_phys = {1: G(2, 3), -1: G(2, -3), 0: G(5)}                          # Hermitian: c(-z) = conj c(z), c(0) real
    c_rep = {z: -v for z, v in c_phys.items()}
    D, a, b, y, x, Nl = 7, -2, 5, 0, 1, 5
    A_rep = gauss_taylor_num(S, c_rep, D, a, b, y, Nl, x)
    A_rev = gauss_taylor_num(S, c_phys, D, -a, b, y, Nl, x)
    check("T3 A_N(c = -c_phys, a) = A_N(c_phys, -a)", "pass", A_rep == A_rev)
    lo, hi = y - Nl - 1, y + Nl + 1
    Hw = hop_matrix(S, {z: v / D for z, v in c_phys.items()}, lo, hi)   # H_phys on a window wider than the light cone
    delta = [G(1) if s == y else ZERO for s in range(lo, hi + 1)]
    phys_val = peval(taylor([[(-I) * e for e in r] for r in Hw], delta, Nl), Q(a, b))[x - lo]
    check("T3 P = A_N/((bD)^N N!) equals the research Taylor value", "pass",
          A_rep / ((b * D) ** Nl * factorial(Nl)) == phys_val)
    check("T3 plant: c = +c_phys", "plant",
          gauss_taylor_num(S, c_phys, D, a, b, y, Nl, x) / ((b * D) ** Nl * factorial(Nl)) == phys_val)
    mass = lambda c: sum(abs(v.re) + abs(v.im) for v in c.values()) / D
    check("T3 gaussMass invariant under c -> -c", "pass", mass(c_rep) == mass(c_phys))

    # T4 SIM-ENTRY-2 tie-in: chain h(+-1) = 1 in u' = iHu, i.e. h_phys(+-1) = -1. Centre at t = 1/10, x = +1, N = 2 is i/10.
    Sc, cc = [-1, 1], {1: G(1), -1: G(1)}
    P2 = gauss_taylor_num(Sc, cc, 1, 1, 10, 0, 2, 1) / (10 ** 2 * factorial(2))
    check("T4 SIM-ENTRY-2 centre i/10 from the pinned recurrence", "pass", P2 == G(0, Q(1, 10)))
    Hc = hop_matrix(Sc, {1: G(-1), -1: G(-1)}, -3, 3)                    # H_phys = -H
    d0 = [G(1) if s == 0 else ZERO for s in range(-3, 4)]
    e1 = [G(1) if s == 1 else ZERO for s in range(-3, 4)]
    u = peval(taylor([[(-I) * e for e in r] for r in Hc], d0, 2), Q(1, 10))
    check("T4 goal <delta_1, u> in the research convention gives the same centre", "pass", ip(e1, u) == P2)
    check("T4 plant: inner product conjugate-linear in the second argument", "plant", ip_wrong(e1, u) == P2)
    check("T4 plant: h_phys(+-1) = +1 (hopping sign not flipped)", "plant",
          ip(e1, peval(taylor([[(-I) * e for e in r] for r in neg(Hc)], d0, 2), Q(1, 10))) == P2)

    # T5 residual and dual on one cell: A = -i t H_phys = i t H. Primal p, dual z arbitrary polynomials in x.
    A = [[(I * t) * e for e in r] for r in H]
    A_res = [[((-I) * t) * e for e in r] for r in Hp]
    check("T5 cell generator: -i t H_phys = i t H", "pass", A == A_res)
    p = [f, [G(1, -1), G(0), G(Q(1, 2)), G(0, 2)], [G(Q(1, 3)), G(0, -1), G(2), G(-1)]]
    z = [[G(0, 1), G(1), G(Q(-1, 2), 1), G(2)], [G(1), G(1, 1), G(0), G(Q(1, 4))]]
    e = [[G(Q(1, 5)), G(0, Q(-1, 3)), G(1), G(0)], [G(0), G(2, 1), G(-1), G(0, 1)], [G(1, 1), G(0), G(0), G(Q(1, 7))]]
    r = padd(pderiv(p), pneg(papply(A, p)))                              # r = p' - A p (the same object in both)
    r_e = padd(papply(A, e), pneg(pderiv(e)))                            # r_e := A e - e', so that e' = A e - r_e
    d = padd(pderiv(z), papply(adj(A), z))                               # d = z' + A^* z
    lhs = sderiv(pip(z, e))
    check("T5 <z, e>' = <d, e> - <z, r_e> with d = z' + A^* z", "pass", seq(lhs, _sub(pip(d, e), pip(z, r_e))))
    d_bad = padd(pderiv(z), papply(A, z))
    check("T5 plant: dual with A in place of A^*", "plant", seq(lhs, _sub(pip(d_bad, e), pip(z, r_e))))
    check("T5 A^* = -i t H = -A (skew-adjoint, real t)", "pass", adj(A) == [[-x for x in rr] for rr in A])
    r_bad = padd(pderiv(p), pneg(papply([[(I * t) * e_ for e_ in rr] for rr in Hp], p)))
    check("T5 plant: residual with H = +H_phys", "plant", r_bad == r)

    # T6 jump: e+ = e- + J, J = p- - p+; increment <z+, e+> - <z-, e-> = <z+, J> + <z+ - z-, e->.
    zm, zp = [G(1, 2), G(0), G(-1), G(0, 1)], [G(2), G(1, -1), G(0, 3), G(Q(1, 2))]
    em, pm, pp = [G(0, 1), G(1), G(2, -1), G(Q(-1, 3))], [G(1), G(0, 2), G(3), G(1, 1)], [G(0), G(1), G(1, 1), G(-2)]
    J = vsub(pm, pp); ep = vadd(em, J)
    inc = ip(zp, ep) - ip(zm, em)
    check("T6 jump telescoping increment", "pass", inc == ip(zp, J) + ip(vsub(zp, zm), em))
    check("T6 plant: J = p+ - p-", "plant", inc == ip(zp, vsub(pp, pm)) + ip(vsub(zp, zm), em))

    # T7 quadratic observable: <u, O u> = 2 Re <O p, u> - <p, O p> + <e, O e> for any u, p; and the energy sign trap.
    O = [[G(1), G(0, 1), G(0), G(1, 1)], [G(0, -1), G(2), G(1), G(0)],
         [G(0), G(1), G(-1), G(0, 2)], [G(1, -1), G(0), G(0, -2), G(Q(1, 2))]]
    assert is_herm(O)
    uu, pq = [G(1, 1), G(0, -2), G(Q(1, 3)), G(2, 1)], [G(1), G(0, -1), G(Q(1, 2), Q(1, 2)), G(2)]
    ee = vsub(uu, pq); gg = mv(O, pq); bb = ip(pq, gg)
    lhs7 = ip(uu, mv(O, uu))
    check("T7 quadratic identity, centre 2 Re C - b", "pass", lhs7 == G(2 * ip(gg, uu).re) - bb + ip(ee, mv(O, ee)))
    check("T7 plant: centre Re C - b", "plant", lhs7 == G(ip(gg, uu).re) - bb + ip(ee, mv(O, ee)))
    check("T7 observables do not change sign; the energy does: <f, H_phys f> = -<f, H f>", "pass",
          ip(f, mv(Hp, f)) == -ip(f, mv(H, f)))

    # T8 parameter sensitivity: H_phys(l) = H0 + l K; repository H(l) = -H0 - l K. The Taylor
    # polynomials of the two conventions are compared exactly at l = 1/3 (the full polynomial, not only its first
    # order in l).
    K = [[G(0), G(1, -1), G(0), G(0)], [G(1, 1), G(Q(1, 2)), G(0, 1), G(0)],
         [G(0), G(0, -1), G(0), G(2)], [G(0), G(0), G(2), G(-1)]]
    assert is_herm(K)
    lam = Q(1, 3)
    Hl = [[x + lam * k for x, k in zip(r1, r2)] for r1, r2 in zip(Hp, K)]
    res8 = peval(taylor([[(-I) * x for x in r] for r in Hl], f, N), t)
    rep8 = peval(taylor([[I * x for x in r] for r in [[-x - lam * k for x, k in zip(r1, r2)]
                                                         for r1, r2 in zip(Hp, K)]], f, N), t)
    check("T8 parameter family: H(l) = -H0 - l K", "pass", res8 == rep8)
    rep8_bad = peval(taylor([[I * x for x in r] for r in [[-x + lam * k for x, k in zip(r1, r2)]
                                                             for r1, r2 in zip(Hp, K)]], f, N), t)
    check("T8 plant: H0 negated, direction K not", "plant", res8 == rep8_bad)
    massK = sum(abs(x.re) + abs(x.im) for r in K for x in r)
    check("T8 PROP-U mass of the difference h - g invariant under joint negation", "pass",
          massK == sum(abs(x.re) + abs(x.im) for r in neg(K) for x in r))

    bad = [c for c in CHECKS if (c["kind"] == "pass") != c["holds"]]
    print(json.dumps({"checks": CHECKS, "pass_checks": sum(c["kind"] == "pass" for c in CHECKS),
                      "plants": sum(c["kind"] == "plant" for c in CHECKS), "failures": [c["name"] for c in bad]},
                     indent=1, sort_keys=True))
    return 1 if bad else 0


def _sub(p, q):
    n = max(len(p), len(q))
    return [(p[k] if k < len(p) else ZERO) - (q[k] if k < len(q) else ZERO) for k in range(n)]


if __name__ == "__main__":
    sys.exit(main())
