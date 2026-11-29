# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Registered numeric test of batch PRP (draft statements `OscInt/Statements/FiniteRangePropagation.lean`).

Pre-registration: `docs/prereg/2026-11-29-PRP.md`. Numerics are tooling, never evidence for a Lean theorem.

Two independent computations of the same objects:
  * exact: Python `fractions.Fraction` complex pairs for the Taylor polynomial p_N = sum_{k<=N} (it)^k/k! H^k delta_y,
    applying the coordinate formula (H g)(x) = sum_{z in S} h(z) g(x - z) literally; and the Gaussian-integer
    recurrence W, A of the draft PROP-R written from its Lean definitions (integer pairs, no Fraction);
  * reference values of u(t, x) = e^{itH} delta_y: mpmath at 50 digits, the series to order K with
    (|t| M)^{K+1}/(K+1)! < 1e-45 (the series converges absolutely; truncation error below that bound in l2).

Lines (each PASS or FAIL):
  R   PROP-R: A_N(x)/((bD)^N N!) == p_N(x) exactly, at every site of a box containing the reachable set, for every
      model (Hermitian and not, d = 0..3, empty S, on-site terms), t = a/b with a negative, zero and positive, every N
      in NS_R.
  S1  PROP-S support: p_N(x) == 0 exactly at every site of the box outside hopReach (computed from its definition), and
      the box strictly contains hopReach.
  S2  PROP-S bound: max over the reference support of |u(t, x)| <= min(1, m + r_N), m = max over hopReach of |p_N|.
  P   PROP-P: the six inequalities at every site of the box, every N in NS_P, every t; reference error accounted by a
      slack of 1e-40.
  E   HOP-E: the same six inequalities with centre A_N/((bD)^N N!) and the rational mass M' (and M' >= M checked).
  U   PROP-U: the three bounds for model pairs on a common offset set, several (t, s), norms over the union support.
  I   informativeness: at least one datum per Hermitian model of d >= 1 with S nonempty, N >= 1 and t != 0 where
      r_N < 1/4 (so P and E are not trivial there).
Controls, each of which must FAIL its criterion (a control that passes is a defect of the test):
  C-orient  recurrence with W_k(x) = sum c(z) W_{k-1}(x + z): compared as in R.
  C-sign    recurrence with (-i a)^k: compared as in R.
  C-fact    centre A_N/(bD)^N (factorial dropped): compared as in R.
  C-mass    enclosure P with mass M/2.
  C-pert    bound U with the term |s| M_{h-g} dropped.
  C-herm    the cap |u(t, x)| <= 1 of PROP-P for a non-Hermitian hopping with a non-real on-site term.
OVERALL PASS iff every line PASSes and every control FAILs its criterion.
"""
import sys
from fractions import Fraction as F
from itertools import product
from math import factorial

import mpmath as mp

mp.mp.dps = 50
SLACK = mp.mpf("1e-40")


# ---- complex rationals as pairs ------------------------------------------------------------------------------------
def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


ZERO, ONE = (F(0), F(0)), (F(1), F(0))


def vsub(x, z):
    return tuple(p - q for p, q in zip(x, z))


def vadd(x, z):
    return tuple(p + q for p, q in zip(x, z))


# ---- models: (name, d, stencil {z: (re, im) Fractions}, source y, times as (a, b), hermitian) ---------------------
def herm_close(st):
    out = dict(st)
    for z, (re, im) in st.items():
        nz = tuple(-c for c in z)
        out[nz] = (re, -im)
    return out


e = lambda d, j, s=1: tuple(s if i == j else 0 for i in range(d))
MODELS = [
    ("M1 d=1 complex nn + onsite", 1, herm_close({(1,): (F(1, 2), F(1, 3)), (0,): (F(-2, 5), F(0))}), (2,),
     [(-5, 2), (-1, 3), (0, 1), (2, 3), (3, 2)], True),
    ("M2 d=2 triangular alpha=7/20", 2, herm_close({e(2, 0): (F(1, 2), F(0)), e(2, 1): (F(1, 2), F(0)),
                                                     (1, 1): (F(7, 40), F(0))}), (0, 0),
     [(-3, 2), (0, 1), (1, 1), (7, 4)], True),
    ("M3 d=2 imaginary + range 2", 2, herm_close({e(2, 0): (F(0), F(1, 2)), (0, 2): (F(1, 4), F(-1, 4)),
                                                   (0, 0): (F(1, 3), F(0))}), (1, -1),
     [(-2, 1), (-1, 2), (0, 1), (4, 3)], True),
    ("M4 d=3 nn + complex diagonal", 3, herm_close({e(3, 0): (F(1, 3), F(0)), e(3, 1): (F(1, 3), F(0)),
                                                     e(3, 2): (F(1, 3), F(0)), (1, 1, -1): (F(0), F(1, 5))}),
     (0, 0, 0), [(-1, 4), (0, 1), (1, 3)], True),
    ("M5 d=0 one offset", 0, {(): (F(3, 4), F(0))}, (), [(-4, 1), (0, 1), (5, 2)], True),
    ("M6 d=1 empty S", 1, {}, (0,), [(-3, 1), (0, 1), (7, 2)], True),
    ("N1 d=1 one-directional", 1, {(1,): (F(1, 3), F(2, 3))}, (0,), [(-2, 1), (0, 1), (3, 1)], False),
    ("N2 d=2 non-Hermitian onsite", 2, {(1, 0): (F(0), F(1)), (0, -1): (F(-1, 2), F(0)), (0, 0): (F(1), F(1, 7))},
     (0, 0), [(-4, 1), (0, 1), (1, 2)], False),
]
NS_R = [0, 1, 2, 5, 9]
NS_P = [0, 1, 2, 4, 8, 16]


def common_den(st):
    D = 1
    for re, im in st.values():
        for q in (re, im):
            D = D * q.denominator // __import__("math").gcd(D, q.denominator)
    return D


def gauss(st, D):
    return {z: (int(re * D), int(im * D)) for z, (re, im) in st.items()}


def mass(st):
    return mp.fsum(mp.sqrt(mp.mpf(re.numerator) ** 2 / re.denominator ** 2 + mp.mpf(im.numerator) ** 2 /
                           im.denominator ** 2) for re, im in st.values())


def mass_rational(c, D):
    return F(sum(abs(re) + abs(im) for re, im in c.values()), D)


def reach(d, S, y, N):
    R = {y}
    for _ in range(N):
        R = R | {vadd(r, z) for r in R for z in S}
    return R


def box_around(d, R, pad):
    if d == 0:
        return [()]
    lo = [min(r[j] for r in R) - pad for j in range(d)]
    hi = [max(r[j] for r in R) + pad for j in range(d)]
    return list(product(*[range(lo[j], hi[j] + 1) for j in range(d)]))


# ---- exact Taylor polynomial (Fraction pairs), literal coordinate formula ------------------------------------------
def H_apply(st, g, orient=-1):
    out = {}
    for x0, val in g.items():
        for z, hz in st.items():
            # (Hg)(x) = sum_z h(z) g(x - z): the value g(x0) contributes to x = x0 + z
            x = vadd(x0, z) if orient == -1 else vsub(x0, z)
            out[x] = cadd(out.get(x, ZERO), cmul(hz, val))
    return {k: v for k, v in out.items() if v != ZERO}


def taylor_exact(st, y, t, N):
    g = {y: ONE}
    p = {y: ONE}
    it = (F(0), t)
    coef = ONE
    for k in range(1, N + 1):
        g = H_apply(st, g)
        coef = cmul(coef, it)
        c = (coef[0] / factorial(k), coef[1] / factorial(k))
        for x, v in g.items():
            p[x] = cadd(p.get(x, ZERO), cmul(c, v))
    return p


# ---- the Gaussian-integer recurrence of PROP-R, from its Lean definitions -----------------------------------------
def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def recurrence(c, D, a, b, y, N, orient=-1, sign=1):
    W = {y: (1, 0)}
    A = {y: (1, 0)}
    ia = (0, sign * a)
    iak = (1, 0)
    for k in range(1, N + 1):
        nW = {}
        for x0, v in W.items():
            for z, cz in c.items():
                x = vadd(x0, z) if orient == -1 else vsub(x0, z)
                w = gmul(cz, v)
                o = nW.get(x, (0, 0))
                nW[x] = (o[0] + w[0], o[1] + w[1])
        W = {x: v for x, v in nW.items() if v != (0, 0)}
        iak = gmul(iak, ia)
        m = b * D * k
        nA = {x: (m * v[0], m * v[1]) for x, v in A.items()}
        for x, v in W.items():
            w = gmul(iak, v)
            o = nA.get(x, (0, 0))
            nA[x] = (o[0] + w[0], o[1] + w[1])
        A = nA
    return A


def centre(A, x, b, D, N, fact=True):
    v = A.get(x, (0, 0))
    q = (b * D) ** N * (factorial(N) if fact else 1)
    return (F(v[0], q), F(v[1], q))


# ---- reference u(t, .) in mpmath -----------------------------------------------------------------------------------
_CACHE = {}


def reference(st, y, t, M):
    key = (tuple(sorted(st.items())), y, t)
    if key not in _CACHE:
        _CACHE[key] = _reference(st, y, t, M)
    return _CACHE[key]


def _reference(st, y, t, M):
    R = abs(mp.mpf(t.numerator) / t.denominator) * M
    K = 1
    while R ** (K + 1) / mp.factorial(K + 1) >= mp.mpf("1e-45"):
        K += 1
    hm = {z: mp.mpc(mp.mpf(re.numerator) / re.denominator, mp.mpf(im.numerator) / im.denominator)
          for z, (re, im) in st.items()}
    tt = mp.mpf(t.numerator) / t.denominator
    g = {y: mp.mpc(1)}
    u = {y: mp.mpc(1)}
    coef = mp.mpc(1)
    for k in range(1, K + 1):
        ng = {}
        for x0, v in g.items():
            for z, hz in hm.items():
                x = vadd(x0, z)
                ng[x] = ng.get(x, 0) + hz * v
        g = ng
        coef = coef * mp.mpc(0, tt) / k
        for x, v in g.items():
            u[x] = u.get(x, 0) + coef * v
    return u


def to_mpc(p):
    return mp.mpc(mp.mpf(p[0].numerator) / p[0].denominator, mp.mpf(p[1].numerator) / p[1].denominator)


def six(w, P, r):
    """The six inequalities of PROP-P / HOP-E with cap 1 (unit datum), each with the slack."""
    aw, aP = abs(w), abs(P)
    up = min(mp.mpf(1), aP + r)
    lo = max(mp.mpf(0), aP - r)
    return [abs(w.real - P.real) <= r + SLACK, abs(w.imag - P.imag) <= r + SLACK, aP - r <= aw + SLACK,
            aw <= up + SLACK, lo ** 2 <= aw ** 2 + SLACK, aw ** 2 <= up ** 2 + SLACK]


def radius(M, t, N):
    return (abs(mp.mpf(t.numerator) / t.denominator) * M) ** (N + 1) / mp.factorial(N + 1)


RESULTS = []


def line(name, ok, detail):
    RESULTS.append((name, ok))
    print(f"{name:9s} {'PASS' if ok else 'FAIL'}  {detail}")


def main():
    print(f"prp_checks: python {sys.version.split()[0]}, mpmath {mp.__version__}, dps {mp.mp.dps}")
    bad_R = n_R = 0
    bad_S1 = n_S1 = 0
    bad_S2 = n_S2 = 0
    bad_P = n_P = 0
    bad_E = n_E = 0
    informative = {}
    ctrl = {"C-orient": 0, "C-sign": 0, "C-fact": 0, "C-mass": 0, "C-pert": 0, "C-herm": 0}
    worst_P = mp.mpf(0)
    for name, d, st, y, times, herm in MODELS:
        S = list(st)
        D = common_den(st)
        c = gauss(st, D)
        M = mass(st)
        Mq = mass_rational(c, D)
        assert mp.mpf(Mq.numerator) / Mq.denominator >= M - SLACK, name
        for (a, b) in times:
            t = F(a, b)
            for N in sorted(set(NS_R + NS_P)):
                Rset = reach(d, S, y, N)
                box = box_around(d, Rset, 2)
                p = taylor_exact(st, y, t, N)
                A = recurrence(c, D, a, b, y, N)
                if N in NS_R:
                    for x in box:
                        n_R += 1
                        if centre(A, x, b, D, N) != p.get(x, ZERO):
                            bad_R += 1
                    # controls of R: a mismatch anywhere counts as the control failing its criterion
                    Ao = recurrence(c, D, a, b, y, N, orient=+1)
                    As = recurrence(c, D, a, b, y, N, sign=-1)
                    if any(centre(Ao, x, b, D, N) != p.get(x, ZERO) for x in box):
                        ctrl["C-orient"] += 1
                    if any(centre(As, x, b, D, N) != p.get(x, ZERO) for x in box):
                        ctrl["C-sign"] += 1
                    if any(centre(A, x, b, D, N, fact=False) != p.get(x, ZERO) for x in box):
                        ctrl["C-fact"] += 1
                    outside = [x for x in box if x not in Rset]
                    n_S1 += 1
                    if (d > 0 and not outside) or any(p.get(x, ZERO) != ZERO for x in outside):
                        bad_S1 += 1
                if N not in NS_P:
                    continue
                if not herm:
                    if N == 0 and a < 0 and name.startswith("N2"):
                        u = reference(st, y, t, M)
                        if abs(u[y]) > 1:
                            ctrl["C-herm"] += 1
                    continue
                u = reference(st, y, t, M)
                r = radius(M, t, N)
                rq = radius(mp.mpf(Mq.numerator) / Mq.denominator, t, N)
                rh = radius(M / 2, t, N)
                m = max(abs(to_mpc(p.get(x, ZERO))) for x in Rset)
                n_S2 += 1
                if max(abs(v) for v in u.values()) > min(mp.mpf(1), m + r) + SLACK:
                    bad_S2 += 1
                if N >= 1 and a != 0 and r < mp.mpf(1) / 4:
                    informative[name] = True
                for x in box:
                    w = u.get(x, mp.mpc(0))
                    P = to_mpc(p.get(x, ZERO))
                    n_P += 1
                    if not all(six(w, P, r)):
                        bad_P += 1
                    if not all(six(w, P, rh)):
                        ctrl["C-mass"] += 1
                    worst_P = max(worst_P, abs(w - P) / r if r > 0 else mp.mpf(0))
                    Pe = to_mpc(centre(A, x, b, D, N))
                    n_E += 1
                    if not all(six(w, Pe, rq)):
                        bad_E += 1
    line("R", bad_R == 0 and n_R > 0, f"{n_R} site comparisons, {bad_R} mismatches")
    line("S1", bad_S1 == 0 and n_S1 > 0, f"{n_S1} (model, t, N), {bad_S1} with a nonzero p_N outside hopReach "
                                          f"or no site outside")
    line("S2", bad_S2 == 0 and n_S2 > 0, f"{n_S2} (model, t, N), {bad_S2} violations of the all-site bound")
    line("P", bad_P == 0 and n_P > 0, f"{n_P} site checks, {bad_P} violations; max |u - p_N|/r_N = "
                                      f"{mp.nstr(worst_P, 6)}")
    line("E", bad_E == 0 and n_E > 0, f"{n_E} site checks, {bad_E} violations (rational mass M')")
    herm_models = [m[0] for m in MODELS if m[5] and m[1] > 0 and m[2]]
    line("I", all(informative.get(n) for n in herm_models), f"informative datum in {sorted(informative)}")

    # PROP-U
    pairs = [
        (MODELS[0], herm_close({(1,): (F(1, 2), F(13, 30)), (0,): (F(-1, 2), F(0))}), [(F(1), F(1)), (F(3, 2),
                                                                                                    F(6, 5)),
                                                                                         (F(-1), F(1, 2)),
                                                                                         (F(0), F(2))]),
        (MODELS[1], herm_close({e(2, 0): (F(1, 2), F(0)), e(2, 1): (F(1, 2), F(0)), (1, 1): (F(3, 20), F(0))}),
         [(F(1), F(1)), (F(7, 4), F(3, 2)), (F(-1), F(1))]),
    ]
    bad_U = n_U = 0
    for (name, d, st, y, _, _), g_st, ts in pairs:
        S = sorted(set(st) | set(g_st))
        hfull = {z: st.get(z, ZERO) for z in S}
        gfull = {z: g_st.get(z, ZERO) for z in S}
        Mh, Mg = mass(hfull), mass(gfull)
        Mhg = mass({z: (hfull[z][0] - gfull[z][0], hfull[z][1] - gfull[z][1]) for z in S})
        for t, s in ts:
            u = reference(hfull, y, t, Mh)
            v = reference(gfull, y, s, Mg)
            keys = set(u) | set(v)
            nrm = mp.sqrt(mp.fsum(abs(u.get(k, 0) - v.get(k, 0)) ** 2 for k in keys))
            tt, ss = mp.mpf(t.numerator) / t.denominator, mp.mpf(s.numerator) / s.denominator
            b1, b2, b3 = 2, abs(tt - ss) * Mh + abs(ss) * Mhg, abs(tt - ss) * Mg + abs(tt) * Mhg
            n_U += 1
            if not (nrm <= b1 + SLACK and nrm <= b2 + SLACK and nrm <= b3 + SLACK):
                bad_U += 1
            if nrm > abs(tt - ss) * Mh + SLACK:
                ctrl["C-pert"] += 1
    line("U", bad_U == 0 and n_U > 0, f"{n_U} (pair, t, s), {bad_U} violations")
    for k, v in ctrl.items():
        # each control must FAIL its criterion, i.e. produce at least one violation or mismatch
        RESULTS.append((k, v > 0))
        print(f"{k:9s} {'FAILS as required' if v > 0 else 'DOES NOT FAIL (defect of the test)'}  ({v} cases)")
    ok = all(o for _, o in RESULTS)
    print("OVERALL:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
