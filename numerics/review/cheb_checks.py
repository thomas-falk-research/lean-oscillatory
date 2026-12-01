# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
r"""Registered numeric test of the draft statements of batch CHEB (docs/prereg/2026-11-30-CHEB.md).

Standard library only (fractions, decimal, random); run as `python3 -I numerics/review/cheb_checks.py`. Every check
is exact rational arithmetic, or a rigorous necessary condition built from exact rationals and explicit remainder
bounds; nothing is floating point except the diagnostic ratios printed for information (never judged). The program
re-implements the definitions of `OscInt/Statements/ChebPropagation.lean` (chebCoeff, chebRadius, hopOnsite,
chebScale, chebStep, chebApply, gaussChebScale, gaussCheb) and of PRP (gaussWalk, gaussTaylorNum, gaussMass) from
their Lean text; it shares no code with the packet's prototypes.

Lines (each PASS or FAIL):
  C   CHEB-C: for a in A_SET, M in 0..12 and 20, x in X_SET: sum_{j<=M} (i a x)^j/j! == sum_{n<=M} c_n(a,M) T_n(x)
      exactly; and for n in 0..M+2: c_n real for even n, imaginary for odd n.
  P   CHEB-P: for a in A_SET, 0<=N<=M<=14 (and N=M+3), x in the 201 points k/100 of [-1,1]: with E the degree-K
      Taylor polynomial of e^{i a x}, K the least degree with |a|^{K+1}/(K+1)! <= 10^-40 (remainder
      rho = |a x|^{K+1}/(K+1)!), |E - Q_N(x)| <= e_{N,M}(a) + rho.
      (A FAIL refutes CHEB-P: the true error would exceed e.)
  N   CHEB-N: for the Hermitian stencils of STENCILS and n <= 16: sum_s |T_n(S) f(s)|^2 <= sum_s |f(s)|^2 exactly, for
      f = delta at two sites and two random finitely supported f.
  R   CHEB-R: for those stencils, m <= 6 and three (x, y) pairs: both identities exactly, the sum over hopReach of
      S \ {0} from x in m hops; and supp T_m(S) delta_x is inside that set.
  X   CHEB-X: for those stencils with R' > 0 and n <= 14: T_n(S) delta_y (x) == B_n(x)/R'^n exactly at every site of
      the union of supports.
  E   CHEB-E (site form) and CHEB-M: for CASES (stencil, t, N, M, y, x): with the reference p_K, r_K of PROP-R/FRG-T at
      least degree K with r_K <= 10^-30 and an enclosure of e^{i t c0} (least Taylor degree with remainder
      rho0 <= 10^-40):
      |p_K - e^{itc0}_K P| <= e + r_K + rho0 (|Re P| + |Im P|), and |P| - e <= |p_K| + r_K, |p_K| - r_K <= |P| + e
      (square roots outward with decimal directed rounding, 60 digits). A FAIL contradicts the proved FRG-T.
Negative controls (each must FAIL its line; a control that passes means the line does not discriminate):
  NC-W  C with w_0 = 2.
  NC-T  C with T_n(x) replaced by x^n.
  NC-Q  P with the radius missing its tail sum (Taylor term only), for N < M.
  NC-H  N with the non-Hermitian stencil h(1) = 1, h(-1) = 0 on S = {1, -1} (d = 1).
  NC-J  R without the conjugation, on the stencils with a non-real coefficient.
  NC-S  X with R'^1 instead of R'^2 in the recurrence.
  NC-G  E without the gauge factor e^{i t c0}, on the cases with c0 != 0 and t c0 not small.
Overall PASS iff every line PASSes and every control FAILs.
"""
import random
import sys
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F
from math import comb, factorial, lcm

SEED = 20261130
A_SET = [F(0), F(1, 3), F(-7, 2), F(5), F(-12), F(32)]
X_SET = [F(-2), F(-1), F(-3, 5), F(0), F(1, 7), F(1, 2), F(1), F(9, 4)]


# Gaussian rationals as pairs (re, im) of Fractions
def cadd(p, q): return (p[0] + q[0], p[1] + q[1])
def csub(p, q): return (p[0] - q[0], p[1] - q[1])
def cmul(p, q): return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])
def cscale(k, p): return (k * p[0], k * p[1])
def conj(p): return (p[0], -p[1])
def abs2(p): return p[0] * p[0] + p[1] * p[1]
def l1(p): return abs(p[0]) + abs(p[1])
ZERO, ONE = (F(0), F(0)), (F(1), F(0))


def ipow(j):            # i^j
    return [(F(1), F(0)), (F(0), F(1)), (F(-1), F(0)), (F(0), F(-1))][j % 4]


def cheb_coeff(a, M, n, w0=1):
    s = ZERO
    for j in range(n, M + 1):
        if (j - n) % 2 == 0:
            w = w0 if n == 0 else 2
            s = cadd(s, cscale(a ** j / factorial(j) * w * comb(j, (j - n) // 2) / F(2) ** j, ipow(j)))
    return s


def cheb_radius(a, N, M, tail=True):
    r = abs(a) ** (M + 1) / factorial(M + 1)
    if tail:
        r += sum((l1(cheb_coeff(a, M, n)) for n in range(N + 1, M + 1)), F(0))
    return r


def cheb_T(n, x):
    t0, t1 = F(1), x
    if n == 0:
        return t0
    for _ in range(n - 1):
        t0, t1 = t1, 2 * x * t1 - t0
    return t1


def le_sqrt(lhs2, rhs):   # |z| <= rhs given |z|^2 = lhs2, rhs rational: exact
    return rhs >= 0 and lhs2 <= rhs * rhs


def dsqrt(q, up):       # outward square root of a nonnegative Fraction, 60 digits
    with localcontext() as ctx:
        ctx.prec = 60
        ctx.rounding = ROUND_CEILING if up else ROUND_FLOOR
        v = (Decimal(q.numerator) / Decimal(q.denominator)).sqrt()
    return F(v)


# ---- line C
def line_C(w0=1, use_T=True):
    for a in A_SET:
        for M in list(range(13)) + [20]:
            cs = [cheb_coeff(a, M, n, w0) for n in range(M + 3)]
            for n, c in enumerate(cs):
                if n % 2 == 0 and c[1] != 0:
                    return False, f"c_{n}(a={a},M={M}) not real"
                if n % 2 == 1 and c[0] != 0:
                    return False, f"c_{n}(a={a},M={M}) not imaginary"
            for x in X_SET:
                lhs = ZERO
                for j in range(M + 1):
                    lhs = cadd(lhs, cscale((a * x) ** j / factorial(j), ipow(j)))
                rhs = ZERO
                for n in range(M + 1):
                    rhs = cadd(rhs, cscale(cheb_T(n, x) if use_T else x ** n, cs[n]))
                if lhs != rhs:
                    return False, f"identity fails at a={a}, M={M}, x={x}"
    return True, "identity and parity exact on every case"


# ---- line P
EPS = F(1, 10 ** 40)


def degree_for(r, eps=EPS):  # least K with r^(K+1)/(K+1)! <= eps, r >= 0 rational
    K = 0
    while r ** (K + 1) / factorial(K + 1) > eps:
        K += 1
    return K


def exp_i(theta, K=None):    # centre of the degree-K Taylor polynomial of e^{i theta} and its remainder bound
    if K is None:
        K = degree_for(abs(theta))
    s = ZERO
    for j in range(K + 1):
        s = cadd(s, cscale(theta ** j / factorial(j), ipow(j)))
    return s, abs(theta) ** (K + 1) / factorial(K + 1)


def line_P(tail=True, only_N_lt_M=False):
    worst, n_cases = 0.0, 0
    xs = [F(k, 100) for k in range(-100, 101)]
    Tx = {x: [cheb_T(n, x) for n in range(18)] for x in xs}
    for a in A_SET:
        K = degree_for(abs(a))                    # |a x| <= |a|: the remainder at every x is at most EPS
        Ex = {x: exp_i(a * x, K) for x in xs}
        for M in range(15):
            cs = [cheb_coeff(a, M, n) for n in range(M + 4)]
            taylor = abs(a) ** (M + 1) / factorial(M + 1)
            suffix = [F(0)] * (M + 5)              # suffix[N + 1] = sum_{N < n <= M} l1(c_n)
            for n in range(M, -1, -1):
                suffix[n] = suffix[n + 1] + l1(cs[n])
            Ns = [N for N in list(range(M + 1)) + [M + 3] if not (only_N_lt_M and N >= M)]
            for x in xs:
                E, rho = Ex[x]
                Q, N_done = ZERO, -1
                for N in Ns:
                    for n in range(N_done + 1, N + 1):
                        Q = cadd(Q, cscale(Tx[x][n], cs[n]))
                    N_done = N
                    e = taylor + (suffix[N + 1] if (tail and N + 1 <= M) else F(0))
                    d2 = abs2(csub(E, Q))
                    n_cases += 1
                    if not le_sqrt(d2, e + rho):
                        return False, f"a={a}, N={N}, M={M}, x={x}: |E-Q|^2={float(d2):.3e} > (e+rho)^2", 0, n_cases
                    if e > 0:
                        worst = max(worst, float(d2) ** 0.5 / float(e))
    return True, f"{n_cases} points; max |E-Q|/e = {worst:.6f} (diagnostic)", worst, n_cases


# ---- stencils
def site_add(s, z): return tuple(a + b for a, b in zip(s, z))
def site_sub(s, z): return tuple(a - b for a, b in zip(s, z))


def make_stencils(rng):
    out = []
    # fixed controls
    out.append(("d0-onsite", 0, {(): (F(3, 2), F(0))}))
    out.append(("d0-empty", 0, {}))
    out.append(("d1-real-nn", 1, {(1,): (F(1), F(0)), (-1,): (F(1), F(0))}))
    out.append(("d1-complex", 1, {(1,): (F(1, 2), F(1, 3)), (-1,): (F(1, 2), F(-1, 3)), (0,): (F(-2), F(0)),
                                  (2,): (F(0), F(1, 4)), (-2,): (F(0), F(-1, 4))}))
    out.append(("d1-zero-coeff", 1, {(1,): (F(0), F(0)), (-1,): (F(0), F(0)), (3,): (F(2, 3), F(-1, 5)),
                                     (-3,): (F(2, 3), F(1, 5))}))
    out.append(("d2-parity", 2, {(1, 1): (F(1), F(1, 2)), (-1, -1): (F(1), F(-1, 2)), (1, -1): (F(1, 3), F(0)),
                                 (-1, 1): (F(1, 3), F(0))}))
    for k in range(6):
        d = rng.choice([1, 1, 2])
        h = {}
        span = range(-2, 3) if d == 1 else range(-1, 2)
        box = [z for z in __import__("itertools").product(span, repeat=d) if any(z)]
        for _ in range(rng.randint(1, 3)):
            z = rng.choice(box)
            v = (F(rng.randint(-6, 6), rng.choice([1, 2, 3, 4, 5, 6])), F(rng.randint(-6, 6), rng.choice([1, 2, 3, 5])))
            h[z] = v
            h[tuple(-c for c in z)] = conj(v)
        if rng.random() < 0.6:
            h[tuple([0] * d)] = (F(rng.randint(-9, 9), rng.choice([1, 2, 4])), F(0))
        out.append((f"rand{k}-d{d}", d, h))
    return out


def scale(h):
    return sum((l1(v) for z, v in h.items() if any(z)), F(0))


def step(h, g):      # chebStep on a dict-supported function
    R = scale(h)
    out = {}
    if R == 0:
        return out
    for s, v in g.items():
        for z, c in h.items():
            if any(z):
                t = site_add(s, z)
                out[t] = cadd(out.get(t, ZERO), cscale(1 / R, cmul(c, v)))
    return {s: v for s, v in out.items() if v != ZERO}


def cheb_apply_all(h, g, n_max):
    Ts = [dict(g), step(h, g)]
    while len(Ts) <= n_max:
        a, b = Ts[-1], Ts[-2]
        sa = step(h, a)
        nxt = {}
        for s in set(sa) | set(b):
            nxt[s] = csub(cscale(2, sa.get(s, ZERO)), b.get(s, ZERO))
        Ts.append({s: v for s, v in nxt.items() if v != ZERO})
    return Ts


def norm2(g): return sum((abs2(v) for v in g.values()), F(0))


def delta(d, y): return {tuple(y): ONE}


def sites_of(d, rng, k):
    return [tuple(rng.randint(-2, 2) for _ in range(d)) for _ in range(k)]


# ---- line N
def line_N(stencils, rng):
    count = 0
    for name, d, h in stencils:
        fs = [delta(d, s) for s in sites_of(d, rng, 2)]
        for _ in range(2):
            f = {}
            for s in sites_of(d, rng, 3):
                f[s] = (F(rng.randint(-5, 5), rng.randint(1, 4)), F(rng.randint(-5, 5), rng.randint(1, 4)))
            f = {s: v for s, v in f.items() if v != ZERO} or delta(d, tuple([0] * d))
            fs.append(f)
        for f in fs:
            Ts = cheb_apply_all(h, f, 16)
            nf = norm2(f)
            for n, g in enumerate(Ts):
                count += 1
                if norm2(g) > nf:
                    return False, f"{name}: n={n}: ||T_n f||^2 = {float(norm2(g)):.6g} > ||f||^2 = {float(nf):.6g}"
    return True, f"{count} norm comparisons exact"


# ---- line R
def reach(h, x, m):
    S = [z for z in h if any(z)]
    R = {tuple(x)}
    for _ in range(m):
        R = R | {site_add(s, z) for s in R for z in S}
    return R


def line_R(stencils, rng, use_conj=True, only_complex=False):
    count = 0
    for name, d, h in stencils:
        if only_complex and all(v[1] == 0 for v in h.values()):
            continue
        for _ in range(3):
            x, y = sites_of(d, rng, 2)
            Tx = cheb_apply_all(h, delta(d, x), 7)
            Ty = cheb_apply_all(h, delta(d, y), 13)
            for m in range(7):
                Rm = reach(h, x, m)
                if not set(Tx[m]) <= Rm:
                    return False, f"{name}: supp T_{m} delta_x not in reach"
                cj = conj if use_conj else (lambda p: p)
                s0 = ZERO
                for s in Rm:
                    s0 = cadd(s0, cmul(cj(Tx[m].get(s, ZERO)), Ty[m].get(s, ZERO)))
                s1 = ZERO
                for s in Rm:
                    s1 = cadd(s1, cmul(cj(Tx[m].get(s, ZERO)), Ty[m + 1].get(s, ZERO)))
                even = csub(cscale(2, s0), ONE if x == y else ZERO)
                odd = csub(cscale(2, s1), step(h, delta(d, y)).get(x, ZERO))
                count += 2
                if Ty[2 * m].get(x, ZERO) != even:
                    return False, f"{name}: even identity fails at m={m}, x={x}, y={y}"
                if Ty[2 * m + 1].get(x, ZERO) != odd:
                    return False, f"{name}: odd identity fails at m={m}, x={x}, y={y}"
    return True, f"{count} identities exact"


# ---- line X
def gauss(h):
    D = 1
    for v in h.values():
        D = lcm(D, v[0].denominator, v[1].denominator)
    c = {z: (int(v[0] * D), int(v[1] * D)) for z, v in h.items()}
    Rp = sum(abs(re) + abs(im) for z, (re, im) in c.items() if any(z))
    return D, c, Rp


def gauss_cheb_all(c, Rp, y, n_max, sq=2):
    def C(g):
        out = {}
        for s, (gr, gi) in g.items():
            for z, (cr, ci) in c.items():
                if any(z):
                    t = site_add(s, z)
                    o = out.get(t, (0, 0))
                    out[t] = (o[0] + cr * gr - ci * gi, o[1] + cr * gi + ci * gr)
        return {s: v for s, v in out.items() if v != (0, 0)}
    Bs = [{tuple(y): (1, 0)}]
    Bs.append(C(Bs[0]))
    while len(Bs) <= n_max:
        a, b = Bs[-1], Bs[-2]
        ca = C(a)
        nxt = {}
        for s in set(ca) | set(b):
            p, q = ca.get(s, (0, 0)), b.get(s, (0, 0))
            nxt[s] = (2 * p[0] - Rp ** sq * q[0], 2 * p[1] - Rp ** sq * q[1])
        Bs.append({s: v for s, v in nxt.items() if v != (0, 0)})
    return Bs


def line_X(stencils, rng, sq=2):
    count = 0
    for name, d, h in stencils:
        D, c, Rp = gauss(h)
        if Rp <= 0:
            continue
        y = sites_of(d, rng, 1)[0]
        Ts = cheb_apply_all(h, delta(d, y), 14)
        Bs = gauss_cheb_all(c, Rp, y, 14, sq)
        for n in range(15):
            for s in set(Ts[n]) | set(Bs[n]):
                b = Bs[n].get(s, (0, 0))
                count += 1
                if Ts[n].get(s, ZERO) != (F(b[0], Rp ** n), F(b[1], Rp ** n)):
                    return False, f"{name}: n={n}, site {s}"
    return True, f"{count} site values exact"


# ---- line E
def taylor_ref(c, D, t, y, xs, K):
    """p_K at each site of xs (PROP-R recurrence) and the radius r_K = (|t| M')^(K+1)/(K+1)! (HOP-E, >= FRG-T's)."""
    a, b = t.numerator, t.denominator
    W = {tuple(y): (1, 0)}
    A = {tuple(x): ((1, 0) if tuple(x) == tuple(y) else (0, 0)) for x in xs}
    p = (1, 0)
    for k in range(1, K + 1):
        nxt = {}
        for s, (wr, wi) in W.items():
            for z, (cr, ci) in c.items():
                tt = site_add(s, z)
                o = nxt.get(tt, (0, 0))
                nxt[tt] = (o[0] + cr * wr - ci * wi, o[1] + cr * wi + ci * wr)
        W = {s: v for s, v in nxt.items() if v != (0, 0)}
        f = b * D * k
        p = (-a * p[1], a * p[0])           # p <- (i a) p
        for xx in A:
            wk = W.get(xx, (0, 0))
            term = (p[0] * wk[0] - p[1] * wk[1], p[0] * wk[1] + p[1] * wk[0])
            A[xx] = (f * A[xx][0] + term[0], f * A[xx][1] + term[1])
    den = (b * D) ** K * factorial(K)
    Mp = F(sum(abs(re) + abs(im) for re, im in c.values()), D)
    return {xx: (F(v[0], den), F(v[1], den)) for xx, v in A.items()}, (abs(t) * Mp) ** (K + 1) / factorial(K + 1)


def onsite(h, d):
    z0 = tuple([0] * d)
    return h[z0][0] if z0 in h else F(0)


def line_E(cases, gauge=True):
    worst = 0.0
    refs = {}
    for name, d, h, t, N, M, y, x in cases:
        D, c, Rp = gauss(h)
        alpha = t * F(Rp, D)
        Bs = gauss_cheb_all(c, Rp, y, N, 2) if Rp > 0 else [{tuple(y): (1, 0)}] + [{}] * N
        P = ZERO
        for n in range(N + 1):
            b = Bs[n].get(tuple(x), (0, 0))
            if Rp == 0 and n > 0:
                continue
            P = cadd(P, cmul(cheb_coeff(alpha, M, n), (F(b[0], Rp ** n), F(b[1], Rp ** n))))
        e = cheb_radius(alpha, N, M)
        key = (name, t, tuple(y))
        if key not in refs:
            Mp = F(sum(abs(re) + abs(im) for re, im in c.values()), D)
            K = degree_for(abs(t) * Mp, F(1, 10 ** 30))
            targets = sorted({tuple(cs[7]) for cs in cases if (cs[0], cs[3], tuple(cs[6])) == key})
            refs[key] = taylor_ref(c, D, t, y, targets, K)
        pKs, rK = refs[key]
        pK = pKs[tuple(x)]
        G, rho0 = exp_i(t * onsite(h, d)) if gauge else (ONE, F(0))
        diff = csub(pK, cmul(G, P))
        bound = e + rK + rho0 * l1(P)
        if not le_sqrt(abs2(diff), bound):
            return False, (f"{name}: t={t}, N={N}, M={M}: |p_K - G P| = {float(abs2(diff)) ** 0.5:.4e}"
                           f" > {float(bound):.4e}")
        aP_lo, aP_hi = dsqrt(abs2(P), False), dsqrt(abs2(P), True)
        ap_lo, ap_hi = dsqrt(abs2(pK), False), dsqrt(abs2(pK), True)
        if not (aP_lo - e <= ap_hi + rK and ap_lo - rK <= aP_hi + e):
            return False, f"{name}: modulus enclosure inconsistent at t={t}, N={N}, M={M}"
        if e > 0:
            worst = max(worst, float(abs2(diff)) ** 0.5 / float(e))
    return True, f"{len(cases)} cases; max |p_K - G P|/e = {worst:.6f} (diagnostic)"


def make_cases(stencils, rng):
    cases = []
    for name, d, h in stencils:
        D, c, Rp = gauss(h)
        Mp = float(sum(abs(re) + abs(im) for re, im in c.values())) / D
        for t in [F(0), F(1, 3), F(-2, 3), F(3, 2), F(-5, 2)]:
            if Mp * abs(float(t)) > 12:
                continue
            y, x = sites_of(d, rng, 2)
            for N, M in [(0, 0), (2, 6), (5, 12), (10, 14), (14, 14), (16, 12)]:
                cases.append((name, d, h, t, N, M, y, x if rng.random() < 0.7 else y))
    return cases


def main():
    rng = random.Random(SEED)
    stencils = make_stencils(rng)
    results, controls = [], []
    ok, msg = line_C(); results.append(("C", ok, msg))
    ok, msg, _, _ = line_P(); results.append(("P", ok, msg))
    ok, msg = line_N(stencils, random.Random(SEED + 1)); results.append(("N", ok, msg))
    ok, msg = line_R(stencils, random.Random(SEED + 2)); results.append(("R", ok, msg))
    ok, msg = line_X(stencils, random.Random(SEED + 3)); results.append(("X", ok, msg))
    cases = make_cases(stencils, random.Random(SEED + 4))
    ok, msg = line_E(cases); results.append(("E", ok, msg))
    # controls: each must FAIL
    ok, msg = line_C(w0=2); controls.append(("NC-W", ok, msg))
    ok, msg = line_C(use_T=False); controls.append(("NC-T", ok, msg))
    ok, msg, _, _ = line_P(tail=False, only_N_lt_M=True); controls.append(("NC-Q", ok, msg))
    nh = [("nonherm-shift", 1, {(1,): (F(1), F(0)), (-1,): (F(0), F(0))})]
    ok, msg = line_N(nh, random.Random(SEED + 5)); controls.append(("NC-H", ok, msg))
    ok, msg = line_R(stencils, random.Random(SEED + 2), use_conj=False, only_complex=True)
    controls.append(("NC-J", ok, msg))
    ok, msg = line_X(stencils, random.Random(SEED + 3), sq=1); controls.append(("NC-S", ok, msg))
    gcases = [cs for cs in cases if onsite(cs[2], cs[1]) != 0 and abs(cs[3] * onsite(cs[2], cs[1])) >= F(1, 2)]
    ok, msg = line_E(gcases, gauge=False); controls.append(("NC-G", ok, msg + f" [{len(gcases)} cases]"))
    overall = all(ok for _, ok, _ in results) and all(not ok for _, ok, _ in controls)
    for k, ok, msg in results:
        print(f"{'PASS' if ok else 'FAIL'}  {k:5} {msg}")
    for k, ok, msg in controls:
        print(f"{'FAIL (as required)' if not ok else 'PASSED (control does not discriminate)'}  {k:5} {msg}")
    print("OVERALL", "PASS" if overall else "FAIL")
    return 0 if overall else 1


if __name__ == "__main__":
    sys.exit(main())
