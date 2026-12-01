# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
r"""Registered numeric test of the draft statements of batch SPLIT (docs/prereg/2026-11-30-SPLIT.md).

Standard library only; run as `python3 -I numerics/review/split_checks.py`. Re-implements the definitions of
`OscInt/Statements/SplitTaylor.lean` and of PRP (hopApply iterates, siteDelta, hopReach, gaussWalk, hopTaylor) from
their Lean text; shares no code with the checkers or the packet's prototypes.

Lines:
  T  SPLIT-T: for every Hermitian stencil of STENCILS, three site pairs, and all p, q with p + q <= 10:
     (H^{p+q} delta_y)(x) == sum_{s in R_p(x)} conj((H^p delta_x)(s)) (H^q delta_y)(s) exactly (Fractions).
  G  SPLIT-G: the same for the Gaussian-integer walks W of PROP-R (c = D h), exactly.
  M  RES-M: for CASES (stencil, t, N, M, y, x) with |t| M' <= 10: with the reference p_K of PROP-R at the least K with
     r_K = (|t| M')^{K+1}/(K+1)! <= 10^-30 (FRG-T), and the RES-M radius rho computed with square roots rounded up
     (decimal, 60 digits): |p_K - p_{N+M+1}(x)| <= rho + r_K. A FAIL contradicts the proved FRG-T.
Negative controls (each must FAIL its line):
  NC-H  T on the non-Hermitian stencil h(1) = 1, h(-1) = 0 (d = 1).
  NC-J  T without the conjugation, on the stencils with a non-real coefficient.
  NC-R  T with the sum over R_{p-1}(x) instead of R_p(x) (p >= 1).
  NC-2  M with the radius halved, on the cases x = y, N = M, |t| <= 1/3 (where Cauchy-Schwarz is an equality and the
        bound is tight to first order).
Overall PASS iff every line PASSes and every control FAILs.
"""
import itertools
import random
import sys
from decimal import Decimal, localcontext, ROUND_CEILING
from fractions import Fraction as F
from math import factorial, lcm

SEED = 20261130


def cadd(p, q): return (p[0] + q[0], p[1] + q[1])
def cmul(p, q): return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])
def conj(p): return (p[0], -p[1])
def abs2(p): return p[0] * p[0] + p[1] * p[1]
ZERO, ONE = (F(0), F(0)), (F(1), F(0))


def site_add(s, z): return tuple(a + b for a, b in zip(s, z))


def apply_h(h, g):
    out = {}
    for s, v in g.items():
        for z, c in h.items():
            t = site_add(s, z)
            out[t] = cadd(out.get(t, ZERO), cmul(c, v))
    return {s: v for s, v in out.items() if v != ZERO}


def powers(h, g, n):
    ps = [dict(g)]
    for _ in range(n):
        ps.append(apply_h(h, ps[-1]))
    return ps


def reach(h, x, m):
    R = {tuple(x)}
    for _ in range(m):
        R = R | {site_add(s, z) for s in R for z in h}
    return R


def make_stencils(rng):
    out = [("d0-onsite", 0, {(): (F(3, 2), F(0))}), ("d0-empty", 0, {}),
           ("d1-complex", 1, {(1,): (F(1, 2), F(1, 3)), (-1,): (F(1, 2), F(-1, 3)), (0,): (F(-2), F(0))}),
           ("d1-zero-coeff", 1, {(1,): (F(0), F(0)), (-1,): (F(0), F(0)), (2,): (F(2, 3), F(-1, 5)),
                                 (-2,): (F(2, 3), F(1, 5))}),
           ("d2-parity", 2, {(1, 1): (F(1), F(1, 2)), (-1, -1): (F(1), F(-1, 2)), (1, -1): (F(1, 3), F(0)),
                             (-1, 1): (F(1, 3), F(0))})]
    for k in range(5):
        d = rng.choice([1, 2])
        span = range(-2, 3) if d == 1 else range(-1, 2)
        box = [z for z in itertools.product(span, repeat=d) if any(z)]
        h = {}
        for _ in range(rng.randint(1, 3)):
            z = rng.choice(box)
            v = (F(rng.randint(-5, 5), rng.choice([1, 2, 3, 4])), F(rng.randint(-5, 5), rng.choice([1, 2, 5])))
            h[z] = v
            h[tuple(-c for c in z)] = conj(v)
        if rng.random() < 0.5:
            h[tuple([0] * d)] = (F(rng.randint(-4, 4), rng.choice([1, 3])), F(0))
        out.append((f"rand{k}-d{d}", d, h))
    return out


def sites(d, rng, k):
    return [tuple(rng.randint(-2, 2) for _ in range(d)) for _ in range(k)]


def line_T(stencils, rng, use_conj=True, only_complex=False, reach_shift=0):
    count = 0
    for name, d, h in stencils:
        if only_complex and all(v[1] == 0 for v in h.values()):
            continue
        for _ in range(3):
            x, y = sites(d, rng, 2)
            Px = powers(h, {x: ONE}, 10)
            Py = powers(h, {y: ONE}, 10)
            for p in range(11):
                for q in range(11 - p):
                    if reach_shift and p == 0:
                        continue
                    R = reach(h, x, p - reach_shift)
                    s_ = ZERO
                    for s in R:
                        a = Px[p].get(s, ZERO)
                        s_ = cadd(s_, cmul(conj(a) if use_conj else a, Py[q].get(s, ZERO)))
                    count += 1
                    if Py[p + q].get(x, ZERO) != s_:
                        return False, f"{name}: p={p}, q={q}, x={x}, y={y}"
    return True, f"{count} identities exact"


def gauss(h):
    D = 1
    for v in h.values():
        D = lcm(D, v[0].denominator, v[1].denominator)
    return D, {z: (int(v[0] * D), int(v[1] * D)) for z, v in h.items()}


def walks(c, y, n):
    ws = [{tuple(y): (1, 0)}]
    for _ in range(n):
        out = {}
        for s, (wr, wi) in ws[-1].items():
            for z, (cr, ci) in c.items():
                t = site_add(s, z)
                o = out.get(t, (0, 0))
                out[t] = (o[0] + cr * wr - ci * wi, o[1] + cr * wi + ci * wr)
        ws.append({s: v for s, v in out.items() if v != (0, 0)})
    return ws


def line_G(stencils, rng):
    count = 0
    for name, d, h in stencils:
        D, c = gauss(h)
        for _ in range(3):
            x, y = sites(d, rng, 2)
            Vx, Uy = walks(c, x, 10), walks(c, y, 10)
            for p in range(11):
                for q in range(11 - p):
                    acc = (0, 0)
                    for s in reach(h, x, p):
                        a, b = Vx[p].get(s, (0, 0)), Uy[q].get(s, (0, 0))
                        acc = (acc[0] + a[0] * b[0] + a[1] * b[1], acc[1] + a[0] * b[1] - a[1] * b[0])
                    count += 1
                    if Uy[p + q].get(tuple(x), (0, 0)) != acc:
                        return False, f"{name}: p={p}, q={q}"
    return True, f"{count} identities exact"


def taylor(h, y, x, t, K):
    D, c = gauss(h)
    ws = walks(c, y, K)
    s = ZERO
    for k in range(K + 1):
        w = ws[k].get(tuple(x), (0, 0))
        coef = t ** k / factorial(k) / F(D) ** k                  # (i t)^k / k! times W_k / D^k
        ik = [(1, 0), (0, 1), (-1, 0), (0, -1)][k % 4]
        val = cmul((F(ik[0]), F(ik[1])), (coef * w[0], coef * w[1]))
        s = cadd(s, val)
    return s


def degree_for(r, eps):
    K = 0
    while r ** (K + 1) / factorial(K + 1) > eps:
        K += 1
    return K


def up_sqrt(q):
    with localcontext() as ctx:
        ctx.prec = 60
        ctx.rounding = ROUND_CEILING
        return F((Decimal(q.numerator) / Decimal(q.denominator)).sqrt())


def line_M(cases, factor=F(1)):
    worst = 0.0
    refs = {}
    for name, d, h, t, N, M, y, x in cases:
        D, c = gauss(h)
        Mp = F(sum(abs(a) + abs(b) for a, b in c.values()), D)
        K = degree_for(abs(t) * Mp, F(1, 10 ** 30))
        rK = (abs(t) * Mp) ** (K + 1) / factorial(K + 1)
        key = (name, t, tuple(y), tuple(x), K)
        if key not in refs:
            refs[key] = taylor(h, y, x, t, K)
        pK = refs[key]
        p = taylor(h, y, x, t, N + M + 1)
        ny = sum((abs2(v) for v in powers(h, {tuple(y): ONE}, N + 1)[N + 1].values()), F(0))
        nx = sum((abs2(v) for v in powers(h, {tuple(x): ONE}, M + 1)[M + 1].values()), F(0))
        rho = abs(t) ** (N + M + 2) / factorial(N + M + 2) * up_sqrt(ny) * up_sqrt(nx) * factor
        diff = (pK[0] - p[0], pK[1] - p[1])
        bound = rho + rK
        if abs2(diff) > bound * bound:
            return False, (f"{name}: t={t}, N={N}, M={M}: |p_K - p|^2 = {float(abs2(diff)):.4e}"
                           f" > {float(bound) ** 2:.4e}")
        if rho > 0:
            worst = max(worst, float(abs2(diff)) ** 0.5 / float(rho))
    return True, f"{len(cases)} cases; max |p_K - p|/rho = {worst:.6f} (diagnostic)"


def make_cases(stencils, rng, tight=False):
    cases = []
    for name, d, h in stencils:
        D, c = gauss(h)
        Mp = float(sum(abs(a) + abs(b) for a, b in c.values())) / D
        ts = [F(1, 5), F(-1, 3)] if tight else [F(0), F(1, 4), F(-2, 3), F(3, 2)]
        for t in ts:
            if Mp * abs(float(t)) > 10:
                continue
            y, x = sites(d, rng, 2)
            pairs = [(0, 0), (1, 1), (3, 3)] if tight else [(0, 0), (1, 0), (0, 2), (3, 2), (5, 5)]
            for N, M in pairs:
                cases.append((name, d, h, t, N, M, y, y if tight else x))
    return cases


def main():
    rng = random.Random(SEED)
    st = make_stencils(rng)
    res, ctl = [], []
    ok, m = line_T(st, random.Random(SEED + 1)); res.append(("T", ok, m))
    ok, m = line_G(st, random.Random(SEED + 2)); res.append(("G", ok, m))
    ok, m = line_M(make_cases(st, random.Random(SEED + 3))); res.append(("M", ok, m))
    nh = [("nonherm", 1, {(1,): (F(1), F(0)), (-1,): (F(0), F(0))})]
    ok, m = line_T(nh, random.Random(SEED + 4)); ctl.append(("NC-H", ok, m))
    ok, m = line_T(st, random.Random(SEED + 1), use_conj=False, only_complex=True); ctl.append(("NC-J", ok, m))
    ok, m = line_T(st, random.Random(SEED + 1), reach_shift=1); ctl.append(("NC-R", ok, m))
    ok, m = line_M(make_cases(st, random.Random(SEED + 5), tight=True), factor=F(1, 2)); ctl.append(("NC-2", ok, m))
    overall = all(ok for _, ok, _ in res) and all(not ok for _, ok, _ in ctl)
    for k, ok, m in res:
        print(f"{'PASS' if ok else 'FAIL'}  {k:5} {m}")
    for k, ok, m in ctl:
        print(f"{'FAIL (as required)' if not ok else 'PASSED (control does not discriminate)'}  {k:5} {m}")
    print("OVERALL", "PASS" if overall else "FAIL")
    return 0 if overall else 1


if __name__ == "__main__":
    sys.exit(main())
