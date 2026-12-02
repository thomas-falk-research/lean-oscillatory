# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
r"""Interface checks of the blueprint of batch CONE (docs/proof-CONE.md, Blueprint/FiniteRangeCone.lean). Revision 2.

Standard library only; run as `python3 -I numerics/review/cone_interface_checks.py`. Exact rational arithmetic
(complex numbers are pairs of Fractions); square roots and exponentials only through rational one-sided bounds.
Re-implements hopApply, coneWeight, coneRate, coneGaussRate and coneExpMajorant from their Lean text. Proves nothing.

Revision 2 (after the route referee, docs/proof-CONE.md, "Revision after the route referee") changes the lines K2b,
K3 and K4b of revision 1 (result numerics/results-cone-interface-checks-2026-12-02.txt, script at commit e1d2670) and
supersedes that run; result numerics/results-cone-interface-checks-2026-12-02-r2.txt. Changes: K3 is tested on its
own, for general complex matrices with the tight constant beta, every case must be executed (a case whose certified
lower bound of |u(t)| is not positive fails the line instead of passing), four controls, largest ratio printed; the
composite K2-then-K3 test of revision 1 is kept as line K2K3 under the same counting rule; K2b counts the cases
executed, includes near-extremal plane waves and has a control; K4b compares the majorant with a certified upper
bound of exp. Certified bounds of exp: for x >= 0 and odd K >= x, P_K(-x) = sum_{k <= K} (-x)^k/k! <= exp(-x)
(alternating series with decreasing terms), so exp(x) <= 1/P_K(-x) once P_K(-x) > 0; and P_K(x) <= exp(x).

Lines:
  K1  conjugation: H_q^k (w(. - y) g) == w(. - y) H^k g exactly, random hoppings (not Hermitian), random finitely
      supported g, k <= 4, d = 1, 2; and the same at g = delta_y (where w(. - y) delta_y = delta_y).
  K2a defect identity: <phi, A phi> - <A phi, phi> == <phi, D phi> exactly, D the hopping z -> g(z) - conj g(-z) on a
      symmetric S (the inner product is conjugate-linear in its first argument); the left side has real part 0.
  K2b defect bound: |<phi, A phi> - <A phi, phi>| <= (sum_z |g(z) - conj g(-z)|) |phi|^2 (rational lower bound of the
      square roots on the right), on random data and on plane waves omega^x, omega = (3 + 4i)/5, on windows of
      length 40 and 200 with g(1) = i omega r, g(-1) = 0 (near-extremal: ratio (L - 1)/L). Only cases with
      phi != 0 and a positive defect sum are counted.
  K2c for Hermitian h and g = h w_q: |g(z) - conj g(-z)|^2 == |h(z)|^2 (w_q(z) - 1/w_q(z))^2 exactly (so the defect
      sum is 2 B_q).
  K3h the constant beta of each matrix family of K3 is admissible, |<phi, (A - A*) phi>|^2 <= (2 beta |phi|^2)^2 on
      random phi, exactly; for the families with an exact beta it is attained (equality) on a stated vector.
  K3  growth for complex n x n matrices A (the operator acts on finitely many sites), u' = i A u, both signs of t:
      with p_N the Taylor polynomial of u(t) and r_N >= |u(t) - p_N| (geometric tail, M >= |A| the Frobenius norm),
      low = lower|p_N| - r_N must be positive and low^2 <= upper[exp(2 |t| beta)] |u(0)|^2. Families: F1 = H + i c Id
      (H Hermitian, beta = |c| exact; the bound is an equality when t c < 0); F2 complex diagonal (beta = max |Im|
      exact); F3 the two-site analogue of the conjugated hopping [[0, w], [1/w, 0]] (beta = |w - 1/w|/2 exact,
      not normal); F4 random matrices (not normal) with the certified bound beta = (tr K^16)^(1/16)/2 rounded up,
      K = -i (A - A*) Hermitian, at most n^(1/16) times the tight value. The largest certified ratio
      low^2 / (upper[exp(2 |t| beta)] |u(0)|^2) is printed per family.
  K2K3 the composite of revision 1: K3's conclusion on non-Hermitian hoppings with beta = half the defect sum of K2
      (Taylor polynomials with an l2 remainder, M = hopMass); every case must be executed.
  K4a factorials: (n+1)! (n+2)^m <= (n+1+m)! for n <= 8, m <= 60.
  K4b majorant: E_{n,j}(x) P_K(-x) >= 1 exactly, K = 301 (odd, >= x, P_K(-x) > 0 checked), on a grid with
      x/2^j < n + 2; so E_{n,j}(x) >= 1/P_K(-x) >= exp(x).
  E   |c/D|^2 <= ((|Re c| + |Im c|)/D)^2 on random Gaussian integers.
Negative controls (each must FAIL its line, by a certified violation):
  NC-K1   K1 with the weight w(z)^-1 in the conjugated hopping.
  NC-K2   K2a with D built from g(z) - conj g(z).
  NC-K2b  K2b with 0.8 times the defect sum (upper bound of the square roots), on the plane waves.
  NC-K3a  K3 with exp(|t| beta) on the right, family F1.
  NC-K3b  K3 with exp(2 t beta) (no absolute value), family F1 at t < 0.
  NC-K3c  K3 with the hypothesis weakened to 4 beta (the conclusion then uses beta/2), family F3.
  NC-K3d  K3 with the generator A in place of i A: A = diag(1, 0), beta = 0, u(0) = e_1, t = 1/2.
  NC-K2K3 the composite with beta halved, on h(+-1) = 1, q = 100, t = 1/50 (sanity layer, bite_weighted_factor).
  NC-K4   the planted majorant with 1 - x0/(n+3) lies below the partial sum P_80(x) <= exp(x), at small x0.
  NC-K4c  K4b for the majorant without its tail term.
Overall PASS iff every line PASSes and every control FAILs.
"""
import itertools
import random
import sys
from fractions import Fraction as F
from math import ceil, factorial, isqrt

random.seed(20261202)
ZERO = (F(0), F(0))


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def csub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def conj(a):
    return (a[0], -a[1])


def nsq(a):
    return a[0] * a[0] + a[1] * a[1]


def rscale(r, a):
    return (r * a[0], r * a[1])


def sqrt_lower(x, digits=30):
    """A rational s with 0 <= s <= sqrt(x)."""
    x = F(x)
    s = 10 ** digits
    return F(isqrt(x.numerator * s * s * x.denominator), x.denominator * s)


def sqrt_upper(x, digits=30):
    x = F(x)
    s = 10 ** digits
    return F(isqrt(x.numerator * s * s * x.denominator) + 1, x.denominator * s)


def up(x, den=10 ** 6):
    """x rounded up to a multiple of 1/den (keeps the exact arithmetic of K3 small)."""
    return F(ceil(x * den), den)


def vsub(a, b):
    return tuple(i - j for i, j in zip(a, b))


def vneg(a):
    return tuple(-i for i in a)


def hop_apply(S, h, g):
    """(H g)(x) = sum_{z in S} h(z) g(x - z); g a dict site -> value (finite support)."""
    out = {}
    for z in S:
        for s, val in g.items():
            x = tuple(i + j for i, j in zip(s, z))
            out[x] = cadd(out.get(x, ZERO), cmul(h[z], val))
    return out


def weight(q, z):
    w = F(1)
    for qj, zj in zip(q, z):
        w *= qj ** zj
    return w


def rand_c(nonzero=False):
    while True:
        c = (F(random.randint(-5, 5), random.randint(1, 4)), F(random.randint(-5, 5), random.randint(1, 4)))
        if not nonzero or c != ZERO:
            return c


def rand_sites(d, n, r=3):
    return random.sample(list(itertools.product(range(-r, r + 1), repeat=d)), n)


def rand_stencil(d, symmetric, hermitian=False):
    base = rand_sites(d, 3, 2)
    S = set(base)
    if symmetric:
        S |= {vneg(z) for z in base}
    h = {z: rand_c(True) for z in S}
    if hermitian:
        for z in list(S):
            h[vneg(z)] = conj(h[z])
            if z == vneg(z):
                h[z] = (h[z][0], F(0))
    return sorted(S), h


def rand_vec(d, n=4):
    return {s: rand_c() for s in rand_sites(d, n)}


def inner(a, b):
    """<a, b> = sum conj(a(x)) b(x)."""
    tot = ZERO
    for s, val in a.items():
        if s in b:
            tot = cadd(tot, cmul(conj(val), b[s]))
    return tot


def eq_fn(a, b):
    return all(a.get(k, ZERO) == b.get(k, ZERO) for k in set(a) | set(b))


results = []


def line(name, ok, detail, control=False):
    if control:
        results.append(not ok)
        print(("FAIL (as required)  " if not ok else "PASS (CONTROL NOT DETECTED)  ") + name + "  " + detail)
    else:
        results.append(ok)
        print(("PASS  " if ok else "FAIL  ") + name + "  " + detail)


# K1
def k1(plant):
    count = 0
    for d in (1, 2):
        for _ in range(40):
            S, h = rand_stencil(d, symmetric=False)
            q = tuple(F(random.randint(1, 7), random.randint(1, 7)) for _ in range(d))
            y = rand_sites(d, 1)[0]
            hq = {z: rscale(weight(q, z) ** (-1 if plant else 1), h[z]) for z in S}
            for g in (rand_vec(d), {y: (F(1), F(0))}):
                a = {s: rscale(weight(q, vsub(s, y)), v) for s, v in g.items()}
                b = dict(g)
                for k in range(5):
                    if not eq_fn(a, {s: rscale(weight(q, vsub(s, y)), v) for s, v in b.items()}):
                        return False, f"d={d} k={k} S={S} q={q} y={y}"
                    a, b = hop_apply(S, hq, a), hop_apply(S, h, b)
                    count += 1
    return True, f"{count} identities exact"


line("K1", *k1(False))
line("NC-K1", *k1(True), control=True)


# K2a, K2b
def defect_hop(S, g, plant=False):
    return {z: csub(g[z], conj(g[z] if plant else g[vneg(z)])) for z in S}


def k2a(plant):
    count = 0
    for d in (1, 2):
        for _ in range(60):
            S, g = rand_stencil(d, symmetric=True)
            phi = rand_vec(d, 6)
            Aphi = hop_apply(S, g, phi)
            X = csub(inner(phi, Aphi), inner(Aphi, phi))
            Y = inner(phi, hop_apply(S, defect_hop(S, g, plant), phi))
            if X != Y or X[0] != 0:
                return False, f"d={d} S={S}"
            count += 1
    return True, f"{count} identities exact, real part 0"


line("K2a", *k2a(False))
line("NC-K2", *k2a(True), control=True)


OMEGA = (F(3, 5), F(4, 5))


def cpow(a, n):
    out = (F(1), F(0))
    for _ in range(abs(n)):
        out = cmul(out, a if n >= 0 else conj(a))
    return out


def plane_wave_cases():
    """Near-extremal data: g(1) = i omega r, g(-1) = 0, phi(x) = omega^x on a window (|omega| = 1)."""
    for L in (40, 200):
        for r in (F(1), F(7, 3)):
            g = {(1,): rscale(r, cmul((F(0), F(1)), OMEGA)), (-1,): ZERO}
            yield [(-1,), (1,)], g, {(x,): cpow(OMEGA, x) for x in range(L)}


def k2b(factor=None):
    """factor None: the line (lower bound of the defect sum). factor c: the control with c times an upper bound."""
    worst, count = F(0), 0
    cases = [] if factor is not None else [(lambda S_g: (S_g[0], S_g[1], rand_vec(d, 6)))(rand_stencil(d, True))
                                           for d in (1, 2) for _ in range(60)]
    for S, g, phi in cases + list(plane_wave_cases()):
        Aphi = hop_apply(S, g, phi)
        X = csub(inner(phi, Aphi), inner(Aphi, phi))
        rt = sqrt_lower if factor is None else sqrt_upper
        s_bd = sum(rt(nsq(v)) for v in defect_hop(S, g).values()) * (1 if factor is None else factor)
        n2 = sum(nsq(v) for v in phi.values())
        if n2 == 0 or s_bd <= 0:
            continue
        count += 1
        if nsq(X) > (s_bd * n2) ** 2:
            return False, f"S={S} |phi|^2={n2} (|X|/(s |phi|^2))^2 = {float(nsq(X) / (s_bd * n2) ** 2):.4f}"
        worst = max(worst, nsq(X) / (s_bd * n2) ** 2)
    return count > 0, f"{count} cases executed; largest (|X|/(s |phi|^2))^2 = {float(worst):.6f}"


line("K2b", *k2b())
line("NC-K2b", *k2b(F(4, 5)), control=True)


def k2c():
    count = 0
    for d in (1, 2):
        for _ in range(40):
            S, h = rand_stencil(d, symmetric=True, hermitian=True)
            q = tuple(F(random.randint(1, 7), random.randint(1, 7)) for _ in range(d))
            g = {z: rscale(weight(q, z), h[z]) for z in S}
            for z, v in defect_hop(S, g).items():
                w = weight(q, z)
                if nsq(v) != nsq(h[z]) * (w - 1 / w) ** 2:
                    return False, f"d={d} S={S} z={z}"
                count += 1
    return True, f"{count} offsets exact"


line("K2c", *k2c())


# Certified bounds of exp
def psum(x, K):
    tot, term = F(0), F(1)
    for k in range(K + 1):
        tot += term
        term = term * x / (k + 1)
    return tot


def exp_lower(x):
    """A rational lower bound of exp(x), x >= 0."""
    assert x >= 0
    return psum(x, 60 + 4 * ceil(x))


def exp_upper(x):
    """A rational upper bound of exp(x), x >= 0: 1/P_K(-x), K odd and >= x, P_K(-x) > 0; rounded up."""
    assert x >= 0
    K = 61 + 4 * ceil(x)
    K += 1 - K % 2
    p = psum(-x, K)
    assert K % 2 == 1 and K >= x and p > 0
    return up(1 / p, 10 ** 12)


def rhs_upper(kind, beta, t):
    """Upper bound of the right-hand factor: exp(2|t| beta), or a control's variant."""
    if kind == "half":
        return exp_upper(up(abs(t) * beta))
    if kind == "signed" and t * beta < 0:
        return up(1 / exp_lower(-2 * t * beta), 10 ** 12)
    return exp_upper(up(2 * abs(t) * beta))


# K3 on matrices
def mat_vec(A, v):
    out = []
    for row in A:
        tot = ZERO
        for a, x in zip(row, v):
            tot = cadd(tot, cmul(a, x))
        out.append(tot)
    return out


def mat_mul(A, B):
    n = len(A)
    return [[sum_c(cmul(A[i][k], B[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]


def sum_c(it):
    tot = ZERO
    for v in it:
        tot = cadd(tot, v)
    return tot


def skew_part(A):
    """A - A* (anti-Hermitian)."""
    n = len(A)
    return [[csub(A[i][j], conj(A[j][i])) for j in range(n)] for i in range(n)]


def defect_form(A, phi):
    """<phi, (A - A*) phi> = <phi, A phi> - <A phi, phi>."""
    return sum_c(cmul(conj(a), b) for a, b in zip(phi, mat_vec(skew_part(A), phi)))


def beta_trace_bounds(A):
    """(lower, upper) for |A - A*|/2 through tr K^16, K = -i (A - A*) Hermitian: (tr/n)^(1/16) <= |K| <= tr^(1/16)."""
    n = len(A)
    K = [[cmul((F(0), F(-1)), v) for v in row] for row in skew_part(A)]
    P = K
    for _ in range(4):
        P = mat_mul(P, P)
    tr = sum_c(P[i][i] for i in range(n))
    assert tr[1] == 0 and tr[0] >= 0
    lo, hi = tr[0] / n, tr[0]
    for _ in range(4):
        lo, hi = sqrt_lower(lo), sqrt_upper(hi)
    return lo / 2, up(hi / 2)


def evolve_lower(A, u0, t, with_i=True):
    """(low, |u0|^2): low <= |u(t)| for u' = i A u (or u' = A u), u(0) = u0, through a Taylor polynomial."""
    M_up = up(sqrt_upper(sum(nsq(v) for row in A for v in row)))
    a = abs(t) * M_up
    N = 12
    while a >= N + 2 or a ** (N + 1) / factorial(N + 1) / (1 - a / (N + 2)) > F(1, 10 ** 12):
        N += 1
    term, p = list(u0), list(u0)
    for k in range(1, N + 1):
        coef = (F(0), t / k) if with_i else (t / k, F(0))
        term = [cmul(coef, v) for v in mat_vec(A, term)]
        p = [cadd(x, y) for x, y in zip(p, term)]
    f2 = sum(nsq(v) for v in u0)
    r = up(a ** (N + 1) / factorial(N + 1) / (1 - a / (N + 2)) * sqrt_upper(f2), 10 ** 15)
    return sqrt_lower(sum(nsq(v) for v in p)) - r, f2


def cvec(n, nonzero_all=False):
    return [rand_c(nonzero_all) for _ in range(n)]


def family_f1():
    for c in (F(1, 2), F(-3, 4), F(1, 3)):
        n = 3
        H = [[ZERO] * n for _ in range(n)]
        for i in range(n):
            H[i][i] = (F(random.randint(-4, 4), 3), F(0))
            for j in range(i + 1, n):
                H[i][j] = rscale(F(1, 2), rand_c())
                H[j][i] = conj(H[i][j])
        A = [[cadd(H[i][j], (F(0), c) if i == j else ZERO) for j in range(n)] for i in range(n)]
        u0 = cvec(n, True)
        yield f"F1 c={c}", A, abs(c), u0, [u0], (F(1, 3), F(-1, 2), F(1), F(-3, 2))


def family_f2():
    for _ in range(3):
        n = 4
        diag = [rand_c(True) for _ in range(n)]
        A = [[diag[i] if i == j else ZERO for j in range(n)] for i in range(n)]
        beta = max(abs(v[1]) for v in diag)
        k = max(range(n), key=lambda i: abs(diag[i][1]))
        e = [(F(1), F(0)) if i == k else ZERO for i in range(n)]
        yield "F2", A, beta, e, [cvec(n, True), e], (F(1, 3), F(-1, 2), F(1), F(-3, 2))


def family_f3():
    one, im = (F(1), F(0)), (F(0), F(1))
    for w, times in ((F(3), (F(1, 50), F(-1, 50), F(1, 3), F(-1, 3))), (F(1, 5), (F(1, 50), F(-1, 50), F(1, 3))),
                     (F(100), (F(1, 50), F(-1, 50)))):
        A = [[ZERO, (w, F(0))], [(1 / w, F(0)), ZERO]]
        yield f"F3 w={w}", A, abs(w - 1 / w) / 2, [one, im], [[one, ZERO], [one, im], [one, conj(im)]], times


def family_f4():
    for n in (3, 4, 3, 4):
        A = [[rscale(F(1, 4), rand_c()) for _ in range(n)] for _ in range(n)]
        lo, hi = beta_trace_bounds(A)
        yield f"F4 n={n} beta in [{float(lo):.4f}, {float(hi):.4f}]", A, hi, None, [cvec(n, True), cvec(n, True)], \
            (F(1, 3), F(-1, 2), F(1), F(-3, 2))


FAMILIES = (family_f1, family_f2, family_f3, family_f4)


def k3h():
    count, attained = 0, 0
    for fam in FAMILIES:
        for name, A, beta, witness, _, _ in fam():
            n = len(A)
            for phi in [cvec(n) for _ in range(20)]:
                n2 = sum(nsq(v) for v in phi)
                if nsq(defect_form(A, phi)) > (2 * beta * n2) ** 2:
                    return False, f"{name}: beta not admissible"
                count += 1
            if witness is not None:
                n2 = sum(nsq(v) for v in witness)
                if n2 == 0 or nsq(defect_form(A, witness)) != (2 * beta * n2) ** 2:
                    return False, f"{name}: beta not attained on the witness"
                attained += 1
    return True, f"{count} admissibility checks exact; beta attained exactly for {attained} matrices (F1, F2, F3)"


line("K3h", *k3h())


def k3(kind="std", only=None, beta_scale=F(1)):
    """kind 'std': the line. Other kinds and beta_scale: controls (a certified violation returns False)."""
    count, worst = 0, {}
    for fam in FAMILIES:
        if only is not None and fam not in only:
            continue
        for name, A, beta, _, starts, times in fam():
            for u0 in starts:
                for t in times:
                    low, f2 = evolve_lower(A, u0, t)
                    if low <= 0 or f2 == 0:
                        return False, f"{name} t={t}: case not executable (lower bound of |u(t)| not positive)"
                    ratio = low ** 2 / (rhs_upper(kind, beta * beta_scale, t) * f2)
                    count += 1
                    if ratio > 1:
                        return False, f"{name} t={t}: certified ratio {float(ratio):.6f} > 1 after {count} case(s)"
                    worst[name[:2]] = max(worst.get(name[:2], F(0)), ratio)
    detail = ", ".join(f"{k} {float(v):.10f}" for k, v in sorted(worst.items()))
    return count > 0, f"{count} cases, all executed; largest certified ratio per family: {detail}"


line("K3", *k3())
line("NC-K3a", *k3("half", only=(family_f1,)), control=True)
line("NC-K3b", *k3("signed", only=(family_f1,)), control=True)
line("NC-K3c", *k3(only=(family_f3,), beta_scale=F(1, 2)), control=True)
one_c = (F(1), F(0))
low, f2 = evolve_lower([[one_c, ZERO], [ZERO, ZERO]], [one_c, ZERO], F(1, 2), with_i=False)
line("NC-K3d", not (low > 0 and low ** 2 > rhs_upper("std", F(0), F(1, 2)) * f2),
     f"u' = A u: certified |u(1/2)|^2 >= {float(low ** 2):.4f} against exp(0) |u(0)|^2 = 1", control=True)


# K2K3: the composite of revision 1 (beta from the defect sum of K2), every case executed
def k2k3_case(S, g, f, t, half=False):
    M_up = up(sum(sqrt_upper(nsq(v)) for v in g.values()))
    beta_up = up(sum(sqrt_upper(nsq(v)) for v in defect_hop(S, g).values()) / 2)
    if half:
        beta_up = beta_up / 2
    a = abs(t) * M_up
    N = 12
    while a >= N + 2 or a ** (N + 1) / factorial(N + 1) / (1 - a / (N + 2)) > F(1, 10 ** 12):
        N += 1
    term, p = dict(f), dict(f)
    for k in range(1, N + 1):
        term = {s: cmul((F(0), t / k), v) for s, v in hop_apply(S, g, term).items()}
        for s, v in term.items():
            p[s] = cadd(p.get(s, ZERO), v)
    f2 = sum(nsq(v) for v in f.values())
    r = up(a ** (N + 1) / factorial(N + 1) / (1 - a / (N + 2)) * sqrt_upper(f2), 10 ** 15)
    low = sqrt_lower(sum(nsq(v) for v in p.values())) - r
    if low <= 0 or f2 == 0:
        return None, low, N
    return low ** 2 / (exp_upper(up(2 * abs(t) * beta_up)) * f2), low, N


def k2k3():
    count, worst = 0, F(0)
    cases = []
    for d in (1, 2):
        for _ in range(6):
            S, g = rand_stencil(d, symmetric=True)
            g = {z: rscale(F(1, 8), v) for z, v in g.items()}
            f = rand_vec(d, 2)
            if any(v != ZERO for v in f.values()):
                cases += [(S, g, f, t) for t in (F(1, 3), F(-1, 2), F(1), F(-3, 2))]
    S = [(-1,), (1,)]
    for qv in (F(100), F(3), F(1, 5)):
        g = {z: (weight((qv,), z), F(0)) for z in S}
        cases += [(S, g, {(0,): (F(1), F(0))}, t) for t in (F(1, 50), F(-1, 50))]
    for S, g, f, t in cases:
        ratio, _, _ = k2k3_case(S, g, f, t)
        if ratio is None:
            return False, f"S={S} t={t}: case not executable"
        if ratio > 1:
            return False, f"S={S} t={t}: certified ratio {float(ratio):.6f} > 1"
        count += 1
        worst = max(worst, ratio)
    return count > 0, f"{count} cases, all executed; largest certified ratio {float(worst):.6f}"


line("K2K3", *k2k3())
S1 = [(-1,), (1,)]
ratio, low, N = k2k3_case(S1, {z: (weight((F(100),), z), F(0)) for z in S1}, {(0,): (F(1), F(0))}, F(1, 50), half=True)
line("NC-K2K3", not (ratio is not None and ratio > 1),
     f"lower|p_{N}|^2 = {float(low ** 2):.4f} against exp(|t| B) = e^(9999/5000) ~ 7.388", control=True)

# K4
line("K4a", all(factorial(n + 1) * (n + 2) ** m <= factorial(n + 1 + m) for n in range(9) for m in range(61)),
     "549 inequalities exact")


def majorant(x, n, j, plant=None):
    x0 = x / 2 ** j
    tail = 0 if plant == "notail" else \
        x0 ** (n + 1) / (factorial(n + 1) * (1 - x0 / (n + (3 if plant == "n+3" else 2))))
    return (sum(x0 ** k / factorial(k) for k in range(n + 1)) + tail) ** (2 ** j)


def k4b(plant=None):
    """E_{n,j}(x) >= 1/P_K(-x) >= exp(x), K = 301 odd, K >= x, P_K(-x) > 0. Returns the smallest E P_K(-x) as well."""
    count, K, tight = 0, 301, None
    for n in range(6):
        for j in range(4):
            top = (n + 2) * 2 ** j
            for x in [F(0)] + [top * F(i, 16) for i in range(1, 16)] + [top - F(1, 1000)]:
                p = psum(-x, K)
                if not (K >= x and p > 0):
                    return False, f"n={n} j={j} x={x}: no certified upper bound of exp"
                prod = majorant(x, n, j, plant) * p
                if prod < 1:
                    return False, f"n={n} j={j} x={x}: E P_K(-x) = {float(prod):.6f} < 1"
                count += 1
                if x > 0 and (tight is None or prod < tight[0]):
                    tight = (prod, n, j, x)
    return True, (f"{count} points exact against 1/P_301(-x); smallest E P_301(-x) - 1 at x > 0: "
                  f"{float(tight[0] - 1):.3e} (n={tight[1]} j={tight[2]} x={tight[3]})")


def k4_plant_below_exp():
    """The planted majorant (n + 3) against the lower bound P_80(x) of exp(x)."""
    for n in range(6):
        for j in range(4):
            x = F(1, 8)
            if psum(x, 80) > majorant(x, n, j, "n+3"):
                return False, f"n={n} j={j} x={x}"
    return True, "not below exp at any point tried"


line("K4b", *k4b())
line("NC-K4", *k4_plant_below_exp(), control=True)
line("NC-K4c", *k4b("notail"), control=True)

# E
okE = True
for _ in range(2000):
    re, im, D = random.randint(-50, 50), random.randint(-50, 50), random.randint(1, 30)
    okE = okE and F(re * re + im * im, D * D) <= F(abs(re) + abs(im), D) ** 2
line("E", okE, "2000 cases exact")

overall = all(results)
print("OVERALL " + ("PASS" if overall else "FAIL"))
sys.exit(0 if overall else 1)
