# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
r"""Interface checks of the blueprint of batch CONE (docs/proof-CONE.md, Blueprint/FiniteRangeCone.lean).

Standard library only; run as `python3 -I numerics/review/cone_interface_checks.py`. Exact rational arithmetic
(complex numbers are pairs of Fractions); square roots and exponentials only through rational one-sided bounds.
Re-implements hopApply, coneWeight, coneRate, coneGaussRate and coneExpMajorant from their Lean text. Proves nothing.

Lines:
  K1  conjugation: H_q^k (w(. - y) g) == w(. - y) H^k g exactly, random hoppings (not Hermitian), random finitely
      supported g, k <= 4, d = 1, 2; and the same at g = delta_y (where w(. - y) delta_y = delta_y).
  K2a defect identity: <phi, A phi> - <A phi, phi> == <phi, D phi> exactly, D the hopping z -> g(z) - conj g(-z) on a
      symmetric S (the inner product is conjugate-linear in its first argument); the left side has real part 0.
  K2b defect bound: |<phi, A phi> - <A phi, phi>| <= (sum_z |g(z) - conj g(-z)|) |phi|^2 (rational lower bound of the
      square roots on the right).
  K2c for Hermitian h and g = h w_q: |g(z) - conj g(-z)|^2 == |h(z)|^2 (w_q(z) - 1/w_q(z))^2 exactly (so the defect
      sum is 2 B_q).
  K3  growth, on general (non-Hermitian) hoppings and both signs of t: with p_N the Taylor polynomial of the
      solution and r_N >= |v(t) - p_N| in l2 (geometric tail of the exponential series with M = hopMass),
      (lower|p_N| - r_N)^2 <= upper[exp(2 |t| beta)] |f|^2, beta = half the defect sum.
  K4a factorials: (n+1)! (n+2)^m <= (n+1+m)! for n <= 8, m <= 60.
  K4b majorant: sum_{k <= K} x^k/k! <= E_{n,j}(x) exactly, K = 80, on a grid with x/2^j < n + 2.
  E   |c/D|^2 <= ((|Re c| + |Im c|)/D)^2 on random Gaussian integers.
Negative controls (each must FAIL its line):
  NC-K1  K1 with the weight w(z)^-1 in the conjugated hopping.
  NC-K2  K2a with D built from g(z) - conj g(z).
  NC-K3  K3 with beta halved, on the cone data h(+-1) = 1, q = 100, t = 1/50 (sanity layer, bite_weighted_factor).
  NC-K4  K4b with 1 - x0/(n+3) in place of 1 - x0/(n+2), at small x0.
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


def k2b():
    worst = F(0)
    for d in (1, 2):
        for _ in range(60):
            S, g = rand_stencil(d, symmetric=True)
            phi = rand_vec(d, 6)
            Aphi = hop_apply(S, g, phi)
            X = csub(inner(phi, Aphi), inner(Aphi, phi))
            s_low = sum(sqrt_lower(nsq(v)) for v in defect_hop(S, g).values())
            n2 = sum(nsq(v) for v in phi.values())
            if n2 == 0:
                continue
            if nsq(X) > (s_low * n2) ** 2:
                return False, f"d={d} S={S}"
            if s_low > 0:
                worst = max(worst, nsq(X) / (s_low * n2) ** 2)
    return True, f"120 cases; max (|X|/(s |phi|^2))^2 = {float(worst):.4f} (diagnostic)"


line("K2b", *k2b())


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


# K3
def exp_upper(x):
    """A rational upper bound of exp(x), x >= 0: (sum_{k<=24} x0^k/k! + geometric tail)^(2^j), x0 = x/2^j <= 1,
    rounded up at each squaring."""
    j = 0
    while x / 2 ** j > 1:
        j += 1
    x0 = x / 2 ** j
    s = up(sum(x0 ** k / factorial(k) for k in range(25)) + x0 ** 25 / (factorial(25) * (1 - x0 / 26)), 10 ** 12)
    for _ in range(j):
        s = up(s * s, 10 ** 12)
    return s


def k3_case(S, g, f, t, half=False):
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
    return low <= 0 or low ** 2 <= exp_upper(up(2 * abs(t) * beta_up)) * f2, low, N


def k3():
    count = 0
    for d in (1, 2):
        for _ in range(6):
            S, g = rand_stencil(d, symmetric=True)
            g = {z: rscale(F(1, 8), v) for z, v in g.items()}
            f = rand_vec(d, 2)
            for t in (F(1, 3), F(-1, 2), F(1), F(-3, 2)):
                ok, _, _ = k3_case(S, g, f, t)
                if not ok:
                    return False, f"d={d} S={S} t={t}"
                count += 1
    S = [(-1,), (1,)]
    for qv in (F(100), F(3), F(1, 5)):
        g = {z: (weight((qv,), z), F(0)) for z in S}
        for t in (F(1, 50), F(-1, 50)):
            ok, _, _ = k3_case(S, g, {(0,): (F(1), F(0))}, t)
            if not ok:
                return False, f"cone q={qv} t={t}"
            count += 1
    return True, f"{count} cases"


line("K3", *k3())
S1 = [(-1,), (1,)]
ok, low, N = k3_case(S1, {z: (weight((F(100),), z), F(0)) for z in S1}, {(0,): (F(1), F(0))}, F(1, 50), half=True)
line("NC-K3", ok, f"lower|p_{N}|^2 = {float(low ** 2):.4f} against exp(|t| B) = e^(9999/5000) ~ 7.388", control=True)

# K4
line("K4a", all(factorial(n + 1) * (n + 2) ** m <= factorial(n + 1 + m) for n in range(9) for m in range(61)),
     "549 inequalities exact")


def majorant(x, n, j, plant=False):
    x0 = x / 2 ** j
    return (sum(x0 ** k / factorial(k) for k in range(n + 1))
            + x0 ** (n + 1) / (factorial(n + 1) * (1 - x0 / (n + (3 if plant else 2))))) ** (2 ** j)


def k4b(plant):
    count = 0
    for n in range(6):
        for j in range(4):
            top = (n + 2) * 2 ** j
            grid = [F(1, 8)] if plant else [F(0)] + [top * F(i, 16) for i in range(1, 16)] + [top - F(1, 1000)]
            for x in grid:
                if sum(x ** k / factorial(k) for k in range(81)) > majorant(x, n, j, plant):
                    return False, f"n={n} j={j} x={x}"
                count += 1
    return True, f"{count} points exact"


line("K4b", *k4b(False))
line("NC-K4", *k4b(True), control=True)

# E
okE = True
for _ in range(2000):
    re, im, D = random.randint(-50, 50), random.randint(-50, 50), random.randint(1, 30)
    okE = okE and F(re * re + im * im, D * D) <= F(abs(re) + abs(im), D) ** 2
line("E", okE, "2000 cases exact")

overall = all(results)
print("OVERALL " + ("PASS" if overall else "FAIL"))
sys.exit(0 if overall else 1)
