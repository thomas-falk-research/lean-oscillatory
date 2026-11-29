#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Registered numeric test of batch FRG (docs/prereg/2026-11-29-FRG.md). Floating-point falsification only (mpmath,
60 digits): no enclosure; tooling, never evidence for a Lean theorem.

Models (Hermitian on S = -S): M1 d=1, S={-1,0,1}, h(1)=(1+2i)/3, h(-1)=conj, h(0)=1/5; M2 d=2 triangular,
h(+-e1)=h(+-e2)=1/2, h(+-(e1+e2))=alpha/2, alpha in {0, 1/(2 sqrt 2), -0.7}; M3 d=2, S={+-e1, +-(e1-2e2), 0},
complex h(e1)=0.3-0.4i, h(e1-2e2)=0.25i, h(0)=-0.6 (an offset of range 2 and an imaginary hop).
Two independent computations of u(t, x) for the datum delta_0:
  series  u_S(t, x) = sum_{k <= 120} (it)^k/k! (H^k delta_0)(x), H^k by the coordinate formula of hopApply
          (tail at R = |t| M <= 8.1 below R^121/121! < 1e-88);
  kernel  u_K(t, x) = (2pi)^(-d) int_{[-pi,pi]^d} exp(i(t P(k) + x.k)) dk, P(k) = sum h(z) e^{-i z.k}, by the
          trapezoidal rule on Q points per axis, Q = 128 (d = 1) or 160 (d = 2). Resolution argument: the rule is
          exact up to aliasing, the error is sum_{m != 0} |u(t, x + Q m)|, and |u(t, y)| <= R^n/n! with n the least
          number of hops reaching y; n >= (Q - 3)/2 >= 62 (d = 1, R <= 5.1) or >= 78 (d = 2) gives < 1e-45.
          A-posteriori: Q doubled at one (t, x) per model (lessons 16).
Criteria (one PASS/FAIL line each; OVERALL PASS iff every criterion PASSes and every control FAILs its criterion):
  K   FRG-K: |u_S - u_K| <= 1e-40 at every model, t in {-2.5, -0.3, 0.7, 3}, |x_j| <= 3; Q-doubling change <= 1e-40.
  T   FRG-T: |u_S(t,x) - sum_{k<=N} ...| <= (|t| M)^(N+1)/(N+1)! for N in {0,1,2,5,10,20}, same data, and the bound
      is below the trivial bound 2 for at least one datum per model with N >= 1 (regime check, lessons 47).
  N   FRG-N: sum_x |u_S(t, x)|^2 = 1 within 1e-40, summed over every site of the support of the truncated series.
  E   FRG-E at d = 1: the series solves the equation: the centred difference quotient of u_S in t at t0 = 0.7 equals
      i (H u_S(t0))(x) within 1e-20 (step 1e-12).
Controls (each must FAIL its criterion): CT (mass M replaced by M/2 in T), CK (kernel with -t in place of t),
  CN (non-Hermitian h: M1 with h(-1) = h(1) instead of its conjugate; norm at t = 3), CTN (the same non-Hermitian h
  in T: the unitary Taylor bound without e^R).
"""
import itertools, sys, time
import mpmath as mp

mp.mp.dps = 60
T0 = time.time()
RESULTS = []


def line(name, ok, detail):
    RESULTS.append((name, ok))
    print(f"{name}: {'PASS' if ok else 'FAIL'}  {detail}", flush=True)


def models():
    a = 1 / (2 * mp.sqrt(2))
    m1 = (1, {(1,): mp.mpc(1, 2) / 3, (-1,): mp.mpc(1, -2) / 3, (0,): mp.mpf(1) / 5})
    out = [("M1", m1)]
    for al in (mp.mpf(0), a, mp.mpf("-0.7")):
        h = {(1, 0): mp.mpf(1) / 2, (-1, 0): mp.mpf(1) / 2, (0, 1): mp.mpf(1) / 2, (0, -1): mp.mpf(1) / 2,
             (1, 1): al / 2, (-1, -1): al / 2}
        out.append((f"M2(alpha={mp.nstr(al, 6)})", (2, h)))
    h3 = {(1, 0): mp.mpc("0.3", "-0.4"), (-1, 0): mp.mpc("0.3", "0.4"), (1, -2): mp.mpc(0, "0.25"),
          (-1, 2): mp.mpc(0, "-0.25"), (0, 0): mp.mpf("-0.6")}
    out.append(("M3", (2, h3)))
    return out


def hermitian(h):
    return all(tuple(-c for c in z) in h and abs(h[tuple(-c for c in z)] - mp.conj(v)) == 0 for z, v in h.items())


def mass(h):
    return sum(abs(v) for v in h.values())


def apply_h(h, g):
    """(H g)(x) = sum_z h(z) g(x - z), g a dict site -> value (finite support)."""
    out = {}
    for y, gy in g.items():
        for z, hz in h.items():
            x = tuple(a + b for a, b in zip(y, z))
            out[x] = out.get(x, 0) + hz * gy
    return out


def powers(h, d, K):
    g = {(0,) * d: mp.mpc(1)}
    ps = [g]
    for _ in range(K):
        g = apply_h(h, g)
        ps.append(g)
    return ps


def series(ps, t, x, N=None):
    N = len(ps) - 1 if N is None else N
    s, c = mp.mpc(0), mp.mpc(1)
    for k in range(N + 1):
        if k:
            c *= 1j * t / k
        s += c * ps[k].get(x, 0)
    return s


def grid(h, d, Q):
    """The trapezoidal nodes k of [-pi, pi)^d with P(k)."""
    pts = [-mp.pi + 2 * mp.pi * j / Q for j in range(Q)]
    out = []
    for k in itertools.product(pts, repeat=d):
        P = sum(v * mp.exp(-1j * sum(zj * kj for zj, kj in zip(z, k))) for z, v in h.items())
        out.append((k, P))
    return out


def kernel(g, d, t, x, sign=1):
    s = mp.mpc(0)
    for k, P in g:
        s += mp.exp(1j * (sign * t * P + sum(xj * kj for xj, kj in zip(x, k))))
    return s / len(g)


def qsize(d):
    return 128 if d == 1 else 160


TS = [mp.mpf("-2.5"), mp.mpf("-0.3"), mp.mpf("0.7"), mp.mpf(3)]
NS = [0, 1, 2, 5, 10, 20]
KMAX = 120


def sites(d, r=3):
    return list(itertools.product(range(-r, r + 1), repeat=d))


def run_T(name, h, d, ps, mscale=1):
    M = mass(h) * mscale
    worst, regime = mp.mpf(0), False
    for t in TS:
        for x in sites(d):
            u = series(ps, t, x)
            for N in NS:
                bound = (abs(t) * M) ** (N + 1) / mp.factorial(N + 1)
                err = abs(u - series(ps, t, x, N))
                if bound > 0:
                    worst = max(worst, err / bound)
                if N >= 1 and bound < 2:
                    regime = True
    return worst, regime


def main():
    ok_all = True
    # K, T, N, E on the Hermitian models
    kw, kq, tw, nw = mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(0)
    regimes = []
    for name, (d, h) in models():
        if not hermitian(h):
            line("setup", False, f"{name} not Hermitian")
            return 1
        ps = powers(h, d, KMAX)
        M = mass(h)
        g = grid(h, d, qsize(d))
        for t in TS:
            for x in (sites(d) if d == 1 else sites(d, 2)):
                uS = series(ps, t, x)
                uK = kernel(g, d, t, x)
                kw = max(kw, abs(uS - uK))
                if t == TS[-1] and x == (0,) * d:
                    kq = max(kq, abs(kernel(grid(h, d, 2 * qsize(d)), d, t, x) - uK))
        w, reg = run_T(name, h, d, ps)
        tw = max(tw, w)
        regimes.append(reg)
        support = set().union(*ps)
        for t in (mp.mpf(3), mp.mpf("-2.5")):
            tot = sum(abs(series(ps, t, x)) ** 2 for x in support)
            nw = max(nw, abs(tot - 1))
        print(f"  {name}: d={d} M={mp.nstr(M, 8)} done at {time.time() - T0:.1f}s", flush=True)
    line("K", kw <= mp.mpf("1e-40") and kq <= mp.mpf("1e-40"),
         f"max |series - kernel| = {mp.nstr(kw, 3)}; Q-doubling change {mp.nstr(kq, 3)}")
    line("T", tw <= 1 and all(regimes), f"max error/bound = {mp.nstr(tw, 6)}; regime datum per model: {regimes}")
    line("N", nw <= mp.mpf("1e-40"), f"max |norm^2 - 1| = {mp.nstr(nw, 3)}")
    # E: difference quotient at d = 1
    d, h = models()[0][1]
    ps = powers(h, d, KMAX)
    t0, eps = mp.mpf("0.7"), mp.mpf("1e-12")
    ew = mp.mpf(0)
    for x in sites(1):
        dq = (series(ps, t0 + eps, x) - series(ps, t0 - eps, x)) / (2 * eps)
        Hu = sum(hz * series(ps, t0, tuple(a - b for a, b in zip(x, z))) for z, hz in h.items())
        ew = max(ew, abs(dq - 1j * Hu))
    line("E", ew <= mp.mpf("1e-20"), f"max |difference quotient - iHu| = {mp.nstr(ew, 3)}")
    # Controls
    worst = mp.mpf(0)
    for name, (d, h) in models():
        w, _ = run_T(name, h, d, powers(h, d, KMAX), mscale=mp.mpf(1) / 2)
        worst = max(worst, w)
    c_ct = worst <= 1
    line("CT", c_ct, f"(control, must FAIL) mass M/2: max error/bound = {mp.nstr(worst, 6)}")
    d, h = models()[1][1]  # triangular alpha = 0
    ps = powers(h, d, KMAX)
    g = grid(h, d, qsize(d))
    cw = max(abs(series(ps, t, x) - kernel(g, d, t, x, sign=-1)) for t in TS for x in sites(d, 1))
    c_ck = cw <= mp.mpf("1e-40")
    line("CK", c_ck, f"(control, must FAIL) kernel with -t: max |series - kernel| = {mp.nstr(cw, 3)}")
    hn = {(1,): mp.mpc(1, 2) / 3, (-1,): mp.mpc(1, 2) / 3, (0,): mp.mpf(1) / 5}
    psn = powers(hn, 1, KMAX)
    totn = sum(abs(series(psn, mp.mpf(3), x)) ** 2 for x in set().union(*psn))
    c_cn = abs(totn - 1) <= mp.mpf("1e-40")
    line("CN", c_cn, f"(control, must FAIL) non-Hermitian h: norm^2 at t = 3 is {mp.nstr(totn, 8)}")
    wn, _ = run_T("CTN", hn, 1, psn)
    c_ctn = wn <= 1
    line("CTN", c_ctn, f"(control, must FAIL) non-Hermitian h in T: max error/bound = {mp.nstr(wn, 6)}")
    crit = all(ok for n, ok in RESULTS if n in ("K", "T", "N", "E"))
    ctrl = not (c_ct or c_ck or c_cn or c_ctn)
    print(f"OVERALL: {'PASS' if crit and ctrl else 'FAIL'}  (criteria {'PASS' if crit else 'FAIL'}, controls "
          f"{'as required' if ctrl else 'NOT as required'}; {time.time() - T0:.1f}s; mpmath {mp.__version__}, "
          f"Python {sys.version.split()[0]})")
    return 0 if crit and ctrl else 1


if __name__ == "__main__":
    sys.exit(main())
