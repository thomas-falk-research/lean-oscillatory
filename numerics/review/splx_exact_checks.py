# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Exact pre-freeze check of the SPLX certificate (batch SPLX, session 20; run before registration, so not a
pre-registered test: `docs/prereg/2026-11-30-SPLX.md`).

The certificate with the SPL-N conventions (32 series terms).

Mirrors OscInt/Front/StationaryLeadingSharpCellsCore.lean term for term for the kernel centre (splnC_re, splnC_im,
splnC_Iq, splnC_s0, splnC_s1, splnC_pad, splnC_cellOK, splnC_chain, splnC_lowOK) and adds the enclosures of
k1 = E + x k2 and k2 = i(L - F) that the SPLX route needs. Stdlib only; Fraction arithmetic; no floating point
decides anything. Exit 0 iff every check passes; every negative control must fail.
"""
import sys
from fractions import Fraction as Q
from math import factorial

CELLS_LEFT = [['1/2', '31/40'], ['31/40', '21/20'], ['21/20', '53/40'], ['53/40', '117/80'], ['117/80', '49/32'], ['49/32', '501/320'], ['501/320', '1013/640'], ['1013/640', '8/5']]
CELLS_RIGHT = [['33/20', '4271/2560'], ['4271/2560', '2159/1280'], ['2159/1280', '1103/640'], ['1103/640', '115/64'], ['115/64', '311/160'], ['311/160', '179/80'], ['179/80', '113/40'], ['113/40', '273/80'], ['273/80', '4']]

N = 32
s0 = Q(1772453850905516, 10**15)
s1 = s0 + Q(1, 10**15)
sm = (s0 + s1) / 2
hs = (s1 - s0) / 2

def Iq(j, x):
    return x ** (2 * j + 3) / (2 ** j * factorial(j) * ((2 * j + 1) * (2 * j + 2) * (2 * j + 3)))

def sumR(x, n):
    return sum((Iq(4 * k + 1, x) - Iq(4 * k + 3, x) for k in range(n)), Q(0))

def sumJ(x, n):
    return sum((Iq(4 * k, x) - Iq(4 * k + 2, x) for k in range(n)), Q(0))

def k0re(s, x):
    return x - s * x ** 2 / 4 + sumR(x, 8)

def k0im(s, x):
    return s * x ** 2 / 4 - sumJ(x, 8)

def endOK(B, x):
    return B >= 0 and all(k0re(s, x) ** 2 + k0im(s, x) ** 2 <= B ** 2 for s in (s0, s1))

def pad(a, b):
    return (b - a) ** 2 / (4 * a)

def cellOK(q, c):
    a, b = c
    return (Q(1, 2) <= a <= b <= 4 and endOK(q - pad(a, b) - 2 * Iq(32, a), a)
            and endOK(q - pad(a, b) - 2 * Iq(32, b), b))

def chain(c, L, d):
    for (p1, p2) in L:
        if not p1 <= c:
            return False
        if d <= p2:
            return True
        c = p2
    return False

def lowOK(thr, x):
    """Strict lower bound thr < |k0(x)|: as splnC_lowOK with thr in place of 72197399/10^8."""
    T = thr + 2 * Iq(32, x) + (s1 - s0) * x ** 2 / 4
    return T ** 2 < k0re(sm, x) ** 2 + k0im(sm, x) ** 2

# E(x) = exp(i x^2/2) = sum_{n<N} (i x^2/2)^n/n! + e_E,  |e_E| <= 2 (x^2/2)^N / N!   (x <= 4)
def Epoly(x):
    re = im = Q(0)
    for n in range(N):
        t = (x * x / 2) ** n / factorial(n)
        r = n % 4
        if r == 0: re += t
        elif r == 1: im += t
        elif r == 2: re -= t
        else: im -= t
    return re, im

def eE(x):
    return 2 * (x * x / 2) ** N / factorial(N)

# F(x) = int_0^x E = sum_{n<N} i^n x^{2n+1}/(2^n n! (2n+1)) + e_F, |e_F| <= 2 x^{2N+1}/(2^N N! (2N+1))
def Fpoly(x):
    re = im = Q(0)
    for n in range(N):
        t = x ** (2 * n + 1) / (2 ** n * factorial(n) * (2 * n + 1))
        r = n % 4
        if r == 0: re += t
        elif r == 1: im += t
        elif r == 2: re -= t
        else: im -= t
    return re, im

def eF(x):
    return 2 * x ** (2 * N + 1) / (2 ** N * factorial(N) * (2 * N + 1))

def l1(z):
    return abs(z[0]) + abs(z[1])

def encl(x):
    """Rational centres at s = sm and radii (l1-norm upper bounds of the error) for k0, k1, k2 at x."""
    Fr, Fi = Fpoly(x)
    Er, Ei = Epoly(x)
    P0 = (k0re(sm, x), k0im(sm, x))
    r0 = 2 * Iq(32, x) + hs * x * x / 2          # Taylor + |s - sm| * |D|_1, |D|_1 = x^2/2
    P2 = (-sm / 2 + Fi, sm / 2 - Fr)              # i(L - F), L = s(1+i)/2
    r2 = eF(x) + hs                               # |s - sm| * |(-1/2, 1/2)|_1
    P1 = (Er + x * P2[0], Ei + x * P2[1])         # E + x k2
    r1 = eE(x) + x * r2
    return P0, r0, P1, r1, P2, r2

def reconjmul(a, b):
    return a[0] * b[0] + a[1] * b[1]

def G1_bounds(x):
    """Rational lower and upper bounds of G'(x) = 2 Re(conj k0 k1)."""
    P0, r0, P1, r1, P2, r2 = encl(x)
    c = 2 * reconjmul(P0, P1)
    e = 2 * (r0 * (l1(P1) + r1) + l1(P0) * r1)
    return c - e, c + e

def G2_cell_upper(m, h):
    """Upper bound of G''(x) = 2(|k1|^2 + Re(conj k0 k2)) for |x - m| <= h, from point data at m and
    |k0'| = |k1|, |k1'| = |k2| <= 2/x, |k2'| = |E| = 1."""
    P0, r0, P1, r1, P2, r2 = encl(m)
    K2 = 2 / (m - h)                              # sup |k2| on the cell, from |k2(x)| <= 2/x
    k1m = l1(P1) + r1                             # |k1(m)| upper
    K1 = k1m + K2 * h                             # sup |k1| on the cell
    k0m = l1(P0) + r0                             # |k0(m)| upper
    re_m = reconjmul(P0, P2) + (r0 * (l1(P2) + r2) + l1(P0) * r2)   # Re(conj k0 k2)(m) upper
    return 2 * (K1 ** 2 + re_m + (K1 * h) * K2 + k0m * h)

def main():
    q = Q(72197399, 10**8)
    A, B = Q(8, 5), Q(33, 20)
    a = Q(446566817477, 274877906944); b = Q(1116417043693, 687194767360); c = Q(4465668174771, 2748779069440)
    Lv = Q(72197399899801, 10**14); Uv = Q(36098699949901, 5 * 10**13)
    lo = [tuple(Q(v) for v in p) for p in CELLS_LEFT]
    hi = [tuple(Q(v) for v in p) for p in CELLS_RIGHT]
    res = {}
    res["constants"] = (b - a == Q(1, 1374389534720) and b - a < Q(1, 10**12) and Uv - Lv == Q(1, 10**14)
                        and A < a < c < b < B and A <= Q(8123, 5000) <= B and q < Lv)
    res["left cells"] = chain(Q(1, 2), lo, A) and all(cellOK(q, p) for p in lo)
    res["right cells"] = chain(B, hi, Q(4)) and all(cellOK(q, p) for p in hi)
    res["branches below q"] = Q(11, 16) < q and Q(277, 400) < q
    res["value cell [a,b] <= U"] = cellOK(Uv, (a, b))
    res["strict lower at c"] = lowOK(Lv, c)
    ga, gb = G1_bounds(a), G1_bounds(b)
    res["G'(a) > 0"] = ga[0] > 0
    res["G'(b) < 0"] = gb[1] < 0
    m, h = (A + B) / 2, (B - A) / 2
    res["G'' < 0 on [A,B]"] = G2_cell_upper(m, h) < 0
    res["E series ratio"] = (B * B / 2) / (N + 1) <= Q(1, 2) and Q(8) / (N + 1) <= Q(1, 2)
    # negative controls: each must fail
    neg = {}
    neg["left cells at q = 7218/10^4 (below |k(8/5)|) fail"] = not all(cellOK(Q(7218, 10**4), p) for p in lo)
    neg["right cells at q = 7218/10^4 (below |k(33/20)|) fail"] = not all(cellOK(Q(7218, 10**4), p) for p in hi)
    neg["value cell at U - 1e-14 fails"] = not cellOK(Uv - Q(1, 10**14), (a, b))
    neg["lower at L + 1e-14 fails"] = not lowOK(Lv + Q(1, 10**14), c)
    neg["G'(a) sign reversed bracket fails"] = not (G1_bounds(b)[0] > 0)
    neg["gap in left chain detected"] = not chain(Q(1, 2), lo[:1] + lo[2:], A) if len(lo) > 2 else True
    neg["G'' cell with h = 1 fails"] = not (G2_cell_upper(m, Q(1, 2)) < 0)
    neg["bracket shifted right by its width: G'(b) > 0 fails"] = not (G1_bounds(b + (b - a))[1] < 0) or \
        not (G1_bounds(a + (b - a))[0] > 0)
    for k, v in res.items():
        print(("PASS " if v else "FAIL ") + k)
    for k, v in neg.items():
        print(("DETECTED " if v else "NOT DETECTED ") + k)
    print("G'(a) in", [float(t) for t in ga], " G'(b) in", [float(t) for t in gb])
    print("G'' upper on [A,B]:", float(G2_cell_upper(m, h)))
    ok = all(res.values()) and all(neg.values())
    print("RESULT", "PASS" if ok else "FAIL")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
