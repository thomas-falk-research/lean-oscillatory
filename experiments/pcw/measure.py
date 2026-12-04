#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Exact-arithmetic cost of PCW witnesses against a direct exact solve: bit lengths and wall time, n up to 512.
Development measurement, not a benchmark: one machine, one run, CPython Fractions. Standard library only.

Run from this directory:  python3 measure.py
Bit length of a rational p/q (lowest terms) = bitlen(|p|) + bitlen(q); a vector's figure is its maximum entry.
Families:
  chain   the packet's anisotropic chain (chains.py); direct = exact dense elimination of (I - B) e = |r|.
  random  seeded sparse B >= 0 (sum of 3 random permutations with entries k/16, k <= 4: row and column sums
          <= 3/4, so a = 1 has slack >= 1/4 for B and for B^T);
          g >= 0 random small integers over 8; seed y = float fixed-point iterate rounded to multiples of 2^-20;
          dual likewise with B^T and c = e_0. Direct = exact dense elimination.
Tightness: ratio (witness bound) / (exact value) for the first coordinate (primal) and for c.e* (dual).
"""
import random
import time
from fractions import Fraction

import chains
import pcw

SEED = 20261204


def bits(q):
    q = Fraction(q)
    return abs(q.numerator).bit_length() + q.denominator.bit_length()


def vbits(v):
    return max((bits(x) for x in v), default=0)


def rnd(x, k=20):
    return Fraction(round(x * (1 << k)), 1 << k)


def float_fixed_point(B, g, transpose, iters=200):
    n = len(B)
    Bf = [{j: float(v) for j, v in row.items()} for row in B]
    gf = [float(t) for t in g]
    e = [0.0] * n
    for _ in range(iters):
        if transpose:
            nxt = list(gf)
            for i, row in enumerate(Bf):
                for j, v in row.items():
                    nxt[j] += v * e[i]
        else:
            nxt = [gf[i] + sum(v * e[j] for j, v in row.items()) for i, row in enumerate(Bf)]
        e = nxt
    return [max(Fraction(0), rnd(t)) for t in e]


def random_family(n, rng):
    B = [dict() for _ in range(n)]
    for _ in range(3):  # three scaled random permutations: row and column sums <= 3/4
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(n):
            v = Fraction(rng.randint(0, 4), 16)
            if v:
                B[i][perm[i]] = B[i].get(perm[i], 0) + v
    g = [Fraction(rng.randint(0, 8), 8) for _ in range(n)]
    return B, g


def main():
    print("chain family (packet construction)")
    print(f"{'n':>4} {'bits Y':>7} {'bits dual y':>11} {'bits R':>6} {'bits e* (direct)':>16} "
          f"{'t witness s':>11} {'t direct s':>10} {'Y0/e0*':>8} {'dualbound/e0*':>13} {'exact-dual-seed/e0*':>19}")
    for n in (4, 8, 32, 128, 512):
        res = chains.run_chain(n)  # fixture values (checked against the oracle inside)
        B = chains.chain(n)
        A = pcw.i_minus(B)
        x = [Fraction((-1) ** i * (i + 1), n + 1) for i in range(n)]
        v = [chains.nearest(t, 64) for t in x]
        b = pcw.matvec(A, x)
        a = [Fraction(4) if i % 2 == 0 else Fraction(1) for i in range(n)]
        ad = [Fraction(1) if i % 2 == 0 else Fraction(4) for i in range(n)]
        c = [1] + [0] * (n - 1)
        z = [0] * n
        z[0] = 1
        if n > 1:
            z[1] = 2
        t0 = time.perf_counter()  # witness checks only: residual, primal repair, signed correction, dual repair
        r = [bi - ai for bi, ai in zip(b, pcw.matvec(A, v))]
        g = [abs(t) for t in r]
        P = pcw.repair(B, a, g, [0] * n)
        G = pcw.goal_correction(A, b, v, c, z, P["Y"])
        D = pcw.repair(B, ad, c, [abs(t) for t in z], transpose=True)
        bound = pcw.check_comparison(B, g, c, D["Y"])["bound"]
        t1 = time.perf_counter()
        exact = pcw.solve(A, g)  # direct: dense exact elimination of (I - B) e = |r|
        t2 = time.perf_counter()
        assert P["Y"] == res["_Y"] and bound == res["positive_dual"] and exact == res["_exact"]
        # dual seeded by the exact dual solution truncated to multiples of 1/64 (repair along a_d)
        ystar = pcw.solve(pcw.i_minus(B, transpose=True), c)
        D2 = pcw.repair(B, ad, c, [Fraction(int(t * 64), 64) for t in ystar], transpose=True)
        tight = pcw.dot(D2["Y"], g) / exact[0]
        print(f"{n:>4} {vbits(P['Y']):>7} {vbits(D['Y']):>11} {bits(G['R']):>6} "
              f"{vbits(exact):>16} {t1 - t0:>11.3f} {t2 - t1:>10.3f} "
              f"{float(P['Y'][0] / exact[0]):>8.3f} {float(bound / exact[0]):>13.3f} "
              f"{float(tight):>19.4f}")
    print()
    print(f"random sparse family, seed {SEED}")
    print(f"{'n':>4} {'bits B,g':>8} {'bits Y':>7} {'bits dual y':>11} {'bits e*':>8} {'t witness s':>11} "
          f"{'t direct s':>10} {'Y0/e0*':>9} {'dual/c.e*':>10}")
    rng = random.Random(SEED)
    for n in (4, 8, 32, 128, 256, 512):
        B, g = random_family(n, rng)
        ones = [1] * n
        c = [1] + [0] * (n - 1)
        y0 = float_fixed_point(B, g, False)
        yd0 = float_fixed_point(B, c, True)
        t0 = time.perf_counter()
        P = pcw.repair(B, ones, g, y0)
        D = pcw.repair(B, ones, c, yd0, transpose=True)
        bound = pcw.check_comparison(B, g, c, D["Y"])["bound"]
        t1 = time.perf_counter()
        inb = max(vbits(g), max((vbits(list(row.values())) for row in B), default=0))
        if True:
            t2 = time.perf_counter()
            exact = pcw.solve(pcw.i_minus(B), g)
            t3 = time.perf_counter()
            assert all(e <= Y for e, Y in zip(exact, P["Y"])) and bound >= exact[0]
            r0 = f"{float(P['Y'][0] / exact[0]):.6f}" if exact[0] else "e0*=0"
            rd = f"{float(bound / exact[0]):.6f}" if exact[0] else "e0*=0"
            eb, td = vbits(exact), f"{t3 - t2:.3f}"
        else:
            r0 = rd = eb = td = "-"
        print(f"{n:>4} {inb:>8} {vbits(P['Y']):>7} {vbits(D['Y']):>11} {eb:>8} {t1 - t0:>11.3f} {td:>10} "
              f"{r0:>9} {rd:>10}")


if __name__ == "__main__":
    main()
