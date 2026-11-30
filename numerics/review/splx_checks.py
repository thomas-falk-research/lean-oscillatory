# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Registered numeric test of batch SPLX (draft statements `OscInt/Statements/StationaryLeadingExtremum.lean`).

Pre-registration: `docs/prereg/2026-11-30-SPLX.md`. Numerics are tooling, never evidence for a Lean theorem.

Independent of the exact certificate check (`numerics/review/splx_exact_checks.py`): no series of the batch-SPL-N
route is used. The kernel is evaluated from its frozen definition
    kappa_+(x) = F(x)/2 + x e^{ix^2/2}/2 + (i x^2/2)(L - F(x)),  F(x) = int_0^x e^{iv^2/2} dv,  L = sqrt(pi)(1+i)/2,
with F by mpmath Gauss-Legendre quadrature at 60 digits, checked against a second quadrature at 80 digits (the
a-posteriori check of rule 16: |difference| < 1e-40 at every point evaluated). G(x) = |kappa_+(x)|^2, G' and G''
from the derivative formulas kappa_+' = e^{ix^2/2} + ix(L - F), kappa_+'' = i(L - F), and also by central
differences of G at step 1e-12 as a cross-check of the formulas (agreement to 1e-15 relative for G').

Criteria (each must PASS):
  R  the root x* of G' near 1.6246 (findroot, tolerance 1e-45) satisfies a < x* < b, both margins > 1e-14;
  V  L < |kappa(x*)| <= U, both margins > 1e-16;
  C  G'' < -1/2 at 41 equally spaced points of [8/5, 33/20];
  X  max |kappa_+| on a grid of step 1/1000 over [0, 8] outside (8/5, 33/20) is below 72197399/10^8, and below
     |kappa_+(x*)| - 1e-5;
  D  derivative formulas agree with central differences of G and G' at 5 points of [8/5, 33/20] (relative 1e-12).
Controls (each must FAIL, so that the criteria can fail):
  CR the bracket shifted right by its width fails R;
  CV U - 1e-14 in place of U fails V;
  CL L + 1e-14 in place of L fails V;
  CX criterion X with the threshold 7218/10^4 (below |kappa(8/5)| ~ 0.72185) in place of 72197399/10^8;
  CC criterion C with the sign of the term Re(conj kappa_+ kappa_+'') reversed (a plausible sign error).
Prints one line per item and OVERALL. Exit 0 iff all criteria PASS and all controls FAIL.
"""
import sys
import time

import mpmath as mp

A_ = mp.mpf(446566817477) / 274877906944
B_ = mp.mpf(1116417043693) / 687194767360
L_ = mp.mpf(72197399899801) / 10**14
U_ = mp.mpf(36098699949901) / (5 * 10**13)
Q_ = mp.mpf(72197399) / 10**8


def fresnel(x, dps):
    with mp.workdps(dps):
        return mp.quad(lambda s: mp.expj(s * s / 2), [0, x / 2, x], method="gauss-legendre")


def parts(x, dps=60):
    with mp.workdps(dps):
        x = mp.mpf(x)
        L = mp.sqrt(mp.pi) * (1 + 1j) / 2
        F = fresnel(x, dps)
        E = mp.expj(x * x / 2)
        k0 = F / 2 + x * E / 2 + 1j * x * x / 2 * (L - F)
        k1 = E + 1j * x * (L - F)
        k2 = 1j * (L - F)
        return k0, k1, k2


def G(x, **kw):
    k0, _, _ = parts(x, **kw)
    return abs(k0) ** 2


def G1(x, **kw):
    k0, k1, _ = parts(x, **kw)
    return 2 * mp.re(mp.conj(k0) * k1)


def G2(x, **kw):
    k0, k1, k2 = parts(x, **kw)
    return 2 * (abs(k1) ** 2 + mp.re(mp.conj(k0) * k2))


def main():
    t0 = time.time()
    mp.mp.dps = 60
    out, ok = [], True

    def rep(name, cond, detail, control=False):
        nonlocal ok
        word = ("FAIL" if not cond else "PASS")
        if control:
            ok = ok and not cond
            out.append(f"{name}: {word}  (control, must FAIL) {detail}")
        else:
            ok = ok and cond
            out.append(f"{name}: {word}  {detail}")

    # a-posteriori quadrature check
    worst = mp.mpf(0)
    for x in [mp.mpf(1) / 2, mp.mpf(8) / 5, mp.mpf("1.6246"), mp.mpf(33) / 20, mp.mpf(4), mp.mpf(8)]:
        worst = max(worst, abs(fresnel(x, 60) - fresnel(x, 80)))
    rep("QUAD", worst < mp.mpf(10) ** -40, f"max |F_60 - F_80| = {mp.nstr(worst, 3)}")

    xs = mp.findroot(lambda x: G1(x), mp.mpf("1.6246006"), tol=mp.mpf(10) ** -45)
    rep("R", A_ + mp.mpf(10) ** -14 < xs < B_ - mp.mpf(10) ** -14,
        f"x* = {mp.nstr(xs, 22)}; margins {mp.nstr(xs - A_, 3)}, {mp.nstr(B_ - xs, 3)}")
    cs = mp.sqrt(G(xs))
    rep("V", L_ + mp.mpf(10) ** -16 < cs <= U_ - mp.mpf(10) ** -16,
        f"C* = {mp.nstr(cs, 22)}; margins {mp.nstr(cs - L_, 3)}, {mp.nstr(U_ - cs, 3)}")
    g2max = max(G2(mp.mpf(8) / 5 + k * (mp.mpf(1) / 20) / 40) for k in range(41))
    rep("C", g2max < -mp.mpf(1) / 2, f"max G'' on 41 points = {mp.nstr(g2max, 8)}")
    with mp.workdps(30):
        grid = [mp.mpf(k) / 1000 for k in range(0, 8001) if not (1600 < k < 1650)]
        gmax = max(mp.sqrt(G(x, dps=30)) for x in grid)
    rep("X", gmax < Q_ and gmax < cs - mp.mpf(10) ** -5, f"max |kappa_+| off the cell = {mp.nstr(gmax, 15)}")
    worstd = mp.mpf(0)
    h = mp.mpf(10) ** -12
    for k in range(5):
        x = mp.mpf(8) / 5 + k * (mp.mpf(1) / 20) / 4
        d1 = (G(x + h) - G(x - h)) / (2 * h)
        d2 = (G1(x + h) - G1(x - h)) / (2 * h)
        worstd = max(worstd, abs(d1 - G1(x)) / abs(G1(x)) if abs(G1(x)) > mp.mpf(10) ** -6 else abs(d1 - G1(x)),
                     abs(d2 - G2(x)) / abs(G2(x)))
    rep("D", worstd < mp.mpf(10) ** -12, f"max relative difference = {mp.nstr(worstd, 3)}")
    w = B_ - A_
    rep("CR", A_ + w < xs < B_ + w, "x* in the shifted bracket", control=True)
    rep("CV", cs <= U_ - mp.mpf(10) ** -14, "C* <= U - 1e-14", control=True)
    rep("CL", L_ + mp.mpf(10) ** -14 < cs, "C* > L + 1e-14", control=True)
    rep("CX", gmax < mp.mpf(7218) / 10**4, "off-cell max below 7218/10^4", control=True)

    def G2wrong(x):
        k0, k1, k2 = parts(x)
        return 2 * (abs(k1) ** 2 - mp.re(mp.conj(k0) * k2))
    g2w = max(G2wrong(mp.mpf(8) / 5 + k * (mp.mpf(1) / 20) / 40) for k in range(41))
    rep("CC", g2w < -mp.mpf(1) / 2, f"max of the sign-reversed G'' = {mp.nstr(g2w, 8)}", control=True)
    for line in out:
        print(line)
    print(f"OVERALL: {'PASS' if ok else 'FAIL'}  ({time.time() - t0:.1f}s; mpmath {mp.__version__}, "
          f"Python {sys.version.split()[0]})")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
