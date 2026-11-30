#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""cone_checks.py -- the registered rigorous numeric test of batch CONE.

Tested drafts: CONE-W (ConeWeightedStatement), CONE-T (ConeTailStatement), CONE-A (ConeAmplitudeStatement),
CONE-X (ConeExpStatement), CONE-E (HopTailStatement) of the draft FiniteRangeCone.lean, with the definitions
coneWeight, coneRate, coneGaussRate, coneExpMajorant, and the frozen definitions of batches FRG and PRP that they
reuse. Written before any run; it is pre-registered and run once afterwards.

Python 3 standard library only. Run: python3 -I cone_checks.py (the flag -W error may be added). Every verdict is an
exact comparison of rationals (fractions.Fraction, or integer pairs (num, den) with den > 0 compared by cross
multiplication); Gaussian integers are pairs (Re, Im) of Python ints. Exit code 0 iff the last line is OVERALL PASS;
any exception is caught at top level, printed with its traceback, and reported as OVERALL FAIL with exit code 1.

0. PRINCIPLE
Every LINE is a rigorous necessary condition for its draft statement on finitely many rational instances: the program
compares a certified LOWER bound of the statement's left side with a certified UPPER bound of its right side. If the
lower bound exceeds the upper bound the draft statement is false (given the facts in section 2); a FAIL can never be
a rounding artefact, because every rounding step lowers a lower bound or raises an upper bound (section 4). A PASS
proves nothing beyond the tested instances. Every CONTROL is the same kind of check applied to a deliberately wrong
variant of a statement; it must FAIL on at least one case, which shows that the corresponding line is able to fail.

1. DEFINITIONS (transcribed from the Lean text; a site is an integer d-tuple, d = 0 gives the single site ())
  S a finite offset set; h(z) = c(z)/D on S with c(z) = (Re, Im) a Gaussian integer and D >= 1 (values off S never
    enter). t = a/b with b >= 1 (Fraction numerator and denominator).
  hopApply: (H g)(x) = sum_{z in S} h(z) g(x - z). A solution: u' = i H u in l^2(Z^d), u(0) = delta_y.
  IsHermitianHopping: for z in S, -z in S and h(-z) = conj h(z); with the common D: c(-z) = conj c(z).
  coneWeight: w_q(z) = prod_j q_j^(z_j) (integer powers; here every q_j is a positive rational).
  coneRate: B_q = (1/2) sum_{z in S} |h(z)| |w_q(z) - 1/w_q(z)|.
  coneGaussRate: B'_q = (1/2) sum_{z in S} (|Re c(z)| + |Im c(z)|)/D |w_q(z) - 1/w_q(z)|.
  coneExpMajorant: E_{n,j}(x) = (sum_{k<=n} x0^k/k! + x0^(n+1)/((n+1)! (1 - x0/(n+2))))^(2^j), x0 = x/2^j.
  hopReach: R_0(y) = {y}, R_{N+1}(y) = R_N(y) union (R_N(y) + S) (computed literally by this recursion).
  gaussWalk: W_0 = delta_y, W_k(x) = sum_{z in S} c(z) W_{k-1}(x - z). Computed in push form: for every x' with
    W_{k-1}(x') != 0 and every z in S, add c(z) W_{k-1}(x') to W_k(x' + z); this is the same sum regrouped (for a
    fixed x each z contributes c(z) W_{k-1}(x - z) exactly once), exact over all of Z^d.
  gaussTaylorNum: A_0 = delta_y, A_k = (b D k) A_{k-1} + (i a)^k W_k (Gaussian integers; (i a)^k = i^k a^k).
  gaussMass: M' = sum_{z in S} (|Re c(z)| + |Im c(z)|)/D, an upper bound of hopMass M = sum_{z in S} |h(z)|.
  hopRadius with M': r'_N = (|t| M')^(N+1)/(N+1)!, an upper bound of r_N = (|t| M)^(N+1)/(N+1)!.

2. FACTS THE RIGOUR RESTS ON
  FRG-E (machine-checked): the datum delta_y has exactly one solution u (no Hermitian hypothesis).
  PROP-R (machine-checked): the Taylor polynomial of FRG-T is p_N(x) = A_N(x)/((b D)^N N!) exactly.
  PROP-P (machine-checked): for Hermitian h, at every site, max(0, |p_N(x)| - r_N) <= |u(t, x)| and the square of
    the left side is <= |u(t, x)|^2 (||delta_y|| = 1). Since r'_N >= r_N, max(0, |p_N(x)| - r'_N) <= |u(t, x)|
    (this is also the modulus clause of the machine-checked HOP-E).
  PROP-S (machine-checked): p_N = 0 outside R_N(y); guard G2 re-checks this on the computed A_N.
  (F1) Lagrange remainder: for v >= 0 and K >= 0, exp(v) = T_K(v) + exp(xi) v^(K+1)/(K+1)! for some 0 <= xi <= v,
    where T_K(v) = sum_{k<=K} v^k/k!. With exp(xi) <= exp(v) and rho = v^(K+1)/(K+1)!: exp(v) (1 - rho) <= T_K(v),
    so exp(v) <= T_K(v)/(1 - rho) whenever rho < 1. This does not use the draft CONE-X.
  (F2) for x >= 0 every term of the exponential series is >= 0, so T_K(x) <= exp(x) for every K.
  (F3) math.isqrt(m) = floor(sqrt(m)) exactly, for every integer m >= 0.
  Why a line FAIL refutes the draft: let u be the solution (FRG-E). Every lower bound below is <= the true left side
  for u (or the series diverges, which refutes the draft too, since it asserts convergence), and every upper bound is
  >= the true right side. So lower > upper contradicts the draft at that instance. The same holds for a control and
  the wrong variant it tests.

3. LOWER BOUND OF |u(t, x)| (lines W, T, A, E and controls NC-2, NC-W)
  den = (b D)^N N!; s_x = isqrt(2^256 (Re A_N(x)^2 + Im A_N(x)^2)) = floor(2^128 |A_N(x)|);
  LB(x) = max(0, s_x/(2^128 den) - r'_N) <= max(0, |p_N(x)| - r'_N) <= |u(t, x)|.
  It is held exactly as ell_x/G, G = 2^128 den rd, ell_x = max(0, s_x rd - rn 2^128 den), r'_N = rn/rd.
  Outside R_N(y) the polynomial vanishes, the lower bound there is 0, and those sites are left out of every sum.
  N is the least N >= 0 with r'_N <= 10^-30 (exact rational comparison; guard N <= 150).
  A lower-bounded sum sum_x a_x (all a_x >= 0) is computed as sum_x floor(2^256 a_x)/2^256.

4. EVERY ROUNDING STEP AND ITS DIRECTION
  R1 |A_N(x)| = sqrt(Re^2 + Im^2): floor on the 2^-128 grid (isqrt), DOWN; enters only lower bounds.
  R2 r'_N: exact rational; M' >= M makes the radius larger, hence the lower bound smaller (valid).
  R3 each summand of a lower-bounded sum: floor on the 2^-256 grid, DOWN.
  R4 |c(z)| = sqrt(Re^2 + Im^2) inside B_q: ceil(2^128 |c(z)|)/2^128 (isqrt, plus 1 unless exact), UP.
  R5 the resulting rational upper bound of B_q: rounded UP to a multiple of 10^-40 (ceil); call it B_up >= B_q.
  R6 exp(v) for v = 2|t| B_up and v = |t| B_up (exact rationals >= 0): upper bound by (F1) with
     K = ceil(2.72 v) + 100 (guard rho < 1), then rounded UP (ceil) to a dyadic rational with about 256 significant
     bits. exp is increasing, so exp(2|t| B_q) <= e2_up and exp(|t| B_q) <= e1_up.
  R7 min(1, .), division by Q^2 or by w_q(x - y): exact (positive rationals).
  R8 E_{n,j}, B'_q, w_q, Q, t, M': exact rationals; E_{n,j}(v) is kept as the exact pair (num^(2^j), den^(2^j)) of
     its exact base num/den. No rounding.
  R9 exp(x) in line X and control NC-X: the exact partial sum T_K(x), K = ceil(2.72 x) + 200, DOWN by (F2).
  R10 printed numbers: 12 significant digits, lower bounds rounded down (floor), upper bounds rounded up (ceil).
     Verdicts never use printed strings, only the exact rationals.
  R11 display only: the instance printed as "binding" (largest lhs/rhs) is chosen with float log2 estimates. This
     never affects a verdict: every instance is compared exactly.

5. LINES (each must PASS on every case)
  W (CONE-W): sumW = sum_{x in R_N(y)} floor(2^256 w_q(x - y)^2 LB(x)^2)/2^256 <= e2_up.
  T (CONE-T): for every Q in QLIST = {1/1000, 1/2, 1, 3/2, 2, 5, 10, 100, 10^4, 10^8}:
     S_Q = sum_{x in R_N(y), w_q(x - y) >= Q} floor(2^256 LB(x)^2)/2^256 <= min(1, e2_up/Q^2)
     (the test w_q(x - y) >= Q is exact).
  A (CONE-A): for every x in R_N(y), LB(x) <= min(1, e1_up/w_q(x - y)); implemented as the exactly equivalent pair
     max_x LB(x) <= 1 and max_x LB(x) w_q(x - y) <= e1_up (w_q > 0). Off R_N(y) the lower bound is 0 <= right side.
  X (CONE-X): for every n in 0..12, j in 0..8 and every grid point x >= 0 with x/2^j < n + 2 (exact):
     T_K(x) <= E_{n,j}(x), both exact rationals, K as in R9. A "case" of line X is a pair (n, j) with its points.
     Grid: XBASE = {0, 1/1000, 1/10, 1/3, 1/2, 1, 3/2, 2, 5/2, 3, 4, 5, 7, 10, 27/2, 20, 30, 50, 100, 200};
     48 points (m/1000) 2^e, m = rng.randrange(1, 1001) then e = rng.randrange(0, 12), drawn in this order from
     rng = random.Random(20261130); and for each (n, j) the points 2^j (n+2)/2 and 2^j (n+2) 999/1000.
  E (CONE-E, HopTailStatement): for every (n, j) in 0..12 x 0..8 with 2|t| B'_q/2^j < n + 2 (exact):
     T-part: for every Q in QLIST, S_Q <= min(1, E_{n,j}(2|t| B'_q)/Q^2);
     A-part: max_x LB(x) <= 1 and max_x LB(x) w_q(x - y) <= E_{n,j}(|t| B'_q).
     Right sides exact. The existence and uniqueness conjunct is not tested (it is FRG-E). If no (n, j) satisfies
     the hypothesis the case is vacuous and counts as PASS (no case of this program is vacuous: j = 8 always works).

6. CONTROLS (each must FAIL its check on at least one case; the program lists where it fails)
  NC-2: line W with e1_up (an upper bound of exp(|t| B_q)) in place of e2_up. For d = 1 and h(+-1) = lambda real the
     true left side is I_0(2|t| B_q), about exp(2|t| B_q)/sqrt(4 pi |t| B_q), far above exp(|t| B_q) when
     |t| B_q >= 7 (cases C03, C04, C05, C10; C05 after the gauge z -> e^{i phi z} that makes h(1) real).
  NC-H: the non-Hermitian shift on Z: S = {-1, 1}, c(1) = 1, c(-1) = 0, D = 1, q = 1. Here (H g)(x) = g(x - 1) is a
     bounded operator of norm 1; U(t) = sum_k (i t)^k H^k/k! converges in operator norm for every real t, and
     t -> U(t) delta_y is differentiable in l^2 with derivative i H U(t) delta_y (term-by-term differentiation of a
     norm-convergent power series of a bounded operator), with U(0) delta_y = delta_y; so it is a solution in the
     sense of IsFiniteRangeSolution, and by FRG-E (no Hermitian hypothesis) the only one. H^k delta_y = delta_{y+k},
     hence u(t, y + k) = (i t)^k/k! for k >= 0 and u(t, x) = 0 for x < y. PROP-P is not used (it needs Hermitian h).
     Check: L_H = sum_{k=0}^{60} w_q(k)^2 t^(2k)/(k!)^2 (exact; a partial sum of the weighted norm, so a lower bound)
     <= e2_up computed exactly as in R4-R6 (here B_q = 0 because q = 1, so e2_up = 1 exactly). The left side is
     I_0(2|t|) > 1 for t != 0. Cases H1: t = 1, y = 0; H2: t = -1/3, y = 2.
  NC-W: line W with w_q(x) (centred at 0) in place of w_q(x - y): sum_{x in R_N(y)} floor(2^256 w_q(x)^2 LB(x)^2)/
     2^256 <= e2_up. It fails where w_q(y)^2 is large (C08: w_q(y)^2 = (3/2)^80).
  NC-X: line X with the tail term of E_{n,j} dropped: T_K(x) <= (sum_{k<=n} x0^k/k!)^(2^j), on the same grid.

7. CASES (all fixed here; every stencil is Hermitian; c is listed as offset: Re + Im i; 13 distinct stencils)
  C01 d=0, S = {} (empty), D=1, t=3/2: d = 0 with S empty; H = 0, u = delta for all t; B = 0, W at equality 1 <= 1.
  C02 d=0, S = {()}, c(()) = 5, D=3, t=-7/2: d = 0 with S = {0}, a real onsite term, negative t; |u| = 1 exactly
      and B = 0, so W is the equality 1 <= 1 approached from below by the Taylor lower bound.
  C03 d=1, c(+-1) = 1, D=1, q=2, t=5, y=0: nearest neighbour h(+-1) = 1; |t| B = 15/2 >= 7 (NC-2); W true value
      I_0(15).
  C04 d=1, c(+-1) = 3, D=2, q=1/3, t=-2, y=7: nearest neighbour h(+-1) = 3/2, q < 1, negative t, y != 0;
      |t| B = 8 (NC-2); W true value I_0(16).
  C05 d=1, c(1) = 1+2i, c(-1) = 1-2i, c(0) = -2, D=3, q=5/2, t=5, y=-2: complex h(1) = (1+2i)/3, h(-1) = conj, onsite
      -2/3; irrational |h(1)| = sqrt(5)/3 exercises R4; |t| B = 7 sqrt(5)/2 > 7.8 (NC-2); W true value I_0(2|t|B).
  C06 d=1, c(+-1) = 2, c(2) = -1+i, c(-2) = -1-i, D=4, q=3/2, t=2, y=-3: range-2 stencil with a complex second
      neighbour (irrational |h(2)|); |t| B about 2.11.
  C07 d=1, c(1) = 3+4i, c(-1) = 3-4i, D=5, q=1, t=7/3, y=0: q = 1, so B = 0 and W is norm conservation (1 approached
      from below); |h(1)| = 1 exactly (exact square root in R4).
  C08 d=1, c(+-1) = 1, D=1, q=3/2, t=1/3, y=40: source far from 0 with q > 1: target of NC-W (w_q(y)^2 = (3/2)^80).
  C09 d=1, c(+-2) = -1, D=1, q=2, t=0, y=-5: t = 0 (N = 0, u = delta_y, equality cases), hopping by 2 only.
  C10 d=1, c(1) = i, c(-1) = -i, c(0) = -1, D=2, q=3, t=-6, y=3: purely imaginary hopping with onsite, negative t;
      |t| B = 8 (NC-2; W true value I_0(16)); NC-W candidate (w_q(y)^2 = 3^6).
  C11 d=2, c(+-e1) = c(+-e2) = 2, c(e1+e2) = 1+i, c(-e1-e2) = 1-i, D=2, q=(3/2, 4/5), t=3/2, y=(2,-1): d = 2 nearest
      neighbour plus a complex diagonal, different q_j (one < 1), y != 0.
  C12 d=2, c(+-e1) = c(+-e2) = 1, D=1, q=(2, 2/3), t=-1, y=(0,3): d = 2 nearest neighbour, different q_j, t < 0.
  C13 d=3, c(+-e1) = c(+-e2) = c(+-e3) = 1, D=1, q=(2, 1, 1/2), t=1/5, y=(1,0,-1): d = 3, q_j = 1 in one direction
      and q_j < 1 in another, y != 0.
  C14 d=1, c(1) = 1-i, c(-1) = 1+i, c(3) = 2i, c(-3) = -2i, D=5, q=7/10, t=9/4, y=11: non-contiguous complex
      range-3 stencil, q < 1, y != 0.
  Exact facts behind "|t| B >= 7" (by hand): C03 B = 3/2, |t| B = 15/2; C04 B = 4, |t| B = 8; C10 B = 4/3, |t| B = 8;
  C05 B = (sqrt(5)/3)(21/10) = 7 sqrt(5)/10, so (|t| B)^2 = 245/4 > 49.

8. GUARDS (internal consistency; a guard failure raises an exception, reported as a crash and OVERALL FAIL; it means
  a defect of this program or of its inputs, not a falsity of a draft)
  G1 inputs: dimensions agree, D >= 1, every q_j > 0, t rational, every line stencil Hermitian, the NC-H stencil not.
  G2 every site where the computed A_N is nonzero lies in the computed R_N(y) (PROP-S).
  G3 on the NC-H stencil the integer recurrence gives p_N(y + k) = (i t)^k/k! for k <= 12 and p_N = 0 elsewhere
     (an exact check of the recurrence code against a closed form, with N = 12).
  G4 exact integer divisions in the Taylor-term recurrence; rho < 1 in (F1); positive denominator in E_{n,j}
     (guaranteed by the hypothesis); N <= 150.

9. OUTPUT
  A header (program SHA-256, Python version, constants); per case a CASE line, then one LINE row each for W, T (with
  one T-detail row per Q), A, E and one CONTROL row each for NC-2 and NC-W; NC-H rows; one LINE X and one CONTROL NC-X
  row per (n, j); a SUMMARY per line and per control; TIMING rows (wall clock, not part of any verdict); and finally
  OVERALL PASS or OVERALL FAIL. Each row shows lower=<lower bound, rounded down> <= upper=<upper bound, rounded up>
  and PASS or FAIL (for a control: check=PASS or check=FAIL; a control needs check=FAIL somewhere).
  OVERALL PASS iff every line PASSes on every case and every control FAILs its check on at least one case.

10. WORK ESTIMATE (one core, CPython; by hand, not measured)
  Expected N and |R_N(y)|: C01 0/1, C02 53/1, C03 69/139, C04 54/109, C05 81/163, C06 45/181, C07 56/113, C08 25/51,
  C09 0/1, C10 66/133, C11 66/13267 (hexagonal ball 3N(N+1)+1), C12 45/4141 (2N(N+1)+1), C13 29/34279 (octahedron
  (2N+1)(2N^2+2N+3)/3), C14 44/263.
  Recurrence: about sum_k |supp W_{k-1}| |S| Gaussian multiply-adds: C11 about 6*66^3 = 1.7e6, C13 about 0.8e6,
  C12 about 0.15e6, the d <= 1 cases below 3e4 each. Literal reach sets: about sum_k |R_k| |S| insertions: C11
  1.7e6, C13 1.4e6. Per-site work (isqrt, three floor divisions, ten comparisons): 52e3 sites in all. Line E: at
  most 117 pairs (n, j) per case, each two exact powers to the 2^j <= 256 of a rational with < 200 digits. Line X:
  117 pairs with <= 70 points each (about 7e3 instances); partial sums cached per x (about 300 distinct x), the
  largest K about 9.9e3 terms of about 5.6e4 digits; comparisons by cross multiplication of numbers of <= 5.6e4
  digits. At 1 to 3 microseconds per elementary step: about 1 to 3 minutes in all, well under 10 minutes.

11. NOT TESTED: non-rational inputs; the existence/uniqueness conjunct of CONE-E; summability (only through the
  argument in section 2); sites outside R_N(y) (their lower bound 0 is trivially below every right side).

12. EXPECTED OUTCOME (by hand, recorded before any run; not used by the program)
  Every line PASSes (the five drafts follow from the weighted-norm Gronwall argument and the geometric tail bound).
  NC-2 fails at least on C03, C04, C05, C10 (I_0(2s) vs exp(s), s = |t| B >= 7.5: ratio above 100), probably more.
  NC-H fails on H1 (left side about I_0(2) = 2.2796) and H2 (about I_0(2/3) = 1.1142). NC-W fails on C08 (the site
  y alone gives about (3/2)^80 J_0(2/3)^2 > 9e13 against exp(5/9) < 1.8), probably also C10 and C13. NC-X fails at
  most grid points with x > 0 (for j = 0 the dropped tail leaves T_n(x) < T_K(x)).
"""

import hashlib
import math
import operator
import random
import sys
import time
import traceback
from fractions import Fraction

# ----------------------------------------------------------------------------------------------------------------------
# Constants (fixed before any run)
# ----------------------------------------------------------------------------------------------------------------------

P_SQRT = 128                      # R1, R4: square roots on the 2^-128 grid
KG = 256                          # R3: summands floored on the 2^-256 grid
B_GRID = 10 ** 40                 # R5: B_up is a multiple of 10^-40
EXP_BITS = 256                    # R6: exp upper bounds rounded up to about 256 significant bits
R_TARGET = Fraction(1, 10 ** 30)  # N is the least N with r'_N <= 10^-30
N_MAX = 150                       # guard G4
SEED = 20261130                   # the only randomness (grid of line X)
Q_LIST = (Fraction(1, 1000), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5), Fraction(10),
          Fraction(100), Fraction(10 ** 4), Fraction(10 ** 8))
N_RANGE = tuple(range(13))        # n in 0..12
J_RANGE = tuple(range(9))         # j in 0..8
X_BASE = (Fraction(0), Fraction(1, 1000), Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(1),
          Fraction(3, 2), Fraction(2), Fraction(5, 2), Fraction(3), Fraction(4), Fraction(5), Fraction(7),
          Fraction(10), Fraction(27, 2), Fraction(20), Fraction(30), Fraction(50), Fraction(100), Fraction(200))
X_RANDOM_COUNT = 48
NCH_TERMS = 60                    # NC-H: partial sum to k = 60
NCH_GUARD_N = 12                  # guard G3: recurrence order on the NC-H stencil
ONE = (1, 1)

# ----------------------------------------------------------------------------------------------------------------------
# Cases (section 7 of the docstring). Comments: expected N, |R_N(y)| (by hand, Stirling; the program computes N).
# ----------------------------------------------------------------------------------------------------------------------

F = Fraction

CASES = [
    # N = 0 (M' = 0), |R| = 1
    dict(name="C01", why="d=0, S empty, B=0", d=0, c={}, D=1, q=(), t=F(3, 2), y=()),
    # |t|M' = 35/6, N = 53, |R| = 1
    dict(name="C02", why="d=0, S={0}, onsite 5/3, t<0", d=0, c={(): (5, 0)}, D=3, q=(), t=F(-7, 2), y=()),
    # |t|M' = 10, N = 69, |R| = 139; |t|B = 15/2
    dict(name="C03", why="d=1 nn h=1, q=2, |t|B=7.5 (NC-2)", d=1, c={(1,): (1, 0), (-1,): (1, 0)}, D=1,
         q=(F(2),), t=F(5), y=(0,)),
    # |t|M' = 6, N = 54, |R| = 109; |t|B = 8
    dict(name="C04", why="d=1 nn h=3/2, q=1/3, t<0, y=7, |t|B=8 (NC-2)", d=1, c={(1,): (3, 0), (-1,): (3, 0)}, D=2,
         q=(F(1, 3),), t=F(-2), y=(7,)),
    # |t|M' = 40/3, N = 81, |R| = 163; |t|B = 7 sqrt(5)/2 ~ 7.83
    dict(name="C05", why="d=1 complex h(1)=(1+2i)/3 + onsite, q=5/2, |t|B~7.83 (NC-2)", d=1,
         c={(1,): (1, 2), (-1,): (1, -2), (0,): (-2, 0)}, D=3, q=(F(5, 2),), t=F(5), y=(-2,)),
    # |t|M' = 4, N = 45, |R| = 181; |t|B ~ 2.11
    dict(name="C06", why="d=1 range 2, complex 2nd neighbour, q=3/2, y=-3", d=1,
         c={(1,): (2, 0), (-1,): (2, 0), (2,): (-1, 1), (-2,): (-1, -1)}, D=4, q=(F(3, 2),), t=F(2), y=(-3,)),
    # |t|M' = 98/15, N = 56, |R| = 113; B = 0
    dict(name="C07", why="d=1 nn h(1)=(3+4i)/5, q=1 (B=0)", d=1, c={(1,): (3, 4), (-1,): (3, -4)}, D=5,
         q=(F(1),), t=F(7, 3), y=(0,)),
    # |t|M' = 2/3, N = 25, |R| = 51
    dict(name="C08", why="d=1 nn h=1, q=3/2, y=40 far from 0 (NC-W)", d=1, c={(1,): (1, 0), (-1,): (1, 0)}, D=1,
         q=(F(3, 2),), t=F(1, 3), y=(40,)),
    # t = 0: N = 0, |R| = 1
    dict(name="C09", why="d=1 hops +-2 h=-1, q=2, t=0, y=-5", d=1, c={(2,): (-1, 0), (-2,): (-1, 0)}, D=1,
         q=(F(2),), t=F(0), y=(-5,)),
    # |t|M' = 9, N = 66, |R| = 133; |t|B = 8
    dict(name="C10", why="d=1 imaginary h(1)=i/2 + onsite, q=3, t<0, |t|B=8 (NC-2)", d=1,
         c={(1,): (0, 1), (-1,): (0, -1), (0,): (-1, 0)}, D=2, q=(F(3),), t=F(-6), y=(3,)),
    # |t|M' = 9, N = 66, |R| = 13267
    dict(name="C11", why="d=2 nn + complex diagonal, q=(3/2,4/5), y=(2,-1)", d=2,
         c={(1, 0): (2, 0), (-1, 0): (2, 0), (0, 1): (2, 0), (0, -1): (2, 0), (1, 1): (1, 1), (-1, -1): (1, -1)},
         D=2, q=(F(3, 2), F(4, 5)), t=F(3, 2), y=(2, -1)),
    # |t|M' = 4, N = 45, |R| = 4141
    dict(name="C12", why="d=2 nn, q=(2,2/3), t<0, y=(0,3)", d=2,
         c={(1, 0): (1, 0), (-1, 0): (1, 0), (0, 1): (1, 0), (0, -1): (1, 0)}, D=1, q=(F(2), F(2, 3)), t=F(-1),
         y=(0, 3)),
    # |t|M' = 6/5, N = 29, |R| = 34279
    dict(name="C13", why="d=3 nn, q=(2,1,1/2), y=(1,0,-1)", d=3,
         c={(1, 0, 0): (1, 0), (-1, 0, 0): (1, 0), (0, 1, 0): (1, 0), (0, -1, 0): (1, 0), (0, 0, 1): (1, 0),
            (0, 0, -1): (1, 0)}, D=1, q=(F(2), F(1), F(1, 2)), t=F(1, 5), y=(1, 0, -1)),
    # |t|M' = 18/5, N = 44, |R| = 263
    dict(name="C14", why="d=1 offsets +-1,+-3 complex, q=7/10, y=11", d=1,
         c={(1,): (1, -1), (-1,): (1, 1), (3,): (0, 2), (-3,): (0, -2)}, D=5, q=(F(7, 10),), t=F(9, 4), y=(11,)),
]

NCH_STENCIL = {(1,): (1, 0), (-1,): (0, 0)}   # h(1) = 1, h(-1) = 0: not Hermitian
NCH_D = 1
NCH_Q = (F(1),)
NCH_CASES = (("H1", F(1), (0,)), ("H2", F(-1, 3), (2,)))


# ----------------------------------------------------------------------------------------------------------------------
# Small exact helpers
# ----------------------------------------------------------------------------------------------------------------------

def emit(line):
    print(line, flush=True)


def pair(fr):
    """A Fraction as an exact pair (num, den), den > 0."""
    return (fr.numerator, fr.denominator)


def p_le(a, b):
    """Exact a <= b for pairs (num, den) with positive denominators."""
    return a[0] * b[1] <= b[0] * a[1]


def p_min(a, b):
    return a if p_le(a, b) else b


def log2_pair(a):
    """Display only (R11): float estimate of log2 of a nonnegative pair; -inf for 0."""
    if a[0] <= 0:
        return float("-inf")
    return math.log2(a[0]) - math.log2(a[1])


def fmt12(a, up):
    """12 significant digits of the pair a = (n, d), d > 0: ceil if up else floor (R10). Integer arithmetic only."""
    n, d = a
    if d <= 0:
        raise ValueError("fmt12: nonpositive denominator")
    if n == 0:
        return "0"
    sign = ""
    if n < 0:
        sign = "-"
        n = -n
        up = not up
    e = ((n.bit_length() - d.bit_length()) * 30103) // 100000
    lo_m = 10 ** 11
    hi_m = 10 ** 12
    for _ in range(10000):
        if e <= 11:
            num = n * 10 ** (11 - e)
            dd = d
        else:
            num = n
            dd = d * 10 ** (e - 11)
        f, rem = divmod(num, dd)
        if f < lo_m:
            e -= 1
            continue
        if f >= hi_m:
            e += 1
            continue
        if up and rem != 0:
            f += 1
            if f == hi_m:
                f = lo_m
                e += 1
        digits = str(f)
        return "%s%s.%se%+03d" % (sign, digits[0], digits[1:], e)
    raise RuntimeError("fmt12: exponent search did not converge")


def lo_s(a):
    return fmt12(a, False)


def up_s(a):
    return fmt12(a, True)


def fr_s(fr):
    """Short exact text of a small Fraction (case parameters only)."""
    return str(fr)


def vadd(x, z):
    return tuple(map(operator.add, x, z))


def vsub(x, z):
    return tuple(map(operator.sub, x, z))


def vneg(z):
    return tuple(-v for v in z)


def ipow_ia(a, k):
    """The Gaussian integer (i a)^k = i^k a^k as (Re, Im)."""
    m = a ** k
    r = k % 4
    if r == 0:
        return (m, 0)
    if r == 1:
        return (0, m)
    if r == 2:
        return (-m, 0)
    return (0, -m)


def is_hermitian(c):
    """IsHermitianHopping for h = c/D with a common D: for z in S, -z in S and c(-z) = conj c(z)."""
    for z, (cr, ci) in c.items():
        mz = vneg(z)
        if mz not in c or c[mz] != (cr, -ci):
            return False
    return True


def weight_pair(q_pairs, z, cache):
    """coneWeight w_q(z) = prod_j q_j^(z_j) as an exact, not necessarily reduced, pair (num, den)."""
    num, den = 1, 1
    for j, e in enumerate(z):
        key = (j, e)
        v = cache.get(key)
        if v is None:
            qn, qd = q_pairs[j]
            if e >= 0:
                v = (qn ** e, qd ** e)
            else:
                v = (qd ** (-e), qn ** (-e))
            cache[key] = v
        num *= v[0]
        den *= v[1]
    return num, den


# ----------------------------------------------------------------------------------------------------------------------
# Rates, masses, radii (sections 1 and 4)
# ----------------------------------------------------------------------------------------------------------------------

def gauss_mass(c, D):
    """gaussMass M' = sum (|Re c| + |Im c|)/D (exact)."""
    return Fraction(sum(abs(cr) + abs(ci) for (cr, ci) in c.values()), D)


def rate_upper(c, D, q_pairs):
    """B_up >= B_q = (1/2) sum |c(z)|/D |w(z) - 1/w(z)|: R4 (ceil square root) then R5 (ceil to 10^-40)."""
    cache = {}
    total = Fraction(0)
    for z in sorted(c):
        cr, ci = c[z]
        m = (cr * cr + ci * ci) << (2 * P_SQRT)
        s = math.isqrt(m)
        if s * s != m:
            s += 1                                   # ceil(2^128 |c(z)|)
        wn, wd = weight_pair(q_pairs, z, cache)
        w = Fraction(wn, wd)
        total += Fraction(s, 1 << P_SQRT) / D * abs(w - 1 / w)
    b = total / 2
    return Fraction(-((-b.numerator * B_GRID) // b.denominator), B_GRID)


def rate_gauss(c, D, q_pairs):
    """coneGaussRate B'_q (exact)."""
    cache = {}
    total = Fraction(0)
    for z in sorted(c):
        cr, ci = c[z]
        wn, wd = weight_pair(q_pairs, z, cache)
        w = Fraction(wn, wd)
        total += Fraction(abs(cr) + abs(ci), D) * abs(w - 1 / w)
    return total / 2


def choose_n(tm):
    """Least N >= 0 with r'_N = tm^(N+1)/(N+1)! <= 10^-30 (exact); returns (N, r'_N)."""
    n = 0
    while True:
        r = tm ** (n + 1) / math.factorial(n + 1)
        if r <= R_TARGET:
            return n, r
        n += 1
        if n > N_MAX:
            raise RuntimeError("guard G4: no N <= N_MAX with r'_N <= 1e-30")


# ----------------------------------------------------------------------------------------------------------------------
# The exponential: lower partial sums (F2), Lagrange upper bound (F1), the majorant E_{n,j} (exact)
# ----------------------------------------------------------------------------------------------------------------------

def ceil_272(v):
    """ceil(2.72 v) for a Fraction v >= 0."""
    return -((-272 * v.numerator) // (100 * v.denominator))


def taylor_exp_partial(p, s, kmax):
    """Exact pair (num, den), den = s^K K!, of T_K(p/s) = sum_{k<=K} (p/s)^k/k!; p >= 0, s >= 1.

    Term k of the numerator is p^k s^(K-k) K!/k! (an integer); term k+1 = term k * p/(s (k+1)), an exact division.
    """
    t = s ** kmax * math.factorial(kmax)
    den = t
    total = t
    for k in range(kmax):
        t, rem = divmod(t * p, s * (k + 1))
        if rem != 0:
            raise ArithmeticError("guard G4: inexact Taylor-term division")
        total += t
    return total, den


def exp_lower_partial(x):
    """R9: the exact partial sum T_K(x) <= exp(x), x >= 0, K = ceil(2.72 x) + 200."""
    if x < 0:
        raise ValueError("exp_lower_partial: negative argument")
    return taylor_exp_partial(x.numerator, x.denominator, ceil_272(x) + 200)


def round_up_bits(a, bits):
    """Ceil of the positive pair a to a dyadic rational m 2^e with about `bits` significant bits (>= a)."""
    n, d = a
    if n <= 0 or d <= 0:
        raise ValueError("round_up_bits: needs a positive value")
    e = n.bit_length() - d.bit_length() - bits
    if e >= 0:
        m = -((-n) // (d << e))
        return (m << e, 1)
    m = -((-(n << (-e))) // d)
    return (m, 1 << (-e))


def exp_upper(v):
    """R6: an upper bound of exp(v), v >= 0 rational, by (F1) with K = ceil(2.72 v) + 100, rounded up."""
    if v < 0:
        raise ValueError("exp_upper: negative argument")
    p, s = v.numerator, v.denominator
    kmax = ceil_272(v) + 100
    num, den = taylor_exp_partial(p, s, kmax)
    rn = p ** (kmax + 1)
    rd = s ** (kmax + 1) * math.factorial(kmax + 1)
    if not rn < rd:
        raise ArithmeticError("guard G4: Lagrange ratio rho >= 1")
    # exp(v) <= (num/den)/(1 - rn/rd) = num rd/(den (rd - rn))
    return round_up_bits((num * rd, den * (rd - rn)), EXP_BITS)


def exp_majorant(v, n, j, tail):
    """coneExpMajorant E_{n,j}(v) as the exact pair (num^(2^j), den^(2^j)); tail=False drops the tail (NC-X)."""
    x0 = v / (2 ** j)
    base = Fraction(0)
    for k in range(n + 1):
        base += x0 ** k / math.factorial(k)
    if tail:
        denom = math.factorial(n + 1) * (1 - x0 / (n + 2))
        if denom <= 0:
            raise ValueError("guard G4: E_{n,j} evaluated outside its hypothesis")
        base += x0 ** (n + 1) / denom
    e = 2 ** j
    return (base.numerator ** e, base.denominator ** e)


# ----------------------------------------------------------------------------------------------------------------------
# The exact integer recurrence (PROP-R) and the reach set (hopReach)
# ----------------------------------------------------------------------------------------------------------------------

def taylor_numerators(c, D, a, b, y, nmax):
    """gaussWalk and gaussTaylorNum: returns (A_N as dict site -> (Re, Im), (b D)^N N!). Integers only."""
    terms = [(z, c[z][0], c[z][1]) for z in sorted(c)]
    w_cur = {y: (1, 0)}
    a_cur = {y: (1, 0)}
    bd = b * D
    for k in range(1, nmax + 1):
        w_new = {}
        for x, (wr, wi) in w_cur.items():
            if wr == 0 and wi == 0:
                continue
            for z, cr, ci in terms:
                key = vadd(x, z)
                pr = cr * wr - ci * wi
                pim = cr * wi + ci * wr
                old = w_new.get(key)
                if old is None:
                    w_new[key] = (pr, pim)
                else:
                    w_new[key] = (old[0] + pr, old[1] + pim)
        w_cur = w_new
        mult = bd * k
        ir, ii = ipow_ia(a, k)
        a_new = {}
        for x in set(a_cur) | set(w_cur):
            ar, ai = a_cur.get(x, (0, 0))
            wr, wi = w_cur.get(x, (0, 0))
            a_new[x] = (mult * ar + ir * wr - ii * wi, mult * ai + ir * wi + ii * wr)
        a_cur = a_new
    return a_cur, bd ** nmax * math.factorial(nmax)


def reach_set(c, y, nmax):
    """hopReach: R_0 = {y}, R_{N+1} = R_N union (R_N + S), literally."""
    offsets = sorted(c)
    reach = {y}
    for _ in range(nmax):
        reach = reach | {vadd(x, z) for x in reach for z in offsets}
    return reach


# ----------------------------------------------------------------------------------------------------------------------
# One Hermitian case: lines W, T, A, E and controls NC-2, NC-W
# ----------------------------------------------------------------------------------------------------------------------

def validate_case(cs):
    d = cs["d"]
    if not isinstance(d, int) or d < 0:
        raise AssertionError("guard G1: bad d in " + cs["name"])
    if len(cs["q"]) != d or len(cs["y"]) != d:
        raise AssertionError("guard G1: q or y of the wrong length in " + cs["name"])
    if not isinstance(cs["D"], int) or cs["D"] < 1:
        raise AssertionError("guard G1: D must be a positive integer in " + cs["name"])
    for qj in cs["q"]:
        if not isinstance(qj, Fraction) or qj <= 0:
            raise AssertionError("guard G1: q_j must be a positive Fraction in " + cs["name"])
    if not isinstance(cs["t"], Fraction):
        raise AssertionError("guard G1: t must be a Fraction in " + cs["name"])
    for z, v in cs["c"].items():
        if len(z) != d or len(v) != 2:
            raise AssertionError("guard G1: malformed offset or coefficient in " + cs["name"])
    if not is_hermitian(cs["c"]):
        raise AssertionError("guard G1: the stencil of " + cs["name"] + " is not Hermitian")


def verdict(ok):
    return "PASS" if ok else "FAIL"


def evaluate_case(cs, res, ctl):
    name = cs["name"]
    validate_case(cs)
    c, D, q, t, y = cs["c"], cs["D"], cs["q"], cs["t"], cs["y"]
    q_pairs = [pair(qj) for qj in q]
    a, b = t.numerator, t.denominator
    abs_t = abs(t)

    mass = gauss_mass(c, D)
    nord, rprime = choose_n(abs_t * mass)
    acoef, den = taylor_numerators(c, D, a, b, y, nord)
    reach = reach_set(c, y, nord)
    for x, v in acoef.items():
        if (v[0] != 0 or v[1] != 0) and x not in reach:
            raise AssertionError("guard G2: A_N is nonzero outside R_N(y) in case " + name)

    b_up = rate_upper(c, D, q_pairs)
    b_gauss = rate_gauss(c, D, q_pairs)
    e2u = exp_upper(2 * abs_t * b_up)
    e1u = exp_upper(abs_t * b_up)

    emit("CASE %s [%s] d=%d |S|=%d D=%d q=(%s) t=%s y=%s N=%d |R_N|=%d r'_N<=%s B_up=%s B'=%s" % (
        name, cs["why"], cs["d"], len(c), D, ",".join(fr_s(qj) for qj in q), fr_s(t), str(y), nord, len(reach),
        up_s(pair(rprime)), up_s(pair(b_up)), up_s(pair(b_gauss))))

    # Lower bounds LB(x) = ell_x/G (section 3) and the lower-bounded sums (R3).
    rn, rd = rprime.numerator, rprime.denominator
    g = (den << P_SQRT) * rd
    sub = (rn * den) << P_SQRT
    g2 = g * g
    wcache = {}
    qp = [pair(qv) for qv in Q_LIST]
    sum_w = 0
    sum_w0 = 0
    sum_q = [0] * len(qp)
    max_ell = 0
    max_ellw = (0, 1)
    for x in sorted(reach):
        ar, ai = acoef.get(x, (0, 0))
        s = math.isqrt((ar * ar + ai * ai) << (2 * P_SQRT))   # R1: floor(2^128 |A_N(x)|)
        ell = s * rd - sub
        if ell <= 0:
            continue                                          # LB(x) = 0
        e2 = ell * ell
        wn, wd = weight_pair(q_pairs, vsub(x, y), wcache)     # w_q(x - y)
        un, ud = weight_pair(q_pairs, x, wcache)              # w_q(x), for NC-W
        sum_w += ((e2 * wn * wn) << KG) // (g2 * wd * wd)
        sum_w0 += ((e2 * un * un) << KG) // (g2 * ud * ud)
        tl = (e2 << KG) // g2
        for i, (qn, qd) in enumerate(qp):
            if wn * qd >= qn * wd:                            # w_q(x - y) >= Q, exact
                sum_q[i] += tl
        if ell > max_ell:
            max_ell = ell
        if ell * wn * max_ellw[1] > max_ellw[0] * wd:
            max_ellw = (ell * wn, wd)
    unit = 1 << KG
    lb_w = (sum_w, unit)
    lb_w0 = (sum_w0, unit)
    lb_q = [(sv, unit) for sv in sum_q]
    m1 = (max_ell, g)                         # max_x LB(x)
    m2 = (max_ellw[0], max_ellw[1] * g)       # max_x LB(x) w_q(x - y)

    # Line W
    ok_w = p_le(lb_w, e2u)
    emit("LINE W    %s lower[sum w(x-y)^2 |u|^2]=%s <= upper[exp(2|t|B)]=%s  %s" % (
        name, lo_s(lb_w), up_s(e2u), verdict(ok_w)))
    res["W"].append((name, ok_w))

    # Control NC-2
    chk2 = p_le(lb_w, e1u)
    emit("CONTROL NC-2 %s lower[sum w(x-y)^2 |u|^2]=%s <= upper[exp(|t|B)]=%s  check=%s" % (
        name, lo_s(lb_w), up_s(e1u), verdict(chk2)))
    ctl["NC-2"].append((name, chk2))

    # Control NC-W
    chkw = p_le(lb_w0, e2u)
    emit("CONTROL NC-W %s lower[sum w(x)^2 |u|^2]=%s <= upper[exp(2|t|B)]=%s  check=%s" % (
        name, lo_s(lb_w0), up_s(e2u), verdict(chkw)))
    ctl["NC-W"].append((name, chkw))

    # Line T
    ok_t = True
    best = None
    for i, qv in enumerate(Q_LIST):
        qn, qd = qp[i]
        rhs = p_min(ONE, (e2u[0] * qd * qd, e2u[1] * qn * qn))
        ok = p_le(lb_q[i], rhs)
        ok_t = ok_t and ok
        emit("  T-detail %s Q=%s lower[tail sum]=%s <= upper[min(1,exp(2|t|B)/Q^2)]=%s  %s" % (
            name, fr_s(qv), lo_s(lb_q[i]), up_s(rhs), verdict(ok)))
        score = log2_pair(lb_q[i]) - log2_pair(rhs)
        if best is None or score > best[0]:
            best = (score, i, rhs)
    emit("LINE T    %s %d levels Q, binding Q=%s: lower[tail sum]=%s <= upper[min(1,exp(2|t|B)/Q^2)]=%s  %s" % (
        name, len(Q_LIST), fr_s(Q_LIST[best[1]]), lo_s(lb_q[best[1]]), up_s(best[2]), verdict(ok_t)))
    res["T"].append((name, ok_t))

    # Line A
    ok_a1 = p_le(m1, ONE)
    ok_a2 = p_le(m2, e1u)
    ok_a = ok_a1 and ok_a2
    emit("LINE A    %s max lower|u|=%s <= 1 ; max lower|u|*w(x-y)=%s <= upper[exp(|t|B)]=%s  %s" % (
        name, lo_s(m1), lo_s(m2), up_s(e1u), verdict(ok_a)))
    res["A"].append((name, ok_a))

    # Line E
    v2 = 2 * abs_t * b_gauss
    v1 = abs_t * b_gauss
    nj_pairs = [(n, j) for n in N_RANGE for j in J_RANGE if v2 / 2 ** j < n + 2]
    ok_e = True
    best_t = None
    best_a = None
    for (n, j) in nj_pairs:
        e2maj = exp_majorant(v2, n, j, True)
        e1maj = exp_majorant(v1, n, j, True)
        for i in range(len(Q_LIST)):
            qn, qd = qp[i]
            rhs = p_min(ONE, (e2maj[0] * qd * qd, e2maj[1] * qn * qn))
            ok = p_le(lb_q[i], rhs)
            ok_e = ok_e and ok
            score = log2_pair(lb_q[i]) - log2_pair(rhs)
            if best_t is None or score > best_t[0]:
                best_t = (score, n, j, i, rhs)
        ok = ok_a1 and p_le(m2, e1maj)
        ok_e = ok_e and ok
        score = log2_pair(m2) - log2_pair(e1maj)
        if best_a is None or score > best_a[0]:
            best_a = (score, n, j, e1maj)
    if nj_pairs:
        emit("LINE E    %s %d/%d pairs (n,j); T-part binding (n,j,Q)=(%d,%d,%s): lower=%s <= "
             "upper[min(1,E(2|t|B')/Q^2)]=%s ; A-part binding (n,j)=(%d,%d): lower[max |u|*w]=%s <= "
             "upper[E(|t|B')]=%s ; max lower|u|=%s <= 1  %s" % (
                 name, len(nj_pairs), len(N_RANGE) * len(J_RANGE), best_t[1], best_t[2], fr_s(Q_LIST[best_t[3]]),
                 lo_s(lb_q[best_t[3]]), up_s(best_t[4]), best_a[1], best_a[2], lo_s(m2), up_s(best_a[3]),
                 lo_s(m1), verdict(ok_e)))
    else:
        emit("LINE E    %s no (n,j) satisfies 2|t|B'/2^j < n+2: vacuous  PASS" % name)
    res["E"].append((name, ok_e))


# ----------------------------------------------------------------------------------------------------------------------
# Control NC-H (non-Hermitian shift, exact closed form) with guard G3
# ----------------------------------------------------------------------------------------------------------------------

def shift_closed_form(t, k):
    """(i t)^k/k! as exact (Re, Im) Fractions."""
    m = t ** k / math.factorial(k)
    r = k % 4
    if r == 0:
        return (m, Fraction(0))
    if r == 1:
        return (Fraction(0), m)
    if r == 2:
        return (-m, Fraction(0))
    return (Fraction(0), -m)


def evaluate_nch(ctl):
    c = NCH_STENCIL
    if is_hermitian(c):
        raise AssertionError("guard G1: the NC-H stencil must not be Hermitian")
    q_pairs = [pair(qj) for qj in NCH_Q]
    for (name, t, y) in NCH_CASES:
        a, b = t.numerator, t.denominator
        # Guard G3: the recurrence reproduces the Taylor polynomial of the closed form.
        acoef, den = taylor_numerators(c, NCH_D, a, b, y, NCH_GUARD_N)
        for k in range(NCH_GUARD_N + 1):
            ar, ai = acoef.get(vadd(y, (k,)), (0, 0))
            er, ei = shift_closed_form(t, k)
            if Fraction(ar, den) != er or Fraction(ai, den) != ei:
                raise AssertionError("guard G3: recurrence differs from (i t)^k/k! in NC-H case " + name)
        for x, (ar, ai) in acoef.items():
            k = x[0] - y[0]
            if not (0 <= k <= NCH_GUARD_N) and (ar != 0 or ai != 0):
                raise AssertionError("guard G3: recurrence nonzero off y..y+N in NC-H case " + name)
        # The check: partial sum of the weighted norm (lower bound) against exp(2|t|B_q) rounded up.
        wcache = {}
        lb = Fraction(0)
        for k in range(NCH_TERMS + 1):
            wn, wd = weight_pair(q_pairs, (k,), wcache)
            lb += Fraction(wn * wn, wd * wd) * t ** (2 * k) / math.factorial(k) ** 2
        b_up = rate_upper(c, NCH_D, q_pairs)
        e2u = exp_upper(2 * abs(t) * b_up)
        chk = p_le(pair(lb), e2u)
        emit("CONTROL NC-H %s t=%s y=%s (guard G3 ok) lower[sum_{k<=%d} t^2k/(k!)^2]=%s <= upper[exp(2|t|B)]=%s"
             "  check=%s" % (name, fr_s(t), str(y), NCH_TERMS, lo_s(pair(lb)), up_s(e2u), verdict(chk)))
        ctl["NC-H"].append((name, chk))


# ----------------------------------------------------------------------------------------------------------------------
# Line X and control NC-X
# ----------------------------------------------------------------------------------------------------------------------

def x_random_points():
    rng = random.Random(SEED)
    pts = []
    for _ in range(X_RANDOM_COUNT):
        m = rng.randrange(1, 1001)
        e = rng.randrange(0, 12)
        pts.append(Fraction(m, 1000) * 2 ** e)
    return pts


def evaluate_x(res, ctl):
    rand_pts = x_random_points()
    cache = {}
    total_points = 0
    for n in N_RANGE:
        for j in J_RANGE:
            lim = (n + 2) * 2 ** j
            cand = list(X_BASE) + rand_pts + [Fraction(lim, 2), Fraction(lim * 999, 1000)]
            pts = sorted(set(x for x in cand if x >= 0 and x / 2 ** j < n + 2))
            total_points += len(pts)
            ok_all = True
            best = None
            nfail_ncx = 0
            best_ncx = None
            for x in pts:
                lo = cache.get(x)
                if lo is None:
                    lo = exp_lower_partial(x)
                    cache[x] = lo
                maj = exp_majorant(x, n, j, True)
                ok = p_le(lo, maj)
                ok_all = ok_all and ok
                score = log2_pair(lo) - log2_pair(maj)
                if best is None or score > best[0]:
                    best = (score, x, lo, maj)
                maj_nt = exp_majorant(x, n, j, False)
                chk = p_le(lo, maj_nt)
                ctl["NC-X"].append(("(n=%d,j=%d,x=%s)" % (n, j, fr_s(x)), chk))
                if not chk:
                    nfail_ncx += 1
                score = log2_pair(lo) - log2_pair(maj_nt)
                if best_ncx is None or score > best_ncx[0]:
                    best_ncx = (score, x, lo, maj_nt)
            if not pts:
                raise AssertionError("line X: empty grid for (n, j)")
            emit("LINE X    n=%d j=%d points=%d binding x=%s: lower[T_K(x)]=%s <= upper[E_{n,j}(x)]=%s  %s" % (
                n, j, len(pts), fr_s(best[1]), lo_s(best[2]), up_s(best[3]), verdict(ok_all)))
            res["X"].append(("(n=%d,j=%d)" % (n, j), ok_all))
            emit("CONTROL NC-X n=%d j=%d check FAILs at %d of %d points; binding x=%s: lower[T_K(x)]=%s <= "
                 "upper[E_{n,j}(x) without tail]=%s" % (
                     n, j, nfail_ncx, len(pts), fr_s(best_ncx[1]), lo_s(best_ncx[2]), up_s(best_ncx[3])))
    emit("LINE X    grid: %d instances (x, n, j), %d distinct x" % (total_points, len(cache)))


# ----------------------------------------------------------------------------------------------------------------------
# Summary and entry point
# ----------------------------------------------------------------------------------------------------------------------

def summarize(res, ctl):
    all_ok = True
    for line in ("W", "T", "A", "X", "E"):
        items = res[line]
        failing = [label for label, ok in items if not ok]
        ok = bool(items) and not failing
        emit("SUMMARY LINE %s: %d cases, %d PASS, %d FAIL -> %s%s" % (
            line, len(items), len(items) - len(failing), len(failing), verdict(ok),
            (" (failing: " + " ".join(failing) + ")") if failing else ""))
        all_ok = all_ok and ok
    for cname in ("NC-2", "NC-H", "NC-W", "NC-X"):
        items = ctl[cname]
        failing = [label for label, chk in items if not chk]
        ok = bool(failing)
        shown = failing if len(failing) <= 20 else failing[:20] + ["... (%d more)" % (len(failing) - 20)]
        emit("SUMMARY CONTROL %s: check FAILs on %d of %d cases%s -> %s" % (
            cname, len(failing), len(items), (": " + " ".join(shown)) if failing else "",
            "control fails as required" if ok else "CONTROL DID NOT FAIL (overall FAIL)"))
        all_ok = all_ok and ok
    return all_ok


def self_sha256():
    try:
        with open(__file__, "rb") as fh:
            return hashlib.sha256(fh.read()).hexdigest()
    except Exception as exc:   # informational only
        return "unavailable (%s)" % type(exc).__name__


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    t_start = time.time()
    emit("cone_checks.py: registered rigorous numeric test of batch CONE (drafts CONE-W, -T, -A, -X, -E)")
    emit("program sha256: " + self_sha256())
    emit("python: " + " ".join(sys.version.split()))
    emit("constants: P_SQRT=%d KG=%d B_GRID=1e-40 EXP_BITS=%d R_TARGET=1e-30 N_MAX=%d SEED=%d cases=%d" % (
        P_SQRT, KG, EXP_BITS, N_MAX, SEED, len(CASES)))
    res = {"W": [], "T": [], "A": [], "X": [], "E": []}
    ctl = {"NC-2": [], "NC-H": [], "NC-W": [], "NC-X": []}
    for cs in CASES:
        t0 = time.time()
        evaluate_case(cs, res, ctl)
        emit("TIMING case %s: %.1f s (wall clock; not part of any verdict)" % (cs["name"], time.time() - t0))
    t0 = time.time()
    evaluate_nch(ctl)
    emit("TIMING NC-H: %.1f s (wall clock; not part of any verdict)" % (time.time() - t0))
    t0 = time.time()
    evaluate_x(res, ctl)
    emit("TIMING line X and NC-X: %.1f s (wall clock; not part of any verdict)" % (time.time() - t0))
    overall = summarize(res, ctl)
    emit("TIMING total: %.1f s (wall clock; not part of any verdict)" % (time.time() - t_start))
    emit("OVERALL PASS" if overall else "OVERALL FAIL")
    return 0 if overall else 1


if __name__ == "__main__":
    try:
        rc = main()
    except BaseException as exc:   # a crash is a FAIL
        print("CRASH: %s: %s" % (type(exc).__name__, exc), flush=True)
        traceback.print_exc(file=sys.stdout)
        print("OVERALL FAIL", flush=True)
        rc = 1
    sys.stdout.flush()
    sys.exit(rc)
