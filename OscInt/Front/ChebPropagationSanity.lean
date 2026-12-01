/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.ChebPropagation
import OscInt.Front.FiniteRangePropagationSanity
import OscInt.Front.FiniteRangeFinal
import OscInt.Front.FiniteRangePropagationFinal

/-! # Sanity theorems through the batch-CHEB statement constants

As for batches FRG and PRP (lessons 33, 38, 44, 47): every theorem about a DRAFT statement of
`OscInt/Statements/ChebPropagation.lean` takes that statement constant as its only statement hypothesis (consistency
theorems take two), discharges its hypotheses on closed data and concludes its conclusion there. No theorem here
proves, or uses a proof of, CHEB-C, CHEB-P, CHEB-N, CHEB-E, CHEB-R, CHEB-X or CHEB-M, or a lemma of their planned
route (the polynomial identity of CHEB-C for all `a`, `x`, `M`; the Taylor bound for `e^{iy}`; the Pell identity;
self-adjointness or `‖𝒮‖ ≤ 1` on `ℓ²`; the general recurrence of CHEB-X; the half-depth identities in general).
Instances on closed data (a fixed small `M`, a fixed stencil, fixed sites) are checked by computation. The PROVED
theorems `OscInt.API.finiteRangeExistsUnique` (FRG-E) and `OscInt.API.hopEntry` (HOP-E), and the FRG and PRP sanity
layers, supply solutions, data and site enclosures. Planted controls: `plants/` of this batch.

Data (`e` the unit vector of `ℤ¹`, sites written `pt k`):
* `S = {e, −e}`: `h = 1` (`R = 2`, numerators `c = 1`, `R' = 2`); `h = 1/2 = c/2`; the shift `h(e) = 1`, `h(−e) = 0`
  (not Hermitian, `R = 1`); the purely imaginary Hermitian `h(±e) = ±i`.
* `S = {e, −e, 0}`, the FRG data `h(e) = (1 + 2i)/3`, `h(−e) = (1 − 2i)/3`, `h(0) = 1/5` = `c/15` (complex, distinct,
  nonzero; `R = 2`, `R' = 30`, `c₀ = 1/5`).
* `S = {e}`, `c = 1 + 2i`, `D = 3` (not Hermitian; CHEB-X has no Hermitian hypothesis).
* `S = {±e, ±2e}`, `c(±e) = 1 ± i`, `c(±2e) = 1` (non-bipartite and complex); `S = {±e, ±2e, ±3e}`, `h = c = 1`.
* `S = {0}` in `ℤ¹` with `c(0) = 3`, `D = 15` (`R' = 0`); `d = 0`, `S = {0}` with the explicit solutions
  `e^{i h(0) t} f` (every `h`); `S = ∅` with constant solutions.
Form A (unconditional): `c_n(a, M) = 0` for `n > M`; `c_0(a, 0) = 1`; `c_0(0, M) = 1`, `c_n(0, M) = 0` (`n ≥ 1`);
`c_n(a, M)` for `M ≤ 3` and every `a` (`c_1(a, 1) = i a`); CHEB-C's identity at `M = 3`; `e_{N,M}(0) = 0`,
`e ≥ 0`, `e` for `N ≥ M`; `c₀`; `R, R' ≥ 0`; `R = R' = 0` at `d = 0` and `S = ∅`; `R = 0` gives `𝒮 = 0`,
`T_{n+2}(𝒮) = −T_n(𝒮)`, `Q_N(𝒮) = id`; `R = R'/D`; `T_n(𝒮)` values and `B_n` values (`decide`) on the stencils;
CHEB-X and CHEB-R on closed data; CHEB-E at `d = 0` holds with equality (the sign of the gauge factor).
Bites (each hypothesis matters on a datum): `|x| ≤ 1` (CHEB-P, `x = 4`); Hermitian (CHEB-N, shift stencil:
`(T_2(𝒮) δ₀)(2) = 2`; CHEB-E and CHEB-M, `d = 0`, `h(0) = −i`; CHEB-R, shift stencil); the conjugation in CHEB-R
(imaginary stencil); the solution notion (CHEB-E: derivative and datum clauses; CHEB-M); `R' > 0`, `0 < D` and
`h = c/D` (CHEB-X); `h = c/D` (CHEB-M).
No bite, with the reason (`nobite_modulus_denominator`, `nobite_modulus_time`): in CHEB-M the hypotheses `0 < D` and
`0 < b` are redundant; at `D = 0` (so `h = 0` on `S`) or `b = 0` (time `0`) the conclusion holds outright, because
`α = 0`, the centre is `δ_y(x)` and the radius `0`. The squared clauses of CHEB-M follow from its modulus clauses
(`squares_of_modulus`) and its existence clause is the proved FRG-E.
Form B: CHEB-C at `x = ±1` and its parity part (`‖c_n‖ = |Re c_n| + |Im c_n|`); CHEB-P at `x = ±1` and the bounds
`|cos 1 − 1/2|, |sin 1 − 5/6| ≤ 1/24`, `|cos(1/2) − 3/4|, |sin(1/2) − 7/16| ≤ 1/3` (`N < M`); CHEB-N at `n = 1`
(contraction) and `|(T_n(𝒮) δ_y)(x)| ≤ 1`; CHEB-E at `R = 0` (`u(t) = e^{i t c₀} f`), at a site, and at the FRG data
(`u(1/4, e) ≠ 0`); CHEB-M at the FRG data (`√5/12 − 1/8 ≤ |u(1/4, e)| ≤ √5/12 + 1/8`, with the proved HOP-E:
`Re u(1/4, e) < 0`) and at `R' = 0` (`|u(t, x)| = δ_y(x)`); CHEB-R on the diagonal (real, `≥ −1`) and its odd
identity on the imaginary stencil; CHEB-X on the one-directional data and integrality; consistency: CHEB-X with CHEB-N
(`|B_n(x)| ≤ R'^n`) and CHEB-X with CHEB-R (the integer half-depth form).
What this layer cannot see (plant record): the radius's `|Re c_n| + |Im c_n|` equals `‖c_n‖` given CHEB-C (plant
D-c); the sign of `i` in the coefficients and the orientation of the numerators are invisible to CHEB-M on real or
bipartite stencils, where they map the centre `P` to `conj P` (seen only on the non-bipartite complex data, plants
K-e and G-b); the factor `1/2` on CHEB-M's radius is not refuted by this layer's data (plant M-b refutes it with three
pairs; this header first said it was invisible on one-pair stencils, which is false: pre-proof referee A refuted it on
one, `review/2026-11-30-CHEB-SPLIT-preproof-answers.md`, A1); the Taylor term `|a|^M/M!` for `|a|^{M+1}/(M+1)!` is not refuted
through CHEB-M (plant D-b).
-/

namespace OscInt.API.ChebPropagationSanity

open OscInt.Statements OscInt.API.LatticeGroupSanity OscInt.API.FiniteRangeSanity
  OscInt.API.FiniteRangePropagationSanity

/-- `c_n(a, M) = 0` for `n > M` (the sum over `n ≤ j ≤ M` is empty). -/
theorem chebCoeff_of_lt {a : ℝ} {M n : ℕ} (h : M < n) : chebCoeff a M n = 0 := by
  rw [chebCoeff, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- `c_0(a, 0) = 1`. -/
theorem chebCoeff_zero_zero (a : ℝ) : chebCoeff a 0 0 = 1 := by
  simp [chebCoeff]

/-- `c_0(0, M) = 1` for every `M` (only `j = 0` survives, `0⁰ = 1`). -/
theorem chebCoeff_arg_zero_zero (M : ℕ) : chebCoeff 0 M 0 = 1 := by
  rw [chebCoeff, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le M⟩) h

/-- `c_n(0, M) = 0` for `n ≥ 1` and every `M`. -/
theorem chebCoeff_arg_zero_pos {M n : ℕ} (hn : 1 ≤ n) : chebCoeff 0 M n = 0 := by
  rw [chebCoeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
  simp [zero_pow this]

/-- `c_1(a, 1) = i a`. -/
theorem chebCoeff_one_one (a : ℝ) : chebCoeff a 1 1 = Complex.I * a := by
  simp [chebCoeff]

/-- `c_0(a, 1) = 1`. -/
theorem chebCoeff_one_zero (a : ℝ) : chebCoeff a 1 0 = 1 := by
  simp [chebCoeff, Finset.sum_Icc_succ_top]

/-- `c_0(a, 2) = 1 − a²/4`. -/
theorem chebCoeff_two_zero (a : ℝ) : chebCoeff a 2 0 = 1 - (a : ℂ) ^ 2 / 4 := by
  simp [chebCoeff, Finset.sum_Icc_succ_top, Nat.factorial]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- `c_1(a, 2) = i a`. -/
theorem chebCoeff_two_one (a : ℝ) : chebCoeff a 2 1 = Complex.I * a := by
  simp [chebCoeff, Finset.sum_Icc_succ_top]

/-- `c_2(a, 2) = −a²/4`. -/
theorem chebCoeff_two_two (a : ℝ) : chebCoeff a 2 2 = -(a : ℂ) ^ 2 / 4 := by
  simp [chebCoeff, Nat.factorial]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- `c_0(a, 3) = 1 − a²/4`. -/
theorem chebCoeff_three_zero (a : ℝ) : chebCoeff a 3 0 = 1 - (a : ℂ) ^ 2 / 4 := by
  simp [chebCoeff, Finset.sum_Icc_succ_top, Nat.factorial, Nat.even_iff]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- `c_1(a, 3) = i a − i a³/8`. -/
theorem chebCoeff_three_one (a : ℝ) : chebCoeff a 3 1 = Complex.I * a - Complex.I * (a : ℂ) ^ 3 / 8 := by
  simp [chebCoeff, Finset.sum_Icc_succ_top, Nat.factorial]
  ring_nf
  simp [Complex.I_pow_three]
  ring

/-- `c_2(a, 3) = −a²/4`. -/
theorem chebCoeff_three_two (a : ℝ) : chebCoeff a 3 2 = -(a : ℂ) ^ 2 / 4 := by
  simp [chebCoeff, Finset.sum_Icc_succ_top, Nat.factorial]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- `c_3(a, 3) = −i a³/24`. -/
theorem chebCoeff_three_three (a : ℝ) : chebCoeff a 3 3 = -(Complex.I * (a : ℂ) ^ 3 / 24) := by
  simp [chebCoeff, Nat.factorial]
  ring_nf
  simp [Complex.I_pow_three]
  ring

/-- `T_3(x) = 4x³ − 3x`. -/
theorem T_three_eval (x : ℝ) : (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ)).eval x = 4 * x ^ 3 - 3 * x := by
  have h := Polynomial.Chebyshev.T_add_two ℝ 1
  norm_num at h
  rw [show ((3 : ℕ) : ℤ) = 3 by norm_num, h, Polynomial.Chebyshev.T_two]
  simp
  ring

/-- **CHEB-C at `M = 3`, all real `a`, `x`** (a fixed small `M`, checked by computation):
`1 + i a x − (a x)²/2 − i (a x)³/6 = Σ_{n ≤ 3} c_n(a, 3) T_n(x)`. -/
theorem coeff_identity_three (a x : ℝ) :
    (∑ j ∈ Finset.range (3 + 1), (Complex.I * ((a * x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) =
      ∑ n ∈ Finset.range (3 + 1), chebCoeff a 3 n * (((Polynomial.Chebyshev.T ℝ n).eval x : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [chebCoeff_three_zero, chebCoeff_three_one, chebCoeff_three_two, chebCoeff_three_three, T_three_eval]
  simp [Polynomial.Chebyshev.T_two, Nat.factorial]
  ring_nf
  simp [Complex.I_sq, Complex.I_pow_three]
  ring

/-- `e_{N,M}(0) = 0` for all `N`, `M`. -/
theorem chebRadius_arg_zero (N M : ℕ) : chebRadius 0 N M = 0 := by
  rw [chebRadius]
  refine (add_eq_zero_iff_of_nonneg (by positivity)
    (Finset.sum_nonneg fun n _ => by positivity)).2 ⟨by simp, Finset.sum_eq_zero fun n hn => ?_⟩
  rw [chebCoeff_arg_zero_pos (by have := (Finset.mem_Ioc.1 hn).1; omega)]
  simp

/-- `e_{N,M}(a) ≥ 0`. -/
theorem chebRadius_nonneg (a : ℝ) (N M : ℕ) : 0 ≤ chebRadius a N M := by
  rw [chebRadius]
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun n _ => by positivity)

/-- `N ≥ M`: the radius is the Taylor term `|a|^{M+1}/(M+1)!` alone. -/
theorem chebRadius_of_le {a : ℝ} {N M : ℕ} (h : M ≤ N) :
    chebRadius a N M = |a| ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  rw [chebRadius, Finset.Ioc_eq_empty (by omega), Finset.sum_empty, add_zero]

/-- `0 ∉ S`: `c₀ = 0`. -/
theorem hopOnsite_of_not_mem {d : ℕ} {S : Finset (Fin d → ℤ)} (h : (Fin d → ℤ) → ℂ) (h0 : (0 : Fin d → ℤ) ∉ S) :
    hopOnsite d S h = 0 := ite_eq_right h0

/-- `0 ∈ S`: `c₀ = Re h(0)`. -/
theorem hopOnsite_of_mem {d : ℕ} {S : Finset (Fin d → ℤ)} (h : (Fin d → ℤ) → ℂ) (h0 : (0 : Fin d → ℤ) ∈ S) :
    hopOnsite d S h = (h 0).re := ite_eq_left h0

/-- `R ≥ 0`. -/
theorem chebScale_nonneg (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : 0 ≤ chebScale d S h :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- `R' ≥ 0`. -/
theorem gaussChebScale_nonneg (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) :
    0 ≤ gaussChebScale d S c :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- `d = 0`: there is no nonzero offset, so `R = 0` for every `S`, `h`. -/
theorem chebScale_dim0 (S : Finset (Fin 0 → ℤ)) (h : (Fin 0 → ℤ) → ℂ) : chebScale 0 S h = 0 := by
  rw [chebScale]
  refine Finset.sum_eq_zero fun z hz => ?_
  exact absurd (Subsingleton.elim z 0) (Finset.mem_filter.1 hz).2

/-- `d = 0`: `R' = 0` for every `S`, `c`. -/
theorem gaussChebScale_dim0 (S : Finset (Fin 0 → ℤ)) (c : (Fin 0 → ℤ) → GaussianInt) :
    gaussChebScale 0 S c = 0 := by
  rw [gaussChebScale]
  refine Finset.sum_eq_zero fun z hz => ?_
  exact absurd (Subsingleton.elim z 0) (Finset.mem_filter.1 hz).2

/-- `S = ∅`: `R = 0`. -/
theorem chebScale_empty (d : ℕ) (h : (Fin d → ℤ) → ℂ) : chebScale d ∅ h = 0 := by
  simp [chebScale]

/-- `S = ∅`: `R' = 0`. -/
theorem gaussChebScale_empty (d : ℕ) (c : (Fin d → ℤ) → GaussianInt) : gaussChebScale d ∅ c = 0 := by
  simp [gaussChebScale]

/-- `R = 0`: `𝒮 = 0` (Lean's `R⁻¹ = 0`). -/
theorem chebStep_of_scale_zero {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} (hR : chebScale d S h = 0)
    (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) : chebStep d S h g x = 0 := by
  rw [chebStep, hR, Complex.ofReal_zero, div_zero]

/-- `R = 0`: `T_{n+2}(𝒮) g = −T_n(𝒮) g`. -/
theorem chebApply_add_two_of_scale_zero {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}
    (hR : chebScale d S h = 0) (n : ℕ) (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    chebApply d S h (n + 2) g x = -chebApply d S h n g x := by
  show 2 * chebStep d S h (chebApply d S h (n + 1) g) x - chebApply d S h n g x = _
  rw [chebStep_of_scale_zero hR]
  ring

/-- `R = 0`: `T_1(𝒮) g = 0` and `T_2(𝒮) g = −g`. -/
theorem chebApply_one_two_of_scale_zero {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}
    (hR : chebScale d S h = 0) (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    chebApply d S h 1 g x = 0 ∧ chebApply d S h 2 g x = -g x :=
  ⟨chebStep_of_scale_zero hR g x, chebApply_add_two_of_scale_zero hR 0 g x⟩

/-- `R = 0`: `Q_N(𝒮) g = g` for all `t`, `N`, `M` (`c_0(0, M) = 1`, `c_n(0, M) = 0` for `n ≥ 1`). -/
theorem chebPoly_of_scale_zero {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} (hR : chebScale d S h = 0)
    (t : ℝ) (N M : ℕ) (g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) : chebPoly d S h t N M g x = g x := by
  rw [chebPoly, hR, mul_zero, Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => by
    rw [chebCoeff_arg_zero_pos (by omega), zero_mul], zero_add, chebCoeff_arg_zero_zero, one_mul]
  rfl

/-- `R = 0`: the radius at `t R = 0` vanishes. -/
theorem chebRadius_of_scale_zero {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}
    (hR : chebScale d S h = 0) (t : ℝ) (N M : ℕ) : chebRadius (t * chebScale d S h) N M = 0 := by
  rw [hR, mul_zero, chebRadius_arg_zero]

/-- `d = 0`, `S = {0}`: `c₀ = Re h(0)`. -/
theorem hopOnsite_dim0 (h : (Fin 0 → ℤ) → ℂ) : hopOnsite 0 {0} h = (h 0).re :=
  hopOnsite_of_mem h (Finset.mem_singleton_self 0)

/-- **Bridge** `R = R'/D` whenever `h = c/D` on `S`, `D > 0`. -/
theorem chebScale_of_gauss {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}
    {c : (Fin d → ℤ) → GaussianInt} {D : ℕ} (hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) :
    chebScale d S h = (gaussChebScale d S c : ℝ) / (D : ℝ) := by
  rw [chebScale, gaussChebScale, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [hc z (Finset.mem_filter.1 hz).1, GaussianInt.toComplex_def]
  have e1 : ((↑(c z).re + ↑(c z).im * Complex.I) / (D : ℂ)).re = ((c z).re : ℝ) / D := by
    rw [show (D : ℂ) = ((D : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    simp
  have e2 : ((↑(c z).re + ↑(c z).im * Complex.I) / (D : ℂ)).im = ((c z).im : ℝ) / D := by
    rw [show (D : ℂ) = ((D : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    simp
  rw [e1, e2, abs_div, abs_div, abs_of_pos hD', ← add_div]
  push_cast
  rfl

/-- The site `k e` of `ℤ¹`. -/
def pt (k : ℤ) : Fin 1 → ℤ := fun _ => k

theorem pt_zero : pt 0 = 0 := rfl

theorem e_eq_pt : latticeUnit 1 0 = pt 1 := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [pt, latticeUnit]

theorem neg_e_eq_pt : -latticeUnit 1 0 = pt (-1) := by
  rw [e_eq_pt]
  rfl

theorem pt_sub_e (k : ℤ) : pt k - latticeUnit 1 0 = pt (k - 1) := by
  rw [e_eq_pt]
  rfl

theorem pt_add_e (k : ℤ) : pt k + latticeUnit 1 0 = pt (k + 1) := by
  rw [e_eq_pt]
  rfl

theorem pt_inj {a b : ℤ} : pt a = pt b ↔ a = b :=
  ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩

/-- `δ_{b e}(a e)` in `ℤ¹`. -/
theorem siteDelta_pt (a b : ℤ) : siteDelta 1 (pt b) (pt a) = if a = b then 1 else 0 := by
  rw [siteDelta]
  exact if_congr pt_inj rfl rfl

/-- `T_2(𝒮) g = 2 𝒮 (𝒮 g) − g`. -/
theorem chebApply_two (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    chebApply d S h 2 g x = 2 * chebStep d S h (chebStep d S h g) x - g x := rfl

/-- `T_{n+2}(𝒮) g = 2 𝒮 T_{n+1}(𝒮) g − T_n(𝒮) g` at a site. -/
theorem chebApply_add_two (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (n : ℕ) (x : Fin d → ℤ) :
    chebApply d S h (n + 2) g x = 2 * chebStep d S h (chebApply d S h (n + 1) g) x - chebApply d S h n g x := rfl

theorem pmS_filter : pmS.filter (· ≠ 0) = pmS := by decide

theorem hermS1_filter : hermS1.filter (· ≠ 0) = pmS := by decide

/-- `R` for a stencil whose off-diagonal part is `{e, −e}`. -/
theorem chebScale_pm {S : Finset (Fin 1 → ℤ)} (hS : S.filter (· ≠ 0) = pmS) (h : (Fin 1 → ℤ) → ℂ) :
    chebScale 1 S h = (|(h (latticeUnit 1 0)).re| + |(h (latticeUnit 1 0)).im|) +
      (|(h (-latticeUnit 1 0)).re| + |(h (-latticeUnit 1 0)).im|) := by
  rw [chebScale, hS, pmS, Finset.sum_pair e1_ne_neg]

/-- `𝒮` for a stencil whose off-diagonal part is `{e, −e}`. -/
theorem chebStep_pm {S : Finset (Fin 1 → ℤ)} (hS : S.filter (· ≠ 0) = pmS) (h g : (Fin 1 → ℤ) → ℂ)
    (x : Fin 1 → ℤ) : chebStep 1 S h g x = (h (latticeUnit 1 0) * g (x - latticeUnit 1 0) +
      h (-latticeUnit 1 0) * g (x + latticeUnit 1 0)) / (chebScale 1 S h : ℂ) := by
  rw [chebStep, hS, hopApply, pmS, Finset.sum_pair e1_ne_neg, sub_neg_eq_add]

/-- `R = 2` for `S = {e, −e}`, `h = 1`. -/
theorem chebScale_pmH : chebScale 1 pmS pmH = 2 := by
  rw [chebScale_pm pmS_filter]
  norm_num [pmH]

/-- The shift stencil `S = {e, −e}`, `h(e) = 1`, `h(−e) = 0` (not Hermitian). -/
noncomputable def shiftH (z : Fin 1 → ℤ) : ℂ := if z = latticeUnit 1 0 then 1 else 0

theorem shiftH_e : shiftH (latticeUnit 1 0) = 1 := ite_eq_left rfl

theorem shiftH_neg_e : shiftH (-latticeUnit 1 0) = 0 := ite_eq_right e1_ne_neg.symm

/-- `R = 1` for the shift stencil. -/
theorem chebScale_shift : chebScale 1 pmS shiftH = 1 := by
  rw [chebScale_pm pmS_filter, shiftH_e, shiftH_neg_e]
  norm_num

/-- The purely imaginary Hermitian stencil `S = {e, −e}`, `h(e) = i`, `h(−e) = −i`. -/
noncomputable def imH (z : Fin 1 → ℤ) : ℂ :=
  if z = latticeUnit 1 0 then Complex.I else if z = -latticeUnit 1 0 then -Complex.I else 0

theorem imH_e : imH (latticeUnit 1 0) = Complex.I := ite_eq_left rfl

theorem imH_neg_e : imH (-latticeUnit 1 0) = -Complex.I := by
  rw [imH, ite_eq_right e1_ne_neg.symm, ite_eq_left rfl]

/-- `R = 2` for the imaginary stencil. -/
theorem chebScale_im : chebScale 1 pmS imH = 2 := by
  rw [chebScale_pm pmS_filter, imH_e, imH_neg_e]
  norm_num

/-- `R = 2` for the `d = 1` Hermitian data of batch FRG (`|Re| + |Im| = 1/3 + 2/3` twice). -/
theorem chebScale_herm1 : chebScale 1 hermS1 hermH1 = 2 := by
  rw [chebScale_pm hermS1_filter, hermH1_e, hermH1_neg_e]
  norm_num [Complex.div_re, Complex.div_im, abs_of_pos]

/-- `pm`: `(𝒮 δ₀)(k)` for `k = 0, ±1`. -/
theorem pm_T1 : chebApply 1 pmS pmH 1 (siteDelta 1 (pt 0)) (pt 0) = 0 ∧
    chebApply 1 pmS pmH 1 (siteDelta 1 (pt 0)) (pt 1) = 1 / 2 ∧
    chebApply 1 pmS pmH 1 (siteDelta 1 (pt 0)) (pt (-1)) = 1 / 2 := by
  simp only [chebApply, chebStep_pm pmS_filter, chebScale_pmH, pt_sub_e, pt_add_e, siteDelta_pt, pmH]
  norm_num

/-- `pm`: `(T_2(𝒮) δ₀)(k)` for `k = 0, 1, 2`: `0, 0, 1/2`. -/
theorem pm_T2 : chebApply 1 pmS pmH 2 (siteDelta 1 (pt 0)) (pt 0) = 0 ∧
    chebApply 1 pmS pmH 2 (siteDelta 1 (pt 0)) (pt 1) = 0 ∧
    chebApply 1 pmS pmH 2 (siteDelta 1 (pt 0)) (pt 2) = 1 / 2 := by
  simp only [chebApply_two, chebStep_pm pmS_filter, chebScale_pmH, pt_sub_e, pt_add_e, siteDelta_pt,
    pmH]
  norm_num

/-- shift: `(T_2(𝒮) δ₀)(2) = 2` and `(T_2(𝒮) δ₀)(0) = −1`. -/
theorem shift_T2 : chebApply 1 pmS shiftH 2 (siteDelta 1 (pt 0)) (pt 2) = 2 ∧
    chebApply 1 pmS shiftH 2 (siteDelta 1 (pt 0)) (pt 0) = -1 := by
  simp only [chebApply_two, chebStep_pm pmS_filter, chebScale_shift, pt_sub_e, pt_add_e, siteDelta_pt,
    shiftH_e, shiftH_neg_e]
  norm_num

/-- herm1: `(T_2(𝒮) δ₀)(0) = 2 |h(e)|²/R² · 2 − 1 = −4/9`. -/
theorem herm1_T2_zero : chebApply 1 hermS1 hermH1 2 (siteDelta 1 (pt 0)) (pt 0) = -4 / 9 := by
  simp only [chebApply_two, chebStep_pm hermS1_filter, chebScale_herm1, pt_sub_e, pt_add_e,
    siteDelta_pt, hermH1_e, hermH1_neg_e]
  norm_num
  ring_nf
  simp [Complex.I_sq]
  norm_num

theorem reach_pm_one : hopReach 1 pmS (pt 0) 1 = {pt 0, pt 1, pt (-1)} := by decide

/-- Sum over `R_1(0) = {0, e, −e}`. -/
theorem sum_reach_pm_one (F : (Fin 1 → ℤ) → ℂ) :
    ∑ s ∈ hopReach 1 (pmS.filter (· ≠ 0)) (pt 0) 1, F s = F (pt 0) + F (pt 1) + F (pt (-1)) := by
  rw [pmS_filter, reach_pm_one, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- imaginary stencil: `𝒮 δ₀` at `0, ±e`. -/
theorem im_S_delta0 :
    chebApply 1 pmS imH 1 (siteDelta 1 (pt 0)) (pt 0) = 0 ∧
    chebApply 1 pmS imH 1 (siteDelta 1 (pt 0)) (pt 1) = Complex.I / 2 ∧
    chebApply 1 pmS imH 1 (siteDelta 1 (pt 0)) (pt (-1)) = -Complex.I / 2 := by
  simp only [chebApply, chebStep_pm pmS_filter, chebScale_im, pt_sub_e, pt_add_e, siteDelta_pt, imH_e,
    imH_neg_e]
  norm_num [Complex.ext_iff]

/-- imaginary stencil: `(𝒮 δ_e)(0) = −i/2`. -/
theorem im_S_deltaE : chebStep 1 pmS imH (siteDelta 1 (pt 1)) (pt 0) = -Complex.I / 2 := by
  simp only [chebStep_pm pmS_filter, chebScale_im, pt_sub_e, pt_add_e, siteDelta_pt, imH_e, imH_neg_e]
  norm_num [Complex.ext_iff]

/-- imaginary stencil: `(T_2(𝒮) δ_e)(k)` for `k = 0, 1, −1`: `0, 0, −1/2`. -/
theorem im_T2_deltaE :
    chebApply 1 pmS imH 2 (siteDelta 1 (pt 1)) (pt 0) = 0 ∧
    chebApply 1 pmS imH 2 (siteDelta 1 (pt 1)) (pt 1) = 0 ∧
    chebApply 1 pmS imH 2 (siteDelta 1 (pt 1)) (pt (-1)) = -1 / 2 := by
  simp only [chebApply_two, chebStep_pm pmS_filter, chebScale_im, pt_sub_e, pt_add_e, siteDelta_pt, imH_e,
    imH_neg_e]
  norm_num [Complex.ext_iff]

/-- imaginary stencil: `(T_3(𝒮) δ_e)(0) = 0`. -/
theorem im_T3_deltaE : chebApply 1 pmS imH 3 (siteDelta 1 (pt 1)) (pt 0) = 0 := by
  simp only [chebApply, chebStep_pm pmS_filter, chebScale_im, pt_sub_e, pt_add_e, siteDelta_pt, imH_e, imH_neg_e]
  norm_num [Complex.ext_iff]

/-- The numerators of the pm data: `c = 1`. -/
def pmC (_ : Fin 1 → ℤ) : GaussianInt := 1

theorem gauss_pm : gaussChebScale 1 pmS pmC = 2 ∧ gaussCheb 1 pmS pmC (pt 0) 1 (pt 1) = 1 ∧
    gaussCheb 1 pmS pmC (pt 0) 2 (pt 0) = 0 ∧ gaussCheb 1 pmS pmC (pt 0) 2 (pt 2) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem gauss_herm1 : gaussChebScale 1 hermS1 herm1C = 30 ∧ gaussCheb 1 hermS1 herm1C (pt 0) 1 (pt 1) = ⟨5, 10⟩ ∧
    gaussCheb 1 hermS1 herm1C (pt 0) 2 (pt 0) = -400 ∧ gaussCheb 1 hermS1 herm1C (pt 0) 2 (pt 2) = ⟨-150, 200⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem gauss_one : gaussChebScale 1 oneS oneC = 3 ∧ gaussCheb 1 oneS oneC (pt 0) 1 (pt 1) = ⟨1, 2⟩ ∧
    gaussCheb 1 oneS oneC (pt 0) 2 (pt 0) = -9 ∧ gaussCheb 1 oneS oneC (pt 0) 2 (pt 2) = ⟨-6, 8⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- shift: `(𝒮 δ₀)(k)` for `k = 0, 1, −1`: `0, 1, 0`. -/
theorem shift_T1 : chebApply 1 pmS shiftH 1 (siteDelta 1 (pt 0)) (pt 0) = 0 ∧
    chebApply 1 pmS shiftH 1 (siteDelta 1 (pt 0)) (pt 1) = 1 ∧
    chebApply 1 pmS shiftH 1 (siteDelta 1 (pt 0)) (pt (-1)) = 0 := by
  simp only [chebApply, chebStep_pm pmS_filter, chebScale_shift, pt_sub_e, pt_add_e, siteDelta_pt, shiftH_e,
    shiftH_neg_e]
  norm_num

/-- The shift stencil is not Hermitian (`h(−e) = 0 ≠ 1 = conj h(e)`). -/
theorem not_hermitian_shift : ¬ IsHermitianHopping 1 pmS shiftH := by
  intro h
  have := (h (latticeUnit 1 0) (by simp [pmS])).2
  rw [shiftH_neg_e, shiftH_e, map_one] at this
  exact zero_ne_one this

/-- The imaginary stencil is Hermitian. -/
theorem isHermitian_im : IsHermitianHopping 1 pmS imH := by
  intro z hz
  simp only [pmS, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ⟨by simp [pmS], by rw [imH_neg_e, imH_e, Complex.conj_I]⟩
  · exact ⟨by simp [pmS], by rw [neg_neg, imH_e, imH_neg_e, map_neg, Complex.conj_I, neg_neg]⟩

/-- **Bite of `|x| ≤ 1`** (CHEB-P): at `a = 1`, `x = 4`, `N = M = 1` the sum is `1 + 4i`, the radius `1/2`, and
`|Im(e^{4i} − 1 − 4i)| = 4 − sin 4 ≥ 3`. -/
theorem bite_scalar_interval : ¬ |(4 : ℝ)| ≤ 1 ∧
    ¬ ‖Complex.exp (Complex.I * ((1 * 4 : ℝ) : ℂ)) -
        ∑ n ∈ Finset.range (1 + 1), chebCoeff 1 1 n * (((Polynomial.Chebyshev.T ℝ n).eval 4 : ℝ) : ℂ)‖ ≤
      chebRadius 1 1 1 := by
  refine ⟨by norm_num [abs_of_pos], fun h => ?_⟩
  rw [chebRadius_of_le le_rfl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, chebCoeff_one_zero, chebCoeff_one_one] at h
  have him := (Complex.abs_im_le_norm _).trans h
  rw [mul_comm Complex.I] at him
  simp [Nat.factorial] at him
  have hs : (Complex.exp (4 * Complex.I)).im = Real.sin 4 := by
    have := Complex.exp_ofReal_mul_I_im 4
    push_cast at this
    exact this
  rw [abs_le, hs] at him
  norm_num at him
  linarith [him.1, Real.sin_le_one 4]

/-- **Bite of `IsHermitianHopping`** (CHEB-N): for the shift stencil (`R = 1`, `𝒮 g(x) = g(x − 1)`),
`(T_2(𝒮) δ₀)(2) = 2`, so no `ℓ²` vector of norm at most `‖δ₀‖ = 1` has the coordinates `T_2(𝒮) δ₀`. -/
theorem bite_contraction_hermitian : ¬ IsHermitianHopping 1 pmS shiftH ∧
    ¬ ∃ w : LatticeL2 1, (∀ x, w x = chebApply 1 pmS shiftH 2 (fun y => (lp.single 2 (pt 0) 1 : LatticeL2 1) y) x) ∧
      ‖w‖ ≤ ‖(lp.single 2 (pt 0) 1 : LatticeL2 1)‖ := by
  refine ⟨not_hermitian_shift, fun ⟨w, hw, hn⟩ => ?_⟩
  have h2 := hw (pt 2)
  rw [← siteDelta_eq_single, shift_T2.1] at h2
  have := (lp.norm_apply_le_norm (by norm_num) w (pt 2)).trans hn
  rw [h2, norm_single_one] at this
  norm_num at this

/-- **Bite of `IsHermitianHopping`** (CHEB-E): `d = 0`, `S = {0}`, `h(0) = −i` (`R = 0`, `c₀ = Re h(0) = 0`), the
solution `u(t) = e^t δ₀`: every candidate `w` has `w = δ₀` and the radius is `0`, but `u(1) ≠ δ₀`. -/
theorem bite_propagation_hermitian :
    ¬ IsHermitianHopping 0 {0} (fun _ => -Complex.I) ∧
      IsFiniteRangeSolution 0 {0} (fun _ => -Complex.I) (delta0 0) (expSol (fun _ => -Complex.I) (delta0 0)) ∧
      ∀ (N M : ℕ) (w : LatticeL2 0),
        (∀ x, w x = Complex.exp (Complex.I * ((1 * hopOnsite 0 {0} (fun _ => -Complex.I) : ℝ) : ℂ)) *
          chebPoly 0 {0} (fun _ => -Complex.I) 1 N M (fun y => (delta0 0 : (Fin 0 → ℤ) → ℂ) y) x) →
        ¬ ‖expSol (fun _ => -Complex.I) (delta0 0) 1 - w‖ ≤
          chebRadius (1 * chebScale 0 {0} (fun _ => -Complex.I)) N M * ‖delta0 0‖ := by
  refine ⟨not_hermitian_onsite, expSol_solution _ _, fun N M w hw hn => ?_⟩
  rw [chebRadius_of_scale_zero (chebScale_dim0 _ _), zero_mul] at hn
  have h0 := hw 0
  rw [chebPoly_of_scale_zero (chebScale_dim0 _ _), hopOnsite_dim0, delta0_dim0] at h0
  have := (lp.norm_apply_le_norm (by norm_num) _ 0).trans hn
  rw [lp.coeFn_sub, Pi.sub_apply, expSol_apply, h0, delta0_dim0] at this
  have e1 : Complex.I * -Complex.I * ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simp
  rw [e1] at this
  simp at this
  have h2 := congrArg Complex.re this
  simp [Complex.exp_re] at h2
  linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]

/-- **Bite of the solution notion** (CHEB-E): `d = 0`, `S = {0}`, `h = 1`: the constant curve `δ₀` is not a
solution, and it misses the gauge-restored centre `e^{i t} δ₀` at `t = 1` (radius `0`). -/
theorem bite_propagation_solution :
    ¬ IsFiniteRangeSolution 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (delta0 0) (fun _ => delta0 0) ∧
      ∀ (N M : ℕ) (w : LatticeL2 0),
        (∀ x, w x = Complex.exp (Complex.I * ((1 * hopOnsite 0 {0} (fun _ => ((1 : ℝ) : ℂ)) : ℝ) : ℂ)) *
          chebPoly 0 {0} (fun _ => ((1 : ℝ) : ℂ)) 1 N M (fun y => (delta0 0 : (Fin 0 → ℤ) → ℂ) y) x) →
        ¬ ‖(fun _ => delta0 0 : ℝ → LatticeL2 0) 1 - w‖ ≤
          chebRadius (1 * chebScale 0 {0} (fun _ => ((1 : ℝ) : ℂ))) N M * ‖delta0 0‖ := by
  refine ⟨bite_solution_const.1, fun N M w hw hn => ?_⟩
  rw [chebRadius_of_scale_zero (chebScale_dim0 _ _), zero_mul] at hn
  have h0 := hw 0
  rw [chebPoly_of_scale_zero (chebScale_dim0 _ _), hopOnsite_dim0, delta0_dim0] at h0
  have := (lp.norm_apply_le_norm (by norm_num) _ 0).trans hn
  rw [lp.coeFn_sub, Pi.sub_apply, h0, delta0_dim0] at this
  have e1 : Complex.I * (((1 * (((1 : ℝ) : ℂ)).re : ℝ)) : ℂ) = Complex.I := by simp
  rw [e1, mul_one, norm_sub_rev] at this
  linarith [norm_exp_I_sub_one]

/-- **Bite of `IsHermitianHopping`** (CHEB-R): for the shift stencil at `m = 1`, `x = y = 0`, the even identity
fails: `(T_2(𝒮) δ₀)(0) = −1`, while `2 Σ_s |(𝒮 δ₀)(s)|² − δ₀(0) = 2 − 1 = 1`. -/
theorem bite_halfdepth_hermitian : ¬ IsHermitianHopping 1 pmS shiftH ∧
    chebApply 1 pmS shiftH (2 * 1) (siteDelta 1 (pt 0)) (pt 0) ≠
      2 * ∑ s ∈ hopReach 1 (pmS.filter (· ≠ 0)) (pt 0) 1,
          (starRingEnd ℂ) (chebApply 1 pmS shiftH 1 (siteDelta 1 (pt 0)) s) *
            chebApply 1 pmS shiftH 1 (siteDelta 1 (pt 0)) s -
        siteDelta 1 (pt 0) (pt 0) := by
  refine ⟨not_hermitian_shift, ?_⟩
  rw [sum_reach_pm_one, shift_T1.1, shift_T1.2.1, shift_T1.2.2, show 2 * 1 = 2 from rfl, shift_T2.2,
    siteDelta_self]
  norm_num

/-- **The conjugation in CHEB-R matters** (a Hermitian, purely imaginary stencil, `m = 1`, `x = 0`, `y = e`): the
odd identity holds with `conj` (`0 = 2 · (−i/4) + i/2`) and fails without it (`0 ≠ 2 · (i/4) + i/2 = i`). -/
theorem bite_halfdepth_conj : IsHermitianHopping 1 pmS imH ∧
    chebApply 1 pmS imH (2 * 1 + 1) (siteDelta 1 (pt 1)) (pt 0) =
      2 * ∑ s ∈ hopReach 1 (pmS.filter (· ≠ 0)) (pt 0) 1,
          (starRingEnd ℂ) (chebApply 1 pmS imH 1 (siteDelta 1 (pt 0)) s) *
            chebApply 1 pmS imH (1 + 1) (siteDelta 1 (pt 1)) s -
        chebStep 1 pmS imH (siteDelta 1 (pt 1)) (pt 0) ∧
    chebApply 1 pmS imH (2 * 1 + 1) (siteDelta 1 (pt 1)) (pt 0) ≠
      2 * ∑ s ∈ hopReach 1 (pmS.filter (· ≠ 0)) (pt 0) 1,
          chebApply 1 pmS imH 1 (siteDelta 1 (pt 0)) s * chebApply 1 pmS imH (1 + 1) (siteDelta 1 (pt 1)) s -
        chebStep 1 pmS imH (siteDelta 1 (pt 1)) (pt 0) := by
  obtain ⟨a0, a1, a2⟩ := im_S_delta0
  obtain ⟨b0, b1, b2⟩ := im_T2_deltaE
  refine ⟨isHermitian_im, ?_, ?_⟩ <;>
  · rw [sum_reach_pm_one, show 2 * 1 + 1 = 3 from rfl, show 1 + 1 = 2 from rfl, im_T3_deltaE, im_S_deltaE, a0, a1,
      a2, b0, b1, b2]
    norm_num [Complex.ext_iff, map_div₀, Complex.conj_I, map_ofNat]

/-- The one-directional stencil `S = {e}`: its off-diagonal part is itself. -/
theorem oneS_filter : oneS.filter (· ≠ 0) = oneS := by decide

/-- `𝒮` for an arbitrary `h` on `S = {e}`. -/
theorem chebStep_oneS (h g : (Fin 1 → ℤ) → ℂ) (x : Fin 1 → ℤ) :
    chebStep 1 oneS h g x = h (latticeUnit 1 0) * g (x - latticeUnit 1 0) / (chebScale 1 oneS h : ℂ) := by
  rw [chebStep, oneS_filter, hopApply, oneS, Finset.sum_singleton]

/-- `R` for an arbitrary `h` on `S = {e}`. -/
theorem chebScale_oneS (h : (Fin 1 → ℤ) → ℂ) :
    chebScale 1 oneS h = |(h (latticeUnit 1 0)).re| + |(h (latticeUnit 1 0)).im| := by
  rw [chebScale, oneS_filter, oneS, Finset.sum_singleton]

/-- **Bite of `R' > 0`** (CHEB-X): `S = ∅` (`h = c/D` holds vacuously, `D = 1`): `R' = 0` and
`(T_2(𝒮) δ₀)(0) = −1 ≠ 0 = B_2(0)/0²`. -/
theorem bite_recurrence_scale :
    (∀ z ∈ (∅ : Finset (Fin 1 → ℤ)), (fun _ => (0 : ℂ)) z = GaussianInt.toComplex ((fun _ => 0) z) / ((1 : ℕ) : ℂ)) ∧
    gaussChebScale 1 ∅ (fun _ => 0) = 0 ∧
    chebApply 1 ∅ (fun _ => 0) 2 (siteDelta 1 (pt 0)) (pt 0) ≠
      GaussianInt.toComplex (gaussCheb 1 ∅ (fun _ => 0) (pt 0) 2 (pt 0)) /
        ((gaussChebScale 1 ∅ (fun _ => 0) : ℂ) ^ 2) := by
  refine ⟨by simp, gaussChebScale_empty _ _, ?_⟩
  rw [(chebApply_one_two_of_scale_zero (chebScale_empty 1 _) _ _).2, siteDelta_self, gaussChebScale_empty]
  simp

/-- **Where CHEB-X fails at `R' = 0`** (`S = ∅`, so `R = R' = 0`): for every odd `n` both sides vanish
(`T_n(𝒮) = ±𝒮 = 0`, and `B_n/0^n = 0`), and for every even `n ≥ 2` the identity fails at `x = y`
(`(T_n(𝒮) δ_y)(y) = ±1`). The prose "fails there for `n ≥ 2`" (statements.md, CHEB item 3) holds for even `n`. -/
theorem recurrence_scale_zero (k : ℕ) (x : Fin 1 → ℤ) :
    chebApply 1 ∅ (fun _ => 0) (2 * k + 1) (siteDelta 1 (pt 0)) x =
        GaussianInt.toComplex (gaussCheb 1 ∅ (fun _ => 0) (pt 0) (2 * k + 1) x) /
          ((gaussChebScale 1 ∅ (fun _ => 0) : ℂ) ^ (2 * k + 1)) ∧
      chebApply 1 ∅ (fun _ => 0) (2 * k + 2) (siteDelta 1 (pt 0)) (pt 0) ≠
        GaussianInt.toComplex (gaussCheb 1 ∅ (fun _ => 0) (pt 0) (2 * k + 2) (pt 0)) /
          ((gaussChebScale 1 ∅ (fun _ => 0) : ℂ) ^ (2 * k + 2)) := by
  have hR := chebScale_empty 1 (fun _ => (0 : ℂ))
  have hodd : ∀ k : ℕ, chebApply 1 ∅ (fun _ => 0) (2 * k + 1) (siteDelta 1 (pt 0)) x = 0 := by
    intro k
    induction k with
    | zero => exact (chebApply_one_two_of_scale_zero hR _ _).1
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, chebApply_add_two_of_scale_zero hR, ih, neg_zero]
  have heven : ∀ k : ℕ, chebApply 1 ∅ (fun _ => 0) (2 * k + 2) (siteDelta 1 (pt 0)) (pt 0) = (-1) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [(chebApply_one_two_of_scale_zero hR _ _).2, siteDelta_self]
      norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring, chebApply_add_two_of_scale_zero hR, ih]
      ring
  rw [gaussChebScale_empty, Int.cast_zero, zero_pow (by omega), zero_pow (by omega), div_zero, div_zero]
  exact ⟨hodd k, by rw [heven k]; exact pow_ne_zero _ (by norm_num)⟩

/-- **Bite of `0 < D`** (CHEB-X): `S = {e}`, `c = 1`, `D = 0` forces `h = c/0 = 0` on `S`; then `R = 0`, `𝒮 = 0`,
but `R' = 1` and `B_1(e)/R' = 1 ≠ 0 = (𝒮 δ₀)(e)`. -/
theorem bite_recurrence_denominator :
    (∀ z ∈ oneS, (fun _ => (0 : ℂ)) z = GaussianInt.toComplex (pmC z) / ((0 : ℕ) : ℂ)) ∧
    0 < gaussChebScale 1 oneS pmC ∧
    chebApply 1 oneS (fun _ => 0) 1 (siteDelta 1 (pt 0)) (pt 1) ≠
      GaussianInt.toComplex (gaussCheb 1 oneS pmC (pt 0) 1 (pt 1)) / ((gaussChebScale 1 oneS pmC : ℂ) ^ 1) := by
  have h1 : gaussChebScale 1 oneS pmC = 1 := by decide
  have h2 : gaussCheb 1 oneS pmC (pt 0) 1 (pt 1) = 1 := by decide
  refine ⟨by simp, by rw [h1]; norm_num, ?_⟩
  rw [h1, h2]
  simp [chebApply, chebStep_oneS]

/-- **Bite of `h = c/D` on `S`** (CHEB-X): `S = {e}`, `h(e) = i`, `c = 1`, `D = 1`: `R = R' = 1` and
`(𝒮 δ₀)(e) = i ≠ 1 = B_1(e)/R'`. -/
theorem bite_recurrence_numerators :
    ¬ (∀ z ∈ oneS, (fun _ => Complex.I) z = GaussianInt.toComplex (pmC z) / ((1 : ℕ) : ℂ)) ∧
    0 < gaussChebScale 1 oneS pmC ∧
    chebApply 1 oneS (fun _ => Complex.I) 1 (siteDelta 1 (pt 0)) (pt 1) ≠
      GaussianInt.toComplex (gaussCheb 1 oneS pmC (pt 0) 1 (pt 1)) / ((gaussChebScale 1 oneS pmC : ℂ) ^ 1) := by
  have h1 : gaussChebScale 1 oneS pmC = 1 := by decide
  have h2 : gaussCheb 1 oneS pmC (pt 0) 1 (pt 1) = 1 := by decide
  refine ⟨fun h => ?_, by rw [h1]; norm_num, ?_⟩
  · have := congrArg Complex.im (h (latticeUnit 1 0) (by simp [oneS]))
    simp [pmC] at this
  · rw [h1, h2]
    simp only [chebApply, chebStep_oneS, chebScale_oneS, pt_sub_e, siteDelta_pt]
    norm_num [Complex.ext_iff]

/-- The four modulus clauses of CHEB-M at one datum and one curve `u`, verbatim from `HopChebModulusStatement`
(`modulus_iff` shows the statement is literally these clauses). -/
def ModulusClauses (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ) (a : ℤ) (b : ℕ)
    (y : Fin d → ℤ) (N M : ℕ) (x : Fin d → ℤ) (u : ℝ → LatticeL2 d) : Prop :=
  let α : ℝ := (a : ℝ) / (b : ℝ) * ((gaussChebScale d S c : ℝ) / (D : ℝ))
  let P : ℂ := ∑ n ∈ Finset.range (N + 1),
    chebCoeff α M n * (GaussianInt.toComplex (gaussCheb d S c y n x) / ((gaussChebScale d S c : ℂ) ^ n))
  let e : ℝ := chebRadius α N M
  let w : ℂ := u ((a : ℝ) / (b : ℝ)) x
  ‖P‖ - e ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖P‖ + e) ∧
    (max 0 (‖P‖ - e)) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (min 1 (‖P‖ + e)) ^ 2

/-- **Bridge** (definitional): CHEB-M is "unique solution, and `ModulusClauses` for every solution". -/
theorem modulus_iff : HopChebModulusStatement ↔
    ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ), 0 < D →
      (∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) → IsHermitianHopping d S h →
      ∀ (a : ℤ) (b : ℕ), 0 < b → ∀ (y : Fin d → ℤ) (N M : ℕ) (x : Fin d → ℤ),
        (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
        ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
          ModulusClauses d S c D a b y N M x u := Iff.rfl

/-- `B_0 = δ_y`. -/
theorem gaussCheb_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (y x : Fin d → ℤ) :
    GaussianInt.toComplex (gaussCheb d S c y 0 x) = siteDelta d y x := by
  simp only [gaussCheb, siteDelta]
  split_ifs <;> simp

/-- At `α = 0` the CHEB-M centre is `δ_y(x)` for every `N`, `M` (only `c_0(0, M) = 1` survives). -/
theorem centre_arg_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (y : Fin d → ℤ)
    (N M : ℕ) (x : Fin d → ℤ) :
    ∑ n ∈ Finset.range (N + 1),
      chebCoeff 0 M n * (GaussianInt.toComplex (gaussCheb d S c y n x) / ((gaussChebScale d S c : ℂ) ^ n)) =
        siteDelta d y x := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => by rw [chebCoeff_arg_zero_pos (by omega), zero_mul],
    zero_add, chebCoeff_arg_zero_zero, gaussCheb_zero]
  simp

/-- The four clauses hold when the radius is `0` and `|w| = |P| ≤ 1`. -/
theorem clauses_of_exact {P w : ℂ} (hw : ‖w‖ = ‖P‖) (h1 : ‖P‖ ≤ 1) :
    ‖P‖ - 0 ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖P‖ + 0) ∧ (max 0 (‖P‖ - 0)) ^ 2 ≤ ‖w‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ (min 1 (‖P‖ + 0)) ^ 2 := by
  rw [sub_zero, add_zero, min_eq_right h1, max_eq_right (norm_nonneg _), hw]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem norm_siteDelta_le (d : ℕ) (y x : Fin d → ℤ) : ‖siteDelta d y x‖ ≤ 1 := by
  rw [siteDelta]
  split_ifs <;> simp

/-- **No bite of `0 < D`** (CHEB-M): with `D = 0` (so `h = c/0 = 0` on `S`) the conclusion holds for every datum:
`α = (a/b)·(R'/0) = 0`, the centre is `δ_y(x)`, the radius `0`, and the unique solution is the constant `δ_y`.
The hypothesis is redundant; this is recorded, not a defect (plant M-e). -/
theorem nobite_modulus_denominator (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (c : (Fin d → ℤ) → GaussianInt) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / ((0 : ℕ) : ℂ))
    (a : ℤ) (b : ℕ) (y : Fin d → ℤ) (N M : ℕ) (x : Fin d → ℤ) :
    (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
      ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u → ModulusClauses d S c 0 a b y N M x u := by
  refine ⟨OscInt.API.finiteRangeExistsUnique d S h _, fun u hu => ?_⟩
  have hz : ∀ z ∈ S, h z = 0 := fun z hz => by rw [hc z hz, Nat.cast_zero, div_zero]
  have hu' := (OscInt.API.finiteRangeExistsUnique d S h (lp.single 2 y 1)).unique hu (const_solution d S h hz _)
  simp only [ModulusClauses]
  rw [Nat.cast_zero, div_zero, mul_zero, centre_arg_zero, chebRadius_arg_zero, hu', siteDelta_eq_single]
  exact clauses_of_exact rfl ((siteDelta_eq_single d y ▸ norm_siteDelta_le d y x))

/-- **No bite of `0 < b`** (CHEB-M): with `b = 0` the time `a/0 = 0`, so `α = 0`, the centre is `δ_y(x)`, the radius
`0`, and `u(0, x) = δ_y(x)` for every solution. The hypothesis is redundant (plant M-f). -/
theorem nobite_modulus_time (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (c : (Fin d → ℤ) → GaussianInt) (D : ℕ) (a : ℤ) (y : Fin d → ℤ) (N M : ℕ) (x : Fin d → ℤ) :
    (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
      ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u → ModulusClauses d S c D a 0 y N M x u := by
  refine ⟨OscInt.API.finiteRangeExistsUnique d S h _, fun u hu => ?_⟩
  simp only [ModulusClauses]
  rw [Nat.cast_zero, div_zero, zero_mul, centre_arg_zero, chebRadius_arg_zero, hu.1, siteDelta_eq_single]
  exact clauses_of_exact rfl ((siteDelta_eq_single d y ▸ norm_siteDelta_le d y x))

/-- **Bite of `IsHermitianHopping`** (CHEB-M): `d = 0`, `S = {0}`, `h(0) = −i = c/1` with `c = −i`, the solution
`u(t) = e^t δ₀`, `t = 1/1`, `N = M = 0`: `R' = 0`, so `P = 1`, `e = 0`, and `|u(1, 0)| = e > 1 = min(1, |P| + e)`. -/
theorem bite_modulus_hermitian :
    ¬ IsHermitianHopping 0 {0} (fun _ => -Complex.I) ∧
      (∀ z ∈ ({0} : Finset (Fin 0 → ℤ)),
        (fun _ => -Complex.I) z = GaussianInt.toComplex ((fun _ => (⟨0, -1⟩ : GaussianInt)) z) / ((1 : ℕ) : ℂ)) ∧
      IsFiniteRangeSolution 0 {0} (fun _ => -Complex.I) (lp.single 2 0 1)
        (expSol (fun _ => -Complex.I) (lp.single 2 0 1)) ∧
      ¬ ModulusClauses 0 {0} (fun _ => ⟨0, -1⟩) 1 1 1 0 0 0 0 (expSol (fun _ => -Complex.I) (lp.single 2 0 1)) := by
  refine ⟨not_hermitian_onsite, fun z _ => by simp [GaussianInt.toComplex_def'], expSol_solution _ _, fun hm => ?_⟩
  simp only [ModulusClauses] at hm
  have h2 := hm.2.1
  have hα : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * ((gaussChebScale 0 {0} (fun _ => (⟨0, -1⟩ : GaussianInt)) : ℝ) /
      ((1 : ℕ) : ℝ)) = 0 := by
    rw [gaussChebScale_dim0]
    simp
  rw [hα, centre_arg_zero, chebRadius_arg_zero, siteDelta_self, norm_one, add_zero, min_self, expSol_apply,
    single_apply_self, mul_one, Complex.norm_exp] at h2
  have e1 : (Complex.I * -Complex.I * ((((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ)).re = 1 := by simp
  rw [e1] at h2
  linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]

/-- `S = {e, −e}`, `h = 0` is Hermitian. -/
theorem isHermitian_zero_pm : IsHermitianHopping 1 pmS (fun _ => 0) := by
  intro z hz
  simp only [pmS, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [pmS]

/-- **Bite of `h = c/D` on `S`** (CHEB-M): `S = {e, −e}`, the Hermitian `h = 0` with the numerators `c = 1`, `D = 1`,
`t = 1/4`, `N = M = 1`, `x = e`: the solution is the constant `δ₀`, but `α = 1/2`, `P = (i/2)·B_1(e)/2 = i/4` and
`e = 1/8`, so `|P| − e = 1/8 > 0 = |u(1/4, e)|`. -/
theorem bite_modulus_numerators :
    ¬ (∀ z ∈ pmS, (fun _ => (0 : ℂ)) z = GaussianInt.toComplex (pmC z) / ((1 : ℕ) : ℂ)) ∧
      IsHermitianHopping 1 pmS (fun _ => 0) ∧
      IsFiniteRangeSolution 1 pmS (fun _ => 0) (lp.single 2 (pt 0) 1) (fun _ => lp.single 2 (pt 0) 1) ∧
      ¬ ModulusClauses 1 pmS pmC 1 1 4 (pt 0) 1 1 (pt 1) (fun _ => lp.single 2 (pt 0) 1) := by
  obtain ⟨g0, g1, -, -⟩ := gauss_pm
  refine ⟨fun h => ?_, isHermitian_zero_pm, const_solution 1 pmS _ (fun _ _ => rfl) _, fun hm => ?_⟩
  · have := h (latticeUnit 1 0) (by simp [pmS])
    simp [pmC] at this
  · simp only [ModulusClauses] at hm
    have h1 := hm.1
    rw [g0] at h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, gaussCheb_zero, g1, siteDelta_pt,
      single_apply_ne 1 (show pt 1 ≠ pt 0 from fun h => by simp [pt_inj] at h)] at h1
    norm_num [chebCoeff_one_zero, chebCoeff_one_one, chebRadius_of_le] at h1

/-- herm1: `(𝒮 δ₀)(k)` for `k = 0, ±1`: `0`, `h(±e)/2 = (1 ± 2i)/6`. -/
theorem herm1_T1 : chebApply 1 hermS1 hermH1 1 (siteDelta 1 (pt 0)) (pt 0) = 0 ∧
    chebApply 1 hermS1 hermH1 1 (siteDelta 1 (pt 0)) (pt 1) = (1 + 2 * Complex.I) / 6 ∧
    chebApply 1 hermS1 hermH1 1 (siteDelta 1 (pt 0)) (pt (-1)) = (1 - 2 * Complex.I) / 6 := by
  simp only [chebApply, chebStep_pm hermS1_filter, chebScale_herm1, pt_sub_e, pt_add_e, siteDelta_pt, hermH1_e,
    hermH1_neg_e]
  norm_num [Complex.ext_iff]

/-- **CHEB-X on closed data** (computation, not a proof of CHEB-X): `T_n(𝒮) δ₀ = B_n/R'^n` at the herm1 data
(`R' = 30`) for `n = 1, 2`, and at the non-Hermitian one-directional data (`R' = 3`) for `n = 2`. -/
theorem recurrence_instances :
    chebApply 1 hermS1 hermH1 1 (siteDelta 1 (pt 0)) (pt 1) =
        GaussianInt.toComplex (gaussCheb 1 hermS1 herm1C (pt 0) 1 (pt 1)) / ((gaussChebScale 1 hermS1 herm1C : ℂ) ^ 1) ∧
      chebApply 1 hermS1 hermH1 2 (siteDelta 1 (pt 0)) (pt 0) =
        GaussianInt.toComplex (gaussCheb 1 hermS1 herm1C (pt 0) 2 (pt 0)) / ((gaussChebScale 1 hermS1 herm1C : ℂ) ^ 2) ∧
      chebApply 1 oneS oneH 2 (siteDelta 1 (pt 0)) (pt 0) =
        GaussianInt.toComplex (gaussCheb 1 oneS oneC (pt 0) 2 (pt 0)) / ((gaussChebScale 1 oneS oneC : ℂ) ^ 2) ∧
      chebApply 1 oneS oneH 2 (siteDelta 1 (pt 0)) (pt 2) =
        GaussianInt.toComplex (gaussCheb 1 oneS oneC (pt 0) 2 (pt 2)) / ((gaussChebScale 1 oneS oneC : ℂ) ^ 2) := by
  obtain ⟨r1, b1, b2, -⟩ := gauss_herm1
  obtain ⟨r2, -, c2, c3⟩ := gauss_one
  have hR : chebScale 1 oneS oneH = 1 := by
    rw [chebScale_oneS]
    norm_num [oneH, Complex.div_re, Complex.div_im, abs_of_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [herm1_T1.2.1, b1, r1]
    simp [GaussianInt.toComplex_def']
    ring
  · rw [herm1_T2_zero, b2, r1]
    norm_num [map_ofNat]
  · rw [c2, r2]
    simp only [chebApply_two, chebStep_oneS, hR, pt_sub_e, siteDelta_pt]
    norm_num [map_ofNat]
  · rw [c3, r2]
    simp only [chebApply_two, chebStep_oneS, hR, pt_sub_e, siteDelta_pt]
    norm_num [GaussianInt.toComplex_def', oneH, Complex.ext_iff]

/-- **CHEB-R on closed data** (computation): the even identity at the herm1 data, `m = 1`, `x = y = 0`:
`−4/9 = 2 (5/36 + 5/36) − 1`. -/
theorem halfdepth_instance_herm1 :
    chebApply 1 hermS1 hermH1 (2 * 1) (siteDelta 1 (pt 0)) (pt 0) =
      2 * ∑ s ∈ hopReach 1 (hermS1.filter (· ≠ 0)) (pt 0) 1,
          (starRingEnd ℂ) (chebApply 1 hermS1 hermH1 1 (siteDelta 1 (pt 0)) s) *
            chebApply 1 hermS1 hermH1 1 (siteDelta 1 (pt 0)) s -
        siteDelta 1 (pt 0) (pt 0) := by
  obtain ⟨a0, a1, a2⟩ := herm1_T1
  rw [hermS1_filter, ← pmS_filter, sum_reach_pm_one, a0, a1, a2, show 2 * 1 = 2 from rfl, herm1_T2_zero, siteDelta_self]
  norm_num [Complex.ext_iff, map_div₀, Complex.conj_I, map_ofNat]

/-- **CHEB-E on closed data** (`d = 0`, `S = {0}`, real `h(0) = r`): the explicit solution `e^{i r t} f` equals the
gauge-restored centre `e^{i t c₀} Q_N(𝒮) f = e^{i t r} f` exactly (`R = 0`, radius `0`). This fixes the sign of the
gauge factor against the solution notion `u′ = i H u`. -/
theorem propagation_dim0 (r t : ℝ) (N M : ℕ) (f : LatticeL2 0) : ∃ w : LatticeL2 0,
    (∀ x, w x = Complex.exp (Complex.I * ((t * hopOnsite 0 {0} (fun _ => (r : ℂ)) : ℝ) : ℂ)) *
      chebPoly 0 {0} (fun _ => (r : ℂ)) t N M (fun y => f y) x) ∧
    ‖expSol (fun _ => (r : ℂ)) f t - w‖ ≤ chebRadius (t * chebScale 0 {0} (fun _ => (r : ℂ))) N M * ‖f‖ := by
  refine ⟨expSol (fun _ => (r : ℂ)) f t, fun x => ?_, ?_⟩
  · rw [expSol_apply, chebPoly_of_scale_zero (chebScale_dim0 _ _), hopOnsite_dim0, Complex.ofReal_re]
    push_cast
    ring_nf
  · rw [sub_self, norm_zero]
    exact mul_nonneg (chebRadius_nonneg _ _ _) (norm_nonneg _)

/-- The squared-modulus clauses of CHEB-M follow from its modulus clauses (they are restatements). -/
theorem squares_of_modulus {p e w : ℝ} (hw : 0 ≤ w) (h1 : p - e ≤ w) (h2 : w ≤ min 1 (p + e)) :
    (max 0 (p - e)) ^ 2 ≤ w ^ 2 ∧ w ^ 2 ≤ (min 1 (p + e)) ^ 2 :=
  ⟨pow_le_pow_left₀ (le_max_left _ _) (max_le hw h1) 2, pow_le_pow_left₀ hw h2 2⟩

/-! ### Form B: theorems whose only statement hypothesis is one statement constant (consistency: two) -/

/-- `T_n(−1) = (−1)^n`. -/
theorem T_eval_neg_one_nat (n : ℕ) : (Polynomial.Chebyshev.T ℝ n).eval (-1) = (-1) ^ n := by
  have h := Polynomial.Chebyshev.T_real_cos Real.pi n
  rw [Real.cos_pi] at h
  rw [h, Int.cast_natCast, Real.cos_nat_mul_pi]

/-- **CHEB-C at `x = 1`** (`T_n(1) = 1`): `Σ_{n ≤ M} c_n(a, M) = Σ_{j ≤ M} (i a)^j/j!`, all `a`, `M`. -/
theorem coeff_at_one (hC : ChebCoeffStatement) (a : ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), chebCoeff a M n =
      ∑ j ∈ Finset.range (M + 1), (Complex.I * (a : ℂ)) ^ j / (j.factorial : ℂ) := by
  have h := (hC a 1 M).1
  simp only [mul_one, Polynomial.Chebyshev.T_eval_one, Complex.ofReal_one] at h
  exact h.symm

/-- **CHEB-C at `x = −1`** (`T_n(−1) = (−1)^n`): `Σ_{n ≤ M} (−1)^n c_n(a, M) = Σ_{j ≤ M} (−i a)^j/j!`. -/
theorem coeff_at_neg_one (hC : ChebCoeffStatement) (a : ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (-1) ^ n * chebCoeff a M n =
      ∑ j ∈ Finset.range (M + 1), (-(Complex.I * (a : ℂ))) ^ j / (j.factorial : ℂ) := by
  have h := (hC a (-1) M).1
  simp only [T_eval_neg_one_nat] at h
  push_cast at h
  rw [Finset.sum_congr rfl fun n _ => mul_comm _ _, ← h]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **CHEB-C, the parity part**: `‖c_n(a, M)‖ = |Re c_n| + |Im c_n|` (one of the two vanishes), so the radius's
`|Re| + |Im|` is the modulus of each coefficient. -/
theorem coeff_norm (hC : ChebCoeffStatement) (a : ℝ) (M n : ℕ) :
    ‖chebCoeff a M n‖ = |(chebCoeff a M n).re| + |(chebCoeff a M n).im| := by
  obtain ⟨h1, h2⟩ := (hC a 0 M).2 n
  rcases Nat.even_or_odd n with he | ho
  · rw [h1 he, abs_zero, add_zero]
    exact (Complex.abs_re_eq_norm.2 (h1 he)).symm
  · rw [h2 ho, abs_zero, zero_add]
    exact (Complex.abs_im_eq_norm.2 (h2 ho)).symm

/-- **CHEB-P at `x = 1`**: `|e^{i a} − Σ_{n ≤ N} c_n(a, M)| ≤ e_{N,M}(a)`. -/
theorem scalar_at_one (hP : ChebScalarStatement) (a : ℝ) (N M : ℕ) :
    ‖Complex.exp (Complex.I * a) - ∑ n ∈ Finset.range (N + 1), chebCoeff a M n‖ ≤ chebRadius a N M := by
  have h := hP a 1 (by norm_num) N M
  simp only [mul_one, Polynomial.Chebyshev.T_eval_one, Complex.ofReal_one] at h
  exact h

/-- **CHEB-P at `x = −1`** (`T_n(−1) = (−1)^n`): `|e^{−i a} − Σ_{n ≤ N} (−1)^n c_n(a, M)| ≤ e_{N,M}(a)`. -/
theorem scalar_at_neg_one (hP : ChebScalarStatement) (a : ℝ) (N M : ℕ) :
    ‖Complex.exp (-(Complex.I * a)) - ∑ n ∈ Finset.range (N + 1), (-1) ^ n * chebCoeff a M n‖ ≤
      chebRadius a N M := by
  have h := hP a (-1) (by norm_num) N M
  simp only [T_eval_neg_one_nat] at h
  push_cast at h
  rw [show Complex.I * ((a : ℂ) * -1) = -(Complex.I * a) by ring] at h
  rw [Finset.sum_congr rfl fun n _ => mul_comm _ _]
  exact h

/-- **CHEB-P at `a = 1`, `x = 1`, `N = M = 3`**: the sum is `1/2 + 5i/6`, the radius `1/24`, so
`|cos 1 − 1/2| ≤ 1/24` and `|sin 1 − 5/6| ≤ 1/24` (true: `cos 1 ≈ 0.5403`, `sin 1 ≈ 0.8415`). -/
theorem scalar_one_three (hP : ChebScalarStatement) :
    |Real.cos 1 - 1 / 2| ≤ 1 / 24 ∧ |Real.sin 1 - 5 / 6| ≤ 1 / 24 := by
  have h := scalar_at_one hP 1 3 3
  rw [chebRadius_of_le le_rfl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, chebCoeff_three_zero, chebCoeff_three_one,
    chebCoeff_three_two, chebCoeff_three_three] at h
  have hre := (Complex.abs_re_le_norm _).trans h
  have him := (Complex.abs_im_le_norm _).trans h
  rw [mul_comm Complex.I] at hre him
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  norm_num [Nat.factorial] at hre him
  exact ⟨hre, him⟩

/-- **CHEB-P inside `[−1, 1]` with `N < M`** (`a = 1`, `x = 1/2`, `N = 1`, `M = 3`): the sum is `3/4 + 7i/16`, the
radius `1/24 + 1/4 + 1/24 = 1/3`, so `|cos(1/2) − 3/4| ≤ 1/3` and `|sin(1/2) − 7/16| ≤ 1/3`. -/
theorem scalar_half (hP : ChebScalarStatement) :
    |Real.cos (1 / 2) - 3 / 4| ≤ 1 / 3 ∧ |Real.sin (1 / 2) - 7 / 16| ≤ 1 / 3 := by
  have h := hP 1 (1 / 2) (by norm_num [abs_of_pos]) 1 3
  have hI : Finset.Ioc 1 3 = {2, 3} := by decide
  rw [chebRadius, hI, Finset.sum_pair (by norm_num), chebCoeff_three_two, chebCoeff_three_three] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, chebCoeff_three_zero, chebCoeff_three_one,
    Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one, Polynomial.eval_one,
    Polynomial.eval_X] at h
  have hre := (Complex.abs_re_le_norm _).trans h
  have him := (Complex.abs_im_le_norm _).trans h
  rw [mul_comm Complex.I] at hre him
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  norm_num [Nat.factorial] at hre him
  exact ⟨hre, him⟩

/-- **CHEB-N at `n = 1`**: for a Hermitian hopping `𝒮` is a contraction of `ℓ²`. -/
theorem contraction_step (hN : ChebContractionStatement) {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}
    (hh : IsHermitianHopping d S h) (f : LatticeL2 d) :
    ∃ w : LatticeL2 d, (∀ x, w x = chebStep d S h (fun y => f y) x) ∧ ‖w‖ ≤ ‖f‖ :=
  hN d S h hh f 1

/-- **CHEB-N at unit data**: `|(T_n(𝒮) δ_y)(x)| ≤ 1` for every Hermitian hopping, `n`, `x`, `y`. -/
theorem contraction_sites (hN : ChebContractionStatement) {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}
    (hh : IsHermitianHopping d S h) (y : Fin d → ℤ) (n : ℕ) (x : Fin d → ℤ) :
    ‖chebApply d S h n (siteDelta d y) x‖ ≤ 1 := by
  obtain ⟨w, hw, hn⟩ := hN d S h hh (lp.single 2 y 1) n
  rw [← siteDelta_eq_single] at hw
  rw [← hw x, ← norm_single_one d y]
  exact (lp.norm_apply_le_norm (by norm_num) w x).trans hn

/-- **CHEB-E at `R = 0`** (`S ⊆ {0}`, or `d = 0`, or a zero off-diagonal hopping): every solution is exactly
`u(t) = e^{i t c₀} f`. -/
theorem propagation_scale_zero (hE : ChebPropagationStatement) {d : ℕ} {S : Finset (Fin d → ℤ)}
    {h : (Fin d → ℤ) → ℂ} (hh : IsHermitianHopping d S h) (hR : chebScale d S h = 0) (f : LatticeL2 d)
    (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h f u) (t : ℝ) :
    u t = Complex.exp (Complex.I * ((t * hopOnsite d S h : ℝ) : ℂ)) • f := by
  obtain ⟨w, hw, hn⟩ := hE d S h hh f u hu t 0 0
  rw [chebRadius_of_scale_zero hR, zero_mul] at hn
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 hn)]
  apply lp.ext
  funext x
  rw [hw x, chebPoly_of_scale_zero hR, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- **CHEB-E at a site**: `|u(t, x) − e^{i t c₀} Q_N(𝒮) f (x)| ≤ e_{N,M}(t R) ‖f‖`. -/
theorem propagation_site (hE : ChebPropagationStatement) {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}
    (hh : IsHermitianHopping d S h) (f : LatticeL2 d) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h f u)
    (t : ℝ) (N M : ℕ) (x : Fin d → ℤ) :
    ‖u t x - Complex.exp (Complex.I * ((t * hopOnsite d S h : ℝ) : ℂ)) * chebPoly d S h t N M (fun y => f y) x‖ ≤
      chebRadius (t * chebScale d S h) N M * ‖f‖ := by
  obtain ⟨w, hw, hn⟩ := hE d S h hh f u hu t N M
  have h1 := lp.norm_apply_le_norm (by norm_num) (u t - w) x
  rw [lp.coeFn_sub, Pi.sub_apply, hw x] at h1
  exact h1.trans hn

/-- `c₀ = 1/5` for the herm1 data. -/
theorem hopOnsite_herm1 : hopOnsite 1 hermS1 hermH1 = 1 / 5 := by
  rw [hopOnsite_of_mem _ zero_mem_hermS1, hermH1_zero]
  norm_num

/-- **CHEB-E with the proved FRG-E** at the herm1 data (complex, distinct coefficients, `c₀ = 1/5`, `R = 2`), datum
`δ₀`, `t = 1/4`, `N = M = 1`, `x = e`: the centre is `e^{i/20} (i/2)(1 + 2i)/6 = e^{i/20} (−2 + i)/12`, the radius
`(1/2)²/2 = 1/8 < √5/12`, so `u(1/4, e) ≠ 0`. -/
theorem propagation_herm1 (hE : ChebPropagationStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 (pt 0) 1) u ∧
      ‖u (1 / 4) (pt 1) - Complex.exp (Complex.I * ((1 / 20 : ℝ) : ℂ)) * ((-2 + Complex.I) / 12)‖ ≤ 1 / 8 ∧
      u (1 / 4) (pt 1) ≠ 0 := by
  obtain ⟨u, hu⟩ := (OscInt.API.finiteRangeExistsUnique 1 hermS1 hermH1 (lp.single 2 (pt 0) 1)).exists
  have h := propagation_site hE isHermitian_herm1 _ u hu (1 / 4) 1 1 (pt 1)
  rw [← siteDelta_eq_single, norm_single_one, mul_one, chebScale_herm1, hopOnsite_herm1,
    chebRadius_of_le le_rfl] at h
  simp only [chebPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, chebScale_herm1,
    chebCoeff_one_zero, chebCoeff_one_one, herm1_T1.2.1] at h
  have hc : chebApply 1 hermS1 hermH1 0 (siteDelta 1 (pt 0)) (pt 1) = 0 := by
    simp [chebApply, siteDelta_pt]
  have e1 : 1 * chebApply 1 hermS1 hermH1 0 (siteDelta 1 (pt 0)) (pt 1) +
      Complex.I * (((1 / 4 * 2 : ℝ)) : ℂ) * ((1 + 2 * Complex.I) / 6) = (-2 + Complex.I) / 12 := by
    rw [hc]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have e2 : ((1 / 4 * (1 / 5) : ℝ) : ℂ) = ((1 / 20 : ℝ) : ℂ) := by norm_num
  rw [e1, e2] at h
  refine ⟨u, hu, by norm_num at h ⊢; exact h, fun h0 => ?_⟩
  rw [h0, zero_sub, norm_neg, norm_mul, show Complex.I * ((1 / 20 : ℝ) : ℂ) = ((1 / 20 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul,
    show (-2 + Complex.I) / 12 = Complex.I / 4 * ((1 + 2 * Complex.I) / 3) by ring_nf; rw [Complex.I_sq]; ring,
    herm1_centre.2.2] at h
  · linarith [sqrt5_bounds.1]

/-- The time `((1 : ℤ) : ℝ)/((4 : ℕ) : ℝ) = 1/4`. -/
theorem time_quarter : ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num

/-- **CHEB-M** at the herm1 data (`c/15`, `R' = 30`, `t = 1/4`, `α = 1/2`, `N = M = 1`, `x = e`): the datum `δ₀` has
exactly one solution, and `√5/12 − 1/8 ≤ |u(1/4, e)| ≤ √5/12 + 1/8` (`P = (i/2)(5 + 10i)/30`, `e = 1/8`). -/
theorem modulus_herm1 (hM : HopChebModulusStatement) :
    (∃! u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 (pt 0) 1) u) ∧
      ∀ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 (pt 0) 1) u →
        Real.sqrt 5 / 12 - 1 / 8 ≤ ‖u (1 / 4) (pt 1)‖ ∧ ‖u (1 / 4) (pt 1)‖ ≤ Real.sqrt 5 / 12 + 1 / 8 := by
  obtain ⟨hex, hall⟩ := (modulus_iff.1 hM) 1 hermS1 hermH1 herm1C 15 (by norm_num) herm1_eq_c isHermitian_herm1 1 4
    (by norm_num) (pt 0) 1 1 (pt 1)
  refine ⟨hex, fun u hu => ?_⟩
  have hw := hall u hu
  simp only [ModulusClauses] at hw
  obtain ⟨r1, b1, -, -⟩ := gauss_herm1
  have hP : ∑ n ∈ Finset.range (1 + 1), chebCoeff (((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) *
      ((gaussChebScale 1 hermS1 herm1C : ℝ) / ((15 : ℕ) : ℝ))) 1 n *
        (GaussianInt.toComplex (gaussCheb 1 hermS1 herm1C (pt 0) n (pt 1)) /
          ((gaussChebScale 1 hermS1 herm1C : ℂ) ^ n)) = Complex.I / 4 * ((1 + 2 * Complex.I) / 3) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, chebCoeff_one_zero, chebCoeff_one_one,
      gaussCheb_zero, siteDelta_pt, b1, r1]
    simp [GaussianInt.toComplex_def']
    ring_nf
  have hr : chebRadius (((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) * ((gaussChebScale 1 hermS1 herm1C : ℝ) / ((15 : ℕ) : ℝ))) 1 1 =
      1 / 8 := by
    rw [chebRadius_of_le le_rfl, r1]
    norm_num [Nat.factorial, abs_of_pos]
  rw [hP, hr, herm1_centre.2.2, time_quarter] at hw
  exact ⟨hw.1, hw.2.1.trans (min_le_right _ _)⟩

/-- **CHEB-M with the proved HOP-E** (consistency): at the herm1 data the two certificate kinds agree on every
solution: `Re u(1/4, e) < 0` (HOP-E, proved) and `√5/12 − 1/8 ≤ |u(1/4, e)| ≤ √5/12 + 1/8` (CHEB-M). -/
theorem modulus_herm1_hopEntry (hM : HopChebModulusStatement) (u : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 (pt 0) 1) u) :
    (u (1 / 4) (latticeUnit 1 0)).re < 0 ∧ Real.sqrt 5 / 12 - 1 / 8 ≤ ‖u (1 / 4) (pt 1)‖ ∧
      ‖u (1 / 4) (pt 1)‖ ≤ Real.sqrt 5 / 12 + 1 / 8 :=
  ⟨((hopEntry_herm1 OscInt.API.hopEntry).2 u hu).1, (modulus_herm1 hM).2 u hu⟩

/-- `S = {0}` in `ℤ¹` with a real on-site value is Hermitian. -/
theorem isHermitian_onsite1 (r : ℝ) : IsHermitianHopping 1 {0} (fun _ => (r : ℂ)) := by
  intro z hz
  rw [Finset.mem_singleton] at hz
  subst hz
  exact ⟨by simp, (Complex.conj_ofReal r).symm⟩

/-- **CHEB-M at `R' = 0`** (`d = 1`, `S = {0}`, `c(0) = 3`, `D = 15`, `h(0) = 1/5`): for every rational time and
every `N`, `M`, `|u(t, x)| = δ_y(x)` exactly (the centre is `δ_y(x)` and the radius `0`). -/
theorem modulus_onsite (hM : HopChebModulusStatement) (a : ℤ) (b : ℕ) (hb : 0 < b) (y : Fin 1 → ℤ) (N M : ℕ)
    (x : Fin 1 → ℤ) (u : ℝ → LatticeL2 1)
    (hu : IsFiniteRangeSolution 1 {0} (fun _ => ((1 / 5 : ℝ) : ℂ)) (lp.single 2 y 1) u) :
    ‖u ((a : ℝ) / (b : ℝ)) x‖ = ‖siteDelta 1 y x‖ := by
  have hc : ∀ z ∈ ({0} : Finset (Fin 1 → ℤ)),
      (fun _ => ((1 / 5 : ℝ) : ℂ)) z = GaussianInt.toComplex ((fun _ => (3 : GaussianInt)) z) / ((15 : ℕ) : ℂ) := by
    intro z _
    simp only [map_ofNat]
    push_cast
    norm_num
  have hw := ((modulus_iff.1 hM) 1 {0} _ (fun _ => 3) 15 (by norm_num) hc (isHermitian_onsite1 _) a b hb y N M
    x).2 u hu
  simp only [ModulusClauses] at hw
  have h0 : gaussChebScale 1 {0} (fun _ => (3 : GaussianInt)) = 0 := by decide
  have hα : (a : ℝ) / (b : ℝ) * ((gaussChebScale 1 {0} (fun _ => (3 : GaussianInt)) : ℝ) / ((15 : ℕ) : ℝ)) = 0 := by
    rw [h0]
    simp
  rw [hα, centre_arg_zero, chebRadius_arg_zero, sub_zero, add_zero] at hw
  exact le_antisymm (hw.2.1.trans (min_le_right _ _)) hw.1

/-- **CHEB-R on the diagonal**: for every Hermitian hopping, `(T_{2m}(𝒮) δ_y)(y) = 2 Σ_s |(T_m(𝒮) δ_y)(s)|² − 1` is
real and at least `−1`. -/
theorem halfdepth_diag (hR : ChebHalfDepthStatement) {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}
    (hh : IsHermitianHopping d S h) (y : Fin d → ℤ) (m : ℕ) :
    (chebApply d S h (2 * m) (siteDelta d y) y).im = 0 ∧ -1 ≤ (chebApply d S h (2 * m) (siteDelta d y) y).re := by
  rw [(hR d S h hh y y m).1, siteDelta_self]
  have e : ∀ s, (starRingEnd ℂ) (chebApply d S h m (siteDelta d y) s) * chebApply d S h m (siteDelta d y) s =
      ((‖chebApply d S h m (siteDelta d y) s‖ ^ 2 : ℝ) : ℂ) := fun s => by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
  simp only [e, ← Complex.ofReal_sum]
  refine ⟨by rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.one_im]; norm_num, ?_⟩
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]
  norm_num
  exact Finset.sum_nonneg fun s _ => by positivity

/-- **CHEB-R, the odd identity**, at the Hermitian imaginary stencil (`m = 1`, `x = 0`, `y = e`): with the depth-1 and
depth-2 values (computed), the identity gives `(T_3(𝒮) δ_e)(0) = 2 · (−i/4) + i/2 = 0`; without the conjugation it
would give `i`. -/
theorem halfdepth_odd_im (hR : ChebHalfDepthStatement) : chebApply 1 pmS imH 3 (siteDelta 1 (pt 1)) (pt 0) = 0 := by
  have e := (hR 1 pmS imH isHermitian_im (pt 0) (pt 1) 1).2
  obtain ⟨a0, a1, a2⟩ := im_S_delta0
  obtain ⟨b0, b1, b2⟩ := im_T2_deltaE
  rw [sum_reach_pm_one, show 2 * 1 + 1 = 3 from rfl, show 1 + 1 = 2 from rfl, im_S_deltaE, a0, a1, a2, b0, b1, b2]
    at e
  rw [e]
  norm_num [Complex.ext_iff, map_div₀, Complex.conj_I, map_ofNat]

/-- **CHEB-X** at the non-Hermitian one-directional data (`S = {e}`, `c = 1 + 2i`, `D = 3`, `R' = 3`):
`(T_2(𝒮) δ₀)(0) = −9/9 = −1` and `(T_2(𝒮) δ₀)(2e) = (−6 + 8i)/9`. -/
theorem recurrence_one (hX : ChebRecurrenceStatement) :
    chebApply 1 oneS oneH 2 (siteDelta 1 (pt 0)) (pt 0) = -1 ∧
      chebApply 1 oneS oneH 2 (siteDelta 1 (pt 0)) (pt 2) = (-6 + 8 * Complex.I) / 9 := by
  obtain ⟨r, -, b0, b2⟩ := gauss_one
  have hpos : 0 < gaussChebScale 1 oneS oneC := by rw [r]; norm_num
  rw [hX 1 oneS oneH oneC 3 (by norm_num) oneH_eq hpos, hX 1 oneS oneH oneC 3 (by norm_num) oneH_eq hpos, b0, b2, r]
  constructor
  · norm_num [map_ofNat]
  · simp [GaussianInt.toComplex_def']
    ring

/-- **CHEB-X, integrality**: `R'^n (T_n(𝒮) δ_y)(x)` is a Gaussian integer (no Hermitian hypothesis). -/
theorem recurrence_integer (hX : ChebRecurrenceStatement) {d : ℕ} {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ}
    {c : (Fin d → ℤ) → GaussianInt} {D : ℕ} (hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ))
    (hpos : 0 < gaussChebScale d S c) (y : Fin d → ℤ) (n : ℕ) (x : Fin d → ℤ) :
    ∃ g : GaussianInt, (gaussChebScale d S c : ℂ) ^ n * chebApply d S h n (siteDelta d y) x = GaussianInt.toComplex g := by
  refine ⟨gaussCheb d S c y n x, ?_⟩
  rw [hX d S h c D hD hc hpos y n x]
  have : (gaussChebScale d S c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpos.ne')
  field_simp

/-- **CHEB-X with CHEB-N** (consistency): for Hermitian rational data, `|B_n(x)| ≤ R'^n`. At the herm1 data:
`|B_2(0)| = 400 ≤ 900`. -/
theorem recurrence_bound (hX : ChebRecurrenceStatement) (hN : ChebContractionStatement) {d : ℕ}
    {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} {c : (Fin d → ℤ) → GaussianInt} {D : ℕ} (hD : 0 < D)
    (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) (hh : IsHermitianHopping d S h)
    (hpos : 0 < gaussChebScale d S c) (y : Fin d → ℤ) (n : ℕ) (x : Fin d → ℤ) :
    ‖GaussianInt.toComplex (gaussCheb d S c y n x)‖ ≤ (gaussChebScale d S c : ℝ) ^ n := by
  have h1 := contraction_sites hN hh y n x
  rw [hX d S h c D hD hc hpos y n x, norm_div, norm_pow] at h1
  have hp : (0 : ℝ) < ‖(gaussChebScale d S c : ℂ)‖ ^ n := pow_pos (by
    rw [norm_pos_iff]; exact_mod_cast hpos.ne') n
  rw [div_le_one hp] at h1
  have e : ‖(gaussChebScale d S c : ℂ)‖ = (gaussChebScale d S c : ℝ) := by
    rw [Complex.norm_intCast, abs_of_pos (by exact_mod_cast hpos)]
  rwa [e] at h1

/-- **CHEB-X with CHEB-R** (consistency): the integer half-depth form for Hermitian rational data with `R' > 0`:
`B_{2m}^{(y)}(x) = 2 Σ_s conj(B_m^{(x)}(s)) B_m^{(y)}(s) − R'^{2m} δ_y(x)`, the sum over `R_m(x)`. -/
theorem halfdepth_integer (hX : ChebRecurrenceStatement) (hR : ChebHalfDepthStatement) {d : ℕ}
    {S : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → ℂ} {c : (Fin d → ℤ) → GaussianInt} {D : ℕ} (hD : 0 < D)
    (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) (hh : IsHermitianHopping d S h)
    (hpos : 0 < gaussChebScale d S c) (x y : Fin d → ℤ) (m : ℕ) :
    GaussianInt.toComplex (gaussCheb d S c y (2 * m) x) =
      2 * ∑ s ∈ hopReach d (S.filter (· ≠ 0)) x m,
          (starRingEnd ℂ) (GaussianInt.toComplex (gaussCheb d S c x m s)) *
            GaussianInt.toComplex (gaussCheb d S c y m s) -
        (gaussChebScale d S c : ℂ) ^ (2 * m) * siteDelta d y x := by
  have e := (hR d S h hh x y m).1
  have hr : (gaussChebScale d S c : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [hX d S h c D hD hc hpos, map_div₀, map_pow, map_intCast] at e
  have e2 : ∀ s, GaussianInt.toComplex (gaussCheb d S c y m s) / (gaussChebScale d S c : ℂ) ^ m *
      ((starRingEnd ℂ) (GaussianInt.toComplex (gaussCheb d S c x m s)) / (gaussChebScale d S c : ℂ) ^ m) =
      (starRingEnd ℂ) (GaussianInt.toComplex (gaussCheb d S c x m s)) *
        GaussianInt.toComplex (gaussCheb d S c y m s) / (gaussChebScale d S c : ℂ) ^ (2 * m) := fun s => by
    rw [pow_mul']
    field_simp
  simp only [mul_comm ((starRingEnd ℂ) _ / _), e2, ← Finset.sum_div] at e
  rw [div_eq_iff (pow_ne_zero _ hr)] at e
  rw [e]
  field_simp

/-- **Bite of the solution notion, the datum** (CHEB-E): `d = 0`, `S = {0}`, `h = 1`: `e^{i t} δ₀` satisfies the
derivative clause but not `u(0) = 0`; with the datum `f = 0` the centre and the radius vanish, and `u(1) ≠ 0`. -/
theorem bite_propagation_datum :
    ¬ IsFiniteRangeSolution 0 {0} (fun _ => ((1 : ℝ) : ℂ)) 0 (expSol (fun _ => ((1 : ℝ) : ℂ)) (delta0 0)) ∧
      ∀ (N M : ℕ) (w : LatticeL2 0),
        (∀ x, w x = Complex.exp (Complex.I * ((1 * hopOnsite 0 {0} (fun _ => ((1 : ℝ) : ℂ)) : ℝ) : ℂ)) *
          chebPoly 0 {0} (fun _ => ((1 : ℝ) : ℂ)) 1 N M (fun y => (0 : LatticeL2 0) y) x) →
        ¬ ‖expSol (fun _ => ((1 : ℝ) : ℂ)) (delta0 0) 1 - w‖ ≤
          chebRadius (1 * chebScale 0 {0} (fun _ => ((1 : ℝ) : ℂ))) N M * ‖(0 : LatticeL2 0)‖ := by
  refine ⟨bite_solution_datum.2.1, fun N M w hw hn => ?_⟩
  rw [norm_zero, mul_zero] at hn
  have h0 := hw 0
  rw [chebPoly_of_scale_zero (chebScale_dim0 _ _)] at h0
  have := (lp.norm_apply_le_norm (by norm_num) _ 0).trans hn
  rw [lp.coeFn_sub, Pi.sub_apply, expSol_apply, h0, delta0_dim0] at this
  simp [Complex.norm_exp] at this
  linarith

/-- The constant curve `δ₀` is not a solution for `S = {e, −e}`, `h = 1` (`i (H δ₀)(e) = i ≠ 0`). -/
theorem const_not_solution_pm :
    ¬ IsFiniteRangeSolution 1 pmS pmH (lp.single 2 (pt 0) 1) (fun _ => lp.single 2 (pt 0) 1) := by
  rintro ⟨-, h⟩
  obtain ⟨w, hw, hwx⟩ := h 0
  have h0 : w = 0 := (hasDerivAt_const (0 : ℝ) (lp.single 2 (pt 0) 1)).unique hw |>.symm
  have hx := hwx (pt 1)
  rw [h0, ← siteDelta_eq_single] at hx
  simp only [hopApply, pmS, Finset.sum_pair e1_ne_neg, pt_sub_e, sub_neg_eq_add, pt_add_e, siteDelta_pt, pmH] at hx
  norm_num at hx
  exact Complex.I_ne_zero hx.symm

/-- **Bite of the solution notion** (CHEB-M): for `S = {e, −e}`, `h = c = 1`, `D = 1`, the constant curve `δ₀` is not
a solution, and it violates the modulus clauses at `t = 1/4`, `N = M = 1`, `x = e` (`|P| − e = 1/8 > 0`). -/
theorem bite_modulus_solution :
    ¬ IsFiniteRangeSolution 1 pmS pmH (lp.single 2 (pt 0) 1) (fun _ => lp.single 2 (pt 0) 1) ∧
      ¬ ModulusClauses 1 pmS pmC 1 1 4 (pt 0) 1 1 (pt 1) (fun _ => lp.single 2 (pt 0) 1) :=
  ⟨const_not_solution_pm, bite_modulus_numerators.2.2.2⟩

/-! ### Closed-data enclosures from the PROVED HOP-E (used by the planted controls) -/

/-- `h = 1 = c/1` on `S = {e, −e}`, `c = 1`. -/
theorem pmH_eq_c : ∀ z ∈ pmS, pmH z = GaussianInt.toComplex (pmC z) / ((1 : ℕ) : ℂ) := by
  intro z _
  simp [pmH, pmC]

/-- `M' = 2/D` for the pm numerators. -/
theorem gaussMass_pm (D : ℕ) : gaussMass 1 pmS pmC D = 2 / D := by
  have h : (∑ z ∈ pmS, (|(pmC z).re| + |(pmC z).im|)) = 2 := by decide
  rw [gaussMass, ← Int.cast_sum, h]
  norm_num

/-- `S = {e, −e}`, `h = 1/2` (`= c/2`, `c = 1`): `R = 1`, `R' = 2`. -/
noncomputable def halfH (_ : Fin 1 → ℤ) : ℂ := 1 / 2

theorem halfH_eq_c : ∀ z ∈ pmS, halfH z = GaussianInt.toComplex (pmC z) / ((2 : ℕ) : ℂ) := by
  intro z _
  simp [halfH, pmC]

theorem isHermitian_half : IsHermitianHopping 1 pmS halfH := by
  intro z hz
  simp only [pmS, Finset.mem_insert, Finset.mem_singleton] at hz
  refine ⟨?_, by simp [halfH, map_ofNat]⟩
  rcases hz with rfl | rfl <;> simp [pmS]

/-- One site of the proved HOP-E on the numerators `c = 1` on `{e, −e}`: the rectangle around `A_N(x)/((bD)^N N!)`. -/
theorem pm_hopEntry {h : (Fin 1 → ℤ) → ℂ} {D : ℕ} (hD : 0 < D)
    (hc : ∀ z ∈ pmS, h z = GaussianInt.toComplex (pmC z) / (D : ℂ)) (hh : IsHermitianHopping 1 pmS h)
    (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS h (lp.single 2 (pt 0) 1) u) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (N : ℕ) (x : Fin 1 → ℤ) :
    |(u ((a : ℝ) / (b : ℝ)) x).re - (GaussianInt.toComplex (gaussTaylorNum 1 pmS pmC D a b (pt 0) N x) /
        (((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ))).re| ≤ hopRadius (2 / D) ((a : ℝ) / (b : ℝ)) N ∧
      |(u ((a : ℝ) / (b : ℝ)) x).im - (GaussianInt.toComplex (gaussTaylorNum 1 pmS pmC D a b (pt 0) N x) /
        (((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ))).im| ≤ hopRadius (2 / D) ((a : ℝ) / (b : ℝ)) N := by
  have hw := (OscInt.API.hopEntry 1 pmS h pmC D hD hc hh a b hb (pt 0) N x).2 u hu
  dsimp only at hw
  rw [gaussMass_pm] at hw
  exact ⟨hw.1, hw.2.1⟩

/-- **The proved HOP-E on the pm data** (`h = 1`, `t = 1/8`, `N = 2`): every solution with datum `δ₀` has
`u(1/8, 0)` within `1/384` of `63/64` and `u(1/8, ±e)` within `1/384` of `i/8` (real and imaginary parts). -/
theorem pm_eighth (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 (pt 0) 1) u) :
    |(u (1 / 8) (pt 0)).re - 63 / 64| ≤ 1 / 384 ∧ |(u (1 / 8) (pt 0)).im| ≤ 1 / 384 ∧
      |(u (1 / 8) (pt 1)).re| ≤ 1 / 384 ∧ |(u (1 / 8) (pt 1)).im - 1 / 8| ≤ 1 / 384 ∧
      |(u (1 / 8) (pt (-1))).re| ≤ 1 / 384 ∧ |(u (1 / 8) (pt (-1))).im - 1 / 8| ≤ 1 / 384 := by
  have ht : ((1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) = 1 / 8 := by norm_num
  have hr : hopRadius (2 / ((1 : ℕ) : ℝ)) (1 / 8) 2 = 1 / 384 := by norm_num [hopRadius, Nat.factorial, abs_of_pos]
  have h0 := pm_hopEntry one_pos pmH_eq_c isHermitian_pm u hu 1 8 (by norm_num) 2 (pt 0)
  have h1 := pm_hopEntry one_pos pmH_eq_c isHermitian_pm u hu 1 8 (by norm_num) 2 (pt 1)
  have h2 := pm_hopEntry one_pos pmH_eq_c isHermitian_pm u hu 1 8 (by norm_num) 2 (pt (-1))
  rw [show gaussTaylorNum 1 pmS pmC 1 1 8 (pt 0) 2 (pt 0) = 126 by decide, ht, hr] at h0
  rw [show gaussTaylorNum 1 pmS pmC 1 1 8 (pt 0) 2 (pt 1) = ⟨0, 16⟩ by decide, ht, hr] at h1
  rw [show gaussTaylorNum 1 pmS pmC 1 1 8 (pt 0) 2 (pt (-1)) = ⟨0, 16⟩ by decide, ht, hr] at h2
  norm_num [GaussianInt.toComplex_def', Nat.factorial, map_ofNat] at h0 h1 h2
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

/-- **The proved HOP-E on the pm data at `t = 1`** (`N = 6`, radius `2⁷/7! = 8/315`): `u(1, 0)` is within `8/315`
of `2/9` and `u(1, ±e)` within `8/315` of `7i/12`. -/
theorem pm_one (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 (pt 0) 1) u) :
    |(u 1 (pt 0)).re - 2 / 9| ≤ 8 / 315 ∧ |(u 1 (pt 0)).im| ≤ 8 / 315 ∧
      |(u 1 (pt 1)).re| ≤ 8 / 315 ∧ |(u 1 (pt 1)).im - 7 / 12| ≤ 8 / 315 ∧
      |(u 1 (pt (-1))).re| ≤ 8 / 315 ∧ |(u 1 (pt (-1))).im - 7 / 12| ≤ 8 / 315 := by
  have ht : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
  have hr : hopRadius (2 / ((1 : ℕ) : ℝ)) 1 6 = 8 / 315 := by norm_num [hopRadius, Nat.factorial]
  have h0 := pm_hopEntry one_pos pmH_eq_c isHermitian_pm u hu 1 1 (by norm_num) 6 (pt 0)
  have h1 := pm_hopEntry one_pos pmH_eq_c isHermitian_pm u hu 1 1 (by norm_num) 6 (pt 1)
  have h2 := pm_hopEntry one_pos pmH_eq_c isHermitian_pm u hu 1 1 (by norm_num) 6 (pt (-1))
  rw [show gaussTaylorNum 1 pmS pmC 1 1 1 (pt 0) 6 (pt 0) = 160 by decide, ht, hr] at h0
  rw [show gaussTaylorNum 1 pmS pmC 1 1 1 (pt 0) 6 (pt 1) = ⟨0, 420⟩ by decide, ht, hr] at h1
  rw [show gaussTaylorNum 1 pmS pmC 1 1 1 (pt 0) 6 (pt (-1)) = ⟨0, 420⟩ by decide, ht, hr] at h2
  norm_num [GaussianInt.toComplex_def', Nat.factorial, map_ofNat] at h0 h1 h2
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

/-- **The proved HOP-E on the data `h = 1/2`** (`c = 1`, `D = 2`, `t = 1/8`, `N = 2`): `u(1/8, 0)` is within
`1/3072` of `255/256`. -/
theorem half_eighth (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS halfH (lp.single 2 (pt 0) 1) u) :
    |(u (1 / 8) (pt 0)).re - 255 / 256| ≤ 1 / 3072 ∧ |(u (1 / 8) (pt 0)).im| ≤ 1 / 3072 := by
  have ht : ((1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) = 1 / 8 := by norm_num
  have hr : hopRadius (2 / ((2 : ℕ) : ℝ)) (1 / 8) 2 = 1 / 3072 := by
    norm_num [hopRadius, Nat.factorial, abs_of_pos]
  have h0 := pm_hopEntry (by norm_num) halfH_eq_c isHermitian_half u hu 1 8 (by norm_num) 2 (pt 0)
  rw [show gaussTaylorNum 1 pmS pmC 2 1 8 (pt 0) 2 (pt 0) = 510 by decide, ht, hr] at h0
  norm_num [GaussianInt.toComplex_def', Nat.factorial, map_ofNat] at h0
  exact h0

/-- The site `−k e`. -/
theorem neg_pt (k : ℤ) : -pt k = pt (-k) := rfl

/-- A non-bipartite complex Hermitian stencil: `S = {±e, ±2e}`, `c(±e) = 1 ± i`, `c(±2e) = 1`, `D = 1`. -/
def s4S : Finset (Fin 1 → ℤ) := {pt 1, pt (-1), pt 2, pt (-2)}

/-- Its numerators. -/
def s4C (z : Fin 1 → ℤ) : GaussianInt :=
  if z = pt 1 then ⟨1, 1⟩ else if z = pt (-1) then ⟨1, -1⟩ else if z = pt 2 ∨ z = pt (-2) then 1 else 0

/-- Its hopping `h = c`. -/
noncomputable def s4H (z : Fin 1 → ℤ) : ℂ := GaussianInt.toComplex (s4C z)

theorem s4H_eq_c : ∀ z ∈ s4S, s4H z = GaussianInt.toComplex (s4C z) / ((1 : ℕ) : ℂ) := by
  intro z _
  simp [s4H]

theorem isHermitian_s4 : IsHermitianHopping 1 s4S s4H := by
  intro z hz
  simp only [s4S, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
  · refine ⟨by decide, ?_⟩
    simp [s4H, s4C, neg_pt, pt_inj, GaussianInt.toComplex_def']

/-- **The proved HOP-E on the non-bipartite data** (`t = 1/100`, `N = 2`, `x = 2e`): `A_2(2e) = 198 i`, so
`u(1/100, 2e)` lies within `9/250000` of `99 i/10000` in both parts and `|u(1/100, 2e)| ≤ 2493/250000`. -/
theorem s4_hundredth (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 s4S s4H (lp.single 2 (pt 0) 1) u) :
    ‖u (1 / 100) (pt 2)‖ ≤ 2493 / 250000 := by
  have hw := (OscInt.API.hopEntry 1 s4S s4H s4C 1 one_pos s4H_eq_c isHermitian_s4 1 100 (by norm_num) (pt 0) 2
    (pt 2)).2 u hu
  dsimp only at hw
  have hm : gaussMass 1 s4S s4C 1 = 6 := by
    have h : (∑ z ∈ s4S, (|(s4C z).re| + |(s4C z).im|)) = 6 := by decide
    rw [gaussMass, ← Int.cast_sum, h]
    norm_num
  rw [show gaussTaylorNum 1 s4S s4C 1 1 100 (pt 0) 2 (pt 2) = ⟨0, 198⟩ by decide, hm,
    show ((1 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) = 1 / 100 by norm_num] at hw
  norm_num [GaussianInt.toComplex_def', Nat.factorial, hopRadius, abs_of_pos] at hw
  obtain ⟨h1, h2, -⟩ := hw
  have him := abs_le.1 h2
  have h3 : |(u (1 / 100) (pt 2)).im| ≤ 99 / 10000 + 9 / 250000 :=
    abs_le.2 ⟨by linarith [him.1], by linarith [him.2]⟩
  linarith [Complex.norm_le_abs_re_add_abs_im (u (1 / 100) (pt 2))]

/-- Three nearest-neighbour pairs in `ℤ¹`: `S = {±e, ±2e, ±3e}`, `h = c = 1` (`R' = 6`). -/
def s6S : Finset (Fin 1 → ℤ) := {pt 1, pt (-1), pt 2, pt (-2), pt 3, pt (-3)}

theorem isHermitian_s6 : IsHermitianHopping 1 s6S pmH := by
  intro z hz
  refine ⟨?_, by simp [pmH]⟩
  simp only [s6S, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem s6H_eq_c : ∀ z ∈ s6S, pmH z = GaussianInt.toComplex (pmC z) / ((1 : ℕ) : ℂ) := by
  intro z _
  simp [pmH, pmC]

/-- **The proved HOP-E on the three-pair data** (`t = 1/50`, `N = 2`, `x = 0`): `A_2(0) = 4994`, so
`|u(1/50, 0)| ≥ Re u(1/50, 0) ≥ 2497/2500 − 9/31250`. -/
theorem s6_fiftieth (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 s6S pmH (lp.single 2 (pt 0) 1) u) :
    2497 / 2500 - 9 / 31250 ≤ ‖u (1 / 50) (pt 0)‖ := by
  have hw := (OscInt.API.hopEntry 1 s6S pmH pmC 1 one_pos s6H_eq_c isHermitian_s6 1 50 (by norm_num) (pt 0) 2
    (pt 0)).2 u hu
  dsimp only at hw
  have hm : gaussMass 1 s6S pmC 1 = 6 := by
    have h : (∑ z ∈ s6S, (|(pmC z).re| + |(pmC z).im|)) = 6 := by decide
    rw [gaussMass, ← Int.cast_sum, h]
    norm_num
  rw [show gaussTaylorNum 1 s6S pmC 1 1 50 (pt 0) 2 (pt 0) = 4994 by decide, hm,
    show ((1 : ℤ) : ℝ) / ((50 : ℕ) : ℝ) = 1 / 50 by norm_num] at hw
  norm_num [map_ofNat, Nat.factorial, hopRadius, abs_of_pos] at hw
  obtain ⟨h1, -⟩ := hw
  have hre := abs_le.1 h1
  linarith [hre.1, (le_abs_self _).trans (Complex.abs_re_le_norm (u (1 / 50) (pt 0)))]

/-- `Σ_{x ∈ s} |g(x)|² ≤ ‖g‖²` in `ℓ²(ℤ¹)`, for every finite set of sites. -/
theorem sum_sq_le_norm_sq (g : LatticeL2 1) (s : Finset (Fin 1 → ℤ)) : ∑ x ∈ s, ‖g x‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) g s
  simpa using h

end OscInt.API.ChebPropagationSanity
