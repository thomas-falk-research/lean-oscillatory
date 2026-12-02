/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangeCone
import OscInt.Front.FiniteRangePropagationSanity
import OscInt.Front.FiniteRangePropagationFinal
import OscInt.Front.FiniteRangeFinal

/-! # Sanity theorems through the batch-CONE statement constants

As for batches FRG, PRP and SPLIT (lessons 33, 38, 44, 47): every theorem about a draft statement of
`OscInt/Statements/FiniteRangeCone.lean` takes that statement constant as its hypothesis, discharges its hypotheses on
closed data and concludes its conclusion there (form B); the unconditional theorems (form A) compute the definitions
on closed data, prove the algebraic facts the prose asserts about the weight and the rates, and show that each
hypothesis and each part matters (bites). No theorem here proves, or uses a proof of, CONE-W, CONE-T, CONE-A, CONE-X
or CONE-E, or a lemma of their route (the coordinate identity for `H_q^k δ_y`, the adjoint relation
`H_q* = H_{q⁻¹}`, a bound on the symmetric part, the differential inequality of the weighted norm, an `ℓ²` estimate
of a weighted solution, the majorant `exp ≤ E_{n,j}` for general `x`, `n`, `j`). The proved batch-FRG and PRP theorems
(`OscInt.API.finiteRangeExistsUnique`, `finiteRangeNorm`, `finiteRangeEnclosure`, `finiteRangeRecurrence`,
`hopEntry`) and the explicit one-site solutions of the PRP sanity layer (`expSol`) supply solutions, exact Taylor
values (`decide` on the Gaussian numerators `A_N(x)` of PROP-R) and lower ends `|u| ≥ |p_N| − r_N` (PROP-P).
Planted copies: `plants/` of this batch.

Data:
* `d = 1`, `S = {e, −e}`, `h = 1 = c/1` (`pmS`, `pmH`, `pmC`): `B_q = B′_q = |q − q⁻¹|`. The regime where the bounds
  beat the trivial `1` is reached at small `t` by a large `q`, where the Taylor polynomial is accurate: `q = 100`,
  `t = 1/50` (`|t| B_q = 9999/5000`), also `q = 100` at `t = 1/20`, `3/50`, and `q = 20` at `t = ±1/10`. Sites `0`,
  `e`, `2e`, `3e`; datum `δ_0`, and `δ_e` to separate `x − y` from `x`.
* `d = 1` complex data with an onsite term (`hermS1`, `hermH1`, numerators `herm1C` over `15`):
  `B_q = (√5/3) |q − q⁻¹| < |q − q⁻¹| = B′_q`; the onsite term drops out.
* `d = 2`, the diagonal stencil `{±(1, 1), ±(1, −1)}`, `h = 1`, `q = (0, 100)`: every offset has weight `0`, so
  `B_q = 0`, while `(0, 2)`, reached in two hops, has weight `100²`. In `d = 1`, `q = 0` reduces CONE-W's conclusion
  to `|u(t, y)|² ≤ 1` (`weighted_q_zero_dim1`), so the positivity of `q` needs `d = 2` to bite there.
* `d = 0`, `S = {0}`, `h(0) = −i = c/1`: the explicit non-Hermitian solution `e^t δ_0`.
* Values: `w_{(2,3)}(1, −2) = 2/9`; `B_3 = 8/3`, `B_{20} = 399/20`, `B_{100} = 9999/100` on `{e, −e}`;
  `B_2 = √5/2 < 3/2 = B′_2` on the complex stencil; `E_{1,0}(1) = 11/4`, `E_{4,0}(1) = 1631/600`, `E_{0,0}(2) = 1`
  (Lean's `a/0 = 0` at `x/2^j = n + 2`), `E_{0,0}(3) = −5`, `E_{n,j}(0) = 1`.
* Bites: the Hermitian hypothesis (CONE-W, CONE-T, CONE-A, CONE-E), `0 < q_j` (all four), `0 < Q`, `h = c/D` on `S`,
  CONE-E's hypothesis on `j`, CONE-X's `0 ≤ x` and `x/2^j < n + 2`; the factor `2` in the exponents of CONE-W, CONE-T
  and CONE-E's tail, the constant `1` in CONE-A's exponent, `Q²`, the power of `w` in CONE-A, the centre `x − y`,
  `|t|`, and each part of `E_{n,j}`.
* Form B: CONE-W at `q ≡ 1` is attained (FRG-N); CONE-T and CONE-A follow from CONE-W and FRG-N
  (`tail_of_weighted`, `amplitude_of_weighted`); CONE-W, CONE-T, CONE-A and CONE-E in their non-trivial regime on the
  `{e, −e}` data, each two-sided with PROP-P (CONE-E in both its clauses); the branch where CONE-T's and CONE-A's cap
  binds; CONE-A on the complex data; CONE-X against Mathlib's `e` and the partial sums, and with `j > 0`; CONE-E with
  the proved HOP-E on one solution.
* What this layer cannot see: `0 < D` in CONE-E does not bite (`hopTail_D_zero`; plant record E-d); the event
  `Q < w_q` is equivalent to `Q ≤ w_q` (T-c); `w_q(y − x)` in place of `w_q(x − y)` is equivalent (`q ↔ q⁻¹`,
  `weighted_mirror`; W-g); `w_q` in place of `w_q²` in CONE-W, the rate without its `1/2`, `Q` in place of `Q²`, the
  cap dropped and `n!` in place of `(n + 1)!` in the tail of `E_{n,j}` are weakenings (W-e, W-f, T-a, T-b, X-f);
  `B_q` in place of `B′_q` in CONE-E is a strengthening (E-c).
-/

namespace OscInt.API.FiniteRangeConeSanity

open OscInt.Statements OscInt.API.LatticeGroupSanity OscInt.API.FiniteRangeSanity
  OscInt.API.FiniteRangePropagationSanity

/-- `w_q(0) = 1`, every `q`. -/
theorem coneWeight_zero (d : ℕ) (q : Fin d → ℝ) : coneWeight d q 0 = 1 := by
  simp [coneWeight]

/-- `w_q(a + b) = w_q(a) w_q(b)` for positive `q`. -/
theorem coneWeight_add (d : ℕ) (q : Fin d → ℝ) (hq : ∀ j, 0 < q j) (a b : Fin d → ℤ) :
    coneWeight d q (a + b) = coneWeight d q a * coneWeight d q b := by
  rw [coneWeight, coneWeight, coneWeight, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (hq j).ne']

/-- `w_q(−z) = w_q(z)⁻¹` (every `q`; the prose states it for positive `q`). -/
theorem coneWeight_neg (d : ℕ) (q : Fin d → ℝ) (z : Fin d → ℤ) :
    coneWeight d q (-z) = (coneWeight d q z)⁻¹ := by
  rw [coneWeight, coneWeight, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.neg_apply, zpow_neg]

/-- `w_q(y − x) = w_q(x − y)⁻¹`. -/
theorem coneWeight_sub_comm (d : ℕ) (q : Fin d → ℝ) (x y : Fin d → ℤ) :
    coneWeight d q (y - x) = (coneWeight d q (x - y))⁻¹ := by
  rw [← neg_sub, coneWeight_neg]

/-- `w_{q⁻¹}(z) = w_q(−z)`. -/
theorem coneWeight_inv (d : ℕ) (q : Fin d → ℝ) (z : Fin d → ℤ) :
    coneWeight d (fun j => (q j)⁻¹) z = coneWeight d q (-z) := by
  rw [coneWeight, coneWeight]
  exact Finset.prod_congr rfl fun j _ => by rw [inv_zpow', Pi.neg_apply]

/-- `w_q(z) > 0` for positive `q`. -/
theorem coneWeight_pos (d : ℕ) (q : Fin d → ℝ) (hq : ∀ j, 0 < q j) (z : Fin d → ℤ) : 0 < coneWeight d q z :=
  Finset.prod_pos fun j _ => zpow_pos (hq j) _

/-- `w ≡ 1` for `q ≡ 1`. -/
theorem coneWeight_one (d : ℕ) (z : Fin d → ℤ) : coneWeight d (fun _ => 1) z = 1 := by
  simp [coneWeight]

/-- `d = 0`: `w ≡ 1` (empty product). -/
theorem coneWeight_dim0 (q : Fin 0 → ℝ) (z : Fin 0 → ℤ) : coneWeight 0 q z = 1 := by
  simp [coneWeight]

/-- A concrete `d = 2` weight: `q = (2, 3)`, `z = (1, −2)`: `w = 2 · 3⁻² = 2/9`. -/
theorem coneWeight_two_example : coneWeight 2 ![2, 3] ![1, -2] = 2 / 9 := by
  rw [coneWeight, Fin.prod_univ_two]
  norm_num

/-- `d = 1`: `w_q(n e) = q^n`. -/
theorem coneWeight_one_dim (q : ℝ) (z : Fin 1 → ℤ) : coneWeight 1 (fun _ => q) z = q ^ z 0 := by
  rw [coneWeight, Fin.prod_univ_one]

/-- `B_q ≥ 0`. -/
theorem coneRate_nonneg (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (q : Fin d → ℝ) :
    0 ≤ coneRate d S h q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)) zero_le_two

/-- `B_q = B_{q⁻¹}`. -/
theorem coneRate_inv (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (q : Fin d → ℝ) :
    coneRate d S h (fun j => (q j)⁻¹) = coneRate d S h q := by
  rw [coneRate, coneRate]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [coneWeight_inv, coneWeight_neg, inv_inv, abs_sub_comm]

/-- `B′_q = B′_{q⁻¹}`. -/
theorem coneGaussRate_inv (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ)
    (q : Fin d → ℝ) : coneGaussRate d S c D (fun j => (q j)⁻¹) = coneGaussRate d S c D q := by
  rw [coneGaussRate, coneGaussRate]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [coneWeight_inv, coneWeight_neg, inv_inv, abs_sub_comm]

/-- `q ≡ 1`: `B_q = 0`. -/
theorem coneRate_one (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) :
    coneRate d S h (fun _ => 1) = 0 := by
  simp [coneRate, coneWeight_one]

/-- **Onsite terms cancel**: two hoppings that agree on `S` off `0` have the same rate. -/
theorem coneRate_onsite (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (q : Fin d → ℝ)
    (hg : ∀ z ∈ S, z ≠ 0 → h z = g z) : coneRate d S h q = coneRate d S g q := by
  rw [coneRate, coneRate]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  by_cases h0 : z = 0
  · subst h0
    simp [coneWeight_zero]
  · rw [hg z hz h0]

/-- `S = ∅`: `B_q = 0`; `d = 0`: `B_q = 0`. -/
theorem coneRate_empty_dim0 (d : ℕ) (h : (Fin d → ℤ) → ℂ) (q : Fin d → ℝ) (S : Finset (Fin 0 → ℤ))
    (h0 : (Fin 0 → ℤ) → ℂ) (q0 : Fin 0 → ℝ) : coneRate d ∅ h q = 0 ∧ coneRate 0 S h0 q0 = 0 := by
  constructor
  · simp [coneRate]
  · simp [coneRate, coneWeight_dim0]

/-- **`B_q ≤ B′_q`** whenever `h = c/D` on `S` (`|c| ≤ |Re c| + |Im c|`). -/
theorem coneRate_le_gaussRate (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (c : (Fin d → ℤ) → GaussianInt) (D : ℕ) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ))
    (q : Fin d → ℝ) : coneRate d S h q ≤ coneGaussRate d S c D q := by
  rw [coneRate, coneGaussRate]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z hz => ?_) zero_le_two
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [hc z hz, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D)
  have h1 := Complex.norm_le_abs_re_add_abs_im (GaussianInt.toComplex (c z))
  rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at h1
  push_cast
  exact h1

/-- `E_{n,j}(0) = 1`. -/
theorem coneExpMajorant_zero (n j : ℕ) : coneExpMajorant 0 n j = 1 := by
  rw [coneExpMajorant, Finset.sum_range_succ']
  simp

/-- `E_{1,0}(1) = 11/4`. -/
theorem coneExpMajorant_one_one_zero : coneExpMajorant 1 1 0 = 11 / 4 := by
  simp [coneExpMajorant, Finset.sum_range_succ, Nat.factorial]
  norm_num

/-- `E_{0,0}(2) = 1`: the tail's denominator `1 − x₀/(n + 2)` vanishes and Lean's `x/0 = 0` drops the tail. -/
theorem coneExpMajorant_two_zero_zero : coneExpMajorant 2 0 0 = 1 := by
  simp [coneExpMajorant]

/-- `E_{0,0}(3) = −5` (beyond the hypothesis `x/2^j < n + 2`: the tail is negative). -/
theorem coneExpMajorant_three_zero_zero : coneExpMajorant 3 0 0 = -5 := by
  simp [coneExpMajorant]
  norm_num

/-- `E_{4,0}(1) = 1 + 1 + 1/2 + 1/6 + 1/24 + 1/(120 · 5/6) = 1631/600`. -/
theorem coneExpMajorant_one_four_zero : coneExpMajorant 1 4 0 = 1631 / 600 := by
  simp [coneExpMajorant, Finset.sum_range_succ, Nat.factorial]
  norm_num

/-- `exp x < 2.7182818286^n` for `x ≤ n`, `n ≠ 0` (Mathlib's `Real.exp_one_lt_d9`). -/
theorem exp_lt_pow_of_le (x : ℝ) (n : ℕ) (hn : n ≠ 0) (hx : x ≤ n) : Real.exp x < 2.7182818286 ^ n := by
  calc Real.exp x ≤ Real.exp n := Real.exp_le_exp.2 hx
    _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
    _ < 2.7182818286 ^ n := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hn

/-- `|Re A|/m ≤ ‖A/m‖` and `|Im A|/m ≤ ‖A/m‖` for a Gaussian integer `A` and `m ∈ ℕ`. -/
theorem norm_gauss_div_ge (A : GaussianInt) (m : ℕ) :
    |(A.re : ℝ)| / m ≤ ‖GaussianInt.toComplex A / (m : ℂ)‖ ∧
      |(A.im : ℝ)| / m ≤ ‖GaussianInt.toComplex A / (m : ℂ)‖ := by
  constructor
  · have h := Complex.abs_re_le_norm (GaussianInt.toComplex A / (m : ℂ))
    rwa [Complex.div_natCast_re, ← GaussianInt.intCast_re, abs_div, Nat.abs_cast] at h
  · have h := Complex.abs_im_le_norm (GaussianInt.toComplex A / (m : ℂ))
    rwa [Complex.div_natCast_im, ← GaussianInt.intCast_im, abs_div, Nat.abs_cast] at h

/-- PROP-P's lower end for the unit datum (the PROVED `finiteRangeEnclosure`):
`|p_N(x)| − r_N ≤ |u(t, x)|`. -/
theorem lower_enclosure (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (hh : IsHermitianHopping d S h)
    (y : Fin d → ℤ) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h (lp.single 2 y 1) u) (t : ℝ) (N : ℕ)
    (x : Fin d → ℤ) : ‖hopTaylor d S h (siteDelta d y) t N x‖ - hopRadius (hopMass d S h) t N ≤ ‖u t x‖ := by
  have h3 := (OscInt.API.finiteRangeEnclosure d S h hh _ u hu t N x).2.2.1
  rwa [← siteDelta_eq_single, norm_single_one, mul_one] at h3

/-- **Exact lower ends from Gaussian numerators** (the PROVED PROP-R and PROP-P): if `h = c/D` on `S` is Hermitian
and `A_N(x) = A`, then `|Re A|/((bD)^N N!) − r_N ≤ |u(a/b, x)|`, and the same with `Im A`. -/
theorem gauss_lower (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt)
    (D : ℕ) (hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ))
    (hh : IsHermitianHopping d S h) (y : Fin d → ℤ) (u : ℝ → LatticeL2 d)
    (hu : IsFiniteRangeSolution d S h (lp.single 2 y 1) u) (a : ℤ) (b : ℕ) (hb : 0 < b) (N : ℕ) (x : Fin d → ℤ)
    (A : GaussianInt) (hA : gaussTaylorNum d S c D a b y N x = A) :
    |(A.re : ℝ)| / (((b * D) ^ N * N.factorial : ℕ) : ℝ) - hopRadius (hopMass d S h) ((a : ℝ) / (b : ℝ)) N ≤
        ‖u ((a : ℝ) / (b : ℝ)) x‖ ∧
      |(A.im : ℝ)| / (((b * D) ^ N * N.factorial : ℕ) : ℝ) - hopRadius (hopMass d S h) ((a : ℝ) / (b : ℝ)) N ≤
        ‖u ((a : ℝ) / (b : ℝ)) x‖ := by
  have h1 := lower_enclosure d S h hh y u hu ((a : ℝ) / (b : ℝ)) N x
  rw [OscInt.API.finiteRangeRecurrence d S h c D hD hc a b hb y N x, hA] at h1
  have e : (((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ)) = (((b * D) ^ N * N.factorial : ℕ) : ℂ) := by push_cast; ring
  rw [e] at h1
  obtain ⟨h2, h3⟩ := norm_gauss_div_ge A ((b * D) ^ N * N.factorial)
  exact ⟨by linarith, by linarith⟩

/-! ### The `d = 1` nearest-neighbour data `S = {e, −e}`, `h = 1 = c/1` (batch PRP's `pmS`, `pmH`) -/

/-- The numerators `c = 1` of `S = {e, −e}`, `h = 1`, over `D = 1`. -/
def pmC (_ : Fin 1 → ℤ) : GaussianInt := 1

/-- `h = c/1` on `{e, −e}`. -/
theorem pmH_eq : ∀ z ∈ pmS, pmH z = GaussianInt.toComplex (pmC z) / ((1 : ℕ) : ℂ) := by
  intro z _
  simp [pmH, pmC]

/-- `w_q(±e) = q^{±1}` in `d = 1`. -/
theorem coneWeight_pm (q : ℝ) :
    coneWeight 1 (fun _ => q) (latticeUnit 1 0) = q ∧ coneWeight 1 (fun _ => q) (-latticeUnit 1 0) = q⁻¹ := by
  rw [coneWeight_one_dim, coneWeight_one_dim, Pi.neg_apply, latticeUnit_self]
  simp

/-- **`B_q = |q − q⁻¹|`** for `S = {e, −e}`, `h = 1`, every `q`. -/
theorem coneRate_pm (q : ℝ) : coneRate 1 pmS pmH (fun _ => q) = |q - q⁻¹| := by
  rw [coneRate, pmS, Finset.sum_pair e1_ne_neg, (coneWeight_pm q).1, (coneWeight_pm q).2, inv_inv,
    abs_sub_comm q⁻¹ q]
  simp [pmH]

/-- **`B′_q = |q − q⁻¹|`** for the same data as `c = 1`, `D = 1` (`B′ = B` for real integer numerators). -/
theorem coneGaussRate_pm (q : ℝ) : coneGaussRate 1 pmS pmC 1 (fun _ => q) = |q - q⁻¹| := by
  rw [coneGaussRate, pmS, Finset.sum_pair e1_ne_neg, (coneWeight_pm q).1, (coneWeight_pm q).2, inv_inv,
    abs_sub_comm q⁻¹ q]
  simp [pmC]

/-- At `q = 3`: `B_3 = 8/3`; at `q = 100`: `B_{100} = 9999/100`; at `q = 20`: `B_{20} = 399/20`. -/
theorem coneRate_pm_values : coneRate 1 pmS pmH (fun _ => 3) = 8 / 3 ∧
    coneRate 1 pmS pmH (fun _ => 100) = 9999 / 100 ∧ coneRate 1 pmS pmH (fun _ => 20) = 399 / 20 := by
  rw [coneRate_pm, coneRate_pm, coneRate_pm]
  norm_num [abs_of_pos]

/-- A solution of the `pm` data with datum `δ_y` (the PROVED FRG-E). -/
theorem exists_pm (y : Fin 1 → ℤ) : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 y 1) u :=
  (OscInt.API.finiteRangeExistsUnique 1 pmS pmH (lp.single 2 y 1)).exists

/-- Lower ends at `t = 1/50`, `y = 0` (exact numerators `A_2(0) = 4998`, `A_2(e) = 100 i`, `A_3(2e) = −150`):
`|u(0)| ≥ 4998/5000 − 1/93750`, `|u(e)| ≥ 1/50 − 1/93750`, `|u(2e)| ≥ 1/5000 − 1/9375000`. -/
theorem pm_lower_fifty (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) :
    4998 / 5000 - 1 / 93750 ≤ ‖u (1 / 50) 0‖ ∧ 1 / 50 - 1 / 93750 ≤ ‖u (1 / 50) ![1]‖ ∧
      1 / 5000 - 1 / 9375000 ≤ ‖u (1 / 50) ![2]‖ := by
  have ht : ((1 : ℤ) : ℝ) / ((50 : ℕ) : ℝ) = 1 / 50 := by norm_num
  have h0 := (gauss_lower 1 pmS pmH pmC 1 one_pos pmH_eq isHermitian_pm 0 u hu 1 50 (by norm_num) 2 0 ⟨4998, 0⟩
    (by decide)).1
  have h1 := (gauss_lower 1 pmS pmH pmC 1 one_pos pmH_eq isHermitian_pm 0 u hu 1 50 (by norm_num) 2 ![1] ⟨0, 100⟩
    (by decide)).2
  have h2 := (gauss_lower 1 pmS pmH pmC 1 one_pos pmH_eq isHermitian_pm 0 u hu 1 50 (by norm_num) 3 ![2] ⟨-150, 0⟩
    (by decide)).1
  rw [ht, hopMass_pm] at h0 h1 h2
  simp only [hopRadius, Nat.factorial] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `d = 0`, `S = {0}`: the explicit solution with datum `δ_0` is `u(t, x) = e^{i h(0) t}` (batch PRP's `expSol`). -/
theorem expSol_single' (h : (Fin 0 → ℤ) → ℂ) (t : ℝ) (x : Fin 0 → ℤ) :
    (expSol h (lp.single 2 0 1) t : (Fin 0 → ℤ) → ℂ) x = Complex.exp (Complex.I * h 0 * t) := by
  rw [expSol_apply, Subsingleton.elim x 0, single_apply_self, mul_one]

/-- `d = 0`, `h(0) = −i` (not Hermitian): `|u(t, 0)| = e^t`. -/
theorem norm_expSol_negI (t : ℝ) (x : Fin 0 → ℤ) :
    ‖(expSol (fun _ => -Complex.I) (lp.single 2 0 1) t : (Fin 0 → ℤ) → ℂ) x‖ = Real.exp t := by
  rw [expSol_single', Complex.norm_exp]
  simp

/-- **`Σ_x |u(t, x)|² = 1`** for every solution of a Hermitian hopping with a unit datum (the PROVED FRG-N and the
`ℓ²` norm identity). -/
theorem hasSum_sq_one (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (hh : IsHermitianHopping d S h)
    (y : Fin d → ℤ) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h (lp.single 2 y 1) u) (t : ℝ) :
    HasSum (fun x => ‖u t x‖ ^ 2) 1 := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (u t)
  rw [OscInt.API.finiteRangeNorm d S h hh _ u hu t, norm_single_one] at h1
  simpa using h1

/-- `|u(t, x)| ≤ 1` for the same solutions (`|u(t, x)| ≤ ‖u(t)‖ = 1`). -/
theorem norm_apply_le_one (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (hh : IsHermitianHopping d S h)
    (y : Fin d → ℤ) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h (lp.single 2 y 1) u) (t : ℝ)
    (x : Fin d → ℤ) : ‖u t x‖ ≤ 1 := by
  have h1 := lp.norm_apply_le_norm (p := 2) (by norm_num) (u t) x
  rwa [OscInt.API.finiteRangeNorm d S h hh _ u hu t, norm_single_one] at h1

/-- **At `t = 0` CONE-W's bound is attained**, every `q` (unconditional): `Σ_x w_q(x − y)² |δ_y(x)|² = 1 =
exp(0)`. -/
theorem weighted_time_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (q : Fin d → ℝ)
    (y : Fin d → ℤ) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h (lp.single 2 y 1) u) :
    HasSum (fun x : Fin d → ℤ => coneWeight d q (x - y) ^ 2 * ‖u 0 x‖ ^ 2)
      (Real.exp (2 * |(0 : ℝ)| * coneRate d S h q)) := by
  rw [abs_zero, mul_zero, zero_mul, Real.exp_zero, hu.1]
  have e : (1 : ℝ) = coneWeight d q (y - y) ^ 2 * ‖(lp.single 2 y 1 : LatticeL2 d) y‖ ^ 2 := by
    rw [sub_self, coneWeight_zero, single_apply_self]
    simp
  rw [e]
  exact hasSum_single y fun x hx => by rw [single_apply_ne d hx]; simp

/-- **A lower end for CONE-W's weighted sum** (`d = 1`, `S = {e, −e}`, `h = 1`, `y = 0`, `q = 100`, `t = 1/50`): if
the series converges, it exceeds `899/100` (the sites `0, e, 2e`, PROP-P lower ends). The true value is
`I₀(2|t| B_q) ≈ 11.3` (prose, item 2). -/
theorem pm_weighted_lower (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u)
    (hs : Summable (fun x : Fin 1 → ℤ => coneWeight 1 (fun _ => 100) (x - 0) ^ 2 * ‖u (1 / 50) x‖ ^ 2)) :
    899 / 100 < ∑' x : Fin 1 → ℤ, coneWeight 1 (fun _ => 100) (x - 0) ^ 2 * ‖u (1 / 50) x‖ ^ 2 := by
  have hsum := hs.sum_le_tsum {0, ![1], ![2]} (fun _ _ => by positivity)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  obtain ⟨l0, l1, l2⟩ := pm_lower_fifty u hu
  have s0 := pow_le_pow_left₀ (by norm_num) l0 2
  have s1 := pow_le_pow_left₀ (by norm_num) l1 2
  have s2 := pow_le_pow_left₀ (by norm_num) l2 2
  have hw : coneWeight 1 (fun _ => 100) (0 - 0) = 1 ∧ coneWeight 1 (fun _ => 100) (![1] - 0) = 100 ∧
      coneWeight 1 (fun _ => 100) (![2] - 0) = 100 ^ 2 := by
    refine ⟨by rw [sub_self, coneWeight_zero], ?_, ?_⟩ <;> rw [sub_zero, coneWeight_one_dim] <;> norm_num
  rw [hw.1, hw.2.1, hw.2.2] at hsum
  refine lt_of_lt_of_le ?_ hsum
  norm_num at s0 s1 s2 ⊢
  linarith

/-- `|t| B_q = 9999/5000` at the `pm` data, `q = 100`, `t = 1/50`. -/
theorem pm_rate_fifty : |(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100) = 9999 / 5000 := by
  rw [coneRate_pm_values.2.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50)]
  norm_num

/-- **Bite of the factor `2` in CONE-W's exponent** (`d = 1`, `S = {e, −e}`, `h = 1`, `y = 0`, `q = 100`,
`t = 1/50`, so `|t| B_q = 9999/5000`): the FRG-E solution's weighted sum exceeds `899/100 > e² > exp(|t| B_q)`
(`pm_weighted_lower`), so CONE-W's conclusion with `exp(|t| B_q)` in place of `exp(2|t| B_q)` fails. The regime
`|t| B_q ≈ 2` is reached at small `t` by a large `q`, where the Taylor polynomial is accurate. -/
theorem bite_weighted_factor : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
    ¬ (Summable (fun x : Fin 1 → ℤ => coneWeight 1 (fun _ => 100) (x - 0) ^ 2 * ‖u (1 / 50) x‖ ^ 2) ∧
      ∑' x : Fin 1 → ℤ, coneWeight 1 (fun _ => 100) (x - 0) ^ 2 * ‖u (1 / 50) x‖ ^ 2 ≤
        Real.exp (|(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100))) := by
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun ⟨hs, hle⟩ => ?_⟩
  have he := exp_lt_pow_of_le (|(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) 2 (by norm_num)
    (by rw [pm_rate_fifty]; norm_num)
  have h1 := pm_weighted_lower u hu hs
  norm_num at he
  linarith

/-- **Bite of `IsHermitianHopping` in CONE-W**: `d = 0`, `S = {0}`, `h(0) = −i`, the explicit solution
`u(t) = e^t δ_0`: `B_q = 0` and `w ≡ 1`, and at `t = 1` the weighted sum is `e² > 1 = exp(2|t| B_q)`. -/
theorem bite_weighted_hermitian (q : Fin 0 → ℝ) :
    ¬ IsHermitianHopping 0 {0} (fun _ => -Complex.I) ∧
      IsFiniteRangeSolution 0 {0} (fun _ => -Complex.I) (lp.single 2 0 1)
        (expSol (fun _ => -Complex.I) (lp.single 2 0 1)) ∧
      ¬ (Summable (fun x : Fin 0 → ℤ => coneWeight 0 q (x - 0) ^ 2 *
          ‖(expSol (fun _ => -Complex.I) (lp.single 2 0 1) 1 : (Fin 0 → ℤ) → ℂ) x‖ ^ 2) ∧
        ∑' x : Fin 0 → ℤ, coneWeight 0 q (x - 0) ^ 2 *
            ‖(expSol (fun _ => -Complex.I) (lp.single 2 0 1) 1 : (Fin 0 → ℤ) → ℂ) x‖ ^ 2 ≤
          Real.exp (2 * |(1 : ℝ)| * coneRate 0 {0} (fun _ => -Complex.I) q)) := by
  refine ⟨not_hermitian_onsite, expSol_solution _ _, fun ⟨hs, hle⟩ => ?_⟩
  have hsum := hs.sum_le_tsum {0} (fun _ _ => by positivity)
  rw [Finset.sum_singleton, coneWeight_dim0, norm_expSol_negI] at hsum
  rw [(coneRate_empty_dim0 0 (fun _ => 0) (fun _ => 0) {0} _ q).2, mul_zero, Real.exp_zero] at hle
  have := Real.add_one_le_exp 1
  nlinarith [Real.exp_pos 1]

/-! ### `d = 2`: the diagonal stencil `S = {±(1, 1), ±(1, −1)}`, `h = 1`, and the weight `q = (0, 100)` -/

/-- The diagonal offsets of `ℤ²`: every hop changes the first coordinate. -/
def diagS : Finset (Fin 2 → ℤ) := {![1, 1], ![-1, -1], ![1, -1], ![-1, 1]}

/-- `h = 1` on the diagonal stencil. -/
noncomputable def diagH (_ : Fin 2 → ℤ) : ℂ := 1

/-- Its numerators `c = 1` over `D = 1`. -/
def diagC (_ : Fin 2 → ℤ) : GaussianInt := 1

/-- `h = c/1` on the diagonal stencil. -/
theorem diagH_eq : ∀ z ∈ diagS, diagH z = GaussianInt.toComplex (diagC z) / ((1 : ℕ) : ℂ) := by
  intro z _
  simp [diagH, diagC]

/-- `IsHermitianHopping` holds for the diagonal stencil. -/
theorem isHermitian_diag : IsHermitianHopping 2 diagS diagH := by
  have hS : ∀ z ∈ diagS, -z ∈ diagS := by decide
  exact fun z hz => ⟨hS z hz, by simp [diagH]⟩

/-- `M = 4` for the diagonal stencil. -/
theorem hopMass_diag : hopMass 2 diagS diagH = 4 := by
  rw [hopMass]
  simp only [diagH, norm_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show diagS.card = 4 by rfl]
  norm_num

/-- `q = (0, 100)` kills every offset of the diagonal stencil: `w_q(z) = 0` on `S`, so `B_q = 0`. -/
theorem coneRate_diag_zero : coneRate 2 diagS diagH ![0, 100] = 0 := by
  have h0 : ∀ z ∈ diagS, z 0 ≠ 0 := by decide
  rw [coneRate, Finset.sum_eq_zero fun z hz => ?_, zero_div]
  rw [coneWeight, Fin.prod_univ_two]
  simp [zero_zpow _ (h0 z hz)]

/-- `w_q((0, 2)) = 100²` for `q = (0, 100)` (`0⁰ = 1`). -/
theorem coneWeight_diag_site : coneWeight 2 ![0, 100] (![0, 2] - 0) = 100 ^ 2 := by
  rw [sub_zero, coneWeight, Fin.prod_univ_two]
  norm_num

/-- PROP-P lower end at `(0, 2)`, `t = 1/20`, `N = 3` (exact numerator `A_3(0, 2) = −120`, two two-hop paths):
`|u(1/20, (0, 2))| ≥ 1/400 − 1/15000 = 73/30000`. -/
theorem diag_lower (u : ℝ → LatticeL2 2) (hu : IsFiniteRangeSolution 2 diagS diagH (lp.single 2 0 1) u) :
    73 / 30000 ≤ ‖u (1 / 20) ![0, 2]‖ := by
  have ht : ((1 : ℤ) : ℝ) / ((20 : ℕ) : ℝ) = 1 / 20 := by norm_num
  have h0 := (gauss_lower 2 diagS diagH diagC 1 one_pos diagH_eq isHermitian_diag 0 u hu 1 20 (by norm_num) 3
    ![0, 2] ⟨-120, 0⟩ (by decide)).1
  rw [ht, hopMass_diag] at h0
  simp only [hopRadius, Nat.factorial] at h0
  norm_num at h0
  linarith

/-- **Bite of `0 < q_j` in CONE-W** (in `d = 1`, `q = 0` does not break it: `weighted_q_zero_dim1`): for the
diagonal stencil and `q = (0, 100)`, `B_q = 0`, but the site `(0, 2)` (reached in two hops, weight `w = 100²`) carries
`w² |u(1/20, (0, 2))|² ≥ 10⁸ (73/30000)² > 1 = exp(2|t| B_q)`. -/
theorem bite_weighted_pos : ¬ (∀ j, 0 < (![0, 100] : Fin 2 → ℝ) j) ∧
    ∃ u : ℝ → LatticeL2 2, IsFiniteRangeSolution 2 diagS diagH (lp.single 2 0 1) u ∧
      ¬ (Summable (fun x : Fin 2 → ℤ => coneWeight 2 ![0, 100] (x - 0) ^ 2 * ‖u (1 / 20) x‖ ^ 2) ∧
        ∑' x : Fin 2 → ℤ, coneWeight 2 ![0, 100] (x - 0) ^ 2 * ‖u (1 / 20) x‖ ^ 2 ≤
          Real.exp (2 * |(1 / 20 : ℝ)| * coneRate 2 diagS diagH ![0, 100])) := by
  refine ⟨fun h => by simpa using h 0, ?_⟩
  obtain ⟨u, hu⟩ := (OscInt.API.finiteRangeExistsUnique 2 diagS diagH (lp.single 2 0 1)).exists
  refine ⟨u, hu, fun ⟨hs, hle⟩ => ?_⟩
  have hsum := hs.sum_le_tsum {![0, 2]} (fun _ _ => by positivity)
  rw [Finset.sum_singleton, coneWeight_diag_site] at hsum
  rw [coneRate_diag_zero, mul_zero, Real.exp_zero] at hle
  have s := pow_le_pow_left₀ (by norm_num) (diag_lower u hu) 2
  nlinarith

/-- **Why `q_j = 0` needs `d = 2` to break CONE-W** (unconditional): in `d = 1` with `q = 0`, `w_0(z) = 0^z` is
the indicator of `z = 0` and `B_0 = 0`, so CONE-W's conclusion reads `|u(t, y)|² ≤ 1`, true by the PROVED FRG-N. -/
theorem weighted_q_zero_dim1 (S : Finset (Fin 1 → ℤ)) (h : (Fin 1 → ℤ) → ℂ) (hh : IsHermitianHopping 1 S h)
    (y : Fin 1 → ℤ) (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 S h (lp.single 2 y 1) u) (t : ℝ) :
    Summable (fun x : Fin 1 → ℤ => coneWeight 1 (fun _ => 0) (x - y) ^ 2 * ‖u t x‖ ^ 2) ∧
      ∑' x : Fin 1 → ℤ, coneWeight 1 (fun _ => 0) (x - y) ^ 2 * ‖u t x‖ ^ 2 ≤
        Real.exp (2 * |t| * coneRate 1 S h (fun _ => 0)) := by
  have hw : ∀ z : Fin 1 → ℤ, coneWeight 1 (fun _ => 0) z = if z = 0 then 1 else 0 := by
    intro z
    rw [coneWeight_one_dim]
    split_ifs with hz
    · rw [hz]
      simp
    · exact zero_zpow _ (fun h0 => hz (fin1_ext (by simpa using h0)))
  have hB : coneRate 1 S h (fun _ => 0) = 0 := by
    rw [coneRate, Finset.sum_eq_zero fun z _ => ?_, zero_div]
    rw [hw]
    split_ifs <;> simp
  have hs : HasSum (fun x : Fin 1 → ℤ => coneWeight 1 (fun _ => 0) (x - y) ^ 2 * ‖u t x‖ ^ 2) (‖u t y‖ ^ 2) := by
    convert hasSum_single y (fun x hx => ?_) using 1
    · rw [sub_self, hw]
      simp
    · rw [hw, ite_eq_right (sub_ne_zero.2 hx)]
      simp
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, hB, mul_zero, Real.exp_zero]
  have := norm_apply_le_one 1 S h hh y u hu t y
  nlinarith [norm_nonneg (u t y)]

/-- **Bite of the centre `x − y` in CONE-W** (`d = 1`, `S = {e, −e}`, `h = 1`, `q = 2`, datum `δ_e`, `t = 0`): the
weight centred at `0` instead of at `y = e` gives `w_2(e)² |u(0, e)|² = 4 > 1 = exp(0)`, while the draft's centred
sum is exactly `1` (`weighted_time_zero`). -/
theorem bite_weighted_centre : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 ![1] 1) u ∧
    ¬ (Summable (fun x : Fin 1 → ℤ => coneWeight 1 (fun _ => 2) x ^ 2 * ‖u 0 x‖ ^ 2) ∧
      ∑' x : Fin 1 → ℤ, coneWeight 1 (fun _ => 2) x ^ 2 * ‖u 0 x‖ ^ 2 ≤
        Real.exp (2 * |(0 : ℝ)| * coneRate 1 pmS pmH (fun _ => 2))) := by
  obtain ⟨u, hu⟩ := exists_pm ![1]
  refine ⟨u, hu, fun ⟨hs, hle⟩ => ?_⟩
  have hsum := hs.sum_le_tsum {![1]} (fun _ _ => by positivity)
  have e : coneWeight 1 (fun _ => 2) ![1] ^ 2 * ‖u 0 ![1]‖ ^ 2 = 4 := by
    rw [hu.1, single_apply_self, coneWeight_one_dim]
    norm_num
  rw [Finset.sum_singleton, e] at hsum
  rw [abs_zero, mul_zero, zero_mul, Real.exp_zero] at hle
  linarith

/-! ### The `d = 1` complex data with an onsite term (batches FRG and PRP) -/

/-- **`B_q = (√5/3) |q − q⁻¹|`** for `S = {e, −e, 0}`, `h(±e) = (1 ± 2i)/3`, `h(0) = 1/5`: the onsite term drops
out. -/
theorem coneRate_herm1 (q : ℝ) : coneRate 1 hermS1 hermH1 (fun _ => q) = Real.sqrt 5 / 3 * |q - q⁻¹| := by
  have hn1 : latticeUnit 1 0 ∉ ({-latticeUnit 1 0, 0} : Finset (Fin 1 → ℤ)) := by
    simp [e1_ne_neg, latticeUnit_ne_zero]
  have hn2 : -latticeUnit 1 0 ∉ ({0} : Finset (Fin 1 → ℤ)) := by simp [latticeUnit_ne_zero]
  rw [coneRate, hermS1, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, (coneWeight_pm q).1,
    (coneWeight_pm q).2, coneWeight_zero, hermH1_e, hermH1_neg_e, norm_hermH1_e, norm_hermH1_neg_e, inv_inv,
    abs_sub_comm q⁻¹ q]
  simp

/-- **`B′_q = |q − q⁻¹|`** for the same data as numerators `c(±e) = 5 ± 10i`, `c(0) = 3` over `D = 15`. -/
theorem coneGaussRate_herm1 (q : ℝ) : coneGaussRate 1 hermS1 herm1C 15 (fun _ => q) = |q - q⁻¹| := by
  have hn1 : latticeUnit 1 0 ∉ ({-latticeUnit 1 0, 0} : Finset (Fin 1 → ℤ)) := by
    simp [e1_ne_neg, latticeUnit_ne_zero]
  have hn2 : -latticeUnit 1 0 ∉ ({0} : Finset (Fin 1 → ℤ)) := by simp [latticeUnit_ne_zero]
  have c1 : herm1C (latticeUnit 1 0) = ⟨5, 10⟩ := by simp [herm1C]
  have c2 : herm1C (-latticeUnit 1 0) = ⟨5, -10⟩ := by simp [herm1C, e1_ne_neg.symm]
  rw [coneGaussRate, hermS1, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, (coneWeight_pm q).1,
    (coneWeight_pm q).2, coneWeight_zero, c1, c2, inv_inv, abs_sub_comm q⁻¹ q]
  norm_num

/-- **`B_q < B′_q` on the complex stencil** (`q = 2`): `B_2 = √5/2 < 3/2 = B′_2`. -/
theorem coneRate_lt_gaussRate_herm1 : coneRate 1 hermS1 hermH1 (fun _ => 2) = Real.sqrt 5 / 2 ∧
    coneGaussRate 1 hermS1 herm1C 15 (fun _ => 2) = 3 / 2 ∧
    coneRate 1 hermS1 hermH1 (fun _ => 2) < coneGaussRate 1 hermS1 herm1C 15 (fun _ => 2) := by
  rw [coneRate_herm1, coneGaussRate_herm1]
  have h := sqrt5_bounds
  refine ⟨by norm_num; ring, by norm_num, by norm_num; linarith [h.2]⟩

/-! ### Form B: consequences of CONE-W -/

/-- **CONE-W at `q ≡ 1`** (`w ≡ 1`, `B_q = 0`): `Σ_x |u(t, x)|² ≤ 1`, and the PROVED FRG-N gives `= 1`: the bound is
attained (every Hermitian datum, every `t`). -/
theorem weighted_one (hW : ConeWeightedStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hh : IsHermitianHopping d S h) (y : Fin d → ℤ) (u : ℝ → LatticeL2 d)
    (hu : IsFiniteRangeSolution d S h (lp.single 2 y 1) u) (t : ℝ) :
    ∑' x, ‖u t x‖ ^ 2 ≤ 1 ∧ ∑' x, ‖u t x‖ ^ 2 = 1 := by
  have h1 := (hW d S h hh (fun _ => 1) (fun _ => one_pos) y u hu t).2
  simp only [coneWeight_one, one_pow, one_mul, coneRate_one, mul_zero, Real.exp_zero] at h1
  exact ⟨h1, (hasSum_sq_one d S h hh y u hu t).tsum_eq⟩

/-- **CONE-W in its non-trivial regime** (`d = 1`, `S = {e, −e}`, `h = 1`, `q = 100`, `t = 1/50`): the weighted sum
lies in `(899/100, 546/10)`; the lower end from PROP-P, the upper end `exp(2|t| B_q) < e⁴` from CONE-W (true value
`I₀(4) ≈ 11.3`). -/
theorem weighted_pm (hW : ConeWeightedStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      899 / 100 < ∑' x : Fin 1 → ℤ, coneWeight 1 (fun _ => 100) (x - 0) ^ 2 * ‖u (1 / 50) x‖ ^ 2 ∧
      ∑' x : Fin 1 → ℤ, coneWeight 1 (fun _ => 100) (x - 0) ^ 2 * ‖u (1 / 50) x‖ ^ 2 < 546 / 10 := by
  obtain ⟨u, hu⟩ := exists_pm 0
  obtain ⟨hs, hle⟩ := hW 1 pmS pmH isHermitian_pm (fun _ => 100) (fun _ => by norm_num) 0 u hu (1 / 50)
  refine ⟨u, hu, pm_weighted_lower u hu hs, ?_⟩
  have he := exp_lt_pow_of_le (2 * |(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) 4 (by norm_num)
    (by rw [mul_assoc, pm_rate_fifty]; norm_num)
  norm_num at he
  linarith

/-- **CONE-T from CONE-W** (Chebyshev: `1 ≤ w²/Q²` on the event) and the PROVED FRG-N (the cap `1`). Written at the
brief's request (form B); it uses no lemma of CONE-W's route. -/
theorem tail_of_weighted (hW : ConeWeightedStatement) : ConeTailStatement := by
  intro d S h hh q hq y u hu t Q hQ
  obtain ⟨hs, hle⟩ := hW d S h hh q hq y u hu t
  have h1 := hasSum_sq_one d S h hh y u hu t
  have g0 : ∀ x, 0 ≤ (if Q ≤ coneWeight d q (x - y) then ‖u t x‖ ^ 2 else 0) := fun x => by
    split_ifs <;> positivity
  have g1 : ∀ x, (if Q ≤ coneWeight d q (x - y) then ‖u t x‖ ^ 2 else 0) ≤ ‖u t x‖ ^ 2 := fun x => by
    split_ifs
    · exact le_rfl
    · positivity
  have g2 : ∀ x, (if Q ≤ coneWeight d q (x - y) then ‖u t x‖ ^ 2 else 0) ≤
      coneWeight d q (x - y) ^ 2 * ‖u t x‖ ^ 2 / Q ^ 2 := fun x => by
    split_ifs with hx
    · rw [le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hQ.le hx 2
      nlinarith [sq_nonneg ‖u t x‖]
    · positivity
  have hsg := Summable.of_nonneg_of_le g0 g1 h1.summable
  refine ⟨hsg, le_min ?_ ?_⟩
  · exact (hsg.tsum_le_tsum g1 h1.summable).trans h1.tsum_eq.le
  · calc _ ≤ ∑' x, coneWeight d q (x - y) ^ 2 * ‖u t x‖ ^ 2 / Q ^ 2 := hsg.tsum_le_tsum g2 (hs.div_const _)
      _ = (∑' x, coneWeight d q (x - y) ^ 2 * ‖u t x‖ ^ 2) / Q ^ 2 := tsum_div_const
      _ ≤ _ := div_le_div_of_nonneg_right hle (by positivity)

/-- **CONE-W at `q⁻¹`** (`w_{q⁻¹}(x − y) = w_q(y − x)`, `B_{q⁻¹} = B_q`): the mirrored weight obeys the same bound.
So `w_q(y − x)` in place of `w_q(x − y)` is an equivalent statement (plant record W-g). -/
theorem weighted_mirror (hW : ConeWeightedStatement) (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (hh : IsHermitianHopping d S h) (q : Fin d → ℝ) (hq : ∀ j, 0 < q j) (y : Fin d → ℤ) (u : ℝ → LatticeL2 d)
    (hu : IsFiniteRangeSolution d S h (lp.single 2 y 1) u) (t : ℝ) :
    Summable (fun x : Fin d → ℤ => coneWeight d q (y - x) ^ 2 * ‖u t x‖ ^ 2) ∧
      ∑' x : Fin d → ℤ, coneWeight d q (y - x) ^ 2 * ‖u t x‖ ^ 2 ≤ Real.exp (2 * |t| * coneRate d S h q) := by
  have h1 := hW d S h hh (fun j => (q j)⁻¹) (fun j => inv_pos.2 (hq j)) y u hu t
  simp only [coneWeight_inv, neg_sub, coneRate_inv] at h1
  exact h1

/-- `exp(2s) = exp(s)²`. -/
theorem exp_two_mul_eq_sq (s : ℝ) : Real.exp (2 * s) = Real.exp s ^ 2 := by
  rw [← Real.exp_nat_mul]
  norm_num

/-- **CONE-A from CONE-W** (one term of the series) and the PROVED FRG-N (`|u(t, x)| ≤ ‖u(t)‖ = 1`). Written at the
brief's request (form B); it uses no lemma of CONE-W's route. -/
theorem amplitude_of_weighted (hW : ConeWeightedStatement) : ConeAmplitudeStatement := by
  intro d S h hh q hq y u hu t x
  obtain ⟨hs, hle⟩ := hW d S h hh q hq y u hu t
  refine le_min (norm_apply_le_one d S h hh y u hu t x) ?_
  have hw := coneWeight_pos d q hq (x - y)
  have h1 : (‖u t x‖ * coneWeight d q (x - y)) ^ 2 ≤ Real.exp (|t| * coneRate d S h q) ^ 2 := by
    rw [← exp_two_mul_eq_sq, ← mul_assoc, mul_pow, mul_comm]
    exact (hs.le_tsum x fun _ _ => by positivity).trans hle
  rw [le_div_iff₀ hw]
  exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le two_ne_zero).1 h1

/-- Lower ends at further times and sites, `y = 0` (exact numerators `A_1(e) = ±i` at `t = ±1/10`,
`A_4(3e) = −80 i` at `t = 1/20`, `A_4(3e) = −5400 i` at `t = 3/50`). -/
theorem pm_lower_misc (u : ℝ → LatticeL2 1) (hu : IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u) :
    2 / 25 ≤ ‖u (1 / 10) ![1]‖ ∧ 2 / 25 ≤ ‖u (-1 / 10) ![1]‖ ∧ 249 / 12000000 ≤ ‖u (1 / 20) ![3]‖ ∧
      9 / 250000 - 243 / 1171875000 ≤ ‖u (3 / 50) ![3]‖ := by
  have t1 : ((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ) = 1 / 10 := by norm_num
  have t2 : ((-1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ) = -1 / 10 := by norm_num
  have t3 : ((1 : ℤ) : ℝ) / ((20 : ℕ) : ℝ) = 1 / 20 := by norm_num
  have t4 : ((3 : ℤ) : ℝ) / ((50 : ℕ) : ℝ) = 3 / 50 := by norm_num
  have h1 := (gauss_lower 1 pmS pmH pmC 1 one_pos pmH_eq isHermitian_pm 0 u hu 1 10 (by norm_num) 1 ![1] ⟨0, 1⟩
    (by decide)).2
  have h2 := (gauss_lower 1 pmS pmH pmC 1 one_pos pmH_eq isHermitian_pm 0 u hu (-1) 10 (by norm_num) 1 ![1]
    ⟨0, -1⟩ (by decide)).2
  have h3 := (gauss_lower 1 pmS pmH pmC 1 one_pos pmH_eq isHermitian_pm 0 u hu 1 20 (by norm_num) 4 ![3]
    ⟨0, -80⟩ (by decide)).2
  have h4 := (gauss_lower 1 pmS pmH pmC 1 one_pos pmH_eq isHermitian_pm 0 u hu 3 50 (by norm_num) 4 ![3]
    ⟨0, -5400⟩ (by decide)).2
  rw [t1, hopMass_pm] at h1
  rw [t2, hopMass_pm] at h2
  rw [t3, hopMass_pm] at h3
  rw [t4, hopMass_pm] at h4
  simp only [hopRadius, Nat.factorial] at h1 h2 h3 h4
  norm_num [abs_of_pos, abs_of_neg] at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Bites of CONE-T -/

/-- **Bite of `0 < Q` in CONE-T** (`d = 1` complex data with onsite term, `q = 2`, `t = 1`): at `Q = 0` the event is
every site, so the series is `‖u(1)‖² = 1` (PROVED FRG-N), while the bound is `min 1 (exp(…)/0) = 0`. -/
theorem bite_tail_zero : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 0 1) u ∧
    ¬ (Summable (fun x : Fin 1 → ℤ => if (0 : ℝ) ≤ coneWeight 1 (fun _ => 2) (x - 0) then ‖u 1 x‖ ^ 2 else 0) ∧
      ∑' x : Fin 1 → ℤ, (if (0 : ℝ) ≤ coneWeight 1 (fun _ => 2) (x - 0) then ‖u 1 x‖ ^ 2 else 0) ≤
        min 1 (Real.exp (2 * |(1 : ℝ)| * coneRate 1 hermS1 hermH1 (fun _ => 2)) / 0 ^ 2)) := by
  obtain ⟨u, hu⟩ := (OscInt.API.finiteRangeExistsUnique 1 hermS1 hermH1 (lp.single 2 0 1)).exists
  refine ⟨u, hu, fun ⟨_, hle⟩ => ?_⟩
  have e : (fun x : Fin 1 → ℤ => if (0 : ℝ) ≤ coneWeight 1 (fun _ => 2) (x - 0) then ‖u 1 x‖ ^ 2 else 0) =
      fun x => ‖u 1 x‖ ^ 2 := funext fun x => ite_eq_left (coneWeight_pos 1 _ (fun _ => by norm_num) _).le
  rw [e, (hasSum_sq_one 1 hermS1 hermH1 isHermitian_herm1 0 u hu 1).tsum_eq] at hle
  norm_num at hle

/-- **Bite of `Q²` in CONE-T** (`pm` data, `q = 100`, `t = 1/50`, `Q = 10⁴`): `|u(t, 2e)|² ≥ 3.99 · 10⁻⁸ >
e⁴/10¹² > exp(2|t| B_q)/Q³`, so `Q³` in place of `Q²` fails. -/
theorem bite_tail_cube : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
    ¬ (Summable (fun x : Fin 1 → ℤ =>
        if (10000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 50) x‖ ^ 2 else 0) ∧
      ∑' x : Fin 1 → ℤ, (if (10000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 50) x‖ ^ 2 else 0) ≤
        min 1 (Real.exp (2 * |(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) / 10000 ^ 3)) := by
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun ⟨hs, hle⟩ => ?_⟩
  have hsum := hs.le_tsum ![2] (fun _ _ => by positivity)
  have hw : (10000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (![2] - 0) := by
    rw [sub_zero, coneWeight_one_dim]; norm_num
  rw [ite_eq_left hw] at hsum
  have s2 := pow_le_pow_left₀ (by norm_num) (pm_lower_fifty u hu).2.2 2
  have he := exp_lt_pow_of_le (2 * |(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) 4 (by norm_num)
    (by rw [mul_assoc, pm_rate_fifty]; norm_num)
  have key := (hsum.trans hle).trans (min_le_right _ _)
  rw [le_div_iff₀ (by norm_num)] at key
  norm_num at he s2 key
  nlinarith

/-- **Bite of the factor `2` in CONE-T's exponent** (`pm` data, `q = 100`, `t = 1/20`, `Q = 10⁶`):
`|u(t, 3e)|² ≥ (249/12000000)² > 4.3 · 10⁻¹⁰ > e⁵/10¹² > exp(|t| B_q)/Q²`. -/
theorem bite_tail_factor : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
    ¬ (Summable (fun x : Fin 1 → ℤ =>
        if (1000000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 20) x‖ ^ 2 else 0) ∧
      ∑' x : Fin 1 → ℤ, (if (1000000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 20) x‖ ^ 2 else 0) ≤
        min 1 (Real.exp (|(1 / 20 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) / 1000000 ^ 2)) := by
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun ⟨hs, hle⟩ => ?_⟩
  have hsum := hs.le_tsum ![3] (fun _ _ => by positivity)
  have hw : (1000000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (![3] - 0) := by
    rw [sub_zero, coneWeight_one_dim]; norm_num
  rw [ite_eq_left hw] at hsum
  have s3 := pow_le_pow_left₀ (by norm_num) (pm_lower_misc u hu).2.2.1 2
  have he := exp_lt_pow_of_le (|(1 / 20 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) 5 (by norm_num)
    (by rw [coneRate_pm_values.2.1]; norm_num [abs_of_pos])
  have key := (hsum.trans hle).trans (min_le_right _ _)
  rw [le_div_iff₀ (by norm_num)] at key
  norm_num at he s3 key
  nlinarith

/-- **Bite of the centre `x − y` in CONE-T** (`pm` data, datum `δ_e`, `q = 2`, `Q = 2`, `t = 0`): with the weight
centred at `0` the event contains `e`, and the series is `1 > 1/4 = min 1 (exp(0)/Q²)`. -/
theorem bite_tail_centre : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 ![1] 1) u ∧
    ¬ (Summable (fun x : Fin 1 → ℤ => if (2 : ℝ) ≤ coneWeight 1 (fun _ => 2) x then ‖u 0 x‖ ^ 2 else 0) ∧
      ∑' x : Fin 1 → ℤ, (if (2 : ℝ) ≤ coneWeight 1 (fun _ => 2) x then ‖u 0 x‖ ^ 2 else 0) ≤
        min 1 (Real.exp (2 * |(0 : ℝ)| * coneRate 1 pmS pmH (fun _ => 2)) / 2 ^ 2)) := by
  obtain ⟨u, hu⟩ := exists_pm ![1]
  refine ⟨u, hu, fun ⟨hs, hle⟩ => ?_⟩
  have hsum := hs.le_tsum ![1] (fun _ _ => by positivity)
  have e : (if (2 : ℝ) ≤ coneWeight 1 (fun _ => 2) ![1] then ‖u 0 ![1]‖ ^ 2 else 0) = 1 := by
    rw [ite_eq_left (by rw [coneWeight_one_dim]; norm_num), hu.1, single_apply_self]
    simp
  rw [e] at hsum
  have key := (hsum.trans hle).trans (min_le_right _ _)
  norm_num at key

/-- **Bite of `IsHermitianHopping` in CONE-T** (`d = 0`, `h(0) = −i`, `u(t) = e^t δ_0`, `Q = 1`, `t = 1`): the series
is `e² > 1 ≥ min 1 (…)`. -/
theorem bite_tail_hermitian (q : Fin 0 → ℝ) :
    ¬ (Summable (fun x : Fin 0 → ℤ => if (1 : ℝ) ≤ coneWeight 0 q (x - 0) then
          ‖(expSol (fun _ => -Complex.I) (lp.single 2 0 1) 1 : (Fin 0 → ℤ) → ℂ) x‖ ^ 2 else 0) ∧
      ∑' x : Fin 0 → ℤ, (if (1 : ℝ) ≤ coneWeight 0 q (x - 0) then
          ‖(expSol (fun _ => -Complex.I) (lp.single 2 0 1) 1 : (Fin 0 → ℤ) → ℂ) x‖ ^ 2 else 0) ≤
        min 1 (Real.exp (2 * |(1 : ℝ)| * coneRate 0 {0} (fun _ => -Complex.I) q) / 1 ^ 2)) := by
  rintro ⟨hs, hle⟩
  have hsum := hs.le_tsum 0 (fun _ _ => by positivity)
  rw [ite_eq_left (by rw [coneWeight_dim0]), norm_expSol_negI] at hsum
  have key := (hsum.trans hle).trans (min_le_left _ _)
  have := Real.add_one_le_exp 1
  nlinarith [Real.exp_pos 1]

/-- **Bite of `0 < q_j` in CONE-T** (diagonal stencil, `q = (0, 100)`, `Q = 10⁴`, `t = 1/20`): `B_q = 0` and
`(0, 2)` is in the event, `|u|² ≥ (73/30000)² > 10⁻⁸ = min 1 (exp(0)/Q²)`. -/
theorem bite_tail_pos : ∃ u : ℝ → LatticeL2 2, IsFiniteRangeSolution 2 diagS diagH (lp.single 2 0 1) u ∧
    ¬ (Summable (fun x : Fin 2 → ℤ =>
        if (10000 : ℝ) ≤ coneWeight 2 ![0, 100] (x - 0) then ‖u (1 / 20) x‖ ^ 2 else 0) ∧
      ∑' x : Fin 2 → ℤ, (if (10000 : ℝ) ≤ coneWeight 2 ![0, 100] (x - 0) then ‖u (1 / 20) x‖ ^ 2 else 0) ≤
        min 1 (Real.exp (2 * |(1 / 20 : ℝ)| * coneRate 2 diagS diagH ![0, 100]) / 10000 ^ 2)) := by
  obtain ⟨u, hu⟩ := (OscInt.API.finiteRangeExistsUnique 2 diagS diagH (lp.single 2 0 1)).exists
  refine ⟨u, hu, fun ⟨hs, hle⟩ => ?_⟩
  have hsum := hs.le_tsum ![0, 2] (fun _ _ => by positivity)
  rw [ite_eq_left (by rw [coneWeight_diag_site]; norm_num)] at hsum
  rw [coneRate_diag_zero, mul_zero, Real.exp_zero] at hle
  have s := pow_le_pow_left₀ (by norm_num) (diag_lower u hu) 2
  have key := (hsum.trans hle).trans (min_le_right _ _)
  norm_num at key s
  linarith

/-! ### Form B: consequences of CONE-T -/

/-- **CONE-T in its non-trivial regime** (`pm` data, `q = 100`, `t = 1/50`, `Q = 10⁴`, so the event is `x ≥ 2`):
the tail lies in `[(1/5000 − 1/9375000)², 546/10⁹)`, the lower end from PROP-P at `2e`, the upper end
`exp(2|t| B_q)/Q² < e⁴/10⁸` (the trivial bound is `1`). -/
theorem tail_pm (hT : ConeTailStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      (1 / 5000 - 1 / 9375000) ^ 2 ≤ ∑' x : Fin 1 → ℤ,
        (if (10000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 50) x‖ ^ 2 else 0) ∧
      ∑' x : Fin 1 → ℤ, (if (10000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 50) x‖ ^ 2 else 0) <
        546 / 1000000000 := by
  obtain ⟨u, hu⟩ := exists_pm 0
  obtain ⟨hs, hle⟩ := hT 1 pmS pmH isHermitian_pm (fun _ => 100) (fun _ => by norm_num) 0 u hu (1 / 50) 10000
    (by norm_num)
  refine ⟨u, hu, ?_, ?_⟩
  · have hsum := hs.le_tsum ![2] (fun _ _ => by positivity)
    rw [ite_eq_left (by rw [sub_zero, coneWeight_one_dim]; norm_num)] at hsum
    exact (pow_le_pow_left₀ (by norm_num) (pm_lower_fifty u hu).2.2 2).trans hsum
  · have he := exp_lt_pow_of_le (2 * |(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) 4 (by norm_num)
      (by rw [mul_assoc, pm_rate_fifty]; norm_num)
    have hR : Real.exp (2 * |(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) / 10000 ^ 2 < 546 / 1000000000 := by
      rw [div_lt_iff₀ (by norm_num)]
      norm_num at he ⊢
      linarith
    exact (hle.trans (min_le_right _ _)).trans_lt hR

/-- **CONE-T in the branch where the cap binds** (`pm` data, `q = 100`, `t = 1/50`, `Q = 1/2`, event `x ≥ 0`):
`exp(2|t| B_q)/Q² > 1`, so the bound is `1`, and the PROP-P lower end at `0` shows the tail is above `0.999`. -/
theorem tail_pm_cap (hT : ConeTailStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      1 < Real.exp (2 * |(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) / (1 / 2) ^ 2 ∧
      999 / 1000 ≤ ∑' x : Fin 1 → ℤ,
        (if (1 / 2 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 50) x‖ ^ 2 else 0) ∧
      ∑' x : Fin 1 → ℤ, (if (1 / 2 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 50) x‖ ^ 2 else 0) ≤
        1 := by
  obtain ⟨u, hu⟩ := exists_pm 0
  obtain ⟨hs, hle⟩ := hT 1 pmS pmH isHermitian_pm (fun _ => 100) (fun _ => by norm_num) 0 u hu (1 / 50) (1 / 2)
    (by norm_num)
  refine ⟨u, hu, ?_, ?_, hle.trans (min_le_left _ _)⟩
  · have := Real.one_le_exp (x := 2 * |(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100))
      (by rw [mul_assoc, pm_rate_fifty]; norm_num)
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  · have hsum := hs.le_tsum 0 (fun _ _ => by positivity)
    rw [ite_eq_left (by rw [sub_self, coneWeight_zero]; norm_num)] at hsum
    have s0 := pow_le_pow_left₀ (by norm_num) (pm_lower_fifty u hu).1 2
    norm_num at s0
    linarith

/-! ### Bites of CONE-A -/

/-- **Bite of `0 < q_j` in CONE-A** (`pm` data, `q = 0`, `t = 1/10`, `x = e`): `w_0(e) = 0` and Lean's `a/0 = 0` make
the bound `min 1 0 = 0`, while `|u(1/10, e)| ≥ 2/25` (PROP-P). -/
theorem bite_amp_pos : ¬ (∀ j, 0 < ((fun _ => 0) : Fin 1 → ℝ) j) ∧
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      ¬ ‖u (1 / 10) ![1]‖ ≤ min 1 (Real.exp (|(1 / 10 : ℝ)| * coneRate 1 pmS pmH (fun _ => 0)) /
        coneWeight 1 (fun _ => 0) (![1] - 0)) := by
  refine ⟨fun h => lt_irrefl _ (h 0), ?_⟩
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun hle => ?_⟩
  have hw : coneWeight 1 (fun _ => (0 : ℝ)) (![1] - 0) = 0 := by rw [sub_zero, coneWeight_one_dim]; norm_num
  rw [hw, div_zero, min_eq_right zero_le_one] at hle
  linarith [(pm_lower_misc u hu).1]

/-- **Bite of the power of `w` in CONE-A** (`pm` data, `q = 20`, `t = 1/10`, `x = e`): `w²` in place of `w` gives
`exp(399/200)/400 < e²/400 < 2/25 ≤ |u(1/10, e)|`. -/
theorem bite_amp_square : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
    ¬ ‖u (1 / 10) ![1]‖ ≤ min 1 (Real.exp (|(1 / 10 : ℝ)| * coneRate 1 pmS pmH (fun _ => 20)) /
      coneWeight 1 (fun _ => 20) (![1] - 0) ^ 2) := by
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun hle => ?_⟩
  have he := exp_lt_pow_of_le (|(1 / 10 : ℝ)| * coneRate 1 pmS pmH (fun _ => 20)) 2 (by norm_num)
    (by rw [coneRate_pm_values.2.2]; norm_num [abs_of_pos])
  have key := hle.trans (min_le_right _ _)
  rw [sub_zero, coneWeight_one_dim, le_div_iff₀ (by norm_num)] at key
  have l := (pm_lower_misc u hu).1
  norm_num at he key
  nlinarith

/-- **Bite of `|t|` in CONE-A** (`pm` data, `q = 20`, `t = −1/10`, `x = e`): `t` in place of `|t|` gives
`exp(−399/200)/20 < 1/90 < 2/25 ≤ |u(−1/10, e)|`. -/
theorem bite_amp_time : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
    ¬ ‖u (-1 / 10) ![1]‖ ≤ min 1 (Real.exp ((-1 / 10 : ℝ) * coneRate 1 pmS pmH (fun _ => 20)) /
      coneWeight 1 (fun _ => 20) (![1] - 0)) := by
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun hle => ?_⟩
  have hq := Real.quadratic_le_exp_of_nonneg (x := 399 / 200) (by norm_num)
  have hm : Real.exp ((-1 / 10 : ℝ) * coneRate 1 pmS pmH (fun _ => 20)) * Real.exp (399 / 200) = 1 := by
    rw [coneRate_pm_values.2.2, ← Real.exp_add]; norm_num
  have key := hle.trans (min_le_right _ _)
  rw [sub_zero, coneWeight_one_dim, le_div_iff₀ (by norm_num)] at key
  have h20 : (20 : ℝ) ^ ((![1] : Fin 1 → ℤ) 0) = 20 := by norm_num
  rw [h20] at key
  have l := (pm_lower_misc u hu).2.1
  have hp := Real.exp_pos ((-1 / 10 : ℝ) * coneRate 1 pmS pmH (fun _ => 20))
  norm_num at hq
  nlinarith

/-- **Bite of the constant `1` in CONE-A's exponent** (`pm` data, `q = 100`, `t = 3/50`, `x = 3e`): `exp(|t| B_q/2)`
in place of `exp(|t| B_q)` gives `exp(29997/10000)/10⁶ < e³/10⁶ < 3.57 · 10⁻⁵ ≤ |u(3/50, 3e)|`. -/
theorem bite_amp_half : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
    ¬ ‖u (3 / 50) ![3]‖ ≤ min 1 (Real.exp (|(3 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100) / 2) /
      coneWeight 1 (fun _ => 100) (![3] - 0)) := by
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun hle => ?_⟩
  have he := exp_lt_pow_of_le (|(3 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100) / 2) 3 (by norm_num)
    (by rw [coneRate_pm_values.2.1]; norm_num [abs_of_pos])
  have key := hle.trans (min_le_right _ _)
  rw [sub_zero, coneWeight_one_dim, le_div_iff₀ (by norm_num)] at key
  have l := (pm_lower_misc u hu).2.2.2
  norm_num at he key l
  nlinarith

/-- **Bite of `IsHermitianHopping` in CONE-A** (`d = 0`, `h(0) = −i`, `t = 1`): `|u(1, 0)| = e > 1 ≥ min 1 (…)`. -/
theorem bite_amp_hermitian (q : Fin 0 → ℝ) :
    ¬ ‖(expSol (fun _ => -Complex.I) (lp.single 2 0 1) 1 : (Fin 0 → ℤ) → ℂ) 0‖ ≤
      min 1 (Real.exp (|(1 : ℝ)| * coneRate 0 {0} (fun _ => -Complex.I) q) / coneWeight 0 q (0 - 0)) := by
  intro hle
  rw [norm_expSol_negI] at hle
  have key := hle.trans (min_le_left _ _)
  have := Real.add_one_le_exp 1
  linarith

/-- **Bite of the centre `x − y` in CONE-A** (`pm` data, datum `δ_e`, `q = 2`, `t = 0`, `x = e`): with the weight
centred at `0`, `1 = |u(0, e)| ≤ min 1 (1/2)` fails. -/
theorem bite_amp_centre : ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 ![1] 1) u ∧
    ¬ ‖u 0 ![1]‖ ≤
      min 1 (Real.exp (|(0 : ℝ)| * coneRate 1 pmS pmH (fun _ => 2)) / coneWeight 1 (fun _ => 2) ![1]) := by
  obtain ⟨u, hu⟩ := exists_pm ![1]
  refine ⟨u, hu, fun hle => ?_⟩
  rw [hu.1, single_apply_self, coneWeight_one_dim] at hle
  have key := hle.trans (min_le_right _ _)
  norm_num at key

/-! ### Form B: consequences of CONE-A -/

/-- **CONE-A in its non-trivial regime** (`pm` data, `q = 100`, `t = 1/50`, `x = 2e`):
`1/5000 − 1/9375000 ≤ |u(t, 2e)| < 739/10⁶` (CONE-A: `exp(|t| B_q)/10⁴ < e²/10⁴`; the trivial bound is `1`), and at
`x = 0` the cap binds (`exp(|t| B_q)/w(0) > 1`). -/
theorem amp_pm (hA : ConeAmplitudeStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      1 / 5000 - 1 / 9375000 ≤ ‖u (1 / 50) ![2]‖ ∧ ‖u (1 / 50) ![2]‖ < 739 / 1000000 ∧
      1 < Real.exp (|(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) / coneWeight 1 (fun _ => 100) (0 - 0) := by
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, (pm_lower_fifty u hu).2.2, ?_, ?_⟩
  · have h := (hA 1 pmS pmH isHermitian_pm (fun _ => 100) (fun _ => by norm_num) 0 u hu (1 / 50) ![2]).trans
      (min_le_right _ _)
    have he := exp_lt_pow_of_le (|(1 / 50 : ℝ)| * coneRate 1 pmS pmH (fun _ => 100)) 2 (by norm_num)
      (by rw [pm_rate_fifty]; norm_num)
    rw [sub_zero, coneWeight_one_dim, le_div_iff₀ (by norm_num)] at h
    norm_num at he h
    nlinarith
  · rw [sub_self, coneWeight_zero, div_one, pm_rate_fifty]
    have := Real.add_one_le_exp (9999 / 5000)
    linarith

/-- **CONE-A on the complex data with an onsite term** (`q = 4`, so `B_4 = (√5/3)(15/4)`, `t = 1/4`, `x = e`): the
bound `exp(5√5/16)/4 < 7/10` and the PROVED PROP-P (`1/200 ≤ |u|²`) are consistent. -/
theorem amp_herm1 (hA : ConeAmplitudeStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 0 1) u ∧
      1 / 200 ≤ ‖u (1 / 4) (latticeUnit 1 0)‖ ^ 2 ∧ ‖u (1 / 4) (latticeUnit 1 0)‖ < 7 / 10 := by
  obtain ⟨u, hu, -, -, h1, -⟩ := enclosure_herm1 OscInt.API.finiteRangeEnclosure
  refine ⟨u, hu, h1, ?_⟩
  have h := (hA 1 hermS1 hermH1 isHermitian_herm1 (fun _ => 4) (fun _ => by norm_num) 0 u hu (1 / 4)
    (latticeUnit 1 0)).trans (min_le_right _ _)
  rw [sub_zero, (coneWeight_pm 4).1, coneRate_herm1] at h
  have he := exp_lt_pow_of_le (|(1 / 4 : ℝ)| * (Real.sqrt 5 / 3 * |4 - 4⁻¹|)) 1 (by norm_num)
    (by norm_num [abs_of_pos]; nlinarith [sqrt5_bounds.2])
  norm_num at he
  rw [le_div_iff₀ (by norm_num)] at h
  linarith

/-! ### Bites of CONE-X (unconditional) -/

/-- **Bite of `x/2^j < n + 2` in CONE-X** (`x = 2`, `n = j = 0`, so `x/2^j = n + 2`): the tail's denominator
vanishes, Lean's `a/0 = 0` drops the tail, and `E_{0,0}(2) = 1 < e²`. -/
theorem bite_exp_hyp : (2 : ℝ) / 2 ^ 0 = ((0 : ℕ) : ℝ) + 2 ∧ coneExpMajorant 2 0 0 < Real.exp 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [coneExpMajorant_two_zero_zero]
  have := Real.add_one_le_exp 2
  linarith

/-- **Bite of `0 ≤ x` in CONE-X** (`x = −1`, `n = j = 0`, `x/2^j = −1 < 2`): `E_{0,0}(−1) = 1 − 2/3 = 1/3 < e⁻¹`. -/
theorem bite_exp_nonneg : (-1 : ℝ) / 2 ^ 0 < ((0 : ℕ) : ℝ) + 2 ∧ coneExpMajorant (-1) 0 0 = 1 / 3 ∧
    coneExpMajorant (-1) 0 0 < Real.exp (-1) := by
  have e : coneExpMajorant (-1) 0 0 = 1 / 3 := by
    simp [coneExpMajorant]
    norm_num
  refine ⟨by norm_num, e, ?_⟩
  rw [e]
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (-1)
  nlinarith

/-- **The parts of the majorant matter** (each formula is `E_{n,j}` with one part changed, at data satisfying
`0 ≤ x`, `x/2^j < n + 2`, and each value is below `exp x`): the tail term dropped (`x = 1`, `n = 1`, `j = 0`: `2`);
the tail's `n + 2` replaced by `n + 1` (`x = 1`, `n = j = 0`: `1`, Lean's `a/0 = 0`) or by `n + 3` (`x = 1/2`,
`n = j = 0`: `8/5 < 1 + 1/2 + 1/8`); `(n + 1)!` replaced by `(n + 2)!` (`x = 1`, `n = j = 0`: `2`);
`x₀ = x/2^j` replaced by `x/2^{j+1}` (`x = 1`, `n = j = 0`: `5/3`); the power `2^j` replaced by `1` (`x = 2`, `n = 0`,
`j = 1`: `3 < e²`, while `3² = 9 > e²`). -/
theorem bite_exp_parts :
    (1 : ℝ) + 1 < Real.exp 1 ∧
    (1 : ℝ) + 1 / (1 * (1 - 1 / 1)) < Real.exp 1 ∧
    (1 : ℝ) + (1 / 2) / (1 * (1 - (1 / 2) / 3)) < Real.exp (1 / 2) ∧
    (1 : ℝ) + 1 / (2 * (1 - 1 / 2)) < Real.exp 1 ∧
    (1 : ℝ) + (1 / 2) / (1 * (1 - (1 / 2) / 2)) < Real.exp 1 ∧
    (1 : ℝ) + (2 / 2) / (1 * (1 - (2 / 2) / 2)) < Real.exp 2 ∧
    Real.exp 2 < ((1 : ℝ) + (2 / 2) / (1 * (1 - (2 / 2) / 2))) ^ 2 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hh := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num at e1 ⊢; linarith
  · norm_num
  · norm_num at hh ⊢; linarith
  · norm_num at e1 ⊢; linarith
  · norm_num at e1 ⊢; linarith
  · rw [h2]; norm_num at e1 e2 ⊢; nlinarith
  · rw [h2]; norm_num at e1 e2 ⊢; nlinarith

/-! ### Form B: consequences of CONE-X -/

/-- **CONE-X at `x = 1`, `j = 0`**: `e ≤ E_{1,0}(1) = 11/4` and `e ≤ E_{4,0}(1) = 1631/600`; with Mathlib's
`e > 2.7182818283` the second is within `6 · 10⁻⁵` of `e` (the non-trivial regime). -/
theorem exp_one_le (hX : ConeExpStatement) :
    Real.exp 1 ≤ 11 / 4 ∧ Real.exp 1 ≤ 1631 / 600 ∧ 1631 / 600 - Real.exp 1 < 6 / 100000 := by
  have h1 := hX 1 1 0 zero_le_one (by norm_num)
  have h4 := hX 1 4 0 zero_le_one (by norm_num)
  rw [coneExpMajorant_one_one_zero] at h1
  rw [coneExpMajorant_one_four_zero] at h4
  have := Real.exp_one_gt_d9
  refine ⟨h1, h4, by norm_num at this ⊢; linarith⟩

/-- `E_{n,0}(x) = Σ_{k ≤ n} x^k/k! + x^{n+1}/((n+1)! (1 − x/(n+2)))`. -/
theorem coneExpMajorant_j_zero (x : ℝ) (n : ℕ) : coneExpMajorant x n 0 =
    ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) +
      x ^ (n + 1) / (((n + 1).factorial : ℝ) * (1 - x / ((n : ℝ) + 2))) := by
  simp [coneExpMajorant]

/-- **CONE-X at `j = 0` against the partial sums** (Mathlib's `Real.sum_le_exp_of_nonneg`): for `0 ≤ x < n + 2`,
`Σ_{k ≤ n+1} x^k/k! ≤ exp x ≤ E_{n,0}(x)`, so `exp x − Σ_{k ≤ n} x^k/k!` lies between the first omitted term
`x^{n+1}/(n+1)!` and the geometric tail `x^{n+1}/((n+1)! (1 − x/(n+2)))`. -/
theorem exp_partial_sum (hX : ConeExpStatement) (x : ℝ) (n : ℕ) (hx : 0 ≤ x) (hxn : x < (n : ℝ) + 2) :
    x ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) ∧
      Real.exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) ≤
        x ^ (n + 1) / (((n + 1).factorial : ℝ) * (1 - x / ((n : ℝ) + 2))) := by
  have h1 := Real.sum_le_exp_of_nonneg hx (n + 2)
  rw [Finset.sum_range_succ] at h1
  have h2 := hX x n 0 hx (by simpa using hxn)
  rw [coneExpMajorant_j_zero] at h2
  exact ⟨by linarith, by linarith⟩

/-- **CONE-X with `j > 0`** (`x = 10`, `n = 3`, `j = 2`, `x₀ = 5/2`, beyond a checker's `x₀ ≤ 1`):
`e¹⁰ ≤ E_{3,2}(10) < 24300`, consistent with Mathlib's `e¹⁰ > 2.7182818283¹⁰ > 22026`. -/
theorem exp_ten (hX : ConeExpStatement) : Real.exp 10 ≤ coneExpMajorant 10 3 2 ∧ coneExpMajorant 10 3 2 < 24300 ∧
    22026 < Real.exp 10 := by
  have h := hX 10 3 2 (by norm_num) (by norm_num)
  have hv : coneExpMajorant 10 3 2 < 24300 := by
    simp [coneExpMajorant, Finset.sum_range_succ, Nat.factorial]
    norm_num
  have e1 := Real.exp_one_gt_d9
  have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨h, hv, ?_⟩
  rw [h10]
  calc (22026 : ℝ) < 2.7182818283 ^ 10 := by norm_num
    _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) e1.le 10

/-- **`E_{n,j}` is nondecreasing on `[0, (n + 2) 2^j)`** (a fact about the definition; it is not the majorant
bound `exp ≤ E`). -/
theorem coneExpMajorant_mono {a b : ℝ} (n j : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b / 2 ^ j < (n : ℝ) + 2) :
    coneExpMajorant a n j ≤ coneExpMajorant b n j := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have ha0 : 0 ≤ a / 2 ^ j := div_nonneg ha h2.le
  have hab0 : a / 2 ^ j ≤ b / 2 ^ j := div_le_div_of_nonneg_right hab h2.le
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdb : 0 < 1 - b / 2 ^ j / ((n : ℝ) + 2) := by rw [sub_pos, div_lt_one hn]; exact hb
  have hda : 1 - b / 2 ^ j / ((n : ℝ) + 2) ≤ 1 - a / 2 ^ j / ((n : ℝ) + 2) :=
    sub_le_sub_left (div_le_div_of_nonneg_right hab0 hn.le) 1
  have hf : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hda' := lt_of_lt_of_le hdb hda
  unfold coneExpMajorant
  refine pow_le_pow_left₀ (add_nonneg (Finset.sum_nonneg fun k _ => by positivity)
    (div_nonneg (pow_nonneg ha0 _) (mul_pos hf hda').le)) (add_le_add ?_ ?_) _
  · exact Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ ha0 hab0 k) (by positivity)
  · exact div_le_div₀ (pow_nonneg (ha0.trans hab0) _) (pow_le_pow_left₀ ha0 hab0 _) (mul_pos hf hdb)
      (mul_le_mul_of_nonneg_left hda hf.le)

/-- `B′_q = 0` for zero numerators, for `D = 0`, and in `d = 0`. -/
theorem coneGaussRate_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ)
    (q : Fin d → ℝ) (S0 : Finset (Fin 0 → ℤ)) (c0 : (Fin 0 → ℤ) → GaussianInt) (q0 : Fin 0 → ℝ) :
    coneGaussRate d S (fun _ => 0) D q = 0 ∧ coneGaussRate d S c 0 q = 0 ∧ coneGaussRate 0 S0 c0 D q0 = 0 := by
  refine ⟨by simp [coneGaussRate], by simp [coneGaussRate], by simp [coneGaussRate, coneWeight_dim0]⟩

/-! ### Bites of CONE-E -/

/-- **Bite of the hypothesis on `j` in CONE-E** (`pm` data as `c = 1`, `D = 1`, `q = 2`, so `B′_q = 3/2`; `t = 2`,
`n = j = 0`): `2|t| B′_q = 6 ≥ 2` violates the hypothesis, and there `E_{0,0}(|t| B′_q) = E_{0,0}(3) = −5`: the
amplitude bound is negative at every site. -/
theorem bite_hopTail_j :
    ¬ (2 * |(2 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 2) / 2 ^ 0 < ((0 : ℕ) : ℝ) + 2) ∧
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      ∀ x : Fin 1 → ℤ, ¬ ‖u 2 x‖ ≤ min 1 (coneExpMajorant (|(2 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 2)) 0 0 /
        coneWeight 1 (fun _ => 2) (x - 0)) := by
  have hB : coneGaussRate 1 pmS pmC 1 (fun _ => 2) = 3 / 2 := by rw [coneGaussRate_pm]; norm_num
  refine ⟨by rw [hB]; norm_num, ?_⟩
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun x hle => ?_⟩
  have hE : coneExpMajorant (|(2 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 2)) 0 0 = -5 := by
    rw [hB, show |(2 : ℝ)| * (3 / 2) = 3 by norm_num, coneExpMajorant_three_zero_zero]
  rw [hE] at hle
  have hw := coneWeight_pos 1 (fun _ => (2 : ℝ)) (fun _ => by norm_num) (x - 0)
  have hneg : -5 / coneWeight 1 (fun _ => 2) (x - 0) < 0 := div_neg_of_neg_of_pos (by norm_num) hw
  linarith [norm_nonneg (u 2 x), hle.trans (min_le_right _ _)]

/-- **Bite of `h = c/D` on `S` in CONE-E** (`h = 1` on `{e, −e}` with numerators `c = 0`, `D = 1`, so `B′_q = 0`;
`q = 20`, `t = 1/10`, `n = j = 0`, `x = e`): the bound is `min 1 (E(0)/20) = 1/20 < 2/25 ≤ |u(1/10, e)|`. -/
theorem bite_hopTail_numerators :
    ¬ (∀ z ∈ pmS, pmH z = GaussianInt.toComplex ((fun _ => 0 : (Fin 1 → ℤ) → GaussianInt) z) / ((1 : ℕ) : ℂ)) ∧
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      ¬ ‖u (1 / 10) ![1]‖ ≤ min 1 (coneExpMajorant (|(1 / 10 : ℝ)| *
        coneGaussRate 1 pmS (fun _ => 0) 1 (fun _ => 20)) 0 0 / coneWeight 1 (fun _ => 20) (![1] - 0)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h (latticeUnit 1 0) (by simp [pmS])
    simp [pmH] at this
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun hle => ?_⟩
  rw [(coneGaussRate_zero 1 pmS pmC 1 (fun _ => 20) {0} (fun _ => 0) (fun _ => 0)).1, mul_zero,
    coneExpMajorant_zero, sub_zero, coneWeight_one_dim] at hle
  have key := hle.trans (min_le_right _ _)
  have l := (pm_lower_misc u hu).1
  norm_num at key
  linarith

/-- **Bite of `IsHermitianHopping` in CONE-E** (`d = 0`, `S = {0}`, `c(0) = −i`, `D = 1`, `t = 1`): `h = c/D` holds,
`B′_q = 0`, and `|u(1, 0)| = e > 1 = min 1 (E(0)/1)`. -/
theorem bite_hopTail_hermitian (q : Fin 0 → ℝ) :
    (∀ z ∈ ({0} : Finset (Fin 0 → ℤ)), (fun _ => -Complex.I : (Fin 0 → ℤ) → ℂ) z =
      GaussianInt.toComplex ((fun _ => ⟨0, -1⟩ : (Fin 0 → ℤ) → GaussianInt) z) / ((1 : ℕ) : ℂ)) ∧
    ¬ IsHermitianHopping 0 {0} (fun _ => -Complex.I) ∧
    ¬ ‖(expSol (fun _ => -Complex.I) (lp.single 2 0 1) 1 : (Fin 0 → ℤ) → ℂ) 0‖ ≤
      min 1 (coneExpMajorant (|(1 : ℝ)| * coneGaussRate 0 {0} (fun _ => ⟨0, -1⟩) 1 q) 0 0 /
        coneWeight 0 q (0 - 0)) := by
  refine ⟨fun z _ => by simp [GaussianInt.toComplex_def'], not_hermitian_onsite, fun hle => ?_⟩
  rw [(coneGaussRate_zero 0 ∅ (fun _ => 0) 1 q {0} (fun _ => ⟨0, -1⟩) q).2.2, mul_zero, coneExpMajorant_zero,
    coneWeight_dim0, norm_expSol_negI] at hle
  have key := hle.trans (min_le_left _ _)
  have := Real.add_one_le_exp 1
  linarith

/-- **Bite of `0 < q_j` in CONE-E** (`pm` data as `c = 1`, `D = 1`, `q = 0`, `t = 1/10`, `n = j = 0`, `x = e`): the
hypothesis on `j` holds (`B′_0 = 0`), and `w_0(e) = 0` makes the bound `min 1 0 = 0 < 2/25 ≤ |u(1/10, e)|`. -/
theorem bite_hopTail_pos :
    (2 * |(1 / 10 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 0) / 2 ^ 0 < ((0 : ℕ) : ℝ) + 2) ∧
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      ¬ ‖u (1 / 10) ![1]‖ ≤ min 1 (coneExpMajorant (|(1 / 10 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 0)) 0 0 /
        coneWeight 1 (fun _ => 0) (![1] - 0)) := by
  refine ⟨by rw [coneGaussRate_pm]; norm_num, ?_⟩
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun hle => ?_⟩
  have hw : coneWeight 1 (fun _ => (0 : ℝ)) (![1] - 0) = 0 := by rw [sub_zero, coneWeight_one_dim]; norm_num
  rw [hw, div_zero, min_eq_right zero_le_one] at hle
  linarith [(pm_lower_misc u hu).1]

/-- **Bite of the factor `2` in CONE-E's tail argument** (`pm` data as `c = 1`, `D = 1`, `q = 100`, `t = 1/20`,
`n = 1`, `j = 2`, `Q = 10⁶`; the hypothesis `2|t| B′/4 = 9999/4000 < 3` holds): `E_{1,2}(|t| B′) < 166`, and
`|u(t, 3e)|² ≥ (249/12000000)² > 166/10¹²`. -/
theorem bite_hopTail_factor :
    (2 * |(1 / 20 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 100) / 2 ^ 2 < ((1 : ℕ) : ℝ) + 2) ∧
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      ¬ (Summable (fun x : Fin 1 → ℤ =>
          if (1000000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 20) x‖ ^ 2 else 0) ∧
        ∑' x : Fin 1 → ℤ, (if (1000000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 20) x‖ ^ 2 else 0) ≤
          min 1 (coneExpMajorant (|(1 / 20 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 100)) 1 2 / 1000000 ^ 2)) := by
  refine ⟨by rw [coneGaussRate_pm]; norm_num [abs_of_pos], ?_⟩
  obtain ⟨u, hu⟩ := exists_pm 0
  refine ⟨u, hu, fun ⟨hs, hle⟩ => ?_⟩
  have hsum := hs.le_tsum ![3] (fun _ _ => by positivity)
  rw [ite_eq_left (by rw [sub_zero, coneWeight_one_dim]; norm_num)] at hsum
  have s3 := pow_le_pow_left₀ (by norm_num) (pm_lower_misc u hu).2.2.1 2
  have hE : coneExpMajorant (|(1 / 20 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 100)) 1 2 < 166 := by
    rw [coneGaussRate_pm, show |(1 / 20 : ℝ)| * |100 - 100⁻¹| = 9999 / 2000 by norm_num [abs_of_pos]]
    simp [coneExpMajorant, Finset.sum_range_succ, Nat.factorial]
    norm_num
  have key := (hsum.trans hle).trans (min_le_right _ _)
  rw [le_div_iff₀ (by norm_num)] at key
  norm_num at s3 key
  nlinarith

/-- **`0 < D` does not bite in CONE-E** (unconditional): at `D = 0`, Lean's `a/0 = 0` forces `h = 0` on `S` and
`B′_q = 0`; the unique solution is the constant `δ_y` (the PROVED FRG-E), and both conclusions hold with
`E_{n,j}(0) = 1`, for every `d`, `S`, `c`, `q`, `y`, `t`, `n`, `j` (no hypothesis on `j` needed). So CONE-E with the
hypothesis `0 < D` deleted is equivalent to the draft (plant record E-d). -/
theorem hopTail_D_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt)
    (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / ((0 : ℕ) : ℂ)) (q : Fin d → ℝ) (hq : ∀ j, 0 < q j)
    (y : Fin d → ℤ) (t : ℝ) (n j : ℕ) :
    (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
      ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
        (∀ Q : ℝ, 0 < Q →
          Summable (fun x : Fin d → ℤ => if Q ≤ coneWeight d q (x - y) then ‖u t x‖ ^ 2 else 0) ∧
            ∑' x : Fin d → ℤ, (if Q ≤ coneWeight d q (x - y) then ‖u t x‖ ^ 2 else 0) ≤
              min 1 (coneExpMajorant (2 * |t| * coneGaussRate d S c 0 q) n j / Q ^ 2)) ∧
        ∀ x : Fin d → ℤ,
          ‖u t x‖ ≤ min 1 (coneExpMajorant (|t| * coneGaussRate d S c 0 q) n j / coneWeight d q (x - y)) := by
  have hz : ∀ z ∈ S, h z = 0 := fun z hz => by rw [hc z hz, Nat.cast_zero, div_zero]
  refine ⟨OscInt.API.finiteRangeExistsUnique d S h _, fun u hu => ?_⟩
  have hconst : u = fun _ => lp.single 2 y 1 :=
    (OscInt.API.finiteRangeExistsUnique d S h _).unique hu (const_solution d S h hz _)
  subst hconst
  rw [(coneGaussRate_zero d S c 0 q ∅ (fun _ => 0) (fun _ => 0)).2.1, mul_zero, mul_zero, coneExpMajorant_zero]
  refine ⟨fun Q hQ => ?_, fun x => ?_⟩
  · have hs : HasSum (fun x : Fin d → ℤ =>
        if Q ≤ coneWeight d q (x - y) then ‖(lp.single 2 y 1 : LatticeL2 d) x‖ ^ 2 else 0)
        (if Q ≤ 1 then 1 else 0) := by
      convert hasSum_single y (fun x hx => ?_) using 1
      · rw [sub_self, coneWeight_zero, single_apply_self]
        simp
      · simp only [single_apply_ne d hx, norm_zero]
        simp
    refine ⟨hs.summable, ?_⟩
    rw [hs.tsum_eq]
    split_ifs with h1
    · exact le_min le_rfl (by rw [le_div_iff₀ (by positivity)]; nlinarith)
    · exact le_min zero_le_one (by positivity)
  · by_cases hx : x = y
    · subst hx
      rw [single_apply_self, sub_self, coneWeight_zero]
      simp
    · rw [single_apply_ne d hx, norm_zero]
      exact le_min zero_le_one (div_nonneg zero_le_one (coneWeight_pos d q hq _).le)

/-! ### Form B: consequences of CONE-E -/

/-- **CONE-E and the PROVED HOP-E on one solution** (`d = 1` complex data `c/15` with onsite term, datum `δ_0`,
`q = 4` so `B′_4 = 15/4`, `t = 1/4`, `n = 2`, `j = 0`, `x = e`): the unique solution of CONE-E's first clause is the
one HOP-E encloses, and `√5/12 − 121/800 ≤ |u(1/4, e)| ≤ E_{2,0}(15/16)/4 < 65/100`. -/
theorem hopTail_hopEntry (hE : HopTailStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 0 1) u ∧
      (∀ v : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (lp.single 2 0 1) v → v = u) ∧
      Real.sqrt 5 / 12 - 121 / 800 ≤ ‖u (1 / 4) (latticeUnit 1 0)‖ ∧
      ‖u (1 / 4) (latticeUnit 1 0)‖ ≤
        coneExpMajorant (|(1 / 4 : ℝ)| * coneGaussRate 1 hermS1 herm1C 15 (fun _ => 4)) 2 0 / 4 ∧
      coneExpMajorant (|(1 / 4 : ℝ)| * coneGaussRate 1 hermS1 herm1C 15 (fun _ => 4)) 2 0 / 4 < 65 / 100 := by
  obtain ⟨⟨u, hu, huniq⟩, hall⟩ := hE 1 hermS1 hermH1 herm1C 15 (by norm_num) herm1_eq_c isHermitian_herm1
    (fun _ => 4) (fun _ => by norm_num) 0 (1 / 4) 2 0 (by rw [coneGaussRate_herm1]; norm_num [abs_of_pos])
  obtain ⟨-, hall'⟩ := OscInt.API.hopEntry 1 hermS1 hermH1 herm1C 15 (by norm_num) herm1_eq_c isHermitian_herm1 1 4
    (by norm_num) 0 1 (latticeUnit 1 0)
  have hw := hall' u hu
  dsimp only at hw
  rw [hopEntry_centre_herm1, hopEntry_radius_herm1] at hw
  have ht : ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
  rw [ht] at hw
  obtain ⟨-, -, h3, -, -, -⟩ := hw
  rw [herm1_centre.2.2] at h3
  have ha := ((hall u hu).2 (latticeUnit 1 0)).trans (min_le_right _ _)
  rw [sub_zero, (coneWeight_pm 4).1] at ha
  refine ⟨u, hu, huniq, h3, ha, ?_⟩
  rw [coneGaussRate_herm1, show |(1 / 4 : ℝ)| * |4 - 4⁻¹| = 15 / 16 by norm_num [abs_of_pos]]
  simp [coneExpMajorant, Finset.sum_range_succ, Nat.factorial]
  norm_num

/-- **CONE-E in its non-trivial regime, both clauses** (`pm` data as `c = 1`, `D = 1`, `q = 100`, `t = 1/50`, `n = 1`,
`j = 2`): the amplitude at `2e`, `1/5000 − 1/9375000 ≤ |u(t, 2e)| ≤ E_{1,2}(9999/5000)/10⁴ < 742/10⁶`
(`E_{1,2}(9999/5000) ≈ 7.41` against `e^{9999/5000} ≈ 7.39`), and the tail beyond `Q = 10⁴` (the sites `x ≥ 2`),
`(1/5000 − 1/9375000)² ≤ Σ ≤ E_{1,2}(9999/2500)/10⁸ < 572/10⁹` (`E_{1,2}(9999/2500) ≈ 57.2` against `e⁴ ≈ 54.6`); the
trivial bound is `1`, and the lower ends are PROP-P's. -/
theorem hopTail_pm (hE : HopTailStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      1 / 5000 - 1 / 9375000 ≤ ‖u (1 / 50) ![2]‖ ∧ ‖u (1 / 50) ![2]‖ < 742 / 1000000 ∧
      (1 / 5000 - 1 / 9375000) ^ 2 ≤ ∑' x : Fin 1 → ℤ,
        (if (10000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 50) x‖ ^ 2 else 0) ∧
      ∑' x : Fin 1 → ℤ, (if (10000 : ℝ) ≤ coneWeight 1 (fun _ => 100) (x - 0) then ‖u (1 / 50) x‖ ^ 2 else 0) <
        572 / 1000000000 := by
  obtain ⟨u, hu⟩ := exists_pm 0
  obtain ⟨-, hall⟩ := hE 1 pmS pmH pmC 1 one_pos pmH_eq isHermitian_pm (fun _ => 100) (fun _ => by norm_num) 0
    (1 / 50) 1 2 (by rw [coneGaussRate_pm]; norm_num [abs_of_pos])
  obtain ⟨htail, hamp⟩ := hall u hu
  have ha := (hamp ![2]).trans (min_le_right _ _)
  have hE' : coneExpMajorant (|(1 / 50 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 100)) 1 2 < 742 / 100 := by
    rw [coneGaussRate_pm, show |(1 / 50 : ℝ)| * |100 - 100⁻¹| = 9999 / 5000 by norm_num [abs_of_pos]]
    simp [coneExpMajorant, Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hE2 : coneExpMajorant (2 * |(1 / 50 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 100)) 1 2 < 572 / 10 := by
    rw [coneGaussRate_pm, show 2 * |(1 / 50 : ℝ)| * |100 - 100⁻¹| = 9999 / 2500 by norm_num [abs_of_pos]]
    simp [coneExpMajorant, Finset.sum_range_succ, Nat.factorial]
    norm_num
  obtain ⟨hs, hle⟩ := htail 10000 (by norm_num)
  refine ⟨u, hu, (pm_lower_fifty u hu).2.2, ?_, ?_, ?_⟩
  · rw [sub_zero, coneWeight_one_dim, le_div_iff₀ (by norm_num)] at ha
    norm_num at ha
    linarith
  · have hsum := hs.le_tsum ![2] (fun _ _ => by positivity)
    rw [ite_eq_left (by rw [sub_zero, coneWeight_one_dim]; norm_num)] at hsum
    exact (pow_le_pow_left₀ (by norm_num) (pm_lower_fifty u hu).2.2 2).trans hsum
  · have hR : coneExpMajorant (2 * |(1 / 50 : ℝ)| * coneGaussRate 1 pmS pmC 1 (fun _ => 100)) 1 2 / 10000 ^ 2 <
        572 / 1000000000 := by
      rw [div_lt_iff₀ (by norm_num)]
      linarith
    exact (hle.trans (min_le_right _ _)).trans_lt hR

end OscInt.API.FiniteRangeConeSanity
