/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangePropagation
import OscInt.Front.FiniteRangeSanity
import OscInt.Front.FiniteRangeFinal

/-! # Sanity theorems through the batch-PRP statement constants

As for batch FRG (lessons 33, 38, 44, 47): every theorem about a draft statement of
`OscInt/Statements/FiniteRangePropagation.lean` takes that statement constant as its hypothesis, discharges its
hypotheses on closed data and concludes its conclusion there. No theorem here proves, or uses a proof of, PROP-P,
PROP-S, PROP-U, PROP-R or HOP-E. The proved batch-FRG theorems (`OscInt.API.finiteRangeExistsUnique`,
`finiteRangeTaylor`) supply solutions and are used as data. Planted copies: `plants/` of this batch.

Data:
* `d = 1`, Hermitian (batch FRG): `S = {e, −e, 0}`, `h(e) = (1 + 2i)/3`, `h(−e) = (1 − 2i)/3`, `h(0) = 1/5`, as
  `c/D` with `D = 15`, `c(e) = 5 + 10i`, `c(−e) = 5 − 10i`, `c(0) = 3` (`M' = 11/5`); the same with `h(0)` set to `0`
  (for PROP-U).
* `d = 1`, `S = {e, −e}`, `h = 1` (for PROP-S): `R_N(0) = {|x| ≤ N}`.
* `d = 1`, one-directional complex hop `S = {e}`, `c(e) = 1 + 2i`, `D = 3` (for PROP-R: not Hermitian).
* `d = 0`, `S = {0}`: the explicit solutions `t ↦ exp(i h(0) t) • f` (`expSol`), for every `h`.
* Bites: `h(0) = −i` (Hermitian), `b D = 0` (`0 < D`, `0 < b`), the constant curve and a curve with the wrong datum
  (the solution notion), `h = 1` with `c = 0` (`h = c/D` on `S`).
-/

namespace OscInt.API.FiniteRangePropagationSanity

open OscInt.Statements OscInt.API.LatticeGroupSanity OscInt.API.FiniteRangeSanity

/-- `δ_y(y) = 1`. -/
theorem siteDelta_self (d : ℕ) (y : Fin d → ℤ) : siteDelta d y y = 1 := ite_eq_left rfl

/-- `δ_y(x) = 0` for `x ≠ y`. -/
theorem siteDelta_of_ne (d : ℕ) {y x : Fin d → ℤ} (h : x ≠ y) : siteDelta d y x = 0 := ite_eq_right h

/-- **Bridge**: `siteDelta d y` is the coordinate function of the `ℓ²` unit vector `lp.single 2 y 1`. -/
theorem siteDelta_eq_single (d : ℕ) (y : Fin d → ℤ) :
    siteDelta d y = fun x => (lp.single 2 y 1 : LatticeL2 d) x := by
  funext x
  rw [lp.single_apply, Pi.single_apply, siteDelta]

/-- `siteDelta d 0` is the coordinate function of `δ₀` of batch LS. -/
theorem siteDelta_zero_eq (d : ℕ) : siteDelta d 0 = fun x => (delta0 d : (Fin d → ℤ) → ℂ) x := by
  funext x
  rw [delta0_apply, siteDelta]

/-- `‖δ_y‖ = 1` in `ℓ²(ℤ^d)`. -/
theorem norm_single_one (d : ℕ) (y : Fin d → ℤ) : ‖(lp.single 2 y 1 : LatticeL2 d)‖ = 1 := by
  rw [lp.norm_single (by norm_num)]
  exact norm_one

/-- **Bridge**: `hopTaylor` of the datum is, term by term, the Taylor sum of FRG-T. -/
theorem hopTaylor_eq_sum (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (f : LatticeL2 d) (t : ℝ) (N : ℕ)
    (x : Fin d → ℤ) : hopTaylor d S h (fun y => f y) t N x = ∑ k ∈ Finset.range (N + 1),
      (Complex.I * t) ^ k / (k.factorial : ℂ) * (hopApply d S h)^[k] (fun y => f y) x := rfl

/-- `p_0 = g`. -/
theorem hopTaylor_order_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (t : ℝ) (x : Fin d → ℤ) :
    hopTaylor d S h g t 0 x = g x := by
  simp [hopTaylor]

/-- `p_N = g` at `t = 0` (`0⁰ = 1`), every `N`. -/
theorem hopTaylor_time_zero (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (N : ℕ) (x : Fin d → ℤ) :
    hopTaylor d S h g 0 N x = g x := by
  rw [hopTaylor, Finset.sum_range_succ']
  simp

/-- `p_{N+1} = p_N + (it)^{N+1}/(N+1)! H^{N+1} g`. -/
theorem hopTaylor_succ (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (t : ℝ) (N : ℕ)
    (x : Fin d → ℤ) : hopTaylor d S h g t (N + 1) x = hopTaylor d S h g t N x +
      (Complex.I * t) ^ (N + 1) / ((N + 1).factorial : ℂ) * (hopApply d S h)^[N + 1] g x := by
  rw [hopTaylor, hopTaylor, Finset.sum_range_succ]

/-- `p_1 = g + i t H g`. -/
theorem hopTaylor_order_one (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (t : ℝ) (x : Fin d → ℤ) :
    hopTaylor d S h g t 1 x = g x + Complex.I * t * hopApply d S h g x := by
  rw [hopTaylor_succ, hopTaylor_order_zero]
  simp

/-- `S = ∅`: `p_N = g` at every time and order. -/
theorem hopTaylor_empty (d : ℕ) (h g : (Fin d → ℤ) → ℂ) (t : ℝ) (N : ℕ) (x : Fin d → ℤ) :
    hopTaylor d ∅ h g t N x = g x := by
  induction N with
  | zero => exact hopTaylor_order_zero d ∅ h g t x
  | succ N ih =>
    rw [hopTaylor_succ, ih, Function.iterate_succ_apply']
    simp [hopApply]

/-- `d = 0`, `S = {0}`: `H g = h(0) g`. -/
theorem hopApply_dim0 (h g : (Fin 0 → ℤ) → ℂ) (x : Fin 0 → ℤ) : hopApply 0 {0} h g x = h 0 * g x := by
  rw [hopApply, Finset.sum_singleton, sub_zero]

/-- `d = 0`, `S = {0}`: `p_1 = (1 + i t h(0)) g`. -/
theorem hopTaylor_dim0_one (h g : (Fin 0 → ℤ) → ℂ) (t : ℝ) (x : Fin 0 → ℤ) :
    hopTaylor 0 {0} h g t 1 x = g x + Complex.I * t * (h 0 * g x) := by
  rw [hopTaylor_order_one, hopApply_dim0]

/-- `r_N = 0` at `t = 0`. -/
theorem hopRadius_time_zero (M : ℝ) (N : ℕ) : hopRadius M 0 N = 0 := by
  simp [hopRadius]

/-- `r_N = 0` for the mass `0`. -/
theorem hopRadius_mass_zero (t : ℝ) (N : ℕ) : hopRadius 0 t N = 0 := by
  simp [hopRadius]

/-- `r_0 = |t| M`. -/
theorem hopRadius_order_zero (M t : ℝ) : hopRadius M t 0 = |t| * M := by
  simp [hopRadius]

/-- `r_N ≥ 0` for `M ≥ 0`. -/
theorem hopRadius_nonneg {M : ℝ} (hM : 0 ≤ M) (t : ℝ) (N : ℕ) : 0 ≤ hopRadius M t N := by
  unfold hopRadius
  positivity

/-- `R_N(y) ∋ y`. -/
theorem mem_hopReach_self (d : ℕ) (S : Finset (Fin d → ℤ)) (y : Fin d → ℤ) (N : ℕ) : y ∈ hopReach d S y N := by
  induction N with
  | zero => exact Finset.mem_singleton_self y
  | succ N ih => exact Finset.mem_union_left _ ih

/-- `S = ∅`: `R_N(y) = {y}`. -/
theorem hopReach_empty (d : ℕ) (y : Fin d → ℤ) (N : ℕ) : hopReach d ∅ y N = {y} := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [hopReach, ih, Finset.image₂_empty_right, Finset.union_empty]

/-- Two points of `ℤ¹` agree when their coordinates agree. -/
theorem fin1_ext {x y : Fin 1 → ℤ} (h : x 0 = y 0) : x = y :=
  funext fun i => by rw [Subsingleton.elim i 0]; exact h

/-- The nearest-neighbour offsets `{e, −e}` of `ℤ¹`. -/
def pmS : Finset (Fin 1 → ℤ) := {latticeUnit 1 0, -latticeUnit 1 0}

/-- `d = 1`, `S = {e, −e}`: `R_N(0) = {x : |x| ≤ N}`. -/
theorem mem_hopReach_pmS (N : ℕ) (x : Fin 1 → ℤ) : x ∈ hopReach 1 pmS 0 N ↔ |x 0| ≤ N := by
  induction N generalizing x with
  | zero =>
    simp only [hopReach, Finset.mem_singleton, Nat.cast_zero, abs_nonpos_iff]
    exact ⟨fun h => by rw [h]; rfl, fun h => fin1_ext h⟩
  | succ N ih =>
    simp only [hopReach, Finset.mem_union, Finset.mem_image₂, pmS, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨a, ha, z, rfl | rfl, rfl⟩)
      · have := abs_le.mp ((ih x).1 h)
        rw [abs_le]
        push_cast
        omega
      · have := abs_le.mp ((ih a).1 ha)
        rw [abs_le]
        simp only [Pi.add_apply, latticeUnit_self]
        push_cast
        omega
      · have := abs_le.mp ((ih a).1 ha)
        rw [abs_le]
        simp only [Pi.add_apply, Pi.neg_apply, latticeUnit_self]
        push_cast
        omega
    · intro h
      have h' := abs_le.mp h
      push_cast at h'
      by_cases hN : |x 0| ≤ N
      · exact Or.inl ((ih x).2 hN)
      · right
        rw [abs_le, not_and_or, not_le, not_le] at hN
        rcases hN with hN | hN
        · refine ⟨x + latticeUnit 1 0, (ih _).2 ?_, -latticeUnit 1 0, Or.inr rfl, by simp⟩
          rw [abs_le]
          simp only [Pi.add_apply, latticeUnit_self]
          omega
        · refine ⟨x - latticeUnit 1 0, (ih _).2 ?_, latticeUnit 1 0, Or.inl rfl, sub_add_cancel _ _⟩
          rw [abs_le]
          simp only [Pi.sub_apply, latticeUnit_self]
          omega

/-- **Translation**: `H` commutes with shifts, `H (g(· − y)) = (H g)(· − y)`. -/
theorem hopApply_shift (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (y x : Fin d → ℤ) :
    hopApply d S h (fun x => g (x - y)) x = hopApply d S h g (x - y) := by
  simp only [hopApply, sub_right_comm]

/-- **Translation** of `H^k`. -/
theorem hopApply_iterate_shift (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ) (y : Fin d → ℤ) (k : ℕ) :
    (hopApply d S h)^[k] (fun x => g (x - y)) = fun x => (hopApply d S h)^[k] g (x - y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext (hopApply_shift d S h _ y)

/-- **Translation** of the Taylor polynomial of a unit datum: `p_N^{(y)}(x) = p_N^{(0)}(x − y)`. -/
theorem hopTaylor_shift (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (y : Fin d → ℤ) (t : ℝ) (N : ℕ)
    (x : Fin d → ℤ) : hopTaylor d S h (siteDelta d y) t N x = hopTaylor d S h (siteDelta d 0) t N (x - y) := by
  have e : siteDelta d y = fun x => siteDelta d 0 (x - y) := funext fun x => by simp [siteDelta, sub_eq_zero]
  simp only [hopTaylor, e, hopApply_iterate_shift]

/-- **Translation** of the reachable set: `x ∈ R_N(0) → x + y ∈ R_N(y)`. -/
theorem mem_hopReach_shift (d : ℕ) (S : Finset (Fin d → ℤ)) (y : Fin d → ℤ) (N : ℕ) (x : Fin d → ℤ)
    (hx : x ∈ hopReach d S 0 N) : x + y ∈ hopReach d S y N := by
  induction N generalizing x with
  | zero =>
    rw [hopReach, Finset.mem_singleton] at hx ⊢
    rw [hx, zero_add]
  | succ N ih =>
    simp only [hopReach, Finset.mem_union, Finset.mem_image₂] at hx ⊢
    rcases hx with hx | ⟨a, ha, z, hz, rfl⟩
    · exact Or.inl (ih x hx)
    · exact Or.inr ⟨a + y, ih a ha, z, hz, by abel⟩

/-- The one-directional complex hop `S = {e}` (not Hermitian). -/
def oneS : Finset (Fin 1 → ℤ) := {latticeUnit 1 0}

/-- Its numerator `c(e) = 1 + 2i` (constant). -/
def oneC (_ : Fin 1 → ℤ) : GaussianInt := ⟨1, 2⟩

/-- Its hopping `h = c/3 = (1 + 2i)/3`. -/
noncomputable def oneH (_ : Fin 1 → ℤ) : ℂ := (1 + 2 * Complex.I) / 3

/-- `h = c/D` on `S` for the one-directional hop, `D = 3`. -/
theorem oneH_eq (z : Fin 1 → ℤ) (_ : z ∈ oneS) : oneH z = GaussianInt.toComplex (oneC z) / ((3 : ℕ) : ℂ) := by
  simp [oneH, oneC, GaussianInt.toComplex_def']

/-- `W_0 = δ_0`. -/
theorem gaussWalk_one_zero (x : Fin 1 → ℤ) : gaussWalk 1 oneS oneC 0 0 x = if x = 0 then 1 else 0 := rfl

/-- `W_1 = c(e) δ_e` (one hop forward, none backward). -/
theorem gaussWalk_one_one (x : Fin 1 → ℤ) :
    gaussWalk 1 oneS oneC 0 1 x = if x = latticeUnit 1 0 then ⟨1, 2⟩ else 0 := by
  simp [gaussWalk, oneS, oneC, sub_eq_zero]

/-- `W_1(e) = 1 + 2i`, `W_1(−e) = 0`. -/
theorem gaussWalk_one_values :
    gaussWalk 1 oneS oneC 0 1 (latticeUnit 1 0) = ⟨1, 2⟩ ∧ gaussWalk 1 oneS oneC 0 1 (-latticeUnit 1 0) = 0 := by
  constructor <;> decide

/-- `A_0 = δ_0` (`D = 3`, `a = 1`, `b = 2`). -/
theorem gaussTaylorNum_one_zero (x : Fin 1 → ℤ) :
    gaussTaylorNum 1 oneS oneC 3 1 2 0 0 x = if x = 0 then 1 else 0 := rfl

/-- `A_1 = 6 δ_0 + i W_1`: `A_1(0) = 6`, `A_1(e) = −2 + i`, `A_1(−e) = 0`. -/
theorem gaussTaylorNum_one_values :
    gaussTaylorNum 1 oneS oneC 3 1 2 0 1 0 = 6 ∧
      gaussTaylorNum 1 oneS oneC 3 1 2 0 1 (latticeUnit 1 0) = ⟨-2, 1⟩ ∧
      gaussTaylorNum 1 oneS oneC 3 1 2 0 1 (-latticeUnit 1 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `A_2(e) = −24 + 12i`, `A_2(2e) = 3 − 4i`. -/
theorem gaussTaylorNum_one_two :
    gaussTaylorNum 1 oneS oneC 3 1 2 0 2 (latticeUnit 1 0) = ⟨-24, 12⟩ ∧
      gaussTaylorNum 1 oneS oneC 3 1 2 0 2 ![2] = ⟨3, -4⟩ := by
  constructor <;> decide

/-- **`M ≤ M'`** whenever `h = c/D` on `S`, `D > 0` (`|c| ≤ |Re c| + |Im c|`). -/
theorem hopMass_le_gaussMass (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (c : (Fin d → ℤ) → GaussianInt) (D : ℕ)
    (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) : hopMass d S h ≤ gaussMass d S c D := by
  rw [hopMass, gaussMass, Finset.sum_div]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [hc z hz, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D)
  have h1 := Complex.norm_le_abs_re_add_abs_im (GaussianInt.toComplex (c z))
  rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at h1
  push_cast
  exact h1

/-- The numerators of the `d = 1` Hermitian data, `D = 15`: `c(e) = 5 + 10i`, `c(−e) = 5 − 10i`, `c(0) = 3`. -/
def herm1C (z : Fin 1 → ℤ) : GaussianInt :=
  if z = latticeUnit 1 0 then ⟨5, 10⟩ else if z = -latticeUnit 1 0 then ⟨5, -10⟩ else if z = 0 then ⟨3, 0⟩ else 0

/-- `h = c/15` on `S` for the `d = 1` Hermitian data. -/
theorem herm1_eq_c : ∀ z ∈ hermS1, hermH1 z = GaussianInt.toComplex (herm1C z) / ((15 : ℕ) : ℂ) := by
  intro z hz
  simp only [hermS1, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · rw [hermH1_e]
    simp [herm1C, GaussianInt.toComplex_def']
    ring
  · rw [hermH1_neg_e]
    simp [herm1C, e1_ne_neg.symm, GaussianInt.toComplex_def']
    ring
  · rw [hermH1_zero]
    simp [herm1C, latticeUnit_ne_zero.symm, neg_e1_ne_zero.symm, GaussianInt.toComplex_def']
    norm_num

/-- `M' = 33/15 = 11/5` for the `d = 1` Hermitian data. -/
theorem gaussMass_herm1 : gaussMass 1 hermS1 herm1C 15 = 11 / 5 := by
  have h : (∑ z ∈ hermS1, (|(herm1C z).re| + |(herm1C z).im|)) = 33 := by decide
  rw [gaussMass, ← Int.cast_sum, h]
  norm_num

/-- **`M' ≥ M` on an example**: `M = 2√5/3 + 1/5 < 17/10 < 11/5 = M'` (strict). -/
theorem hopMass_lt_gaussMass_herm1 : hopMass 1 hermS1 hermH1 < gaussMass 1 hermS1 herm1C 15 := by
  rw [gaussMass_herm1]
  linarith [hopMass_herm1_lt]

/-- `S = ∅`: `M' = 0`. -/
theorem gaussMass_empty (d : ℕ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ) : gaussMass d ∅ c D = 0 := by
  simp [gaussMass]

/-- The one-site curve `t ↦ exp(i h(0) t) • f` (`d = 0`). -/
noncomputable def expSol (h : (Fin 0 → ℤ) → ℂ) (f : LatticeL2 0) (t : ℝ) : LatticeL2 0 :=
  Complex.exp (Complex.I * h 0 * t) • f

/-- **The explicit one-site solutions**: `expSol h f` solves `u′ = i H u`, `u(0) = f` for `d = 0`, `S = {0}`, every
`h` (Hermitian or not). -/
theorem expSol_solution (h : (Fin 0 → ℤ) → ℂ) (f : LatticeL2 0) :
    IsFiniteRangeSolution 0 {0} h f (expSol h f) := by
  refine ⟨by simp [expSol], fun t => ⟨(Complex.exp (Complex.I * h 0 * t) * (Complex.I * h 0)) • f, ?_, fun x => ?_⟩⟩
  · have h1 : HasDerivAt (fun s : ℝ => Complex.I * h 0 * (s : ℂ)) (Complex.I * h 0) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * h 0)
    exact h1.cexp.smul_const f
  · simp only [hopApply, Finset.sum_singleton, sub_zero, expSol, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- `expSol h f` at a site. -/
theorem expSol_apply (h : (Fin 0 → ℤ) → ℂ) (f : LatticeL2 0) (t : ℝ) (x : Fin 0 → ℤ) :
    (expSol h f t : (Fin 0 → ℤ) → ℂ) x = Complex.exp (Complex.I * h 0 * t) * f x := by
  simp [expSol, lp.coeFn_smul]

/-- `δ₀(x) = 1` at the one site of `ℤ⁰`. -/
theorem delta0_dim0 (x : Fin 0 → ℤ) : (delta0 0 : (Fin 0 → ℤ) → ℂ) x = 1 := by
  rw [delta0_apply, ite_eq_left (Subsingleton.elim _ _)]

/-- `sin 1 > 5/6`. -/
theorem sin_one_gt : 5 / 6 < Real.sin 1 := by
  have := Real.sin_gt_sub_cube (x := 1) one_pos
  norm_num at this
  linarith

/-- `cos 1 < 5/9` (at the pin). -/
theorem cos_one_lt : Real.cos 1 ≤ 5 / 9 := Real.cos_one_le

/-- `exp(i c t)` for real `c`, `t`: real part `cos(c t)`. -/
theorem exp_I_re (c t : ℝ) : (Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))).re = Real.cos (c * t) := by
  rw [show Complex.I * (c : ℂ) * (t : ℂ) = ((c * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- `exp(i c t)` for real `c`, `t`: imaginary part `sin(c t)`. -/
theorem exp_I_im (c t : ℝ) : (Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))).im = Real.sin (c * t) := by
  rw [show Complex.I * (c : ℂ) * (t : ℂ) = ((c * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

/-- `|exp(i c t)| = 1` for real `c`, `t`. -/
theorem norm_exp_I (c t : ℝ) : ‖Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (c : ℂ) * (t : ℂ) = ((c * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The difference of two one-site curves with datum `δ₀`. -/
theorem norm_expSol_sub (c c' : ℂ) (t s : ℝ) :
    ‖expSol (fun _ => c) (delta0 0) t - expSol (fun _ => c') (delta0 0) s‖ =
      ‖Complex.exp (Complex.I * c * t) - Complex.exp (Complex.I * c' * s)‖ := by
  rw [expSol, expSol, ← sub_smul, norm_smul, norm_delta0, mul_one]

/-- `|e^{i} − 1| ≥ sin 1 > 1/2`. -/
theorem norm_exp_I_sub_one : 1 / 2 < ‖Complex.exp Complex.I - 1‖ := by
  have h := Complex.abs_im_le_norm (Complex.exp Complex.I - 1)
  have e : (Complex.exp Complex.I - 1).im = Real.sin 1 := by simp [Complex.exp_im]
  rw [e, abs_of_pos (by linarith [sin_one_gt])] at h
  linarith [sin_one_gt]

/-- The unit datum at its source: `δ_y(y) = 1` in `ℓ²`. -/
theorem single_apply_self (d : ℕ) (y : Fin d → ℤ) : (lp.single 2 y 1 : LatticeL2 d) y = 1 := by
  rw [lp.single_apply, Pi.single_eq_same]

/-- The unit datum off its source: `δ_y(x) = 0` for `x ≠ y`. -/
theorem single_apply_ne (d : ℕ) {y x : Fin d → ℤ} (h : x ≠ y) : (lp.single 2 y 1 : LatticeL2 d) x = 0 := by
  rw [lp.single_apply, Pi.single_eq_of_ne h]

/-- `d = 0`, `S = {0}`, `c = 1`, `D = 1`: `M' = 1`. -/
theorem gaussMass_dim0_one : gaussMass 0 {0} (fun _ => 1) 1 = 1 := by
  simp [gaussMass]

/-- The one-directional hop at `t = 1/2`, `N = 1`, `x = e`: `p_1(e) = (i/2)(1 + 2i)/3 = (−2 + i)/6`. -/
theorem taylor_one_e_val : hopTaylor 1 oneS oneH (siteDelta 1 0) (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) 1
    (latticeUnit 1 0) = (-2 + Complex.I) / 6 := by
  rw [hopTaylor_order_one, siteDelta_of_ne _ latticeUnit_ne_zero, hopApply, oneS, Finset.sum_singleton, sub_self,
    siteDelta_self, oneH]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Bite of `IsHermitianHopping`** (the caps of PROP-P, PROP-S and HOP-E): `d = 0`, `S = {0}`, `h(0) = −i = c/D`
with `c = −i`, `D = 1`, is not Hermitian; `u(t) = e^t δ₀` is a solution; `|u(1, 0)| = e`, so `|u(1, 0)| ≤ min ‖δ₀‖ X`
fails for every `X`. -/
theorem bite_hermitian_cap :
    ¬ IsHermitianHopping 0 {0} (fun _ => -Complex.I) ∧
      (∀ z ∈ ({0} : Finset (Fin 0 → ℤ)),
        (fun _ => -Complex.I) z = GaussianInt.toComplex (⟨0, -1⟩ : GaussianInt) / ((1 : ℕ) : ℂ)) ∧
      IsFiniteRangeSolution 0 {0} (fun _ => -Complex.I) (delta0 0) (expSol (fun _ => -Complex.I) (delta0 0)) ∧
      ∀ X : ℝ, ¬ ‖(expSol (fun _ => -Complex.I) (delta0 0) 1 : (Fin 0 → ℤ) → ℂ) 0‖ ≤ min ‖delta0 0‖ X := by
  refine ⟨not_hermitian_onsite, fun z _ => by simp [GaussianInt.toComplex_def'], expSol_solution _ _,
    fun X hX => ?_⟩
  rw [expSol_apply, delta0_dim0, mul_one, Complex.norm_exp, norm_delta0] at hX
  have e : (Complex.I * -Complex.I * ((1 : ℝ) : ℂ)).re = 1 := by simp
  rw [e] at hX
  linarith [min_le_left 1 X, Real.add_one_lt_exp (one_ne_zero (α := ℝ))]

/-- **Bite of `IsHermitianHopping`** (the first bound of PROP-U): with `h(0) = −i` and the Hermitian `g = 0`
(solution `δ₀`), `‖u(2) − v(0)‖ = e² − 1 > 2 = 2‖δ₀‖`. -/
theorem bite_hermitian_lipschitz :
    IsFiniteRangeSolution 0 {0} (fun _ => 0) (delta0 0) (fun _ => delta0 0) ∧
      ¬ ‖expSol (fun _ => -Complex.I) (delta0 0) 2 - delta0 0‖ ≤ 2 * ‖delta0 0‖ := by
  refine ⟨const_solution 0 {0} _ (fun _ _ => rfl) _, fun hX => ?_⟩
  have e0 : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have e : expSol (fun _ => -Complex.I) (delta0 0) 2 - delta0 0 = ((Real.exp 2 - 1 : ℝ) : ℂ) • delta0 0 := by
    simp only [expSol]
    rw [e0, one_mul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, Complex.ofReal_exp]
  rw [e, norm_smul, norm_delta0, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [Real.add_one_lt_exp (two_ne_zero (α := ℝ))])] at hX
  linarith [Real.add_one_lt_exp (two_ne_zero (α := ℝ))]

/-- **Bite of `0 < D` and `0 < b`** (PROP-R): if `b D = 0` the recurrence's denominator `(b D)^1 1!` vanishes, and at
`S = ∅` (where `h = c/D` on `S` holds vacuously) `p_1(0) = 1 ≠ 0 = A_1(0)/0`. -/
theorem bite_denominator (h : (Fin 0 → ℤ) → ℂ) (c : (Fin 0 → ℤ) → GaussianInt) (D b : ℕ) (hbD : b * D = 0)
    (a : ℤ) : hopTaylor 0 ∅ h (siteDelta 0 0) ((a : ℝ) / (b : ℝ)) 1 0 ≠
      GaussianInt.toComplex (gaussTaylorNum 0 ∅ c D a b 0 1 0) /
        (((b * D : ℕ) : ℂ) ^ 1 * ((1 : ℕ).factorial : ℂ)) := by
  rw [hopTaylor_empty, siteDelta_self, hbD]
  simp

/-- **Bite of the solution notion** (PROP-P, HOP-E): at `d = 0`, `S = {0}`, `h = 1` the constant curve `δ₀` is not a
solution, and it violates the imaginary-part enclosure at `t = 1`, `N = 1` (`p_1 = 1 + i`, `r_1 = 1/2`). -/
theorem bite_solution_const :
    ¬ IsFiniteRangeSolution 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (delta0 0) (fun _ => delta0 0) ∧
      ¬ |((delta0 0 : (Fin 0 → ℤ) → ℂ) 0).im -
          (hopTaylor 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (fun y => (delta0 0 : (Fin 0 → ℤ) → ℂ) y) 1 1 0).im| ≤
        hopRadius (hopMass 0 {0} (fun _ => ((1 : ℝ) : ℂ))) 1 1 * ‖delta0 0‖ := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨w, hw, hwx⟩ := h 0
    have h0 : w = 0 := (hasDerivAt_const (0 : ℝ) (delta0 0)).unique hw |>.symm
    have hx := hwx 0
    rw [h0, hopApply_dim0, delta0_dim0] at hx
    have := congrArg Complex.im hx
    simp at this
  · rw [hopTaylor_dim0_one, delta0_dim0, norm_delta0]
    simp [hopRadius, hopMass]
    norm_num

/-- **Bite of the solution notion, the datum** (PROP-P): `expSol 1 δ₀` satisfies the derivative clause but not
`u(0) = 0`; with the datum `f = 0` the cap `|u(0, 0)| ≤ min ‖f‖ X` fails. -/
theorem bite_solution_datum :
    (∀ t : ℝ, ∃ w : LatticeL2 0, HasDerivAt (expSol (fun _ => ((1 : ℝ) : ℂ)) (delta0 0)) w t ∧
      ∀ x : Fin 0 → ℤ,
        w x = Complex.I *
          hopApply 0 {0} (fun _ => ((1 : ℝ) : ℂ)) (fun y => expSol (fun _ => ((1 : ℝ) : ℂ)) (delta0 0) t y) x) ∧
      ¬ IsFiniteRangeSolution 0 {0} (fun _ => ((1 : ℝ) : ℂ)) 0 (expSol (fun _ => ((1 : ℝ) : ℂ)) (delta0 0)) ∧
      ∀ X : ℝ,
        ¬ ‖(expSol (fun _ => ((1 : ℝ) : ℂ)) (delta0 0) 0 : (Fin 0 → ℤ) → ℂ) 0‖ ≤ min ‖(0 : LatticeL2 0)‖ X := by
  have hv : ‖(expSol (fun _ => ((1 : ℝ) : ℂ)) (delta0 0) 0 : (Fin 0 → ℤ) → ℂ) 0‖ = 1 := by
    rw [expSol_apply, delta0_dim0]
    simp
  refine ⟨(expSol_solution _ _).2, fun ⟨h0, _⟩ => ?_, fun X hX => ?_⟩
  · have h1 : (expSol (fun _ => ((1 : ℝ) : ℂ)) (delta0 0) 0 : (Fin 0 → ℤ) → ℂ) 0 = 0 := by rw [h0]; rfl
    rw [h1, norm_zero] at hv
    norm_num at hv
  · rw [hv, norm_zero] at hX
    linarith [min_le_left (0 : ℝ) X]

/-- **Bite of `h = c/D` on `S`** (PROP-R): `d = 0`, `S = {0}`, `h = 1`, `c = 0`, `D = 1`, `t = 1/1`: the hypothesis
fails, and `p_1(0) = 1 + i ≠ 1 = A_1(0)/(1·1!)`. -/
theorem bite_numerators :
    ¬ (∀ z ∈ ({0} : Finset (Fin 0 → ℤ)),
        (fun _ => (1 : ℂ)) z = GaussianInt.toComplex ((fun _ => (0 : GaussianInt)) z) / ((1 : ℕ) : ℂ)) ∧
      hopTaylor 0 {0} (fun _ => 1) (siteDelta 0 0) (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) 1 0 ≠
        GaussianInt.toComplex (gaussTaylorNum 0 {0} (fun _ => 0) 1 1 1 0 1 0) /
          (((1 * 1 : ℕ) : ℂ) ^ 1 * ((1 : ℕ).factorial : ℂ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 0 (Finset.mem_singleton_self _)
    simp at this
  · rw [show gaussTaylorNum 0 {0} (fun _ => 0) 1 1 1 0 1 0 = 1 by decide, hopTaylor_dim0_one, siteDelta_self] at h
    have := congrArg Complex.im h
    simp at this

/-- The Taylor polynomial at the `d = 1` Hermitian data, `δ₀`, `t = 1/4`, `N = 1`, `x = e`: `p = (i/4) h(e)`. -/
theorem taylor_herm1_e : hopTaylor 1 hermS1 hermH1 (fun y => (delta0 1 : (Fin 1 → ℤ) → ℂ) y) (1 / 4) 1
    (latticeUnit 1 0) = Complex.I / 4 * ((1 + 2 * Complex.I) / 3) := by
  rw [hopTaylor_order_one, hopApply_delta0, delta0_apply, ite_eq_right latticeUnit_ne_zero, ite_eq_left e1_mem_hermS1,
    hermH1_e]
  push_cast
  ring

/-- `Re p = −1/6`, `Im p = 1/12`, `|p| = √5/12` for `p = (i/4)(1 + 2i)/3`. -/
theorem herm1_centre :
    (Complex.I / 4 * ((1 + 2 * Complex.I) / 3)).re = -1 / 6 ∧
      (Complex.I / 4 * ((1 + 2 * Complex.I) / 3)).im = 1 / 12 ∧
      ‖Complex.I / 4 * ((1 + 2 * Complex.I) / 3)‖ = Real.sqrt 5 / 12 := by
  refine ⟨by simp [Complex.mul_re]; norm_num, by simp [Complex.mul_im]; norm_num, ?_⟩
  rw [norm_mul, norm_hermH1_e, norm_div, Complex.norm_I, Complex.norm_ofNat]
  ring

/-- `0 ≤ r_1 < 1/10` for the `d = 1` Hermitian data at `t = 1/4` (`(M/4)²/2`, `M < 17/10`). -/
theorem radius_herm1 : 0 ≤ hopRadius (hopMass 1 hermS1 hermH1) (1 / 4) 1 ∧
    hopRadius (hopMass 1 hermS1 hermH1) (1 / 4) 1 < 1 / 10 := by
  have h1 := hopMass_herm1_lt
  have h0 := hopMass_herm1_pos
  refine ⟨hopRadius_nonneg h0.le _ _, ?_⟩
  simp only [hopRadius, Nat.factorial]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num
  nlinarith

/-- `11/5 < √5 < 9/4`. -/
theorem sqrt5_bounds : 11 / 5 < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- **PROP-P with the proved FRG-E** at the `d = 1` Hermitian data, datum `δ₀`, `t = 1/4`, `N = 1`, `x = e`: the
rectangle `|Re u + 1/6| ≤ 1/10`, `|Im u − 1/12| ≤ 1/10` (so `Re u < 0`), and the probability
`1/200 ≤ |u|² ≤ 1/10` (all below the trivial bound `|u| ≤ 1`). -/
theorem enclosure_herm1 (hP : FiniteRangeEnclosureStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧
      |(u (1 / 4) (latticeUnit 1 0)).re + 1 / 6| ≤ 1 / 10 ∧ |(u (1 / 4) (latticeUnit 1 0)).im - 1 / 12| ≤ 1 / 10 ∧
      1 / 200 ≤ ‖u (1 / 4) (latticeUnit 1 0)‖ ^ 2 ∧ ‖u (1 / 4) (latticeUnit 1 0)‖ ^ 2 ≤ 1 / 10 := by
  obtain ⟨u, hu⟩ := exists_herm1 OscInt.API.finiteRangeExistsUnique
  refine ⟨u, hu, ?_⟩
  obtain ⟨h1, h2, -, h4, h5, -⟩ := hP 1 hermS1 hermH1 isHermitian_herm1 (delta0 1) u hu (1 / 4) 1 (latticeUnit 1 0)
  rw [taylor_herm1_e, norm_delta0, mul_one] at h1 h2 h4 h5
  obtain ⟨hre, him, hn⟩ := herm1_centre
  rw [hre] at h1
  rw [him] at h2
  rw [hn] at h4 h5
  obtain ⟨r0, r1⟩ := radius_herm1
  obtain ⟨s1, s2⟩ := sqrt5_bounds
  have hw0 := norm_nonneg (u (1 / 4) (latticeUnit 1 0))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  · rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1, h2.2]
  · have hm : 1 / 12 ≤ max 0 (Real.sqrt 5 / 12 - hopRadius (hopMass 1 hermS1 hermH1) (1 / 4) 1) :=
      le_max_of_le_right (by linarith)
    have := pow_le_pow_left₀ (by norm_num) hm 2
    linarith
  · have hb := h4.trans (min_le_right _ _)
    have := pow_le_pow_left₀ hw0 hb 2
    nlinarith

/-- The data for PROP-S: `d = 1`, `S = {e, −e}`, `h = 1`. -/
noncomputable def pmH (_ : Fin 1 → ℤ) : ℂ := 1

/-- `IsHermitianHopping` holds for `S = {e, −e}`, `h = 1`. -/
theorem isHermitian_pm : IsHermitianHopping 1 pmS pmH := by
  intro z hz
  simp only [pmS, Finset.mem_insert, Finset.mem_singleton] at hz
  refine ⟨?_, by simp [pmH]⟩
  rcases hz with rfl | rfl <;> simp [pmS]

/-- `M = 2` for `S = {e, −e}`, `h = 1`. -/
theorem hopMass_pm : hopMass 1 pmS pmH = 2 := by
  rw [hopMass, pmS, Finset.sum_pair e1_ne_neg]
  simp [pmH]
  norm_num

/-- `H g(x) = g(x − 1) + g(x + 1)` for `S = {e, −e}`, `h = 1`, when `g` is a function `φ` of the coordinate. -/
theorem hopApply_pm (g : (Fin 1 → ℤ) → ℂ) (φ : ℤ → ℂ) (hg : ∀ y, g y = φ (y 0)) (x : Fin 1 → ℤ) :
    hopApply 1 pmS pmH g x = φ (x 0 - 1) + φ (x 0 + 1) := by
  rw [hopApply, pmS, Finset.sum_pair e1_ne_neg, hg, hg]
  simp [pmH, latticeUnit_self]

/-- `δ₀` as a function of the coordinate. -/
noncomputable def pm0 (n : ℤ) : ℂ := if n = 0 then 1 else 0

/-- `H δ₀` as a function of the coordinate. -/
noncomputable def pm1 (n : ℤ) : ℂ := pm0 (n - 1) + pm0 (n + 1)

/-- `siteDelta 1 0` as a function of the coordinate. -/
theorem siteDelta_one_zero (y : Fin 1 → ℤ) : siteDelta 1 0 y = pm0 (y 0) :=
  if_congr ⟨fun h => by rw [h]; rfl, fun h => fin1_ext h⟩ rfl rfl

/-- The Taylor polynomial `p_2` for `S = {e, −e}`, `h = 1`, `δ₀`, `t = 1/2`, as a function of the coordinate. -/
theorem taylor_pm (x : Fin 1 → ℤ) : hopTaylor 1 pmS pmH (siteDelta 1 0) (1 / 2) 2 x =
    pm0 (x 0) + Complex.I * (1 / 2 : ℝ) * pm1 (x 0) +
      (Complex.I * (1 / 2 : ℝ)) ^ 2 / 2 * (pm1 (x 0 - 1) + pm1 (x 0 + 1)) := by
  have e1 : ∀ y, hopApply 1 pmS pmH (siteDelta 1 0) y = pm1 (y 0) := hopApply_pm _ pm0 siteDelta_one_zero
  have e2 := hopApply_pm _ pm1 e1 x
  rw [hopTaylor_succ, hopTaylor_order_one, Function.iterate_succ_apply', Function.iterate_one, e2, e1,
    siteDelta_one_zero]
  norm_num

/-- `|p_2| ≤ 3/4` on `R_2(0)` for `S = {e, −e}`, `h = 1`, `t = 1/2`: `p_2(0) = 3/4`, `p_2(±1) = i/2`,
`p_2(±2) = −1/8`. -/
theorem taylor_pm_bound (x : Fin 1 → ℤ) (hx : x ∈ hopReach 1 pmS 0 2) :
    ‖hopTaylor 1 pmS pmH (siteDelta 1 0) (1 / 2) 2 x‖ ≤ 3 / 4 := by
  rw [mem_hopReach_pmS, abs_le] at hx
  push_cast at hx
  rw [taylor_pm]
  have : x 0 = -2 ∨ x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by omega
  have hI : (Complex.I * ((1 / 2 : ℝ) : ℂ)) ^ 2 = -1 / 4 := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hI]
  rcases this with h | h | h | h | h <;> rw [h] <;> norm_num [pm0, pm1]

/-- **PROP-S with the proved FRG-E**, the support clause on closed data: for `S = {e, −e}`, `h = 1`, every real `t`
and every `N`, the Taylor polynomial of `δ₀` vanishes at every site at distance `> N`. -/
theorem support_pm (hS : FiniteRangeSupportStatement) (t : ℝ) (N : ℕ) (x : Fin 1 → ℤ) (hx : (N : ℤ) < |x 0|) :
    hopTaylor 1 pmS pmH (siteDelta 1 0) t N x = 0 := by
  obtain ⟨u, hu⟩ := (OscInt.API.finiteRangeExistsUnique 1 pmS pmH (lp.single 2 0 1)).exists
  exact (hS 1 pmS pmH isHermitian_pm 0 u hu t N).1 x (fun h => absurd ((mem_hopReach_pmS N x).1 h) (not_le.2 hx))

/-- **PROP-S with the proved FRG-E**, the all-site bound on closed data: for `S = {e, −e}`, `h = 1`, datum `δ₀`,
`|u(1/2, x)| ≤ 3/4 + 1/6 = 11/12 < 1` at every site of `ℤ` (`N = 2`, `m = 3/4`, `r_2 = 1/6`). -/
theorem allsite_pm (hS : FiniteRangeSupportStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 0 1) u ∧
      ∀ x : Fin 1 → ℤ, ‖u (1 / 2) x‖ ≤ 11 / 12 := by
  obtain ⟨u, hu⟩ := (OscInt.API.finiteRangeExistsUnique 1 pmS pmH (lp.single 2 0 1)).exists
  refine ⟨u, hu, fun x => ?_⟩
  have h := (hS 1 pmS pmH isHermitian_pm 0 u hu (1 / 2) 2).2 (3 / 4) taylor_pm_bound x
  have hr : hopRadius (hopMass 1 pmS pmH) (1 / 2) 2 = 1 / 6 := by
    rw [hopMass_pm]
    simp [hopRadius, Nat.factorial]
  rw [hr] at h
  exact h.trans ((min_le_right _ _).trans (by norm_num))

/-- The `d = 1` data with the on-site term removed: `g(0) = 0`, `g = h` elsewhere. -/
noncomputable def offH (z : Fin 1 → ℤ) : ℂ := if z = 0 then 0 else hermH1 z

/-- `IsHermitianHopping` holds for the data without the on-site term. -/
theorem isHermitian_off : IsHermitianHopping 1 hermS1 offH := by
  intro z hz
  refine ⟨(isHermitian_herm1 z hz).1, ?_⟩
  by_cases h0 : z = 0
  · subst h0
    simp [offH]
  · rw [offH, offH, ite_eq_right (neg_ne_zero.mpr h0), ite_eq_right h0]
    exact (isHermitian_herm1 z hz).2

/-- `M_{h−g} = 1/5`: the two hoppings differ by the on-site term only. -/
theorem hopMass_sub_off : hopMass 1 hermS1 (hermH1 - offH) = 1 / 5 := by
  have hn1 : latticeUnit 1 0 ∉ ({-latticeUnit 1 0, 0} : Finset (Fin 1 → ℤ)) := by
    simp [e1_ne_neg, latticeUnit_ne_zero]
  have hn2 : -latticeUnit 1 0 ∉ ({0} : Finset (Fin 1 → ℤ)) := by simp [latticeUnit_ne_zero]
  rw [hopMass, hermS1, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
  simp [offH, latticeUnit_ne_zero, hermH1_zero]

/-- **PROP-U with the proved FRG-E** at `t = s`, `h ≠ g` (on-site term `1/5` against `0`), datum `δ₀`:
`‖u(t) − v(t)‖ ≤ |t|/5` (at `t = 1`: `1/5`, against the trivial bound `2`). -/
theorem perturbation_herm1 (hU : FiniteRangePerturbationStatement) :
    ∃ u v : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧
      IsFiniteRangeSolution 1 hermS1 offH (delta0 1) v ∧ ∀ t : ℝ, ‖u t - v t‖ ≤ |t| / 5 := by
  obtain ⟨u, hu⟩ := exists_herm1 OscInt.API.finiteRangeExistsUnique
  obtain ⟨v, hv⟩ := (OscInt.API.finiteRangeExistsUnique 1 hermS1 offH (delta0 1)).exists
  refine ⟨u, v, hu, hv, fun t => ?_⟩
  have h := (hU 1 hermS1 hermH1 offH isHermitian_herm1 isHermitian_off (delta0 1) u v hu hv t t).2.1
  rw [sub_self, abs_zero, zero_mul, zero_add, hopMass_sub_off, norm_delta0, mul_one] at h
  linarith

/-- **PROP-U with the proved FRG-E**, `g = h`, `s = 0`: the Lipschitz bound `‖u(1/4) − δ₀‖ ≤ M/4 < 17/40`. -/
theorem lipschitz_herm1 (hU : FiniteRangePerturbationStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u ∧
      ‖u (1 / 4) - delta0 1‖ < 17 / 40 := by
  obtain ⟨u, hu⟩ := exists_herm1 OscInt.API.finiteRangeExistsUnique
  refine ⟨u, hu, ?_⟩
  have h := (hU 1 hermS1 hermH1 hermH1 isHermitian_herm1 isHermitian_herm1 (delta0 1) u u hu hu (1 / 4) 0).2.1
  rw [hu.1, sub_zero, abs_zero, zero_mul, add_zero, norm_delta0, mul_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
  linarith [hopMass_herm1_lt]

/-- **PROP-R** at the one-directional complex hop (`c = 1 + 2i`, `D = 3`, `t = 1/2`, `N = 2`): the recurrence gives
`p_2(2e) = (3 − 4i)/72` and `p_2(e) = (−2 + i)/6`. -/
theorem recurrence_one (hR : FiniteRangeRecurrenceStatement) :
    hopTaylor 1 oneS oneH (siteDelta 1 0) (1 / 2) 2 ![2] = (3 - 4 * Complex.I) / 72 ∧
      hopTaylor 1 oneS oneH (siteDelta 1 0) (1 / 2) 2 (latticeUnit 1 0) = (-2 + Complex.I) / 6 := by
  have ht : ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have h1 := hR 1 oneS oneH oneC 3 (by norm_num) oneH_eq 1 2 (by norm_num) 0 2 ![2]
  have h2 := hR 1 oneS oneH oneC 3 (by norm_num) oneH_eq 1 2 (by norm_num) 0 2 (latticeUnit 1 0)
  rw [ht, gaussTaylorNum_one_two.2] at h1
  rw [ht, gaussTaylorNum_one_two.1] at h2
  rw [h1, h2]
  constructor <;> simp [GaussianInt.toComplex_def', Nat.factorial] <;> ring

/-- The HOP-E centre at the `d = 1` Hermitian data (`D = 15`, `t = 1/4`, `N = 1`, `x = e`):
`A_1(e) = −10 + 5i`, `P = A_1(e)/60 = (i/4)(1 + 2i)/3`. -/
theorem hopEntry_centre_herm1 :
    GaussianInt.toComplex (gaussTaylorNum 1 hermS1 herm1C 15 1 4 0 1 (latticeUnit 1 0)) /
      (((4 * 15 : ℕ) : ℂ) ^ 1 * ((1 : ℕ).factorial : ℂ)) = Complex.I / 4 * ((1 + 2 * Complex.I) / 3) := by
  rw [show gaussTaylorNum 1 hermS1 herm1C 15 1 4 0 1 (latticeUnit 1 0) = ⟨-10, 5⟩ by decide]
  simp [GaussianInt.toComplex_def']
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The HOP-E radius at the same data: `r = (M'/4)²/2 = 121/800`. -/
theorem hopEntry_radius_herm1 : hopRadius (gaussMass 1 hermS1 herm1C 15) (((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ)) 1 =
    121 / 800 := by
  rw [gaussMass_herm1]
  simp [hopRadius, Nat.factorial]
  norm_num

/-- **HOP-E** at the `d = 1` Hermitian data (`c/15`, `t = 1/4`, `N = 1`, `x = e`): the datum `δ₀` has exactly one
solution, and for it `Re u(1/4, e) ≤ −1/6 + 121/800 < 0`, `u(1/4, e) ≠ 0` and `|u(1/4, e)|² ≤ 3/25`. -/
theorem hopEntry_herm1 (hH : HopEntryStatement) :
    (∃! u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u) ∧
      ∀ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 hermS1 hermH1 (delta0 1) u →
        (u (1 / 4) (latticeUnit 1 0)).re < 0 ∧ u (1 / 4) (latticeUnit 1 0) ≠ 0 ∧
          ‖u (1 / 4) (latticeUnit 1 0)‖ ^ 2 ≤ 3 / 25 := by
  obtain ⟨hex, hall⟩ := hH 1 hermS1 hermH1 herm1C 15 (by norm_num) herm1_eq_c isHermitian_herm1 1 4 (by norm_num) 0
    1 (latticeUnit 1 0)
  refine ⟨hex, fun u hu => ?_⟩
  have hw := hall u hu
  dsimp only at hw
  rw [hopEntry_centre_herm1, hopEntry_radius_herm1] at hw
  have ht : ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
  rw [ht] at hw
  obtain ⟨h1, -, h3, h4, -, -⟩ := hw
  obtain ⟨hre, -, hn⟩ := herm1_centre
  rw [hre] at h1
  rw [hn] at h3 h4
  obtain ⟨s1, s2⟩ := sqrt5_bounds
  have hw0 := norm_nonneg (u (1 / 4) (latticeUnit 1 0))
  refine ⟨by linarith [(abs_le.mp h1).2], fun h0 => ?_, ?_⟩
  · rw [h0, norm_zero] at h3
    linarith
  · have hb := h4.trans (min_le_right _ _)
    have := pow_le_pow_left₀ hw0 hb 2
    nlinarith

end OscInt.API.FiniteRangePropagationSanity
