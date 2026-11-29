/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Batch FRG, part F-taylor: the Taylor remainder in `ℓ²`

Route `docs/proof-FRG.md`, row F-taylor; interface `Blueprint/FiniteRange.lean`. With
`T_n(s) = Σ_{k<n} (is)^k/k! Bᵏ u(0)`, the remainder `u − T_{n+1}` has derivative `iB (u − T_n)`; induction on `n`
with `image_norm_le_of_norm_deriv_right_le_deriv_boundary` and the boundary `(sM)^{n+1}/(n+1)! C` gives the bound on
`[0, ∞)`. Negative times: the reflected curve `s ↦ u(−s)` has derivative `i(−A)` of itself, same norm bound.
-/

noncomputable section

namespace OscInt.FiniteRangeAux.TaylorAux

open OscInt.Statements OscInt.Blueprint.FiniteRange

/-- The derivative of a solution is `(I • A) (u t)`. -/
theorem sol_deriv (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    (hA : IsHopOp d S h A) (f : LatticeL2 d) (u : ℝ → LatticeL2 d) (hu : IsFiniteRangeSolution d S h f u)
    (t : ℝ) : HasDerivAt u ((Complex.I • A) (u t)) t := by
  obtain ⟨w, hw, hwx⟩ := hu.2 t
  have heq : w = (Complex.I • A) (u t) := by
    apply lp.ext
    funext x
    change w x = Complex.I * (A (u t)) x
    rw [hA]
    exact hwx x
  rw [← heq]
  exact hw

/-- The Taylor sum `T_n(s) = Σ_{k<n} (is)^k/k! Bᵏ g`. -/
def taySum (d : ℕ) (B : LatticeL2 d →L[ℂ] LatticeL2 d) (g : LatticeL2 d) (n : ℕ) (s : ℝ) : LatticeL2 d :=
  ∑ k ∈ Finset.range n, ((Complex.I * s) ^ k / (k.factorial : ℂ)) • (B ^ k) g

/-- The scalar coefficient: `d/ds (is)^{k+1}/(k+1)! = (is)^k/k! · i`. -/
theorem tayCoeff_hasDerivAt (k : ℕ) (s : ℝ) :
    HasDerivAt (fun y : ℝ => (Complex.I * y) ^ (k + 1) / ((k + 1).factorial : ℂ))
      ((Complex.I * s) ^ k / (k.factorial : ℂ) * Complex.I) s := by
  have h1 : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) ((1 : ℝ) : ℂ) s := (hasDerivAt_id s).ofReal_comp
  have h2 := ((h1.const_mul Complex.I).pow (k + 1)).div_const ((k + 1).factorial : ℂ)
  convert h2 using 1
  rw [Nat.factorial_succ]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast
  field_simp

/-- `d/ds T_{n+1}(s) = iB T_n(s)`. -/
theorem taySum_hasDerivAt (d : ℕ) (B : LatticeL2 d →L[ℂ] LatticeL2 d) (g : LatticeL2 d) (n : ℕ) (s : ℝ) :
    HasDerivAt (taySum d B g (n + 1)) ((Complex.I • B) (taySum d B g n s)) s := by
  induction n with
  | zero =>
    have : taySum d B g 1 = fun _ => g := by
      funext y
      simp [taySum]
    rw [this]
    simpa [taySum] using hasDerivAt_const s g
  | succ n ih =>
    have hfun : taySum d B g (n + 1 + 1) = fun y =>
        taySum d B g (n + 1) y + ((Complex.I * y) ^ (n + 1) / ((n + 1).factorial : ℂ)) • (B ^ (n + 1)) g := by
      funext y
      simp only [taySum, Finset.sum_range_succ _ (n + 1)]
    rw [hfun]
    have h3 := ih.add ((tayCoeff_hasDerivAt n s).smul_const ((B ^ (n + 1)) g))
    convert h3 using 1
    simp only [taySum, Finset.sum_range_succ _ n, map_add, map_smul, smul_apply, pow_succ',
      mul_apply_eq_comp, smul_smul]

theorem taySum_zero (d : ℕ) (B : LatticeL2 d →L[ℂ] LatticeL2 d) (g : LatticeL2 d) (n : ℕ) :
    taySum d B g (n + 1) 0 = g := by
  simp [taySum, Finset.sum_range_succ']

/-- One comparison step: if `g(0) = 0`, `g′ = iB r` and `‖r(s)‖ ≤ (sM)^n/n! C` on `[0, ∞)`, then
`‖g(t)‖ ≤ (tM)^{n+1}/(n+1)! C` on `[0, ∞)`. -/
theorem taylor_step (d : ℕ) (B : LatticeL2 d →L[ℂ] LatticeL2 d) (M C : ℝ) (hB : ‖B‖ ≤ M) (n : ℕ)
    (g r : ℝ → LatticeL2 d) (hg0 : g 0 = 0) (hg : ∀ s, HasDerivAt g ((Complex.I • B) (r s)) s)
    (hr : ∀ s, 0 ≤ s → ‖r s‖ ≤ (s * M) ^ n / (n.factorial : ℝ) * C) (t : ℝ) (ht : 0 ≤ t) :
    ‖g t‖ ≤ (t * M) ^ (n + 1) / ((n + 1).factorial : ℝ) * C := by
  have hM : 0 ≤ M := (norm_nonneg B).trans hB
  have hBd : ∀ x, HasDerivAt (fun s : ℝ => (s * M) ^ (n + 1) / ((n + 1).factorial : ℝ) * C)
      (M * ((x * M) ^ n / (n.factorial : ℝ) * C)) x := by
    intro x
    have h2 := ((((hasDerivAt_id x).mul_const M).pow (n + 1)).div_const ((n + 1).factorial : ℝ)).mul_const C
    refine h2.congr_deriv ?_
    have hk : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp only [id, Nat.add_sub_cancel, one_mul, Nat.factorial_succ]
    push_cast
    field_simp
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (a := 0) (b := t)
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => (hg x).hasDerivWithinAt) ?_ hBd ?_
    ⟨ht, le_refl t⟩
  · simp [hg0]
  · intro x hx
    have hIB : ‖Complex.I • B‖ ≤ M := by rw [norm_smul, Complex.norm_I, one_mul]; exact hB
    calc ‖(Complex.I • B) (r x)‖ ≤ ‖Complex.I • B‖ * ‖r x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖r x‖ := mul_le_mul_of_nonneg_right hIB (norm_nonneg _)
      _ ≤ M * ((x * M) ^ n / (n.factorial : ℝ) * C) := mul_le_mul_of_nonneg_left (hr x hx.1) hM

/-- The Taylor bound on `[0, ∞)` for any curve with `u′ = iB u` and `‖u(s)‖ ≤ C` for `s ≥ 0`. -/
theorem taylor_remainder_bound (d : ℕ) (B : LatticeL2 d →L[ℂ] LatticeL2 d) (M C : ℝ) (hB : ‖B‖ ≤ M)
    (u : ℝ → LatticeL2 d) (hu : ∀ s, HasDerivAt u ((Complex.I • B) (u s)) s) (hC : ∀ s, 0 ≤ s → ‖u s‖ ≤ C)
    (n : ℕ) : ∀ t : ℝ, 0 ≤ t →
      ‖u t - taySum d B (u 0) n t‖ ≤ (t * M) ^ n / (n.factorial : ℝ) * C := by
  induction n with
  | zero =>
    intro t ht
    simpa [taySum] using hC t ht
  | succ n ih =>
    refine taylor_step d B M C hB n (fun s => u s - taySum d B (u 0) (n + 1) s)
      (fun s => u s - taySum d B (u 0) n s) ?_ ?_ ih
    · simp [taySum_zero]
    · intro s
      have h := (hu s).sub (taySum_hasDerivAt d B (u 0) n s)
      rwa [← map_sub] at h

/-- `(i(−t))^k/k! (−A)^k g = (it)^k/k! A^k g`. -/
theorem taylor_neg_term (d : ℕ) (A : LatticeL2 d →L[ℂ] LatticeL2 d) (g : LatticeL2 d) (t : ℝ) (k : ℕ) :
    ((Complex.I * ((-t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) • ((-A) ^ k) g =
      ((Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)) • (A ^ k) g := by
  have hI : Complex.I * ((-t : ℝ) : ℂ) = -(Complex.I * (t : ℂ)) := by push_cast; ring
  rw [hI]
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_pow (Complex.I * (t : ℂ)), hk.neg_pow A]
  · rw [hk.neg_pow (Complex.I * (t : ℂ)), hk.neg_pow A, neg_apply, neg_div, neg_smul, smul_neg, neg_neg]

end OscInt.FiniteRangeAux.TaylorAux

namespace OscInt.FiniteRangeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange TaylorAux

/-- **F-taylor**, exact Blueprint type. -/
theorem taylorFacts : TaylorFacts := by
  intro d S h A hA hAM hnorm f u hu t N
  have hd := sol_deriv d S h A hA f u hu
  have hn := hnorm f u hu
  rcases le_or_gt 0 t with ht | ht
  · have key := taylor_remainder_bound d A (hopMass d S h) ‖f‖ hAM u hd (fun s _ => (hn s).le) (N + 1) t ht
    rw [hu.1] at key
    rw [abs_of_nonneg ht]
    exact key
  · let v : ℝ → LatticeL2 d := fun s => u (-s)
    have hv : ∀ s, HasDerivAt v ((Complex.I • (-A)) (v s)) s := by
      intro s
      have h1 := (hd (-s)).scomp s (hasDerivAt_neg s)
      refine h1.congr_deriv ?_
      simp [v]
    have hnA : ‖-A‖ ≤ hopMass d S h := by rw [norm_neg]; exact hAM
    have key := taylor_remainder_bound d (-A) (hopMass d S h) ‖f‖ hnA v hv (fun s _ => (hn (-s)).le) (N + 1) (-t)
      (by linarith)
    simp only [v, neg_neg, neg_zero, hu.1, taySum, taylor_neg_term] at key
    rw [abs_of_neg ht]
    exact key

end OscInt.FiniteRangeAux
