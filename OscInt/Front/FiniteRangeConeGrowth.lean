/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangeCone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Batch CONE, part K3: the energy inequality for a bounded generator

Route `docs/proof-CONE.md`, part K3; interface `Blueprint/FiniteRangeCone.lean` (`GrowthFacts`). For `u′ = iAu` the
real function `φ(s) = ‖u(s)‖²` has derivative `Re(i (⟪u, Au⟫ − ⟪Au, u⟫))` (`HasDerivAt.inner`, real part through
`Complex.reCLM`), of absolute value at most `2β φ(s)` by the hypothesis. Hence `φ(s) e^{−2βs}` is antitone
(`antitone_of_deriv_nonpos`) and `φ(s) e^{2βs}` is monotone (`monotone_of_deriv_nonneg`); the first at `0 ≤ t` and
the second at `t ≤ 0` give `φ(t) ≤ e^{2|t|β} φ(0)`. Nothing is divided by `β`, so no sign of `β` is assumed.
-/

namespace OscInt.FiniteRangeConeAux

open OscInt.Statements OscInt.Blueprint.FiniteRangeCone

/-- The derivative of `‖u(s)‖²` along `u′ = iAu`. -/
theorem norm_sq_hasDerivAt (d : ℕ) (A : LatticeL2 d →L[ℂ] LatticeL2 d) (u : ℝ → LatticeL2 d)
    (hu : ∀ t : ℝ, HasDerivAt u ((Complex.I • A) (u t)) t) (s : ℝ) :
    HasDerivAt (fun t => ‖u t‖ ^ 2)
      (Complex.I * (inner ℂ (u s) (A (u s)) - inner ℂ (A (u s)) (u s))).re s := by
  have hN : HasDerivAt (fun t => inner ℂ (u t) (u t))
      (Complex.I * (inner ℂ (u s) (A (u s)) - inner ℂ (A (u s)) (u s))) s := by
    convert (hu s).inner ℂ (hu s) using 1
    rw [show (Complex.I • A) (u s) = Complex.I • A (u s) from rfl, inner_smul_right, inner_smul_left,
      Complex.conj_I]
    ring
  have hre := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt s hN
  refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The derivative of `‖u(s)‖²` is at most `2β ‖u(s)‖²` in absolute value. -/
theorem abs_norm_sq_deriv_le (d : ℕ) (A : LatticeL2 d →L[ℂ] LatticeL2 d) (β : ℝ)
    (hA : ∀ φ : LatticeL2 d, ‖inner ℂ φ (A φ) - inner ℂ (A φ) φ‖ ≤ 2 * β * ‖φ‖ ^ 2) (φ : LatticeL2 d) :
    |(Complex.I * (inner ℂ φ (A φ) - inner ℂ (A φ) φ)).re| ≤ 2 * β * ‖φ‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  exact hA φ

/-- The derivative of `‖u(s)‖² e^{cs}`. -/
theorem norm_sq_mul_exp_hasDerivAt (d : ℕ) (A : LatticeL2 d →L[ℂ] LatticeL2 d) (u : ℝ → LatticeL2 d)
    (hu : ∀ t : ℝ, HasDerivAt u ((Complex.I • A) (u t)) t) (c s : ℝ) :
    HasDerivAt (fun t => ‖u t‖ ^ 2 * Real.exp (c * t))
      (((Complex.I * (inner ℂ (u s) (A (u s)) - inner ℂ (A (u s)) (u s))).re + c * ‖u s‖ ^ 2) *
        Real.exp (c * s)) s := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * s) * c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).exp
  refine ((norm_sq_hasDerivAt d A u hu s).mul he).congr_deriv ?_
  ring

/-- **K3**, the exact blueprint type. -/
theorem growthFacts : GrowthFacts := by
  intro d A β hA u hu t
  have hd := norm_sq_mul_exp_hasDerivAt d A u hu
  have hanti : Antitone fun s => ‖u s‖ ^ 2 * Real.exp (-(2 * β) * s) :=
    antitone_of_deriv_nonpos (fun s => (hd _ s).differentiableAt) fun s => by
      rw [(hd _ s).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      linarith [(abs_le.1 (abs_norm_sq_deriv_le d A β hA (u s))).2]
  have hmono : Monotone fun s => ‖u s‖ ^ 2 * Real.exp (2 * β * s) :=
    monotone_of_deriv_nonneg (fun s => (hd _ s).differentiableAt) fun s => by
      rw [(hd _ s).deriv]
      refine mul_nonneg ?_ (Real.exp_pos _).le
      linarith [(abs_le.1 (abs_norm_sq_deriv_le d A β hA (u s))).1]
  rcases le_total 0 t with ht | ht
  · have h := hanti ht
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    rw [abs_of_nonneg ht]
    have hpos := Real.exp_pos (2 * t * β)
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rwa [mul_left_comm, ← Real.exp_add, show 2 * t * β + -(2 * β) * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  · have h := hmono ht
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    rw [abs_of_nonpos ht]
    have hpos := Real.exp_pos (2 * -t * β)
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rwa [mul_left_comm, ← Real.exp_add, show 2 * -t * β + 2 * β * t = 0 by ring, Real.exp_zero, mul_one] at hmul

end OscInt.FiniteRangeConeAux
