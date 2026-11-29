/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.FiniteRangePropagationWalk

/-! # Batch PRP, part P-rec: PROP-R, the exact Gaussian-integer recurrence (route `docs/proof-PRP.md`) -/

namespace OscInt.FiniteRangePropagationAux.P1

open OscInt.Statements OscInt.Blueprint.FiniteRangePropagation

/-- The Gaussian integer `i a` in `ℂ`. -/
theorem rec_ia (a : ℤ) : GaussianInt.toComplex (⟨0, a⟩ : GaussianInt) = Complex.I * (a : ℂ) := by
  rw [GaussianInt.toComplex_def]
  push_cast
  ring

/-- One step of the recurrence, in `ℂ`. -/
theorem rec_step (P Q : ℂ) (a : ℤ) (b D N : ℕ) (hb : 0 < b) :
    ((b * D * (N + 1) : ℕ) : ℂ) * (((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ) * P) +
        (Complex.I * (a : ℂ)) ^ (N + 1) * ((D : ℂ) ^ (N + 1) * Q) =
      ((b * D : ℕ) : ℂ) ^ (N + 1) * ((N + 1).factorial : ℂ) *
        (P + (Complex.I * (((a : ℝ) / (b : ℝ) : ℝ) : ℂ)) ^ (N + 1) / ((N + 1).factorial : ℂ) * Q) := by
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hf : ((N + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have key : (b : ℂ) ^ (N + 1) * ((b : ℂ)⁻¹) ^ (N + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hb', one_pow]
  have hcan : ((N + 1).factorial : ℂ) * ((N + 1).factorial : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hf
  have hfac : ((N + 1).factorial : ℂ) = ((N : ℂ) + 1) * (N.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  push_cast
  simp only [div_eq_mul_inv]
  linear_combination (-((b : ℂ) * D) ^ (N + 1) * P) * hfac -
    (Complex.I * a) ^ (N + 1) * (D : ℂ) ^ (N + 1) * Q * hcan -
    (Complex.I * a) ^ (N + 1) * (D : ℂ) ^ (N + 1) * Q * ((N + 1).factorial : ℂ) *
      ((N + 1).factorial : ℂ)⁻¹ * key

/-- One more term of the Taylor polynomial. -/
theorem rec_taylor_succ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (g : (Fin d → ℤ) → ℂ) (t : ℝ)
    (N : ℕ) (x : Fin d → ℤ) :
    hopTaylor d S h g t (N + 1) x =
      hopTaylor d S h g t N x + (Complex.I * t) ^ (N + 1) / ((N + 1).factorial : ℂ) * (hopApply d S h)^[N + 1] g x :=
  Finset.sum_range_succ _ _

/-- The numerators are `(b D)^N N!` times the Taylor polynomial. -/
theorem rec_num (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ)
    (hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (y : Fin d → ℤ) (N : ℕ) (x : Fin d → ℤ) :
    GaussianInt.toComplex (gaussTaylorNum d S c D a b y N x) =
      ((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ) * hopTaylor d S h (siteDelta d y) ((a : ℝ) / (b : ℝ)) N x := by
  induction N with
  | zero =>
    by_cases hxy : x = y <;> simp [gaussTaylorNum, hopTaylor, siteDelta, hxy]
  | succ N ih =>
    have hW := OscInt.FiniteRangePropagationAux.P1.walkFacts d S h c D hD hc y (N + 1) x
    simp only [gaussTaylorNum, map_add, map_mul, map_pow, map_natCast, rec_ia]
    rw [ih, hW, rec_taylor_succ]
    exact rec_step _ _ a b D N hb

/-- **P-rec** PROP-R itself (from P-walk). -/
theorem recFacts : RecFacts := by
  intro d S h c D hD hc a b hb y N x
  have hne : ((b * D : ℕ) : ℂ) ^ N * (N.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mul_pos hb hD).ne'))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hne, rec_num d S h c D hD hc a b hb y N x]
  ring

end OscInt.FiniteRangePropagationAux.P1
