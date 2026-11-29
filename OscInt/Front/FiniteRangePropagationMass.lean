/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangePropagation

/-! # Batch PRP, part P-mass: the rational mass and the monotone radius (route `docs/proof-PRP.md`) -/

namespace OscInt.FiniteRangePropagationAux.P1

open OscInt.Statements OscInt.Blueprint.FiniteRangePropagation

/-- `|w| ≤ |Re w| + |Im w|` for a Gaussian integer `w`, in `ℂ`. -/
theorem mass_norm_le (w : GaussianInt) :
    ‖GaussianInt.toComplex w‖ ≤ ((|w.re| + |w.im| : ℤ) : ℝ) := by
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_of_eq ?_)
  rw [GaussianInt.toComplex_def]
  simp [Int.cast_add, Int.cast_abs]

/-- `M ≤ M'` for `h = c/D` on `S`. -/
theorem mass_le (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ)
    (_hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) :
    hopMass d S h ≤ gaussMass d S c D := by
  unfold hopMass gaussMass
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [hc z hz, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mass_norm_le (c z)) (Nat.cast_nonneg D)

/-- The radius is monotone in a nonnegative mass. -/
theorem radius_mono (M M' t : ℝ) (N : ℕ) (hM : 0 ≤ M) (hMM : M ≤ M') :
    hopRadius M t N ≤ hopRadius M' t N := by
  unfold hopRadius
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) hM) (mul_le_mul_of_nonneg_left hMM (abs_nonneg t)) _

/-- **P-mass** `M ≤ M'` for `h = c/D` on `S`, and the radius is monotone in a nonnegative mass. -/
theorem massFacts : MassFacts :=
  ⟨mass_le, radius_mono⟩

end OscInt.FiniteRangePropagationAux.P1
