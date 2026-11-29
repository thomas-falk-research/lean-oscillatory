/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangePropagation
import OscInt.Front.FiniteRangeFinal

/-!
# Batch PRP, part P-lip: solutions are Lipschitz in time

Route `docs/proof-PRP.md` (row P-lip); interfaces `Blueprint/FiniteRangePropagation.lean`. Proves `LipFacts`: the
derivative of a solution is `(I • A) (u σ)` (`OscInt.FiniteRangeAux.solution_hasDerivAt`, `A` = `frgHopOperator`),
of norm at most `M ‖u σ‖ = M ‖f‖` (`frgHopLinear_bound`, FRG-N), and the mean-value inequality on `ℝ`
(`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `Set.univ`).
-/

noncomputable section

namespace OscInt.FiniteRangePropagationAux.P3

open OscInt.Statements OscInt.Blueprint.FiniteRangePropagation OscInt.FiniteRangeAux

/-- The vector field `(I • A) w` of FRG's operator has norm at most `M ‖w‖`. -/
theorem iHop_norm_le (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (w : LatticeL2 d) :
    ‖(Complex.I • frgHopOperator d S h) w‖ ≤ hopMass d S h * ‖w‖ := by
  change ‖Complex.I • frgHopOperator d S h w‖ ≤ _
  rw [norm_smul, Complex.norm_I, one_mul]
  exact frgHopLinear_bound d S h w

/-- **P-lip**, the exact blueprint type. -/
theorem lipFacts : LipFacts := by
  intro d S h hH f u hu t s
  have hd : ∀ σ ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt u ((Complex.I • frgHopOperator d S h) (u σ)) Set.univ σ := fun σ _ =>
    (solution_hasDerivAt d S h _ (frgHopOperator_isHopOp d S h) f u hu σ).hasDerivWithinAt
  have hb : ∀ σ ∈ (Set.univ : Set ℝ), ‖(Complex.I • frgHopOperator d S h) (u σ)‖ ≤ hopMass d S h * ‖f‖ :=
    fun σ _ => by
      rw [← OscInt.API.finiteRangeNorm d S h hH f u hu σ]
      exact iHop_norm_le d S h (u σ)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (Set.mem_univ s)
    (Set.mem_univ t)
  rw [Real.norm_eq_abs] at key
  linarith [key]

end OscInt.FiniteRangePropagationAux.P3
