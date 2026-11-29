/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangePropagation

/-! # Batch PRP, part P-walk: the walk numerators (route `docs/proof-PRP.md`) -/

namespace OscInt.FiniteRangePropagationAux.P1

open OscInt.Statements OscInt.Blueprint.FiniteRangePropagation

/-- The numerator of `h z = c z / D` on `S`. -/
theorem walk_num (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt)
    (D : ℕ) (hD : 0 < D) (hc : ∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) (z : Fin d → ℤ)
    (hz : z ∈ S) : GaussianInt.toComplex (c z) = h z * (D : ℂ) := by
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [hc z hz, div_mul_cancel₀ _ hD']

/-- **P-walk** With `h = c/D` on `S`, the walk numerators are `D^k` times the iterates of the unit datum. -/
theorem walkFacts : WalkFacts := by
  intro d S h c D hD hc y k
  induction k with
  | zero =>
    intro x
    by_cases hxy : x = y <;> simp [gaussWalk, siteDelta, hxy]
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply']
    simp only [gaussWalk, hopApply, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [ih (x - z), walk_num d S h c D hD hc z hz]
    ring

end OscInt.FiniteRangePropagationAux.P1
