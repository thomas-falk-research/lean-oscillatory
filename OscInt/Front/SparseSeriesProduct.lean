/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SparseSeries

namespace OscInt.SparseSeriesAux

open OscInt.Statements OscInt.Blueprint.SparseSeries

/-- Together with the perturbation bound keep the exact partial product in the unit disk.
The approximate partial product may have modulus greater than one. -/
theorem partialProducts {m : ℕ} {ε : ℝ} (A B : Fin m → ℂ) (he : 0 ≤ ε)
    (h : ∀ j, ‖A j‖ ≤ 1 ∧ ‖A j - B j‖ ≤ ε) (s : Finset (Fin m)) :
    ‖∏ j ∈ s, A j‖ ≤ 1 ∧
    ‖(∏ j ∈ s, A j) - ∏ j ∈ s, B j‖ ≤ (1 + ε) ^ s.card - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have ha := (h j).1
    have he' := (h j).2
    have hb : ‖B j‖ ≤ 1 + ε := by
      have hle := norm_le_insert' (B j) (A j)
      rw [norm_sub_rev] at hle
      exact hle.trans (add_le_add ha he')
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      simpa using mul_le_mul ha ih.1 (norm_nonneg _) zero_le_one
    · let X := ∏ k ∈ s, A k
      let Y := ∏ k ∈ s, B k
      change ‖A j * X - B j * Y‖ ≤ _
      rw [show A j * X - B j * Y = (A j - B j) * X + B j * (X - Y) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have lhs := mul_le_mul he' ih.1 (norm_nonneg _) he
      have rhs := mul_le_mul hb ih.2 (norm_nonneg _) (by positivity)
      refine (add_le_add lhs rhs).trans ?_
      rw [pow_succ]
      exact le_of_eq (by ring)

/-- S2. The cardinality of the full finite index type is exactly m. -/
theorem productFacts : ProductFacts := by
  intro m ε A B he h
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (partialProducts A B he h Finset.univ).2

end OscInt.SparseSeriesAux
