/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangeCone
import OscInt.Front.FiniteRangeSymm

/-!
# Batch CONE, part K2: the anti-symmetric defect of a hopping operator

Route `docs/proof-CONE.md`, part K2; interface `Blueprint/FiniteRangeCone.lean` (`DefectFacts`). With
`A φ = Σ_{z ∈ S} g(z) • shift(−z) φ` (`isHopOp_apply_eq_sum`), the shift by `−z` adjoint to the shift by `z`
(`inner_shiftVector_neg`) and the reindexing `z ↦ −z` on `S = −S` (`Finset.sum_nbij'`, as in F-sym):
`⟪φ, Aφ⟫ − ⟪Aφ, φ⟫ = Σ_{z ∈ S} (g(z) − conj g(−z)) ⟪φ, shift(−z) φ⟫`; each inner product has modulus at most `‖φ‖²`
because the shift is an isometry. Nothing is assumed about `g`.
-/

namespace OscInt.FiniteRangeConeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange OscInt.Blueprint.FiniteRangeCone OscInt.FiniteRangeAux
  OscInt.LatticeGroupAux

/-- The defect as one finite sum over the offsets. -/
theorem defect_eq_sum (d : ℕ) (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℂ) (hS : ∀ z ∈ S, -z ∈ S)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S g A) (φ : LatticeL2 d) :
    inner ℂ φ (A φ) - inner ℂ (A φ) φ =
      ∑ z ∈ S, (g z - (starRingEnd ℂ) (g (-z))) * inner ℂ φ (shiftVector d (-z) φ) := by
  have h2 : inner ℂ (A φ) φ = ∑ z ∈ S, (starRingEnd ℂ) (g (-z)) * inner ℂ φ (shiftVector d (-z) φ) := by
    rw [isHopOp_apply_eq_sum d S g A hA φ, sum_inner]
    simp only [inner_smul_left, inner_shiftVector_neg]
    -- Reindex by `z ↦ −z` on `S = −S`.
    refine Finset.sum_nbij' (fun z => -z) (fun z => -z) hS hS (fun z _ => neg_neg z) (fun z _ => neg_neg z)
      fun z _ => ?_
    rw [neg_neg]
  rw [h2]
  conv_lhs => rw [isHopOp_apply_eq_sum d S g A hA φ, inner_sum]
  simp only [inner_smul_right, sub_mul, Finset.sum_sub_distrib]

/-- **K2**, the exact blueprint type. -/
theorem defectFacts : DefectFacts := by
  intro d S g hS A hA φ
  rw [defect_eq_sum d S g hS A hA φ, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_mul, pow_two]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans_eq (by rw [shiftVector_norm])

end OscInt.FiniteRangeConeAux
