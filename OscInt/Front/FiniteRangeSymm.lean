/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange
import OscInt.Front.FiniteRangeOp
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Batch FRG, part F-sym: a Hermitian hopping gives a symmetric operator

Route `docs/proof-FRG.md` (row F-sym); interfaces `Blueprint/FiniteRange.lean`. Proves `SymmFacts`, at the level of
vectors: `A g = Σ_{z ∈ S} h(z) • shift(−z) g`, the shift by `−z` is adjoint to the shift by `z` (`lp.inner_eq_tsum`,
reindexing `x ↦ x + z` by `Equiv.tsum_eq`), and the finite sum is reindexed by `z ↦ −z` on `S = −S`
(`Finset.sum_nbij'`), with `conj h(−z) = h(z)`.
-/

noncomputable section

namespace OscInt.FiniteRangeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange OscInt.LatticeGroupAux

/-- An operator with the coordinate formula is the vector sum `Σ_{z ∈ S} h(z) • shift(−z) g`. -/
theorem isHopOp_apply_eq_sum (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A) (g : LatticeL2 d) :
    A g = ∑ z ∈ S, h z • shiftVector d (-z) g := by
  have h1 : A g = frgHopLinear d S h g := by
    -- `lp.ext`: both sides have the coordinates of `hopApply`.
    apply lp.ext
    funext x
    rw [hA, frgHopLinear_apply]
  rw [h1]
  simp only [frgHopLinear, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

/-- The shift by `−z` is adjoint to the shift by `z`. -/
theorem inner_shiftVector_neg (d : ℕ) (z : Fin d → ℤ) (g g' : LatticeL2 d) :
    inner ℂ (shiftVector d (-z) g) g' = inner ℂ g (shiftVector d z g') := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  -- `Equiv.tsum_eq`: substitute `x = y + z` in the left sum.
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, shiftVector_apply, add_neg_cancel_right]

/-- **F-sym**, the exact blueprint type. -/
theorem symmFacts : SymmFacts := by
  intro d S h hH A hA g g'
  rw [isHopOp_apply_eq_sum d S h A hA g, isHopOp_apply_eq_sum d S h A hA g', sum_inner, inner_sum]
  simp only [inner_smul_left, inner_smul_right, inner_shiftVector_neg]
  -- Reindex the left sum by `z ↦ −z` on `S = −S`; `conj h(−w) = h(w)` by the Hermitian hypothesis.
  refine Finset.sum_nbij' (fun z => -z) (fun z => -z) (fun z hz => (hH z hz).1) (fun z hz => (hH z hz).1)
    (fun z _ => neg_neg z) (fun z _ => neg_neg z) fun z hz => ?_
  rw [neg_neg, (hH z hz).2]

end OscInt.FiniteRangeAux
