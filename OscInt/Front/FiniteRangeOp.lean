/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange
import OscInt.Front.LatticeGroupOp

/-!
# Batch FRG, part F-op: the finite-range hopping operator on ℓ²(ℤ^d)

Route `docs/proof-FRG.md` (row F-op); interfaces `Blueprint/FiniteRange.lean`. Proves `OpFacts`:
`A = Σ_{z ∈ S} h(z) • shift(−z)`, each shift an isometry (`OscInt.LatticeGroupAux.shiftVector_norm`).
-/

noncomputable section

namespace OscInt.FiniteRangeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange OscInt.LatticeGroupAux

/-- The hopping operator as a linear map: `Σ_{z ∈ S} h(z) • shift(−z)`. -/
def frgHopLinear (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : LatticeL2 d →ₗ[ℂ] LatticeL2 d :=
  ∑ z ∈ S, h z • shiftLinear d (-z)

theorem frgHopLinear_apply (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (g : LatticeL2 d)
    (x : Fin d → ℤ) : frgHopLinear d S h g x = hopApply d S h (fun y => g y) x := by
  -- Finite sums and scalar multiples of `lp` vectors evaluate pointwise (`lp.coeFn_sum`, `lp.coeFn_smul`).
  simp only [frgHopLinear, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]
  rfl

theorem frgHopLinear_bound (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (g : LatticeL2 d) :
    ‖frgHopLinear d S h g‖ ≤ hopMass d S h * ‖g‖ := by
  simp only [frgHopLinear, LinearMap.sum_apply, LinearMap.smul_apply]
  -- `norm_sum_le`, then each term has norm `‖h z‖ ‖g‖` (`norm_smul`, `shiftVector_norm`).
  calc
    _ ≤ ∑ z ∈ S, ‖h z • shiftLinear d (-z) g‖ := norm_sum_le _ _
    _ = ∑ z ∈ S, ‖h z‖ * ‖g‖ := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [norm_smul]
      exact congrArg _ (shiftVector_norm d (-z) g)
    _ = hopMass d S h * ‖g‖ := by rw [hopMass, Finset.sum_mul]

/-- The hopping operator as a bounded operator. -/
def frgHopOperator (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  (frgHopLinear d S h).mkContinuous (hopMass d S h) (frgHopLinear_bound d S h)

theorem frgHopOperator_isHopOp (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) :
    IsHopOp d S h (frgHopOperator d S h) :=
  frgHopLinear_apply d S h

theorem frgHopOperator_norm_le (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) :
    ‖frgHopOperator d S h‖ ≤ hopMass d S h :=
  -- `LinearMap.mkContinuous_norm_le`: the constructing bound controls the operator norm (`hopMass ≥ 0`).
  LinearMap.mkContinuous_norm_le _ (Finset.sum_nonneg fun z _ => norm_nonneg (h z)) _

/-- **F-op**, the exact blueprint type. -/
theorem opFacts : OpFacts := fun d S h =>
  ⟨frgHopOperator d S h, frgHopOperator_isHopOp d S h, frgHopOperator_norm_le d S h⟩

end OscInt.FiniteRangeAux
