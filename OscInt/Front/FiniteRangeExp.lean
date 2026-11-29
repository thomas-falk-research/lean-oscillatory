/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange
import OscInt.Front.LatticeGroupExp

/-!
# Batch FRG, part F-exp: the exponential is a solution

Route `docs/proof-FRG.md` (row F-exp); interfaces `Blueprint/FiniteRange.lean`. Proves `ExpSolutionFacts` as batch
LS's `expSolutionFacts`: `OscInt.LatticeGroupAux.expOrbit_hasDerivAt` is generic in the operator.
-/

noncomputable section

namespace OscInt.FiniteRangeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange OscInt.LatticeGroupAux

/-- **F-exp**, the exact blueprint type. -/
theorem expSolutionFacts : ExpSolutionFacts := by
  intro d S h A hA f
  constructor
  · -- `NormedSpace.exp_zero`; `zero_smul` does not unify (two ℝ-actions on the operator space), so pointwise.
    have h0 : (0 : ℝ) • (Complex.I • A) = 0 := by
      ext g x
      simp
    beta_reduce
    rw [h0, NormedSpace.exp_zero]
    rfl
  · intro t
    refine ⟨(Complex.I • A) (NormedSpace.exp (t • (Complex.I • A)) f), expOrbit_hasDerivAt d A f t, ?_⟩
    intro x
    -- Scalar multiplication of operators and of `lp` vectors is pointwise; then the coordinate formula.
    change Complex.I * (A (NormedSpace.exp (t • (Complex.I • A)) f)) x = _
    rw [hA]

end OscInt.FiniteRangeAux
