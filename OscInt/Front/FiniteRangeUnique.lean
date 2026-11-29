/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange
import OscInt.Front.FiniteRangeOp
import OscInt.Front.FiniteRangeDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Batch FRG, part F-unique: uniqueness of solutions

Route `docs/proof-FRG.md` (row F-unique); interfaces `Blueprint/FiniteRange.lean`. Proves `UniqueFacts` as batch LS's
`uniqueFacts`: the derivative of a solution is `(I • A) (u t)` (`solution_hasDerivAt`), then
`ODE_solution_unique_univ` with the globally Lipschitz field `(I • A).restrictScalars ℝ`.
-/

noncomputable section

namespace OscInt.FiniteRangeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange

/-- **F-unique**, the exact blueprint type. -/
theorem uniqueFacts : UniqueFacts := by
  intro d S h f u v hu hv
  obtain ⟨A, hA, _⟩ := opFacts d S h
  let B : LatticeL2 d →L[ℝ] LatticeL2 d := (Complex.I • A).restrictScalars ℝ
  -- `ODE_solution_unique_univ`: constant-in-time globally Lipschitz vector field, initial time zero.
  apply ODE_solution_unique_univ (v := fun _ => B) (s := fun _ => Set.univ) (K := ‖B‖₊) (t₀ := 0)
  · intro t
    -- `ContinuousLinearMap.lipschitzWith`, `LipschitzWith.lipschitzOnWith`.
    exact B.lipschitzWith.lipschitzOnWith
  · intro t
    exact ⟨solution_hasDerivAt d S h A hA f u hu t, Set.mem_univ _⟩
  · intro t
    exact ⟨solution_hasDerivAt d S h A hA f v hv t, Set.mem_univ _⟩
  · exact hu.1.trans hv.1.symm

end OscInt.FiniteRangeAux
