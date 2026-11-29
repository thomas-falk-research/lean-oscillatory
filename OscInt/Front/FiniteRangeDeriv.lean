/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange

/-!
# Batch FRG: the derivative of a solution as an `ℓ²` vector

Route `docs/proof-FRG.md` (rows F-unique, F-norm, F-taylor): for an operator `A` with the coordinate formula
(`IsHopOp`), the derivative of every solution at `t` is the vector `(I • A) (u t)`.
-/

namespace OscInt.FiniteRangeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange

/-- A solution's derivative is `(I • A) (u t)`, for any operator with the coordinate formula. -/
theorem solution_hasDerivAt (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (hA : IsHopOp d S h A) (f : LatticeL2 d) (u : ℝ → LatticeL2 d)
    (hu : IsFiniteRangeSolution d S h f u) (t : ℝ) : HasDerivAt u ((Complex.I • A) (u t)) t := by
  obtain ⟨w, hw, hwx⟩ := hu.2 t
  have heq : w = (Complex.I • A) (u t) := by
    -- `lp.ext`: the two vectors agree at every site, by the solution predicate and `IsHopOp`.
    apply lp.ext
    funext x
    change w x = Complex.I * (A (u t)) x
    rw [hA]
    exact hwx x
  rw [← heq]
  exact hw

end OscInt.FiniteRangeAux
