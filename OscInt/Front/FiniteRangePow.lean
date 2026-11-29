/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRange

/-!
# Batch FRG, part F-pow: powers of the operator act by the iterated coordinate formula

Route `docs/proof-FRG.md` (row F-pow); interfaces `Blueprint/FiniteRange.lean`. Proves `PowFacts` by induction on
`k`: `A^(k+1) g = A (A^k g)` (`pow_succ'`), `IsHopOp`, and `Function.iterate_succ_apply'`.
-/

namespace OscInt.FiniteRangeAux

open OscInt.Statements OscInt.Blueprint.FiniteRange

/-- **F-pow**, the exact blueprint type. -/
theorem powFacts : PowFacts := by
  intro d S h A hA k
  induction k with
  | zero => intro g x; rfl
  | succ k ih =>
    intro g x
    -- `pow_succ'`: `A^(k+1) g = A (A^k g)` (multiplication is composition); then the coordinate formula.
    rw [pow_succ']
    change A ((A ^ k) g) x = _
    rw [hA, Function.iterate_succ_apply']
    -- `hopApply` only reads coordinates, and those of `A^k g` are the iterate by the induction hypothesis.
    congr 1
    funext y
    exact ih g y

end OscInt.FiniteRangeAux
