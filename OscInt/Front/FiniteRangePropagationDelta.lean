/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.FiniteRangePropagation

/-! # Batch PRP, part P-delta: the unit datum `lp.single 2 y 1` (route `docs/proof-PRP.md`) -/

namespace OscInt.FiniteRangePropagationAux.P1

open OscInt.Statements OscInt.Blueprint.FiniteRangePropagation

/-- **P-delta** The coordinates of `lp.single 2 y 1` are `siteDelta d y`, and its norm is `1`. -/
theorem deltaFacts : DeltaFacts := by
  intro d y
  refine ⟨?_, ?_⟩
  · funext x
    rw [lp.single_apply, Pi.single_apply]
    rfl
  · rw [lp.norm_single (by norm_num), norm_one]

end OscInt.FiniteRangePropagationAux.P1
