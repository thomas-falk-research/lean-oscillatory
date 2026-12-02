/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.FiniteRangeConeAssembly
import OscInt.Front.FiniteRangeConeConjugation
import OscInt.Front.FiniteRangeConeDefect
import OscInt.Front.FiniteRangeConeGrowth
import OscInt.Front.FiniteRangeConeExpMajorant

/-!
# Batch CONE: the final theorems

Route `docs/proof-CONE.md`; blueprint `Blueprint/FiniteRangeCone.lean`; the lead's assembly
`OscInt/Front/FiniteRangeConeAssembly.lean`. Parts, each by a proof agent: `FiniteRangeConeConjugation.lean` (K1),
`FiniteRangeConeDefect.lean` (K2), `FiniteRangeConeGrowth.lean` (K3), `FiniteRangeConeExpMajorant.lean` (K4).
-/

namespace OscInt.API

open OscInt.Statements OscInt.FiniteRangeConeAux

/-- **CONE-W** for a Hermitian hopping, positive weights `q` and a solution with `u(0) = δ_y`:
`Σ_x w_q(x − y)² |u(t, x)|²` converges and is at most `exp(2|t| B_q)`. -/
theorem coneWeighted : ConeWeightedStatement := coneWeighted_of conjugationFacts defectFacts growthFacts

/-- **CONE-T** the tail beyond the weight level `Q > 0`:
`Σ_{x : w_q(x − y) ≥ Q} |u(t, x)|² ≤ min(1, exp(2|t| B_q)/Q²)`. -/
theorem coneTail : ConeTailStatement := coneTail_of conjugationFacts defectFacts growthFacts

/-- **CONE-A** the amplitude at every site: `|u(t, x)| ≤ min(1, exp(|t| B_q)/w_q(x − y))`. -/
theorem coneAmplitude : ConeAmplitudeStatement := coneAmplitude_of conjugationFacts defectFacts growthFacts

/-- **CONE-X** the exponential majorant: for `x ≥ 0` and `x/2^j < n + 2`, `exp x ≤ E_{n,j}(x)`. -/
theorem coneExp : ConeExpStatement := coneExp_of expMajorantFacts

/-- **CONE-E** the composite statement of the proposed certificate kind `hop-tail`: for `h = c/D` Hermitian and
`2|t| B′_q/2^j < n + 2`, the unit datum has exactly one solution, and every solution satisfies the bounds of CONE-T
and CONE-A with the exponentials replaced by `E_{n,j}(2|t| B′_q)` and `E_{n,j}(|t| B′_q)`. -/
theorem hopTail : HopTailStatement := hopTail_of conjugationFacts defectFacts growthFacts expMajorantFacts

end OscInt.API
