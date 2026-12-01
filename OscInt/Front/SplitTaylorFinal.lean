/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.SplitTaylorAssembly
import OscInt.Front.SplitTaylorWalk
import OscInt.Front.SplitTaylorMoment

/-!
# Batch SPLIT: the final theorems

Route `docs/proof-SPLIT.md`; blueprint `Blueprint/SplitTaylor.lean`; the lead's assembly
`OscInt/Front/SplitTaylorAssembly.lean`. Parts: `SplitTaylorWalk.lean` (S1, S4, by a proof agent) and
`SplitTaylorMoment.lean` (S2, S3, by a proof agent).
-/

namespace OscInt.API

open OscInt.Statements OscInt.SplitTaylorAux

/-- **SPLIT-T** for a Hermitian hopping, half-depth walks:
`(H^{p+q} δ_y)(x) = Σ_{s ∈ R_p(x)} conj((H^p δ_x)(s)) (H^q δ_y)(s)`. -/
theorem splitWalk : SplitWalkStatement := splitWalk_of walkPairFacts

/-- **SPLIT-G** the same identity for the Gaussian-integer walk numerators of a Hermitian `c`. -/
theorem splitGaussWalk : SplitGaussWalkStatement := splitGaussWalk_of walkPairFacts

/-- **RES-M** for a Hermitian hopping and a solution with `u(0) = δ_y`, the moment radius
`|u(t, x) − p_{N+M+1}(x)| ≤ |t|^{N+M+2}/(N+M+2)! ‖H^{N+1} δ_y‖ ‖H^{M+1} δ_x‖`. -/
theorem splitMoment : SplitMomentStatement := splitMoment_of momentTaylorFacts momentPairFacts normSumFacts

end OscInt.API
