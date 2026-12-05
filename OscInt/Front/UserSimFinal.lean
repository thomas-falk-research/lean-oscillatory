/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.UserSimAssembly
import OscInt.Front.UserSimParts

/-!
# Batch USIM: the final theorem

Route `docs/proof-USIM.md`; blueprint `Blueprint/UserSim.lean`; the assembly `OscInt/Front/UserSimAssembly.lean`
(HOP-E, `OscInt.API.hopEntry`, at the data of the batch); the parts in `OscInt/Front/UserSimParts.lean`.
-/

namespace OscInt.API

open OscInt.Statements OscInt.UserSimAux

/-- **USER-SIM-1** The owner's problem `i ψ′ = H_phys ψ`,
`(H_phys ψ)_n = (1/3) ψ_n + (−1 + i/2) ψ_{n−1} + (−1 − i/2) ψ_{n+1}`, `ψ(0) = δ_{−2}`, written as `u′ = i H u` with
`H = −H_phys`, has exactly one solution, and every solution satisfies at `t = 1/5` and the site `−1`:
`110297178/10⁹ ≤ Re u ≤ 110297323/10⁹`, `188111587/10⁹ ≤ Im u ≤ 188111731/10⁹` and
`475514366/10¹⁰ ≤ |u|² ≤ 475515229/10¹⁰`. -/
theorem userSimOne : UserSimOneStatement :=
  userSimOne_of dataFacts numeratorFacts massFacts arithmeticFacts

end OscInt.API
