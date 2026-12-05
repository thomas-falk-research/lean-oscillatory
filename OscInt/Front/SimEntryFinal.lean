/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.SimEntryAssembly
import OscInt.Front.SimEntryParts

/-!
# Batch SIM: the final theorems

Route `docs/proof-SIM.md`; blueprint `Blueprint/SimEntry.lean`; the assembly `OscInt/Front/SimEntryAssembly.lean`
(HOP-E, `OscInt.API.hopEntry`, at the data of the batch); the parts in `OscInt/Front/SimEntryParts.lean`.
-/

namespace OscInt.API

open OscInt.Statements OscInt.SimEntryAux

/-- **SIM-ENTRY-2** The chain `u′ = i H u`, `(H g)(x) = g(x − 1) + g(x + 1)`, `u(0) = δ₀`, has exactly one solution,
and every solution satisfies at `t = 1/10` and the site `+1`: `|Re u| ≤ 1/750`, `|Im u − 1/10| ≤ 1/750` and
`1369/140625 ≤ |u|² ≤ 1444/140625`. -/
theorem simEntryTwo : SimEntryTwoStatement :=
  simEntryTwo_of dataFacts numeratorFacts massFacts arithmeticFacts

/-- **SIM-ENTRY-8** The same chain, time and site, with the degree-8 enclosure: `|Re u| ≤ 1/708750000000`,
`|Im u − 143281199/1440000000| ≤ 1/708750000000`, and `|u|²` in an interval of width about `5.6·10⁻¹³`. -/
theorem simEntryEight : SimEntryEightStatement :=
  simEntryEight_of dataFacts numeratorFacts massFacts arithmeticFacts

end OscInt.API
