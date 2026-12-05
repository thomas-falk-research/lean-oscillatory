/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.UserSim

/-!
# Blueprint of batch USIM (route `docs/proof-USIM.md`)

One proposition per part; the assembly `OscInt/Front/UserSimAssembly.lean` derives the frozen statement from them and
from the proved HOP-E (`OscInt.API.hopEntry`). The parts are closed facts about the frozen definitions at the data of
the batch (`c(0) = −2`, `c(+1) = 6 − 3i`, `c(−1) = 6 + 3i` as Gaussian integers, `D = 6`, `a = 1`, `b = 5`,
`y = −2`, `x = −1`, `N = 8`) and one piece of arithmetic about an arbitrary complex number; no part mentions a
solution.
-/

namespace OscInt.Blueprint.UserSim

open OscInt.Statements

/-- The numerators of the batch over `D = 6`, so that `c/D = −h_phys` on the offsets: `c(0) = −2`, `c(+1) = 6 − 3i`,
`c(−1) = 6 + 3i`, and `0` elsewhere. -/
def usimC (z : Fin 1 → ℤ) : GaussianInt :=
  if z 0 = 0 then ⟨-2, 0⟩ else if z 0 = 1 then ⟨6, -3⟩ else if z 0 = -1 then ⟨6, 3⟩ else 0

/-- **U1** The data facts HOP-E asks for: the generator `−h_phys` is Hermitian on `{−1, 0, +1}`, and it is `c/D`
with `D = 6`. -/
def UsimDataFacts : Prop :=
  IsHermitianHopping 1 userSimOffsets (fun z => -userSimPhysHopping z) ∧
    ∀ z ∈ userSimOffsets, (fun z => -userSimPhysHopping z) z = GaussianInt.toComplex (usimC z) / ((6 : ℕ) : ℂ)

/-- **U2** The Gaussian-integer Taylor numerator of degree 8 at the detector `−1` (`t = 1/5`, `D = 6`, source `−2`):
`A₈(−1) = 2917798169286576 + 4976296804995312 i`. -/
def UsimNumeratorFacts : Prop :=
  gaussTaylorNum 1 userSimOffsets usimC 6 1 5 (fun _ => -2) 8 (fun _ => -1) = ⟨2917798169286576, 4976296804995312⟩

/-- **U3** The rational mass: `Σ_{z ∈ S} (|Re c z| + |Im c z|)/D = 20/6 = 10/3`. -/
def UsimMassFacts : Prop := gaussMass 1 userSimOffsets usimC 6 = 10 / 3

/-- **U4** Arithmetic (no solution, no lattice): for every complex `w`, the six clauses of HOP-E with the centre
`P = toComplex ⟨A, B⟩ / ((5 · 6)^8 · 8!)` and the radius `r = hopRadius (10/3) (1/5) 8` give the six clauses of
USER-SIM-1. Stated with the casts exactly as HOP-E produces them. -/
def UsimArithmeticFacts : Prop :=
  ∀ w : ℂ,
    let P : ℂ := GaussianInt.toComplex ⟨2917798169286576, 4976296804995312⟩ /
      ((((5 * 6 : ℕ) : ℂ)) ^ 8 * ((Nat.factorial 8 : ℕ) : ℂ))
    let r : ℝ := hopRadius (10 / 3) (((1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ)) 8
    (|w.re - P.re| ≤ r ∧ |w.im - P.im| ≤ r ∧ ‖P‖ - r ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖P‖ + r) ∧
      (max 0 (‖P‖ - r)) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (min 1 (‖P‖ + r)) ^ 2) →
    110297178 / 1000000000 ≤ w.re ∧ w.re ≤ 110297323 / 1000000000 ∧
      188111587 / 1000000000 ≤ w.im ∧ w.im ≤ 188111731 / 1000000000 ∧
      475514366 / 10000000000 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ 475515229 / 10000000000

end OscInt.Blueprint.UserSim
