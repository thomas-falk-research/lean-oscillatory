/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.SimEntry

/-!
# Blueprint of batch SIM (route `docs/proof-SIM.md`)

One proposition per part; the assembly `OscInt/Front/SimEntryAssembly.lean` derives the two frozen statements from
them and from the proved HOP-E (`OscInt.API.hopEntry`). The parts are closed facts about the frozen definitions at
the data of the batch (`c = 1` as Gaussian integers, `D = 1`, `a = 1`, `b = 10`, `y = 0`, `x = +1`) and one piece of
arithmetic about an arbitrary complex number; no part mentions a solution.
-/

namespace OscInt.Blueprint.SimEntry

open OscInt.Statements

/-- The numerators of the batch: `c = 1` on every offset, as Gaussian integers. -/
def simC (_ : Fin 1 → ℤ) : GaussianInt := 1

/-- **S1** The data facts HOP-E asks for: the hopping `1` is Hermitian on `{+1, −1}`, and it is `c/D` with `c = 1`,
`D = 1`. -/
def SimDataFacts : Prop :=
  IsHermitianHopping 1 simChainOffsets (fun _ => 1) ∧
    ∀ z ∈ simChainOffsets, (fun _ => (1 : ℂ)) z = GaussianInt.toComplex (simC z) / ((1 : ℕ) : ℂ)

/-- **S2** The two Gaussian-integer Taylor numerators at the detector `+1` (`t = 1/10`, `D = 1`):
`A₂(+1) = 20 i` and `A₈(+1) = 401187357200 i`. -/
def SimNumeratorFacts : Prop :=
  gaussTaylorNum 1 simChainOffsets simC 1 1 10 0 2 (fun _ => 1) = ⟨0, 20⟩ ∧
    gaussTaylorNum 1 simChainOffsets simC 1 1 10 0 8 (fun _ => 1) = ⟨0, 401187357200⟩

/-- **S3** The rational mass: `Σ_{z ∈ S} (|Re c z| + |Im c z|)/D = 2`. -/
def SimMassFacts : Prop := gaussMass 1 simChainOffsets simC 1 = 2

/-- **S4** Arithmetic (no solution, no lattice): for every complex `w`, the six clauses of HOP-E with the centre
`P = toComplex ⟨0, A⟩ / ((10 · 1)^N N!)` and the radius `r = hopRadius 2 (1/10) N` give the four clauses of
SIM-ENTRY-2 (`N = 2`, `A = 20`) and of SIM-ENTRY-8 (`N = 8`, `A = 401187357200`). Stated with the casts exactly as
HOP-E produces them. -/
def SimArithmeticFacts : Prop :=
  (∀ w : ℂ,
    let P : ℂ := GaussianInt.toComplex ⟨0, 20⟩ / ((((10 * 1 : ℕ) : ℂ)) ^ 2 * ((Nat.factorial 2 : ℕ) : ℂ))
    let r : ℝ := hopRadius 2 (((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) 2
    (|w.re - P.re| ≤ r ∧ |w.im - P.im| ≤ r ∧ ‖P‖ - r ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖P‖ + r) ∧
      (max 0 (‖P‖ - r)) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (min 1 (‖P‖ + r)) ^ 2) →
    |w.re| ≤ 1 / 750 ∧ |w.im - 1 / 10| ≤ 1 / 750 ∧ 1369 / 140625 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ 1444 / 140625) ∧
  (∀ w : ℂ,
    let P : ℂ := GaussianInt.toComplex ⟨0, 401187357200⟩ /
      ((((10 * 1 : ℕ) : ℂ)) ^ 8 * ((Nat.factorial 8 : ℕ) : ℂ))
    let r : ℝ := hopRadius 2 (((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ)) 8
    (|w.re - P.re| ≤ r ∧ |w.im - P.im| ≤ r ∧ ‖P‖ - r ≤ ‖w‖ ∧ ‖w‖ ≤ min 1 (‖P‖ + r) ∧
      (max 0 (‖P‖ - r)) ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (min 1 (‖P‖ + r)) ^ 2) →
    |w.re| ≤ 1 / 708750000000 ∧ |w.im - 143281199 / 1440000000| ≤ 1 / 708750000000 ∧
      1273149896618849362367881 / 128595600000000000000000000 ≤ ‖w‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ 1273149896691063086663881 / 128595600000000000000000000)

end OscInt.Blueprint.SimEntry
