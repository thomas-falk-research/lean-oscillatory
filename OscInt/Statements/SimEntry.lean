/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangePropagation

/-!
# Batch SIM: two concrete amplitude and probability enclosures on the infinite chain (statements only)

Mathematics: `docs/statements.md`, "Batch SIM". Written before any Lean proof of these two statements exists, to be
stamped and blind-reviewed before one is written (`CONTRIBUTING.md`; `docs/lessons.md`, rule 1). They are closed
propositions about one model; they reuse the frozen definitions of batch FRG (`OscInt/Statements/FiniteRange.lean`:
`IsFiniteRangeSolution`, through it `hopApply`) and nothing else of the repository.

The model: the chain `ℤ = ℤ¹`, the offsets `S = {+1, −1}`, the hopping `h = 1` on both, so that
`(H g)(x) = g(x − 1) + g(x + 1)`; the equation `u′(t) = i H u(t)` on `ℓ²(ℤ)` in the solution sense of batch FRG
(differentiable in the `ℓ²` norm at every real time, derivative `i H u(t)` site by site), on the whole infinite lattice
(no finite box, no boundary condition); the datum `u(0) = δ₀`; the detector site `+1`; the times `t = 1/10`.
The physical equation `i ψ′ = H_phys ψ` is the case `H = −H_phys`: here `H_phys = −H`, the nearest-neighbour hopping
`−1`. The value is `u(t, x) = iˣ Jₓ(2t)` (Bessel function), so `u(1/10, +1) = i J₁(1/5) ≈ 0.0995008 i`.
* SIM-ENTRY-2 `SimEntryTwoStatement`: there is exactly one solution, and every solution satisfies
  `|Re u(1/10, +1)| ≤ 1/750`, `|Im u(1/10, +1) − 1/10| ≤ 1/750` and
  `1369/140625 ≤ |u(1/10, +1)|² ≤ 1444/140625` (width `1/1875`). These are the numbers of HOP-E
  (`HopEntryStatement`) at `c = 1`, `D = 1`, `a = 1`, `b = 10`, `N = 2`: `A₂(+1) = 20 i`, centre `20 i/200 = i/10`,
  mass `2`, radius `(2/10)³/3! = 1/750`.
* SIM-ENTRY-8 `SimEntryEightStatement`: the same with `N = 8`: centre `143281199 i/1440000000`, radius
  `(2/10)⁹/9! = 1/708750000000`, and `|u(1/10, +1)|²` between `1273149896618849362367881/128595600000000000000000000`
  and `1273149896691063086663881/128595600000000000000000000` (width `143281199/255150000000000000000 ≈ 5.6·10⁻¹³`).

What the two statements do not distinguish, by the exact plant record of the batch: the detector `−1` in place of `+1`
(mirror symmetry: `u(t, −1) = u(t, +1)`, both statements stay true); at the precision of SIM-ENTRY-2, the one-sided
offset set `{+1}` (for it `u(1/10, +1) = i/10` exactly, which satisfies every clause of SIM-ENTRY-2; SIM-ENTRY-8 is
false for it). The amplitude clauses are what make the sign of `t` and of `h` matter: the squared modulus is the same
for `t` and `−t`, and for `h` and `−h`.
-/

namespace OscInt.Statements

/-- The nearest-neighbour offsets `{+1, −1}` of the chain `ℤ = ℤ¹`, as lattice vectors `Fin 1 → ℤ`. -/
def simChainOffsets : Finset (Fin 1 → ℤ) := {fun _ => 1, fun _ => -1}

/-- `u` solves `u′ = i H u` on `ℓ²(ℤ)` with `(H g)(x) = g(x − 1) + g(x + 1)` (hopping `1` on the offsets `±1`) and
`u(0) = δ₀`, in the solution sense of batch FRG. -/
def IsSimChainSolution (u : ℝ → LatticeL2 1) : Prop :=
  IsFiniteRangeSolution 1 simChainOffsets (fun _ => 1) (lp.single 2 0 1) u

/-- **SIM-ENTRY-2** The chain `u′ = i H u`, `(H g)(x) = g(x − 1) + g(x + 1)`, `u(0) = δ₀`, has exactly one solution, and
every solution satisfies at `t = 1/10` and the site `+1`: `|Re u| ≤ 1/750`, `|Im u − 1/10| ≤ 1/750` and
`1369/140625 ≤ |u|² ≤ 1444/140625`. -/
def SimEntryTwoStatement : Prop :=
  (∃! u : ℝ → LatticeL2 1, IsSimChainSolution u) ∧
    ∀ u : ℝ → LatticeL2 1, IsSimChainSolution u →
      |(u (1 / 10) (fun _ => 1)).re| ≤ 1 / 750 ∧
        |(u (1 / 10) (fun _ => 1)).im - 1 / 10| ≤ 1 / 750 ∧
        1369 / 140625 ≤ ‖u (1 / 10) (fun _ => 1)‖ ^ 2 ∧
        ‖u (1 / 10) (fun _ => 1)‖ ^ 2 ≤ 1444 / 140625

theorem statement_pin_SimEntryTwo : SimEntryTwoStatement = SimEntryTwoStatement := rfl

/-- **SIM-ENTRY-8** The chain `u′ = i H u`, `(H g)(x) = g(x − 1) + g(x + 1)`, `u(0) = δ₀`, has exactly one solution, and
every solution satisfies at `t = 1/10` and the site `+1`: `|Re u| ≤ 1/708750000000`,
`|Im u − 143281199/1440000000| ≤ 1/708750000000` and `|u|²` between
`1273149896618849362367881/128595600000000000000000000` and `1273149896691063086663881/128595600000000000000000000`. -/
def SimEntryEightStatement : Prop :=
  (∃! u : ℝ → LatticeL2 1, IsSimChainSolution u) ∧
    ∀ u : ℝ → LatticeL2 1, IsSimChainSolution u →
      |(u (1 / 10) (fun _ => 1)).re| ≤ 1 / 708750000000 ∧
        |(u (1 / 10) (fun _ => 1)).im - 143281199 / 1440000000| ≤ 1 / 708750000000 ∧
        1273149896618849362367881 / 128595600000000000000000000 ≤ ‖u (1 / 10) (fun _ => 1)‖ ^ 2 ∧
        ‖u (1 / 10) (fun _ => 1)‖ ^ 2 ≤ 1273149896691063086663881 / 128595600000000000000000000

theorem statement_pin_SimEntryEight : SimEntryEightStatement = SimEntryEightStatement := rfl

end OscInt.Statements
