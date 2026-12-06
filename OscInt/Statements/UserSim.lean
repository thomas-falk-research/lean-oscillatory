/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangePropagation

/-!
# Batch USIM: one owner-specified amplitude and probability enclosure on the infinite chain (statement only)

Mathematics: `docs/statements.md`, "Batch USIM". Written before any Lean proof of this statement exists, to be stamped
and blind-reviewed before one is written (`CONTRIBUTING.md`; `docs/lessons.md`, rule 1). Commissioned by the owner
(`docs/decisions/2026-12-05-session23-owner-decisions-after-reconciliation.md`, point 1). It is a closed proposition
about one model; it uses the frozen definitions `IsFiniteRangeSolution` (batch FRG, and through it `hopApply`) and
`LatticeL2` (batch LS), and nothing else of the repository.

The owner's physical problem: `i ψ′ = H_phys ψ` on `ℓ²(ℤ; ℂ)`, `ℏ = 1`, with
`(H_phys ψ)_n = (1/3) ψ_n + (−1 + i/2) ψ_{n−1} + (−1 − i/2) ψ_{n+1}`, the datum `δ_{−2}`, the detector site `−1` and the
signed time `+1/5`, on the whole infinite lattice (no finite box, no boundary condition, no periodic substitute).

Translation into the repository's convention (`review/2026-12-05-session23-convention-answers.md`, rule (a)):
`u′ = i H u` with `H = −H_phys` and the time unchanged. `hopApply` reads `(H g)(x) = Σ_{z ∈ S} h(z) g(x − z)`, so the
term `ψ_{n−1}` is the offset `z = +1` and `ψ_{n+1}` is `z = −1`: `h_phys(0) = 1/3`, `h_phys(+1) = −1 + i/2`,
`h_phys(−1) = −1 − i/2`, and the statement's generator is `h = −h_phys`: `h(0) = −1/3`, `h(+1) = 1 − i/2`,
`h(−1) = 1 + i/2`. The physical coefficients are written below as given, and the negation is explicit.

* USER-SIM-1 `UserSimOneStatement`: there is exactly one solution, and every solution satisfies at `t = 1/5` and the
  site `−1`:
  `110297178/10⁹ ≤ Re u ≤ 110297323/10⁹`, `188111587/10⁹ ≤ Im u ≤ 188111731/10⁹` and
  `475514366/10¹⁰ ≤ |u|² ≤ 475515229/10¹⁰` (widths `1.45·10⁻⁷`, `1.44·10⁻⁷` and `8.63·10⁻⁸`).
  The numbers are HOP-E (`HopEntryStatement`) at `c(0) = −2`, `c(+1) = 6 − 3i`, `c(−1) = 6 + 3i`, `D = 6`, `a = 1`,
  `b = 5`, `y = −2`, `x = −1`, `N = 8`: centre `P = A₈(−1)/(30⁸ · 8!)`, mass `10/3`, radius `(2/3)⁹/9! = 4/55801305`;
  the real and imaginary ends are `Re P ∓ r` and `Im P ∓ r` rounded outward to `10⁻⁹`, and the probability ends are
  the sums of the squares of those ends rounded outward to `10⁻¹⁰` (both parts are positive on the whole box).
-/

namespace OscInt.Statements

/-- The offsets `{−1, 0, +1}` of the owner's chain, as lattice vectors `Fin 1 → ℤ`. -/
def userSimOffsets : Finset (Fin 1 → ℤ) := {fun _ => -1, fun _ => 0, fun _ => 1}

/-- The owner's physical coefficients in the orientation of `hopApply`, `(H_phys g)(x) = Σ_z h_phys(z) g(x − z)`:
`h_phys(0) = 1/3`, `h_phys(+1) = −1 + i/2` (the term `ψ_{n−1}`), `h_phys(−1) = −1 − i/2` (the term `ψ_{n+1}`), and `0`
at every other offset. -/
noncomputable def userSimPhysHopping (z : Fin 1 → ℤ) : ℂ :=
  if z 0 = 0 then 1 / 3
  else if z 0 = 1 then -1 + Complex.I / 2
  else if z 0 = -1 then -1 - Complex.I / 2
  else 0

/-- `u` solves the owner's problem in the repository's convention: `u′ = i H u` on `ℓ²(ℤ)` with `H = −H_phys`, that is
the hopping `z ↦ −h_phys(z)` on `{−1, 0, +1}`, and `u(0) = δ_{−2}`, in the solution sense of batch FRG. -/
def IsUserSimSolution (u : ℝ → LatticeL2 1) : Prop :=
  IsFiniteRangeSolution 1 userSimOffsets (fun z => -userSimPhysHopping z) (lp.single 2 (fun _ => -2) 1) u

/-- **USER-SIM-1** The owner's problem `i ψ′ = H_phys ψ`,
`(H_phys ψ)_n = (1/3) ψ_n + (−1 + i/2) ψ_{n−1} + (−1 − i/2) ψ_{n+1}`, `ψ(0) = δ_{−2}`, written as `u′ = i H u` with
`H = −H_phys`, has exactly one solution, and every solution satisfies at `t = 1/5` and the site `−1`:
`110297178/10⁹ ≤ Re u ≤ 110297323/10⁹`, `188111587/10⁹ ≤ Im u ≤ 188111731/10⁹` and
`475514366/10¹⁰ ≤ |u|² ≤ 475515229/10¹⁰`. -/
def UserSimOneStatement : Prop :=
  (∃! u : ℝ → LatticeL2 1, IsUserSimSolution u) ∧
    ∀ u : ℝ → LatticeL2 1, IsUserSimSolution u →
      110297178 / 1000000000 ≤ (u (1 / 5) (fun _ => -1)).re ∧
        (u (1 / 5) (fun _ => -1)).re ≤ 110297323 / 1000000000 ∧
        188111587 / 1000000000 ≤ (u (1 / 5) (fun _ => -1)).im ∧
        (u (1 / 5) (fun _ => -1)).im ≤ 188111731 / 1000000000 ∧
        475514366 / 10000000000 ≤ ‖u (1 / 5) (fun _ => -1)‖ ^ 2 ∧
        ‖u (1 / 5) (fun _ => -1)‖ ^ 2 ≤ 475515229 / 10000000000

theorem statement_pin_UserSimOne : UserSimOneStatement = UserSimOneStatement := rfl

end OscInt.Statements
