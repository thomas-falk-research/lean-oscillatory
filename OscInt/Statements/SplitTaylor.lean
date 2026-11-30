/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangePropagation

/-!
# Batch SPLIT: half-depth walks and the moment radius for the finite-range lattice group (statements only)

Mathematics: `docs/statements.md`, "Batch SPLIT". Written, stamped and blind-reviewed before any Lean proof of these
statements exists (`CONTRIBUTING.md`; `docs/lessons.md`, rule 1). A route on paper and exact prototypes are older:
the external research packet of 2026-11-30 (work packages WP-SPLIT and WP-RESIDUAL), recorded in
`review/2026-11-30-session20-packet-answers.md` (section 6). Every statement reuses the frozen definitions of batches
FRG and PRP (`hopApply`, `IsHermitianHopping`, `IsFiniteRangeSolution`, `siteDelta`, `hopReach`, `hopTaylor`,
`gaussWalk`), whose statements are machine-checked as stated.

Notation: `H` is the coordinate formula `(H g)(x) = Σ_{z ∈ S} h(z) g(x − z)`, `H^k` its `k`-fold application, `δ_y`
the unit datum at `y`, `R_m(x)` (`hopReach`) the sites reachable from `x` in at most `m` hops of `S`.
* SPLIT-T `SplitWalkStatement`: for Hermitian `h`, sites `x`, `y` and all `p`, `q`:
  `(H^{p+q} δ_y)(x) = Σ_{s ∈ R_p(x)} conj((H^p δ_x)(s)) (H^q δ_y)(s)`.
* SPLIT-G `SplitGaussWalkStatement`: the same for the Gaussian-integer walk numerators of PROP-R, for `c` with
  `S = −S` and `c(−z) = conj c(z)` on `S`: `W_{p+q}(x) = Σ_{s ∈ R_p(x)} conj(V_p(s)) U_q(s)`, `V` the walk from `x`,
  `U` the walk from `y`.
* RES-M `SplitMomentStatement`: for Hermitian `h`, every solution `u` with `u(0) = δ_y`, real `t`, all `N`, `M` and
  sites `x`: `|u(t, x) − p_{N+M+1}(x)| ≤ |t|^{N+M+2}/(N+M+2)! · ‖H^{N+1} δ_y‖ · ‖H^{M+1} δ_x‖`, `p_K` the Taylor
  polynomial of PRP (`hopTaylor`) and the norms `ℓ²` norms of finitely supported functions, written as finite sums
  over the reach sets.

Modelling choices: the infinite lattice `ℤ^d`; scalar hopping; `d = 0`, `S = ∅` and `p = 0` or `q = 0` included. The
identities are statements about the mathematical walks, not about any program.
-/

namespace OscInt.Statements

/-- **SPLIT-T** Half-depth walks for a Hermitian hopping: `(H^{p+q} δ_y)(x)` is the inner product of `H^p δ_x` and
`H^q δ_y`, summed over the sites reachable from `x` in at most `p` hops. -/
def SplitWalkStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (x y : Fin d → ℤ) (p q : ℕ),
      (hopApply d S h)^[p + q] (siteDelta d y) x =
        ∑ s ∈ hopReach d S x p,
          (starRingEnd ℂ) ((hopApply d S h)^[p] (siteDelta d x) s) * (hopApply d S h)^[q] (siteDelta d y) s

theorem statement_pin_SplitWalk : SplitWalkStatement = SplitWalkStatement := rfl

/-- **SPLIT-G** Half-depth walks for the Gaussian-integer numerators of PROP-R: if `S = −S` and `c(−z) = conj c(z)` on
`S`, then `W_{p+q}(x) = Σ_{s ∈ R_p(x)} conj(V_p(s)) U_q(s)`, with `V` the walk from `x` and `U` the walk from `y`. -/
def SplitGaussWalkStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → GaussianInt), (∀ z ∈ S, -z ∈ S ∧ c (-z) = star (c z)) →
    ∀ (x y : Fin d → ℤ) (p q : ℕ),
      gaussWalk d S c y (p + q) x =
        ∑ s ∈ hopReach d S x p, star (gaussWalk d S c x p s) * gaussWalk d S c y q s

theorem statement_pin_SplitGaussWalk : SplitGaussWalkStatement = SplitGaussWalkStatement := rfl

/-- **RES-M** The moment radius: for a Hermitian hopping and every solution `u` with `u(0) = δ_y`,
`|u(t, x) − p_{N+M+1}(x)| ≤ |t|^{N+M+2}/(N+M+2)! · ‖H^{N+1} δ_y‖ · ‖H^{M+1} δ_x‖` for all real `t`, `N`, `M` and sites
`x`. -/
def SplitMomentStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (y : Fin d → ℤ) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
      ∀ (t : ℝ) (N M : ℕ) (x : Fin d → ℤ),
        ‖u t x - hopTaylor d S h (siteDelta d y) t (N + M + 1) x‖ ≤
          |t| ^ (N + M + 2) / ((N + M + 2).factorial : ℝ) *
            Real.sqrt (∑ s ∈ hopReach d S y (N + 1), ‖(hopApply d S h)^[N + 1] (siteDelta d y) s‖ ^ 2) *
            Real.sqrt (∑ s ∈ hopReach d S x (M + 1), ‖(hopApply d S h)^[M + 1] (siteDelta d x) s‖ ^ 2)

theorem statement_pin_SplitMoment : SplitMomentStatement = SplitMomentStatement := rfl

end OscInt.Statements
