/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.SplitTaylor
import Blueprint.FiniteRange

/-!
# Blueprint of batch SPLIT (route `docs/proof-SPLIT.md`)

One proposition per part; the lead's assembly `OscInt/Front/SplitTaylorAssembly.lean` derives the three frozen
statements from them and from the proved batch-FRG and batch-PRP theorems.
-/

namespace OscInt.Blueprint.SplitTaylor

open OscInt.Statements OscInt.Blueprint.FiniteRange

/-- **S1** SPLIT-T itself (from the proved F-op, F-sym, F-pow, P-delta and P-supp). -/
def WalkPairFacts : Prop := SplitWalkStatement

/-- **S2** The moment form of FRG-T: for an operator with the coordinate formula all of whose solutions keep their
norm, `‖u(t) − Σ_{k≤N} (it)^k/k! Aᵏ f‖ ≤ |t|^{N+1}/(N+1)! ‖A^{N+1} f‖`. -/
def MomentTaylorFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d), IsHopOp d S h A →
    (∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u → ∀ t : ℝ, ‖u t‖ = ‖f‖) →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u → ∀ (t : ℝ) (N : ℕ),
      ‖u t - ∑ k ∈ Finset.range (N + 1), ((Complex.I * t) ^ k / (k.factorial : ℂ)) • (A ^ k) f‖ ≤
        |t| ^ (N + 1) / ((N + 1).factorial : ℝ) * ‖(A ^ (N + 1)) f‖

/-- **S3** Given S2, the pairing bound at a site: for a Hermitian hopping and a solution started at `δ_y`,
`|u(t, x) − p_{N+M+1}(x)| ≤ |t|^{N+M+2}/(N+M+2)! ‖A^{N+1} δ_y‖ ‖A^{M+1} δ_x‖` (norms in `ℓ²`). -/
def MomentPairFacts : Prop :=
  MomentTaylorFacts →
    ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
      ∀ A : LatticeL2 d →L[ℂ] LatticeL2 d, IsHopOp d S h A →
        ∀ (y : Fin d → ℤ) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
          ∀ (t : ℝ) (N M : ℕ) (x : Fin d → ℤ),
            ‖u t x - hopTaylor d S h (siteDelta d y) t (N + M + 1) x‖ ≤
              |t| ^ (N + M + 2) / ((N + M + 2).factorial : ℝ) *
                ‖(A ^ (N + 1)) (lp.single 2 y (1 : ℂ) : LatticeL2 d)‖ *
                ‖(A ^ (M + 1)) (lp.single 2 x (1 : ℂ) : LatticeL2 d)‖

/-- **S4** The `ℓ²` norm of `Aᵏ δ_y` is the square root of the finite sum of `|(Hᵏ δ_y)(s)|²` over `R_k(y)`. -/
def NormSumFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d), IsHopOp d S h A →
    ∀ (y : Fin d → ℤ) (k : ℕ),
      ‖(A ^ k) (lp.single 2 y (1 : ℂ) : LatticeL2 d)‖ =
        Real.sqrt (∑ s ∈ hopReach d S y k, ‖(hopApply d S h)^[k] (siteDelta d y) s‖ ^ 2)

end OscInt.Blueprint.SplitTaylor
