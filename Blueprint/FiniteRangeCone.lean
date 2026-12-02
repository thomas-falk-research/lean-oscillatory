/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangeCone
import Blueprint.FiniteRange

/-!
# Blueprint of batch CONE (route `docs/proof-CONE.md`)

One proposition per part; the assembly `OscInt/Front/FiniteRangeConeAssembly.lean` (written by an agent on the lead's route) derives the five frozen
statements from them, from the proved batch-FRG parts and from facts about the definitions that the sanity layer
already compiles (`OscInt/Front/FiniteRangeConeSanity.lean`). No unbounded operator appears: the weight enters only
through the conjugated hopping `coneHopping`, a finite-range hopping on the same offsets.
-/

namespace OscInt.Blueprint.FiniteRangeCone

open OscInt.Statements OscInt.Blueprint.FiniteRange

/-- The conjugated hopping `h_q(z) = h(z) · w_q(z)` (not Hermitian in general). -/
noncomputable def coneHopping (d : ℕ) (h : (Fin d → ℤ) → ℂ) (q : Fin d → ℝ) (z : Fin d → ℤ) : ℂ :=
  h z * ((coneWeight d q z : ℝ) : ℂ)

/-- **K1** Conjugation by the weight, on coordinate functions: for positive `q`, every centre `y`, every function
`g` and every `k`, `H_q^k (w_q(· − y) g) = w_q(· − y) · H^k g`, where `H_q` is the coordinate formula of the
conjugated hopping. Algebra only (finite sums; `w_q(a + b) = w_q(a) w_q(b)`). -/
def ConjugationFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (q : Fin d → ℝ), (∀ j, 0 < q j) →
    ∀ (y : Fin d → ℤ) (g : (Fin d → ℤ) → ℂ) (k : ℕ) (x : Fin d → ℤ),
      (hopApply d S (coneHopping d h q))^[k] (fun s => ((coneWeight d q (s - y) : ℝ) : ℂ) * g s) x =
        ((coneWeight d q (x - y) : ℝ) : ℂ) * (hopApply d S h)^[k] g x

/-- **K2** The anti-symmetric defect of a hopping operator on a symmetric offset set: for every hopping `g` (no
Hermitian hypothesis), every operator with the coordinate formula and every vector `φ`,
`|⟪φ, A φ⟫ − ⟪A φ, φ⟫| ≤ (Σ_{z ∈ S} |g(z) − conj g(−z)|) ‖φ‖²`. -/
def DefectFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → ℂ), (∀ z ∈ S, -z ∈ S) →
    ∀ A : LatticeL2 d →L[ℂ] LatticeL2 d, IsHopOp d S g A →
      ∀ φ : LatticeL2 d,
        ‖inner ℂ φ (A φ) - inner ℂ (A φ) φ‖ ≤ (∑ z ∈ S, ‖g z - (starRingEnd ℂ) (g (-z))‖) * ‖φ‖ ^ 2

/-- **K3** The energy inequality: if a bounded operator `A` on `ℓ²(ℤ^d)` has defect at most `2β`
(`|⟪φ, A φ⟫ − ⟪A φ, φ⟫| ≤ 2β ‖φ‖²` for every `φ`) and a curve satisfies `u′ = i A u` at every real time, then
`‖u(t)‖² ≤ exp(2|t|β) ‖u(0)‖²` for every real `t` (both signs). -/
def GrowthFacts : Prop :=
  ∀ (d : ℕ) (A : LatticeL2 d →L[ℂ] LatticeL2 d) (β : ℝ),
    (∀ φ : LatticeL2 d, ‖inner ℂ φ (A φ) - inner ℂ (A φ) φ‖ ≤ 2 * β * ‖φ‖ ^ 2) →
    ∀ u : ℝ → LatticeL2 d, (∀ t : ℝ, HasDerivAt u ((Complex.I • A) (u t)) t) →
      ∀ t : ℝ, ‖u t‖ ^ 2 ≤ Real.exp (2 * |t| * β) * ‖u 0‖ ^ 2

/-- **K4** CONE-X itself (real analysis: the series of `exp`, a geometric tail, and `exp x = exp(x/2^j)^{2^j}`). -/
def ExpMajorantFacts : Prop := ConeExpStatement

end OscInt.Blueprint.FiniteRangeCone
