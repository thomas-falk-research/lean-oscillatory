/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import OscInt.Statements.SparseOrders

/-! # Interfaces of the ORD proofs. See docs/proof-ORD.md. -/

namespace OscInt.Blueprint.SparseOrders
open OscInt.Statements

/-- O1. Recover every tuple on a key fiber, including outside the scan. -/
def FiberFacts : Prop :=
  ∀ (d m : ℕ) (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ), OrderInverse Z t L b D →
    ∀ k w, orderMatches Z r w ∧ orderKey t w = k ↔
      orderAccept Z r t L b D k = true ∧ orderCandidate r L b D k = w

/-- O2. Turn the local equivalence into a canonical list and account for its size. -/
def ScanFacts : Prop :=
  FiberFacts →
  ∀ (d m : ℕ) (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ) (N : ℕ),
    OrderInverse Z t L b D →
    let l := orderList Z r t L b D N
    (∀ k, k ∈ l ↔ k.natAbs ≤ N ∧ orderAccept Z r t L b D k = true) ∧ l.Nodup ∧
    (∀ w, w ∈ orderRows Z r t L b D N ↔ orderMatches Z r w ∧ (orderKey t w).natAbs ≤ N) ∧
    (orderRows Z r t L b D N).Pairwise (fun u v => orderKey t u < orderKey t v)

noncomputable def signedTerm {d m : ℕ} (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ)
    (t : Fin m → ℤ) (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ)
    (A : (Fin m → ℤ) → Fin (m+1) → ℂ) (k : ℤ) : ℂ :=
  if orderAccept Z r t L b D k then ∏ j, A (orderCandidate r L b D k) j else 0

/-- O3. Transfer a sum back to the full tuple space without a convergence assumption there. -/
def TransferFacts : Prop :=
  FiberFacts →
  ∀ (d m : ℕ) (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ)
    (A : (Fin m → ℤ) → Fin (m+1) → ℂ) (z : ℂ), OrderInverse Z t L b D →
    HasSum (signedTerm Z r t L b D A) z → HasSum (orderTerm Z r A) z

/-- O4. Verify all hypotheses of the previously proved two-sided estimate. -/
def WindowFacts : Prop :=
  FiberFacts → ScanFacts →
  ∀ (d m : ℕ) (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ) (N : ℕ) (x g : ℝ)
    (A B : (Fin m → ℤ) → Fin (m+1) → ℂ),
    OrderInverse Z t L b D → OrderBounds Z r t N x g A B →
    let c := orderCandidate r L b D
    let f := signedTerm Z r t L b D A
    SparseWindow (m+1) N g (orderList Z r t L b D N).toFinset f (A ∘ c) (B ∘ c) ∧
    SparseExterior N x f

/-- O5. Recurrence and absolute convergence, independently of the stopping rule. -/
def SeriesFacts : Prop :=
  ∀ (p : ℕ) (q : ℝ), 0 ≤ q →
    (∀ j, pairStep p q j = pairTerm p q j) ∧ Summable (pairTerm p q)

/-- O6. The first omitted term controls the remainder, even at equality of the ratio. -/
def AlternatingFacts : Prop :=
  SeriesFacts → ∀ (z : ℂ) (k : ℤ) (K : ℕ), PairDecreasing z k K →
    ‖pairPower z k * ((∑' j, pairTerm k.natAbs (Complex.normSq z) j : ℝ) : ℂ) -
        pairPartial z k K‖ ≤ ‖pairOmitted z k K‖

/-- O7. Short walks on the periodic lift. -/
def ImageFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (P R : Fin d → ℕ)
    (y x : Fin d → ℤ) (N : ℕ), PeriodWindow S P R y x N →
    ∀ j ≤ N, (hopApply d S h)^[j] (periodImpulse P y) x =
      (hopApply d S h)^[j] (siteDelta d y) x

/-- O8. Tail for the bounded periodic impulse without treating the lift as square summable. -/
def PeriodTailFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (P : Fin d → ℕ)
    (y x : Fin d → ℤ) (t : ℝ) (N : ℕ), |t| * hopMass d S h < (N : ℝ) + 2 →
    let X := |t| * hopMass d S h
    let a := periodTerm S h P y x t
    Summable a ∧ ‖(∑' j, a j) - ∑ j ∈ Finset.range (N+1), a j‖ ≤
      X ^ (N+1) / (((N+1).factorial : ℝ) * (1 - X / ((N : ℝ) + 2)))

end OscInt.Blueprint.SparseOrders
