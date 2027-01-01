/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import OscInt.Statements.SparseSeries

/-! # Batch ORD. See docs/statements.md for conventions and limitations. -/

namespace OscInt.Statements

variable {d m : ℕ}

/-- A linear integer observable of a tuple. The zero row handles the independent case. -/
def orderKey (t w : Fin m → ℤ) : ℤ := ∑ i, t i * w i

/-- Original equations, including rows outside any selected minor. -/
def orderMatches (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (w : Fin m → ℤ) : Prop :=
  ∀ a, ∑ i, Z i a * w i = r a

/-- A scaled left inverse for the columns augmented by the observable row. -/
def OrderInverse (Z : Fin m → Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ) : Prop :=
  D ≠ 0 ∧ ∀ i j, (∑ a, L i a * Z j a) + b i * t j = if i = j then D else 0

/-- Propose the component by Euclidean division. Acceptance rechecks the original system. -/
def orderCandidate (r : Fin d → ℤ) (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ)
    (D k : ℤ) : Fin m → ℤ := fun i => ((∑ a, L i a * r a) + b i * k) / D

/-- Both the displacement and the assigned key must be exact. -/
def orderAccept (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D k : ℤ) : Bool :=
  let w := orderCandidate r L b D k
  decide ((∀ a, ∑ i, Z i a * w i = r a) ∧ orderKey t w = k)

/-- Enumerate both signed endpoints and every interior integer. -/
def orderScan (N : ℕ) : List ℤ :=
  (List.range (2*N+1)).map fun i => (i : ℤ) - N

/-- Keep the accepted keys in order. -/
def orderList (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ) (N : ℕ) : List ℤ :=
  (orderScan N).filter (orderAccept Z r t L b D)

/-- Canonical list in increasing key order. -/
def orderRows (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ) (N : ℕ) : List (Fin m → ℤ) :=
  (orderList Z r t L b D N).map (orderCandidate r L b D)

/-- **ORD-INDEX** Exact fibers, complete window enumeration and strict key order. -/
def OrderIndexStatement : Prop :=
  ∀ (d m : ℕ) (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ) (N : ℕ),
    OrderInverse Z t L b D →
    (∀ k w, orderMatches Z r w ∧ orderKey t w = k ↔
      orderAccept Z r t L b D k = true ∧ orderCandidate r L b D k = w) ∧
    (∀ w, w ∈ orderRows Z r t L b D N ↔ orderMatches Z r w ∧ (orderKey t w).natAbs ≤ N) ∧
    (orderRows Z r t L b D N).Pairwise (fun u v => orderKey t u < orderKey t v)

theorem statement_pin_OrderIndex : OrderIndexStatement = OrderIndexStatement := rfl

/-- Zero off the displacement fiber. There is one additional factor for the rotation. -/
noncomputable def orderTerm (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ)
    (A : (Fin m → ℤ) → Fin (m+1) → ℂ) (w : Fin m → ℤ) : ℂ :=
  if ∀ a, ∑ i, Z i a * w i = r a then ∏ j, A w j else 0

/-- Only feasible tuples matter. One suitably small factor suffices outside the window. -/
def OrderBounds (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (N : ℕ) (x g : ℝ) (A B : (Fin m → ℤ) → Fin (m+1) → ℂ) : Prop :=
  0 < g ∧ 0 ≤ x ∧ x < (N : ℝ) + 2 ∧
  ∀ w, orderMatches Z r w →
    (∀ j, ‖A w j‖ ≤ 1) ∧
    ((orderKey t w).natAbs ≤ N → ∀ j, ‖A w j - B w j‖ ≤ 3 / g) ∧
    (N < (orderKey t w).natAbs → ∃ j,
      ‖A w j‖ ≤ x ^ (orderKey t w).natAbs / ((orderKey t w).natAbs.factorial : ℝ))

/-- **ORD-SUM** The sum over all integer tuples is approximated by the certified list. -/
def OrderSumStatement : Prop :=
  ∀ (d m : ℕ) (Z : Fin m → Fin d → ℤ) (r : Fin d → ℤ) (t : Fin m → ℤ)
    (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ) (D : ℤ) (N : ℕ) (x g : ℝ)
    (A B : (Fin m → ℤ) → Fin (m+1) → ℂ),
    OrderInverse Z t L b D → OrderBounds Z r t N x g A B →
    let rows := orderRows Z r t L b D N
    Summable (orderTerm Z r A) ∧
      ‖(∑' w, orderTerm Z r A w) - (rows.map (fun w => ∏ j, B w j)).sum‖ ≤
        2 * x ^ (N+1) / (((N+1).factorial : ℝ) * (1 - x / ((N : ℝ) + 2))) +
          (rows.length : ℝ) * ((1 + 3 / g) ^ (m+1) - 1)

theorem statement_pin_OrderSum : OrderSumStatement = OrderSumStatement := rfl

/-- Signed order chooses the directed weight. -/
noncomputable def pairPower (z : ℂ) (k : ℤ) : ℂ :=
  (Complex.I * (if k < 0 then star z else z)) ^ k.natAbs

/-- Closed form of the signed real term before the common complex multiplier. -/
noncomputable def pairTerm (p : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (q ^ j / ((j.factorial : ℝ) * ((p+j).factorial : ℝ)))

/-- Exact rational recurrence viewed in the reals. -/
noncomputable def pairStep (p : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => 1 / (p.factorial : ℝ)
  | j+1 => -q * pairStep p q j / (((j+1 : ℕ) : ℝ) * ((p+j+1 : ℕ) : ℝ))

/-- Multiply once, before final component rounding. -/
noncomputable def pairPartial (z : ℂ) (k : ℤ) (K : ℕ) : ℂ :=
  pairPower z k * ↑(∑ j ∈ Finset.range K, pairStep k.natAbs (Complex.normSq z) j)

/-- The first omitted term, including its direction and scale. -/
noncomputable def pairOmitted (z : ℂ) (k : ℤ) (K : ℕ) : ℂ :=
  pairPower z k * ↑(pairStep k.natAbs (Complex.normSq z) K)

/-- The first omitted term need only dominate its successors. -/
def PairDecreasing (z : ℂ) (k : ℤ) (K : ℕ) : Prop :=
  Complex.normSq z ≤ ((K+1 : ℕ) : ℝ) * ((k.natAbs+K+1 : ℕ) : ℝ)

/-- Coordinate test on the omitted term and on the final rounding. -/
def PairTicks (z : ℂ) (k : ℤ) (K : ℕ) (g : ℝ) (B : ℂ) : Prop :=
  0 < g ∧ |(pairOmitted z k K).re| + |(pairOmitted z k K).im| ≤ 1 / g ∧
    |(pairPartial z k K).re - B.re| ≤ 1 / g ∧ |(pairPartial z k K).im - B.im| ≤ 1 / g

/-- **ORD-PAIR** Signed pair recurrence, absolute summability, alternating remainder and rounding. -/
def OrderPairStatement : Prop :=
  ∀ (z : ℂ) (k : ℤ) (K : ℕ),
    let f := pairTerm k.natAbs (Complex.normSq z)
    let exactValue := pairPower z k * ((∑' j, f j : ℝ) : ℂ)
    (∀ j, pairStep k.natAbs (Complex.normSq z) j = f j) ∧ Summable f ∧
    (PairDecreasing z k K →
      ‖exactValue - pairPartial z k K‖ ≤ ‖pairOmitted z k K‖ ∧
      ∀ (g : ℝ) (B : ℂ), PairTicks z k K g B → ‖exactValue - B‖ ≤ 3 / g)

theorem statement_pin_OrderPair : OrderPairStatement = OrderPairStatement := rfl

/-- Lift one periodic impulse. Periods need not be equal across axes. -/
def periodImpulse (P : Fin d → ℕ) (y x : Fin d → ℤ) : ℂ :=
  if ∀ i, (P i : ℤ) ∣ (x i - y i) then 1 else 0

/-- A detector-specific sufficient separation from every other image. -/
def PeriodWindow (S : Finset (Fin d → ℤ)) (P R : Fin d → ℕ) (y x : Fin d → ℤ) (N : ℕ) : Prop :=
  (∀ z ∈ S, ∀ i, (z i).natAbs ≤ R i) ∧ ∀ i, N * R i + (x i - y i).natAbs < P i

/-- Taylor term of the periodic recurrence with coincident directed offsets added. -/
noncomputable def periodTerm (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (P : Fin d → ℕ) (y x : Fin d → ℤ) (t : ℝ) (j : ℕ) : ℂ :=
  (Complex.I * t) ^ j / (j.factorial : ℂ) * (hopApply d S h)^[j] (periodImpulse P y) x

/-- **ORD-PERIOD** No image through degree N and a full series comparison with the infinite impulse. -/
def OrderPeriodStatement : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (P R : Fin d → ℕ)
    (y x : Fin d → ℤ) (t : ℝ) (N : ℕ),
    IsHermitianHopping d S h → PeriodWindow S P R y x N → |t| * hopMass d S h < (N : ℝ) + 2 →
    (∀ j ≤ N, (hopApply d S h)^[j] (periodImpulse P y) x =
      (hopApply d S h)^[j] (siteDelta d y) x) ∧
    Summable (periodTerm S h P y x t) ∧
    (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
    ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
      let X := |t| * hopMass d S h
      ‖u t x - ∑' j, periodTerm S h P y x t j‖ ≤
        hopRadius (hopMass d S h) t N +
          X ^ (N+1) / (((N+1).factorial : ℝ) * (1 - X / ((N : ℝ) + 2)))

theorem statement_pin_OrderPeriod : OrderPeriodStatement = OrderPeriodStatement := rfl

end OscInt.Statements
