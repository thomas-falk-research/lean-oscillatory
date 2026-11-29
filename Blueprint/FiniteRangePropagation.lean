/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRangePropagation

/-!
# Blueprint of batch PRP (route `docs/proof-PRP.md`)

One proposition per part; the lead's assembly `OscInt/Front/FiniteRangePropagationAssembly.lean` derives the five
frozen statements from them and from the proved batch-FRG theorems.
-/

namespace OscInt.Blueprint.FiniteRangePropagation

open OscInt.Statements

/-- **P-delta** The coordinates of `lp.single 2 y 1` are `siteDelta d y`, and its norm is `1`. -/
def DeltaFacts : Prop :=
  ∀ (d : ℕ) (y : Fin d → ℤ),
    (fun x => (lp.single 2 y (1 : ℂ) : LatticeL2 d) x) = siteDelta d y ∧ ‖(lp.single 2 y (1 : ℂ) : LatticeL2 d)‖ = 1

/-- **P-enc** PROP-P itself (from FRG-T and FRG-N). -/
def EncFacts : Prop := FiniteRangeEnclosureStatement

/-- **P-supp** The iterates of the unit datum vanish outside the reachable sets, which increase with `k` and contain
`y`. -/
def SuppFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (y : Fin d → ℤ),
    (∀ (k : ℕ) (x : Fin d → ℤ), x ∉ hopReach d S y k → (hopApply d S h)^[k] (siteDelta d y) x = 0) ∧
    (∀ k N : ℕ, k ≤ N → hopReach d S y k ⊆ hopReach d S y N) ∧
    (∀ N : ℕ, y ∈ hopReach d S y N)

/-- **P-walk** With `h = c/D` on `S`, the walk numerators are `D^k` times the iterates of the unit datum. -/
def WalkFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ), 0 < D →
    (∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) →
    ∀ (y : Fin d → ℤ) (k : ℕ) (x : Fin d → ℤ),
      GaussianInt.toComplex (gaussWalk d S c y k x) = (D : ℂ) ^ k * (hopApply d S h)^[k] (siteDelta d y) x

/-- **P-rec** PROP-R itself (from P-walk). -/
def RecFacts : Prop := FiniteRangeRecurrenceStatement

/-- **P-lip** For a Hermitian hopping, every solution is Lipschitz in time with constant `M ‖f‖`. -/
def LipFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      ∀ t s : ℝ, ‖u t - u s‖ ≤ |t - s| * hopMass d S h * ‖f‖

/-- **P-duh** For Hermitian `h`, `g` on one `S` and solutions of one datum, `‖u s − v s‖ ≤ |s| M_{h−g} ‖f‖`. -/
def DuhamelFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h g : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    IsHermitianHopping d S g →
    ∀ (f : LatticeL2 d) (u v : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u →
      IsFiniteRangeSolution d S g f v → ∀ s : ℝ, ‖u s - v s‖ ≤ |s| * hopMass d S (h - g) * ‖f‖

/-- **P-mass** `M ≤ M'` for `h = c/D` on `S`, and the radius is monotone in a nonnegative mass. -/
def MassFacts : Prop :=
  (∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → GaussianInt) (D : ℕ), 0 < D →
    (∀ z ∈ S, h z = GaussianInt.toComplex (c z) / (D : ℂ)) → hopMass d S h ≤ gaussMass d S c D) ∧
  (∀ (M M' t : ℝ) (N : ℕ), 0 ≤ M → M ≤ M' → hopRadius M t N ≤ hopRadius M' t N)

end OscInt.Blueprint.FiniteRangePropagation
