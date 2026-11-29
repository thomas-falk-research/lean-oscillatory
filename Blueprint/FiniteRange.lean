/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.FiniteRange

/-!
# Blueprint of batch FRG (route `docs/proof-FRG.md`)

One proposition per part; the lead's assembly `OscInt/Front/FiniteRangeAssembly.lean` derives the four frozen
statements from them. `A` is any bounded operator with the coordinate formula of `hopApply` (`IsHopOp`).
-/

namespace OscInt.Blueprint.FiniteRange

open OscInt.Statements

/-- `A` acts on `ℓ²(ℤ^d)` by the coordinate formula `(A g)(x) = Σ_{z∈S} h(z) g(x − z)`. -/
def IsHopOp (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d) : Prop :=
  ∀ (g : LatticeL2 d) (x : Fin d → ℤ), A g x = hopApply d S h (fun y => g y) x

/-- **F-op** The hopping operator exists as a bounded operator on `ℓ²(ℤ^d)` with norm at most `M`. -/
def OpFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ),
    ∃ A : LatticeL2 d →L[ℂ] LatticeL2 d, IsHopOp d S h A ∧ ‖A‖ ≤ hopMass d S h

/-- **F-exp** `t ↦ exp(t · iA) f` is a solution, for any operator with the coordinate formula. -/
def ExpSolutionFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d), IsHopOp d S h A →
    ∀ f : LatticeL2 d, IsFiniteRangeSolution d S h f (fun t => NormedSpace.exp (t • (Complex.I • A)) f)

/-- **F-unique** Two solutions with the same datum coincide. -/
def UniqueFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (f : LatticeL2 d) (u v : ℝ → LatticeL2 d),
    IsFiniteRangeSolution d S h f u → IsFiniteRangeSolution d S h f v → u = v

/-- **F-sym** For a Hermitian hopping the operator is symmetric: `⟨A g, g'⟩ = ⟨g, A g'⟩`. -/
def SymmFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ A : LatticeL2 d →L[ℂ] LatticeL2 d, IsHopOp d S h A →
      ∀ g g' : LatticeL2 d, inner ℂ (A g) g' = inner ℂ g (A g')

/-- **F-norm** For a symmetric operator with the coordinate formula, every solution keeps its norm. -/
def NormFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d), IsHopOp d S h A →
    (∀ g g' : LatticeL2 d, inner ℂ (A g) g' = inner ℂ g (A g')) →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u → ∀ t : ℝ, ‖u t‖ = ‖f‖

/-- **F-pow** The powers of the operator act by the iterated coordinate formula. -/
def PowFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d), IsHopOp d S h A →
    ∀ (k : ℕ) (g : LatticeL2 d) (x : Fin d → ℤ), (A ^ k) g x = (hopApply d S h)^[k] (fun y => g y) x

/-- **F-taylor** The Taylor remainder in `ℓ²`, for an operator of norm at most `M` all of whose solutions keep their
norm: `‖u(t) − Σ_{k≤N} (it)^k/k! Aᵏ f‖ ≤ (|t| M)^{N+1}/(N+1)! ‖f‖`. -/
def TaylorFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (A : LatticeL2 d →L[ℂ] LatticeL2 d), IsHopOp d S h A →
    ‖A‖ ≤ hopMass d S h →
    (∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u → ∀ t : ℝ, ‖u t‖ = ‖f‖) →
    ∀ (f : LatticeL2 d) (u : ℝ → LatticeL2 d), IsFiniteRangeSolution d S h f u → ∀ (t : ℝ) (N : ℕ),
      ‖u t - ∑ k ∈ Finset.range (N + 1), ((Complex.I * t) ^ k / (k.factorial : ℂ)) • (A ^ k) f‖ ≤
        (|t| * hopMass d S h) ^ (N + 1) / ((N + 1).factorial : ℝ) * ‖f‖

/-- **F-conv** The coordinates of `exp(t · iA) f` are the kernel convolution, absolutely convergent. -/
def KernelConvFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∀ A : LatticeL2 d →L[ℂ] LatticeL2 d, IsHopOp d S h A →
      ∀ (f : LatticeL2 d) (t : ℝ) (x : Fin d → ℤ),
        Summable (fun y => ‖hopKernel d S h t (x - y) * f y‖) ∧
          NormedSpace.exp (t • (Complex.I • A)) f x = ∑' y, hopKernel d S h t (x - y) * f y

end OscInt.Blueprint.FiniteRange
