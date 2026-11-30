/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.ChebPropagation
import Blueprint.FiniteRange

/-!
# Blueprint of batch CHEB (route `docs/proof-CHEB.md`)

One proposition per part; the lead's assembly `OscInt/Front/ChebPropagationAssembly.lean` derives the seven frozen
statements from them (the parts, not the assembly, use the proved batch-FRG and batch-PRP theorems). A part that
needs another part takes it as a hypothesis, so that the parts can be proved independently.
-/

namespace OscInt.Blueprint.ChebPropagation

open OscInt.Statements

/-- **C1** The truncated exponential series is a Chebyshev sum as polynomials in `ℂ[X]`. -/
def ChebPolyFacts : Prop :=
  ∀ (a : ℝ) (M : ℕ),
    (∑ j ∈ Finset.range (M + 1),
        Polynomial.C ((Complex.I * (a : ℂ)) ^ j / (j.factorial : ℂ)) * Polynomial.X ^ j : Polynomial ℂ) =
      ∑ n ∈ Finset.range (M + 1), Polynomial.C (chebCoeff a M n) * Polynomial.Chebyshev.T ℂ n

/-- **C2** `c_n(a, M)` is real for even `n` and purely imaginary for odd `n`. -/
def ChebParityFacts : Prop :=
  ∀ (a : ℝ) (M n : ℕ), (Even n → (chebCoeff a M n).im = 0) ∧ (Odd n → (chebCoeff a M n).re = 0)

/-- **P1** Given CHEB-C, CHEB-P. -/
def ChebScalarFacts : Prop := ChebCoeffStatement → ChebScalarStatement

/-- **N1** For a Hermitian hopping, the normalised off-diagonal operator `𝒮` exists on `ℓ²` with the coordinate formula
`chebStep`, has norm at most `1`, and is symmetric. -/
def ChebStepOpFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ), IsHermitianHopping d S h →
    ∃ B : LatticeL2 d →L[ℂ] LatticeL2 d,
      (∀ (g : LatticeL2 d) (x : Fin d → ℤ), B g x = chebStep d S h (fun y => g y) x) ∧ ‖B‖ ≤ 1 ∧
        ∀ g g' : LatticeL2 d, inner ℂ (B g) g' = inner ℂ g (B g')

/-- **N2** An operator with the coordinate formula `chebStep` applies `T_n` by the coordinate recurrence `chebApply`. -/
def ChebPolyOpFacts : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ) (B : LatticeL2 d →L[ℂ] LatticeL2 d),
    (∀ (g : LatticeL2 d) (x : Fin d → ℤ), B g x = chebStep d S h (fun y => g y) x) →
      ∀ (n : ℕ) (g : LatticeL2 d) (x : Fin d → ℤ),
        (Polynomial.aeval B (Polynomial.Chebyshev.T ℂ n)) g x = chebApply d S h n (fun y => g y) x

/-- **N3** For a symmetric operator of norm at most `1`, `‖T_n(B) g‖ ≤ ‖g‖`. -/
def ChebContractFacts : Prop :=
  ∀ (d : ℕ) (B : LatticeL2 d →L[ℂ] LatticeL2 d), ‖B‖ ≤ 1 →
    (∀ g g' : LatticeL2 d, inner ℂ (B g) g' = inner ℂ g (B g')) →
      ∀ (n : ℕ) (g : LatticeL2 d), ‖(Polynomial.aeval B (Polynomial.Chebyshev.T ℂ n)) g‖ ≤ ‖g‖

/-- **E1** Given C1, N1, N2 and N3, CHEB-E. -/
def ChebPropFacts : Prop :=
  ChebPolyFacts → ChebStepOpFacts → ChebPolyOpFacts → ChebContractFacts → ChebPropagationStatement

/-- **R1** Given N1 and N2, CHEB-R. -/
def ChebHalfFacts : Prop := ChebStepOpFacts → ChebPolyOpFacts → ChebHalfDepthStatement

/-- **X1** CHEB-X itself (algebra; no Hermitian hypothesis). -/
def ChebIntFacts : Prop := ChebRecurrenceStatement

/-- **M1** Given CHEB-E and CHEB-X, CHEB-M. -/
def ChebModFacts : Prop := ChebPropagationStatement → ChebRecurrenceStatement → HopChebModulusStatement

end OscInt.Blueprint.ChebPropagation
