/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.ChebPropagation

/-! # Batch CHEB: the lead's assembly of the seven statements from the blueprint parts (route `docs/proof-CHEB.md`) -/

namespace OscInt.ChebPropagationAux

open OscInt.Statements OscInt.Blueprint.ChebPropagation

/-- CHEB-C: C1 evaluated at the real point `x` (`complex_ofReal_eval_T`), and C2. -/
theorem chebCoeff_of (hP : ChebPolyFacts) (hQ : ChebParityFacts) : ChebCoeffStatement := by
  intro a x M
  refine ⟨?_, fun n => hQ a M n⟩
  have e := congrArg (Polynomial.eval (x : ℂ)) (hP a M)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at e
  refine Eq.trans ?_ (e.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.Chebyshev.complex_ofReal_eval_T]

theorem chebScalar_of (hS : ChebScalarFacts) (hP : ChebPolyFacts) (hQ : ChebParityFacts) : ChebScalarStatement :=
  hS (chebCoeff_of hP hQ)

/-- CHEB-N: the operator of N1, its Chebyshev polynomial applied to `f` (coordinates by N2, norm by N3). -/
theorem chebContraction_of (h1 : ChebStepOpFacts) (h2 : ChebPolyOpFacts) (h3 : ChebContractFacts) :
    ChebContractionStatement := by
  intro d S h hH f n
  obtain ⟨B, hB, hn, hs⟩ := h1 d S h hH
  exact ⟨(Polynomial.aeval B (Polynomial.Chebyshev.T ℂ n)) f, fun x => h2 d S h B hB n f x, h3 d B hn hs n f⟩

theorem chebPropagation_of (hE : ChebPropFacts) (hP : ChebPolyFacts) (h1 : ChebStepOpFacts)
    (h2 : ChebPolyOpFacts) (h3 : ChebContractFacts) : ChebPropagationStatement :=
  hE hP h1 h2 h3

theorem chebHalfDepth_of (hR : ChebHalfFacts) (h1 : ChebStepOpFacts) (h2 : ChebPolyOpFacts) :
    ChebHalfDepthStatement :=
  hR h1 h2

theorem chebRecurrence_of (hX : ChebIntFacts) : ChebRecurrenceStatement := hX

theorem hopChebModulus_of (hM : ChebModFacts) (hE : ChebPropFacts) (hP : ChebPolyFacts) (h1 : ChebStepOpFacts)
    (h2 : ChebPolyOpFacts) (h3 : ChebContractFacts) (hX : ChebIntFacts) : HopChebModulusStatement :=
  hM (chebPropagation_of hE hP h1 h2 h3) hX

end OscInt.ChebPropagationAux
