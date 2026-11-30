/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.ChebPropagationAssembly
import OscInt.Front.ChebPropagationPoly
import OscInt.Front.ChebPropagationInt
import OscInt.Front.ChebPropagationOp
import OscInt.Front.ChebPropagationScalar
import OscInt.Front.ChebPropagationProp
import OscInt.Front.ChebPropagationHalf
import OscInt.Front.ChebPropagationMod

/-!
# Batch CHEB: the final theorems

Route `docs/proof-CHEB.md`; blueprint `Blueprint/ChebPropagation.lean`; the lead's assembly
`OscInt/Front/ChebPropagationAssembly.lean`. Parts, each by a proof agent: `ChebPropagationPoly.lean` (C1),
`ChebPropagationInt.lean` (X1, C2), `ChebPropagationOp.lean` (N1, N2, N3), `ChebPropagationScalar.lean` (P1),
`ChebPropagationProp.lean` (E1), `ChebPropagationHalf.lean` (R1), `ChebPropagationMod.lean` (M1).
-/

namespace OscInt.API

open OscInt.Statements OscInt.ChebPropagationAux

/-- **CHEB-C** the truncated exponential series is the Chebyshev sum with coefficients `c_n(a, M)`, real for even `n`
and imaginary for odd `n`. -/
theorem chebCoeffIdentity : ChebCoeffStatement := chebCoeff_of chebPolyFacts chebParityFacts

/-- **CHEB-P** `|e^{iax} − Σ_{n≤N} c_n(a, M) T_n(x)| ≤ e_{N,M}(a)` for real `a` and `|x| ≤ 1`. -/
theorem chebScalarBound : ChebScalarStatement := chebScalar_of chebScalarFacts chebPolyFacts chebParityFacts

/-- **CHEB-N** for a Hermitian hopping, `T_n(𝒮)` is a contraction of `ℓ²`. -/
theorem chebContraction : ChebContractionStatement :=
  chebContraction_of chebStepOpFacts chebPolyOpFacts chebContractFacts

/-- **CHEB-E** for a Hermitian hopping, Chebyshev propagation with the radius `e_{N,M}(tR) ‖f‖` in `ℓ²`. -/
theorem chebPropagation : ChebPropagationStatement :=
  chebPropagation_of chebPropFacts chebPolyFacts chebStepOpFacts chebPolyOpFacts chebContractFacts

/-- **CHEB-R** the half-depth identities for `T_{2m}(𝒮) δ_y` and `T_{2m+1}(𝒮) δ_y` at a site. -/
theorem chebHalfDepth : ChebHalfDepthStatement := chebHalfDepth_of chebHalfFacts chebStepOpFacts chebPolyOpFacts

/-- **CHEB-X** the exact Gaussian-integer Chebyshev recurrence. -/
theorem chebRecurrence : ChebRecurrenceStatement := chebRecurrence_of chebIntFacts

/-- **CHEB-M** the modulus and probability enclosures of the proposed kind `hop-cheb-modulus` (no checker
implements it). -/
theorem hopChebModulus : HopChebModulusStatement :=
  hopChebModulus_of chebModFacts chebPropFacts chebPolyFacts chebStepOpFacts chebPolyOpFacts chebContractFacts
    chebIntFacts

end OscInt.API
