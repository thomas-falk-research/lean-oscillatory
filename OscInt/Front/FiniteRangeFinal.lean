/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.FiniteRangeAssembly
import OscInt.Front.FiniteRangeOp
import OscInt.Front.FiniteRangeExp
import OscInt.Front.FiniteRangeUnique
import OscInt.Front.FiniteRangePow
import OscInt.Front.FiniteRangeSymm
import OscInt.Front.FiniteRangeNorm
import OscInt.Front.FiniteRangeTaylor
import OscInt.Front.FiniteRangeConv

/-!
# Batch FRG: the final theorems

Route `docs/proof-FRG.md`; blueprint `Blueprint/FiniteRange.lean`; the lead's assembly
`OscInt/Front/FiniteRangeAssembly.lean`. Parts by proof agents: `FiniteRangeOp`, `…Deriv`, `…Exp`, `…Unique`,
`…Pow`, `…Symm`, `…Norm` (agent P1), `FiniteRangeTaylor` (agent P2), `FiniteRangeStencil`, `…Fourier`, `…Series`,
`…Conv` (agent P3). Classical results (bounded generators, Taylor remainders, Fourier series on the torus; e.g. Reed
and Simon, Methods of Modern Mathematical Physics I, ch. VIII), formalised for finite-range hopping on `ℤ^d`.
-/

namespace OscInt.API

open OscInt.Statements OscInt.FiniteRangeAux

/-- **FRG-E** Every `ℓ²` datum has exactly one solution of `u′ = iHu`, for every finite-range hopping. -/
theorem finiteRangeExistsUnique : FiniteRangeExistsUniqueStatement :=
  frgE_of opFacts expSolutionFacts uniqueFacts

/-- **FRG-N** For a Hermitian hopping every solution keeps its `ℓ²` norm. -/
theorem finiteRangeNorm : FiniteRangeNormStatement :=
  frgN_of opFacts symmFacts normFacts

/-- **FRG-T** Single-site Taylor bound `(|t| M)^{N+1}/(N+1)! ‖f‖` for a Hermitian hopping. -/
theorem finiteRangeTaylor : FiniteRangeTaylorStatement :=
  frgT_of opFacts symmFacts normFacts powFacts taylorFacts

/-- **FRG-K** For a Hermitian hopping every solution is the kernel convolution of its datum. -/
theorem finiteRangeKernel : FiniteRangeKernelStatement :=
  frgK_of opFacts expSolutionFacts uniqueFacts kernelConvFacts

end OscInt.API
