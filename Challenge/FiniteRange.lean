import OscInt.Statements.FiniteRange

/-! Frozen challenge for batch FRG (FRG-E, FRG-N, FRG-T, FRG-K) (`lake comparator`, `comparator-FRG.json`).
`sorry` by design; never imported, not audited. -/

namespace OscInt.API

open OscInt.Statements

theorem finiteRangeExistsUnique : FiniteRangeExistsUniqueStatement := sorry

theorem finiteRangeNorm : FiniteRangeNormStatement := sorry

theorem finiteRangeTaylor : FiniteRangeTaylorStatement := sorry

theorem finiteRangeKernel : FiniteRangeKernelStatement := sorry

end OscInt.API
