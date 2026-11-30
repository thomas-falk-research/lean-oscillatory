import OscInt.Statements.ChebPropagation

/-! Frozen challenges for batch CHEB (CHEB-C, CHEB-P, CHEB-N, CHEB-E, CHEB-R, CHEB-X, CHEB-M) (`lake comparator`,
`comparator-CHEB.json`). `sorry` by design; never imported, not audited. -/

namespace OscInt.API

open OscInt.Statements

theorem chebCoeffIdentity : ChebCoeffStatement := sorry

theorem chebScalarBound : ChebScalarStatement := sorry

theorem chebContraction : ChebContractionStatement := sorry

theorem chebPropagation : ChebPropagationStatement := sorry

theorem chebHalfDepth : ChebHalfDepthStatement := sorry

theorem chebRecurrence : ChebRecurrenceStatement := sorry

theorem hopChebModulus : HopChebModulusStatement := sorry

end OscInt.API
