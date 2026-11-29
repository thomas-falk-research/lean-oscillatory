import OscInt.Statements.FiniteRangePropagation

/-! Frozen challenge for batch PRP (PROP-P, PROP-S, PROP-U, PROP-R, HOP-E) (`lake comparator`,
`comparator-PRP.json`). `sorry` by design; never imported, not audited. -/

namespace OscInt.API

open OscInt.Statements

theorem finiteRangeEnclosure : FiniteRangeEnclosureStatement := sorry

theorem finiteRangeSupportBound : FiniteRangeSupportStatement := sorry

theorem finiteRangePerturbation : FiniteRangePerturbationStatement := sorry

theorem finiteRangeRecurrence : FiniteRangeRecurrenceStatement := sorry

theorem hopEntry : HopEntryStatement := sorry

end OscInt.API
