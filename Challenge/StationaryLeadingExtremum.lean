import OscInt.Statements.StationaryLeadingExtremum

/-! Frozen challenges for batch SPLX (SPLX-M, SPLX-V, SPLX-K, SPLX-B) (`lake comparator`, `comparator-SPLX.json`).
`sorry` by design; never imported, not audited. -/

namespace OscInt.API

open OscInt.Statements

theorem splKernelArgmax : SplKernelArgmaxStatement := sorry

theorem splKernelMaxValue : SplKernelMaxValueStatement := sorry

theorem stationaryLeadingTight : StationaryLeadingTightStatement := sorry

theorem stationaryLeadingBestConstant : StationaryLeadingBestConstantStatement := sorry

end OscInt.API
