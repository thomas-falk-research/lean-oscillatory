import OscInt.Statements.GlobalResidual

/-! Frozen challenges for batch RESG (RES-G, RES-B, RES-D) (`lake comparator`, `comparator-RESG.json`). `sorry` by
design; never imported, not audited. -/

namespace OscInt.API

open OscInt.Statements

theorem residualGram : ResidualGramStatement := sorry

theorem residualBernstein : ResidualBernsteinStatement := sorry

theorem residualDual : ResidualDualStatement := sorry

end OscInt.API
