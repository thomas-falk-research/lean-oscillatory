/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.StationaryLeadingExtremumAssembly
import OscInt.Front.StationaryLeadingExtremumCells
import OscInt.Front.StationaryLeadingExtremumSeries
import OscInt.Front.StationaryLeadingExtremumEncl
import OscInt.Front.StationaryLeadingExtremumCalc

/-!
# Batch SPLX: the final theorems

Route `docs/proof-SPLX.md`; blueprint `Blueprint/StationaryLeadingExtremum.lean`; the lead's assembly
`OscInt/Front/StationaryLeadingExtremumAssembly.lean`. Parts: `StationaryLeadingExtremumCells.lean` (X1, X2, by the
lead), `StationaryLeadingExtremumSeries.lean` (X3, by the lead), `StationaryLeadingExtremumEncl.lean` (X4, X5, by a
proof agent), `StationaryLeadingExtremumCalc.lean` (X6, by a proof agent).
-/

namespace OscInt.API

open OscInt.Statements OscInt.SPLXAux

/-- **SPLX-M** `|κ|` has exactly two maximisers `±x*`, with `x*` in `(446566817477/2³⁸, 1116417043693/(5·2³⁷))`. -/
theorem splKernelArgmax : SplKernelArgmaxStatement :=
  splKernelArgmax_of splxCells splxSeries splxSign splxCurv splxCalc

/-- **SPLX-V** the maximum of `|κ|` lies in `(72197399899801/10¹⁴, 36098699949901/(5·10¹³)]`. -/
theorem splKernelMaxValue : SplKernelMaxValueStatement := splKernelMaxValue_of splKernelArgmax splxValue

/-- **SPLX-K** the remainder of the quadratic-phase leading term is at most
`(36098699949901/(5·10¹³)) ‖g‴‖₁ λ^{−3/2}`. -/
theorem stationaryLeadingTight : StationaryLeadingTightStatement := stationaryLeadingTight_of splKernelMaxValue

/-- **SPLX-B** the best constant of that remainder bound is `|κ(x*)|`. -/
theorem stationaryLeadingBestConstant : StationaryLeadingBestConstantStatement :=
  stationaryLeadingBestConstant_of splKernelArgmax

end OscInt.API
