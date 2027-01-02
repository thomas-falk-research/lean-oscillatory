/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import OscInt.Front.SparseOrdersAssembly
import OscInt.Front.SparseOrdersFiber
import OscInt.Front.SparseOrdersScan
import OscInt.Front.SparseOrdersTransfer
import OscInt.Front.SparseOrdersWindow
import OscInt.Front.SparseOrdersSeries
import OscInt.Front.SparseOrdersAlternating
import OscInt.Front.SparseOrdersImage
import OscInt.Front.SparseOrdersPeriodTail

/-! # Signed order lists, one coefficient and a periodic detector

See docs/statements.md, Batch ORD and docs/proof-ORD.md.
The sum estimate requires factor bounds. The periodic estimate compares the
lifted recurrence with the unique infinite-lattice evolution.
-/

namespace OscInt.API
open OscInt.Statements OscInt.SparseOrdersAux

/-- ORD-INDEX. A scaled integer left inverse certifies a complete key-ordered list. -/
theorem orderIndex : OrderIndexStatement := orderIndex_of fiberFacts scanFacts

/-- ORD-SUM. Transfer the two-sided factorial estimate to the series over all tuples. -/
theorem orderSum : OrderSumStatement := orderSum_of fiberFacts scanFacts transferFacts windowFacts

/-- ORD-PAIR. The signed pair expansion of docs/statements.md, including the first
omitted term estimate and the coordinate rounding rule. -/
theorem orderPair : OrderPairStatement := orderPair_of seriesFacts alternatingFacts

/-- ORD-PERIOD. Finite propagation of walk powers and a detector bound for periodic images. -/
theorem orderPeriod : OrderPeriodStatement := orderPeriod_of imageFacts periodTailFacts

end OscInt.API
