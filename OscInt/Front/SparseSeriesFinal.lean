/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.SparseSeriesAssembly
import OscInt.Front.SparseSeriesExterior
import OscInt.Front.SparseSeriesProduct
import OscInt.Front.SparseSeriesGeometry
import OscInt.Front.SparseSeriesDecode

/-! # Sparse series and detector enclosures

See docs/statements.md, Batch SPARSE, and docs/proof-SPARSE.md. The signed sum is
conditional on its term bounds. The detector check uses the separate Taylor recurrence.
-/

namespace OscInt.API

open OscInt.Statements OscInt.SparseSeriesAux

/-- SPARSE-TAIL, factorial comparison and perturbation of a product on a signed window. -/
theorem sparseTail : SparseTailStatement := sparseTail_of exteriorFacts productFacts

/-- SPARSE-READ, interval arithmetic with an absolute error bar at the exact midpoint. -/
theorem sparseRead : SparseReadStatement := sparseRead_of geometryFacts decodeFacts

/-- SPARSE-BOX, the inclusive interval and full-width part of SPARSE-READ. -/
theorem sparseBox : SparseBoxStatement := sparseBox_of sparseRead

/-- SPARSE-ENTRY, an independent detector check via the HOP-E Taylor remainder bound. -/
theorem sparseEntry : SparseEntryStatement := sparseEntry_of sparseBox

end OscInt.API
