/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.SparseSeries

/-! Frozen challenges for batch SPARSE. Used only by the comparator. -/

namespace OscInt.API

open OscInt.Statements

theorem sparseTail : SparseTailStatement := sorry
theorem sparseBox : SparseBoxStatement := sorry
theorem sparseEntry : SparseEntryStatement := sorry

end OscInt.API
