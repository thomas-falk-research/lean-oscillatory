/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import Blueprint.SparseOrders

namespace OscInt.SparseOrdersAux
open OscInt.Statements OscInt.Blueprint.SparseOrders

/-- O3. Nonzero tuple terms map injectively to keys and cover the signed support. -/
theorem transferFacts : TransferFacts := by
  intro fiber d m Z r t L b D A z hi hs
  let f := signedTerm Z r t L b D A
  let g := orderTerm Z r A
  let i : Function.support g → ℤ := fun w => orderKey t w.val
  have eq := fiber d m Z r t L b D hi
  have feas : ∀ w : Function.support g, orderMatches Z r w.val := by
    intro w
    by_contra hw
    exact w.property (ite_eq_right hw)
  have good (w : Function.support g) :
      orderAccept Z r t L b D (i w) = true ∧ orderCandidate r L b D (i w) = w.val :=
    (eq (i w) _).mp ⟨feas w, rfl⟩
  refine (hasSum_iff_hasSum_of_ne_zero_bij (f := f) (g := g) i ?_ ?_ ?_).mp hs
  · intro u v huv
    exact Subtype.ext ((good u).2.symm.trans (huv ▸ (good v).2))
  · intro k hk
    change f k ≠ 0 at hk
    unfold f signedTerm at hk
    split at hk
    · next ha =>
      obtain ⟨hw, hkey⟩ := (eq k _).mpr ⟨ha, rfl⟩
      unfold orderMatches at hw
      have hne : orderCandidate r L b D k ∈ Function.support g := by
        change orderTerm Z r A _ ≠ 0
        rw [orderTerm, ite_eq_left hw]
        exact hk
      exact ⟨⟨_, hne⟩, hkey⟩
    · exact absurd rfl hk
  · intro w
    change signedTerm Z r t L b D A (i w) = orderTerm Z r A w.val
    have hw := feas w
    unfold orderMatches at hw
    rw [signedTerm, ite_eq_left (good w).1, (good w).2, orderTerm, ite_eq_left hw]

end OscInt.SparseOrdersAux
