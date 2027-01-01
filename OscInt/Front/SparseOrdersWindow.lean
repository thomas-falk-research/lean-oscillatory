/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import Blueprint.SparseOrders

namespace OscInt.SparseOrdersAux
open OscInt.Statements OscInt.Blueprint.SparseOrders

/-- Use one distinguished small factor and bound all others by one. -/
theorem product_small {m : ℕ} (a : Fin (m+1) → ℂ) (h : ∀ i, ‖a i‖ ≤ 1)
    (j : Fin (m+1)) : ‖∏ i, a i‖ ≤ ‖a j‖ := by
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h i))

/-- O4. Accepted keys furnish the window, rejected keys give zero on both sides. -/
theorem windowFacts : WindowFacts := by
  intro fiber scan d m Z r t L b D N x g A B hi hb
  obtain ⟨hg, hx, hlim, good⟩ := hb
  have mem (k : ℤ) : k ∈ (orderList Z r t L b D N).toFinset ↔
      k.natAbs ≤ N ∧ orderAccept Z r t L b D k = true := by
    rw [List.mem_toFinset, (scan fiber d m Z r t L b D N hi).1]
  have feas (k : ℤ) (hk : orderAccept Z r t L b D k = true) :=
    (fiber d m Z r t L b D hi k _).mpr ⟨hk, rfl⟩
  refine ⟨⟨hg, fun k hk => ((mem k).mp hk).1, ?_, ?_⟩, hx, hlim, ?_⟩
  · intro k hk
    simp only [signedTerm, mem, hk, true_and, Function.comp_apply]
  · intro k hk j
    obtain ⟨hn, ha⟩ := (mem k).mp hk
    obtain ⟨hw, key⟩ := feas k ha
    exact ⟨(good _ hw).1 j, (good _ hw).2.1 (by rwa [key]) j⟩
  · intro k hk
    unfold signedTerm
    split
    · next ha =>
      obtain ⟨hw, key⟩ := feas k ha
      obtain ⟨j, hj⟩ := (good _ hw).2.2 (by rwa [key])
      rw [key] at hj
      exact (product_small _ (good _ hw).1 j).trans hj
    · rw [norm_zero]
      positivity

end OscInt.SparseOrdersAux
