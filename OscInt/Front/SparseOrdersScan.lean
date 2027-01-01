/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import Blueprint.SparseOrders

namespace OscInt.SparseOrdersAux
open OscInt.Statements OscInt.Blueprint.SparseOrders

theorem scan_eq (N : ℕ) :
    orderScan N = (List.range (2*N+1)).map (fun i : ℕ => (i : ℤ) - N) := by
  unfold orderScan
  change List.map (fun i : ℤ => i - N)
    (List.flatMap (fun i : ℕ => [(i : ℤ)]) (List.range (2*N+1))) = _
  rw [← List.map_eq_flatMap, List.map_map]
  rfl

/-- Shift the natural range by N without dropping either endpoint. -/
theorem scan_mem (k : ℤ) (N : ℕ) : k ∈ orderScan N ↔ k.natAbs ≤ N := by
  simp only [scan_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hk
    exact ⟨(k + N).toNat, by omega, by omega⟩

theorem scan_strict (N : ℕ) : (orderScan N).Pairwise (· < ·) := by
  rw [scan_eq, List.pairwise_map]
  exact List.pairwise_lt_range.imp (by intro a b hab; omega)

/-- O2. Filtering preserves strict order. O1 identifies the key of each accepted tuple. -/
theorem scanFacts : ScanFacts := by
  intro fiber d m Z r t L b D N hi
  have localEq := fiber d m Z r t L b D hi
  have mem : ∀ k, k ∈ orderList Z r t L b D N ↔
      k.natAbs ≤ N ∧ orderAccept Z r t L b D k = true := by
    intro k
    rw [orderList, List.mem_filter, scan_mem]
  have sorted : (orderList Z r t L b D N).Pairwise (· < ·) := (scan_strict N).filter _
  have ok : ∀ k ∈ orderList Z r t L b D N,
      orderKey t (orderCandidate r L b D k) = k :=
    fun k hk => ((localEq k _).mpr ⟨((mem k).mp hk).2, rfl⟩).2
  refine ⟨mem, sorted.nodup, ?_, ?_⟩
  · intro w
    rw [orderRows, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have eq := (localEq k _).mpr ⟨((mem k).mp hk).2, rfl⟩
      exact ⟨eq.1, by rw [eq.2]; exact ((mem k).mp hk).1⟩
    · rintro ⟨hw, hN⟩
      obtain ⟨ha, hc⟩ := (localEq (orderKey t w) w).mp ⟨hw, rfl⟩
      exact ⟨_, (mem _).mpr ⟨hN, ha⟩, hc⟩
  · rw [orderRows, List.pairwise_map]
    apply sorted.imp_of_mem
    intro a b' ha hb hab
    rw [ok a ha, ok b' hb]
    exact hab

end OscInt.SparseOrdersAux
