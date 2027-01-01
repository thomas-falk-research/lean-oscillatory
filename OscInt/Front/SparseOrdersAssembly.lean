/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import Blueprint.SparseOrders
import OscInt.Front.SparseSeriesFinal
import OscInt.Front.FiniteRangeFinal
import OscInt.Front.FiniteRangePropagationDelta

/-! # ORD assembly from O1–O8 and existing OSCINT results -/

namespace OscInt.SparseOrdersAux
open OscInt.Statements OscInt.Blueprint.SparseOrders

theorem orderIndex_of (fiber : FiberFacts) (scan : ScanFacts) : OrderIndexStatement := by
  intro d m Z r t L b D N hi
  exact ⟨fiber d m Z r t L b D hi, (scan fiber d m Z r t L b D N hi).2.2⟩

theorem orderSum_of (fiber : FiberFacts) (scan : ScanFacts) (transfer : TransferFacts)
    (window : WindowFacts) : OrderSumStatement := by
  intro d m Z r t L b D N x g A B hi hb
  obtain ⟨hw, he⟩ := window fiber scan d m Z r t L b D N x g A B hi hb
  obtain ⟨hs, bound⟩ := OscInt.API.sparseTail _ _ _ _ _ _ _ _ hw he
  have full := transfer fiber d m Z r t L b D A _ hi hs.hasSum
  have hn := (scan fiber d m Z r t L b D N hi).2.1
  refine ⟨full.summable, ?_⟩
  rw [full.tsum_eq]
  rw [List.sum_toFinset _ hn, List.toFinset_card_of_nodup hn] at bound
  simp only [orderRows, List.length_map, List.map_map]
  exact bound

theorem orderPair_of (series : SeriesFacts) (alt : AlternatingFacts) : OrderPairStatement := by
  intro z k K
  obtain ⟨steps, hs⟩ := series k.natAbs _ (Complex.normSq_nonneg z)
  refine ⟨steps, hs, fun hd => ⟨alt series z k K hd, ?_⟩⟩
  intro g B ht
  obtain ⟨_, omitted, re, im⟩ := ht
  have h₁ := (Complex.norm_le_abs_re_add_abs_im (pairOmitted z k K)).trans omitted
  have h₂ := Complex.norm_le_abs_re_add_abs_im (pairPartial z k K - B)
  rw [Complex.sub_re, Complex.sub_im] at h₂
  apply (norm_sub_le_norm_sub_add_norm_sub _ (pairPartial z k K) _).trans
  exact (add_le_add ((alt series z k K hd).trans h₁) (h₂.trans (add_le_add re im))).trans
    (le_of_eq (by ring))

theorem orderPeriod_of (images : ImageFacts) (tail : PeriodTailFacts) : OrderPeriodStatement := by
  intro d S h P R y x t N hh hw hx
  have hi := images d S h P R y x N hw
  obtain ⟨summ, err⟩ := tail d S h P y x t N hx
  refine ⟨hi, summ, OscInt.API.finiteRangeExistsUnique _ _ _ _, ?_⟩
  intro u hu
  obtain ⟨coord, unit⟩ := OscInt.FiniteRangePropagationAux.P1.deltaFacts d y
  have inf := OscInt.API.finiteRangeTaylor d S h hh _ u hu t N x
  rw [coord, unit, mul_one] at inf
  have agree : (∑ j ∈ Finset.range (N+1), periodTerm S h P y x t j) =
      ∑ j ∈ Finset.range (N+1), (Complex.I * t) ^ j / (j.factorial : ℂ) *
        (hopApply d S h)^[j] (siteDelta d y) x := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [periodTerm, hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [← agree] at inf
  rw [norm_sub_rev] at err
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add inf err)

end OscInt.SparseOrdersAux
