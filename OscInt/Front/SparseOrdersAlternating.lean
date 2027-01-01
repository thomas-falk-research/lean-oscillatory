/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import Blueprint.SparseOrders
import OscInt.Front.SparseOrdersSeries

namespace OscInt.SparseOrdersAux
open OscInt.Statements OscInt.Blueprint.SparseOrders

/-- The absolute terms decrease on the shifted tail. -/
theorem tail_anti (p K : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hr : q ≤ ((K+1 : ℕ) : ℝ) * ((p+K+1 : ℕ) : ℝ)) :
    Antitone (fun i : ℕ => |pairTerm p q (i+K)|) := by
  apply antitone_nat_of_succ_le
  intro i
  change |pairTerm p q (i+1+K)| ≤ |pairTerm p q (i+K)|
  rw [show i+1+K = i+K+1 by omega, term_step, abs_div, abs_mul, abs_neg, abs_of_nonneg hq,
    abs_of_nonneg (show (0 : ℝ) ≤ ((i+K+1 : ℕ) : ℝ) * ((p+(i+K)+1 : ℕ) : ℝ)
      by positivity), div_le_iff₀ (by positivity)]
  rw [mul_comm q]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply hr.trans
  gcongr <;> omega

theorem scalar_error (p K : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hr : q ≤ ((K+1 : ℕ) : ℝ) * ((p+K+1 : ℕ) : ℝ))
    (hs : Summable (pairTerm p q)) :
    |(∑' i, pairTerm p q i) - ∑ i ∈ Finset.range K, pairTerm p q i| ≤
      |pairTerm p q K| := by
  let a := fun i : ℕ => |pairTerm p q (i+K)|
  have sa : Summable a := (summable_nat_add_iff K).mpr hs.abs
  have alt := alternating_series_error_bound a (tail_anti p K q hq hr) sa 0
  rw [Finset.sum_range_zero, sub_zero] at alt
  have sign : (fun i : ℕ => pairTerm p q (i+K)) =
      fun i => (-1 : ℝ)^K * ((-1)^i * a i) := by
    funext i
    unfold a
    rw [term_abs p _ hq, pairTerm, pow_add]
    ring
  rw [← hs.sum_add_tsum_nat_add K, add_sub_cancel_left, sign, tsum_mul_left,
    abs_mul, abs_neg_one_pow, one_mul]
  simpa only [a, zero_add] using alt

/-- O6. Carry the common directed complex power through the real remainder estimate. -/
theorem alternatingFacts : AlternatingFacts := by
  intro series z k K hd
  have hq := Complex.normSq_nonneg z
  obtain ⟨steps, hs⟩ := series k.natAbs _ hq
  simp only [pairPartial, pairOmitted, steps, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (scalar_error _ _ _ hq hd hs) (norm_nonneg _)

end OscInt.SparseOrdersAux
