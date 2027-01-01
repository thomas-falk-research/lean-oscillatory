/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import Blueprint.SparseOrders
import OscInt.Front.FiniteRangeConeExpMajorant

namespace OscInt.SparseOrdersAux
open OscInt.Statements OscInt.Blueprint.SparseOrders

/-- The factorial expression obeys the signed one-step recursion. -/
theorem term_step (p j : ℕ) (q : ℝ) :
    pairTerm p q (j+1) = -q * pairTerm p q j /
        (((j+1 : ℕ) : ℝ) * ((p+j+1 : ℕ) : ℝ)) := by
  unfold pairTerm
  rw [pow_succ, pow_succ, ← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ (p+j)]
  push_cast
  field_simp

theorem term_abs (p j : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    |pairTerm p q j| = q ^ j / ((j.factorial : ℝ) * ((p+j).factorial : ℝ)) := by
  rw [pairTerm, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity)]

/-- O5. Drop the second factorial for a summable exponential majorant. -/
theorem seriesFacts : SeriesFacts := by
  intro p q hq
  constructor
  · intro j
    induction j with
    | zero => simp [pairStep, pairTerm]
    | succ j ih => rw [pairStep, ih, term_step]
  · apply Summable.of_norm_bounded
      (OscInt.FiniteRangeConeAux.hasSum_pow_div_factorial_exp q).summable
    intro j
    rw [Real.norm_eq_abs, term_abs p j hq]
    have one : (1 : ℝ) ≤ ((p+j).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (p+j)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right (by positivity) one)

end OscInt.SparseOrdersAux
