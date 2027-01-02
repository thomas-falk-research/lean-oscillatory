/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import Blueprint.SparseOrders
import OscInt.Front.SparseSeriesExterior

namespace OscInt.SparseOrdersAux
open OscInt.Statements OscInt.Blueprint.SparseOrders

/-- The coordinate recurrence is bounded on the entire lattice at each degree. -/
theorem lift_bound {d : ℕ} (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (P : Fin d → ℕ) (y : Fin d → ℤ) (j : ℕ) (x : Fin d → ℤ) :
    ‖(hopApply d S h)^[j] (periodImpulse P y) x‖ ≤ hopMass d S h ^ j := by
  induction j generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, periodImpulse]
    split <;> simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', hopApply, pow_succ']
    apply (norm_sum_le _ _).trans
    unfold hopMass
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)

theorem term_bound {d : ℕ} (S : Finset (Fin d → ℤ)) (h : (Fin d → ℤ) → ℂ)
    (P : Fin d → ℕ) (y x : Fin d → ℤ) (t : ℝ) (j : ℕ) :
    ‖periodTerm S h P y x t j‖ ≤ (|t| * hopMass d S h)^j / (j.factorial : ℝ) := by
  rw [periodTerm, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, mul_pow, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (lift_bound S h P y j x) (by positivity)

/-- O8. Split the periodic series after N and sum its absolute majorant. -/
theorem periodTailFacts : PeriodTailFacts := by
  intro d S h P y x t N hx
  let a := periodTerm S h P y x t
  have hm : 0 ≤ hopMass d S h := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨hs, err⟩ := OscInt.SparseSeriesAux.oneSide N
    (mul_nonneg (abs_nonneg _) hm) hx (fun j => a (j+(N+1))) (fun j => term_bound S h P y x t _)
  have full : Summable a := (summable_nat_add_iff (N+1)).mp hs
  refine ⟨full, ?_⟩
  rw [← full.sum_add_tsum_nat_add (N+1), add_sub_cancel_left]
  exact err

end OscInt.SparseOrdersAux
