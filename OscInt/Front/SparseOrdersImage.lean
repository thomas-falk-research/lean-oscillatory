/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import Blueprint.SparseOrders

namespace OscInt.SparseOrdersAux
open OscInt.Statements OscInt.Blueprint.SparseOrders

/-- Inside the strict period box the only congruent point is the source. -/
theorem image_zero {d : ℕ} {P : Fin d → ℕ} {x y : Fin d → ℤ}
    (h : ∀ i, (x i - y i).natAbs < P i) :
    periodImpulse P y x = siteDelta d y x := by
  by_cases he : x = y
  · simp [periodImpulse, siteDelta, he]
  have bad : ¬ ∀ i, (P i : ℤ) ∣ x i - y i := by
    intro hd
    apply he
    funext i
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hd i) (by simpa using h i))
  rw [periodImpulse, siteDelta, ite_eq_right he, ite_eq_right bad]

theorem image_walk {d : ℕ} {S : Finset (Fin d → ℤ)} (h : (Fin d → ℤ) → ℂ)
    {P R : Fin d → ℕ} {y : Fin d → ℤ} (hr : ∀ z ∈ S, ∀ i, (z i).natAbs ≤ R i)
    (j : ℕ) (x : Fin d → ℤ) (hx : ∀ i, j * R i + (x i - y i).natAbs < P i) :
    (hopApply d S h)^[j] (periodImpulse P y) x = (hopApply d S h)^[j] (siteDelta d y) x := by
  induction j generalizing x with
  | zero => exact image_zero (by simpa using hx)
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hopApply, hopApply]
    apply Finset.sum_congr rfl
    intro z hz
    apply congrArg (h z * ·)
    apply ih
    intro i
    have sep := hx i
    rw [Nat.succ_mul] at sep
    have hz' := hr z hz i
    have hshift := Int.natAbs_sub_le (x i - y i) (z i)
    rw [Pi.sub_apply, sub_right_comm]
    omega

/-- O7. Every shorter prefix also has strict separation. -/
theorem imageFacts : ImageFacts := by
  intro d S h P R y x N hw j hj
  apply image_walk h hw.1
  intro i
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _) (hw.2 i)

end OscInt.SparseOrdersAux
