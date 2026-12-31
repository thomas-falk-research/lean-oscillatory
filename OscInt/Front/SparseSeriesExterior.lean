/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.SparseSeries
import OscInt.Front.FiniteRangeConeExpMajorant

namespace OscInt.SparseSeriesAux

open OscInt.Statements OscInt.Blueprint.SparseSeries

/-- A single half-line, reindexed so its first term is the first omitted order. -/
theorem oneSide (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < (N : ℝ) + 2)
    (a : ℕ → ℂ) (h : ∀ j, ‖a j‖ ≤ x ^ (j+(N+1)) / ((j+(N+1)).factorial : ℝ)) :
    Summable a ∧ ‖∑' j, a j‖ ≤
      x ^ (N+1) / (((N+1).factorial : ℝ) * (1 - x / ((N : ℝ) + 2))) := by
  let q := x / ((N : ℝ) + 2)
  let M := x ^ (N+1) / ((N+1).factorial : ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  have lt : q < 1 := (div_lt_one (by positivity)).mpr hx'
  have dom : ∀ j, ‖a j‖ ≤ M * q ^ j := fun j => (h j).trans (OscInt.FiniteRangeConeAux.exp_tail_term_le x N j hx)
  have major : Summable (fun j : ℕ => M * q ^ j) :=
    (summable_geometric_of_lt_one hq lt).mul_left M
  have sa := Summable.of_norm_bounded major dom
  refine ⟨sa, (norm_tsum_le_tsum_norm sa.norm).trans ?_⟩
  refine (sa.norm.tsum_le_tsum dom major).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq lt, ← div_eq_mul_inv]
  unfold M q
  rw [div_div]

/-- A finite zero prefix changes neither convergence nor the value of the sum. -/
theorem removePrefix (a : ℕ → ℂ) (k : ℕ) (B : ℝ)
    (z : ∀ i < k, a i = 0)
    (t : Summable (fun j => a (j+k)) ∧ ‖∑' j, a (j+k)‖ ≤ B) :
    Summable a ∧ ‖∑' j, a j‖ ≤ B := by
  have sa := (summable_nat_add_iff k).mp t.1
  have zero : ∑ i ∈ Finset.range k, a i = 0 :=
    Finset.sum_eq_zero fun i hi => z i (Finset.mem_range.mp hi)
  rw [← sa.sum_add_tsum_nat_add k, zero, zero_add]
  exact ⟨sa, t.2⟩

/-- S1. On the nonnegative side the zero prefix includes the origin. The negative
side starts at −1, so its prefix is shorter by exactly one. -/
theorem exteriorFacts : ExteriorFacts := by
  intro N x v he hz
  obtain ⟨hx, hx', out⟩ := he
  let B := x ^ (N+1) / (((N+1).factorial : ℝ) * (1 - x / ((N : ℝ) + 2)))
  have pos : Summable (fun n : ℕ => v n) ∧ ‖∑' n : ℕ, v n‖ ≤ B := by
    apply removePrefix _ (N+1)
    · intro i hi
      exact hz _ (by rw [Int.natAbs_natCast]; omega)
    · apply oneSide N hx hx'
      intro j
      have eq : ((↑(j + (N+1)) : ℤ)).natAbs = j+(N+1) := by
        rw [Int.natAbs_natCast]
      rw [← eq]
      exact out _ (by rw [eq]; omega)
  have neg : Summable (fun n : ℕ => v (-(↑n + 1))) ∧ ‖∑' n : ℕ, v (-(↑n + 1))‖ ≤ B := by
    apply removePrefix _ N
    · intro i hi
      exact hz _ (by rw [Int.natAbs_neg]; omega)
    · apply oneSide N hx hx'
      intro j
      have eq : (-(↑(j + N) + 1) : ℤ).natAbs = j+(N+1) := by omega
      rw [← eq]
      exact out _ (by rw [eq]; omega)
  refine ⟨Summable.of_nat_of_neg_add_one pos.1 neg.1, ?_⟩
  rw [tsum_of_nat_of_neg_add_one pos.1 neg.1]
  refine (norm_add_le _ _).trans ((add_le_add pos.2 neg.2).trans ?_)
  unfold B
  exact le_of_eq (by ring)

end OscInt.SparseSeriesAux
