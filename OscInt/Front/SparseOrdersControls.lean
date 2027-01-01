/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import OscInt.Front.SparseOrdersSanity

/-! # Additional ORD controls after the blind statement reviews -/

namespace OscInt.API.SparseOrdersSanity
open OscInt.Statements

theorem mixed_key :
    OrderInverse cols (![-1,2]) ![fun _ => -2,fun _ => -1] ![3,-2] (-7) ∧
    orderKey (![-1,2] : Fin 2 → ℤ) ![2,-1] = -4 ∧
    orderRows cols (fun _ => 1) ![-1,2] ![fun _ => -2,fun _ => -1] ![3,-2] (-7) 4 =
      [![2,-1],![-1,1]] := by
  unfold OrderInverse
  decide

theorem infeasible_term : orderTerm cols (fun _ => 1) factors ![1,-1] = 0 := by
  unfold orderTerm
  exact ite_eq_right (by decide)

theorem feasible_term : orderTerm cols (fun _ => 1) factors ![2,-1] = -Complex.I/10 := by
  unfold orderTerm
  rw [ite_eq_left (by decide), Fin.prod_univ_succ, Fin.prod_univ_two]
  norm_num [factors, show (orderKey key ![2,-1]).natAbs = 1 by decide]
  ring

theorem direct_term : pairTerm 1 (1/100) 1 = -1/200 ∧ pairTerm 2 (1/2) 0 = 1/2 := by
  norm_num [pairTerm, Nat.factorial]

def jumps : Finset (Fin 1 → ℤ) := {![1],![-1]}

noncomputable def complexHop (z : Fin 1 → ℤ) : ℂ :=
  if z 0 = 1 then ⟨1,2⟩ else ⟨1,-2⟩

theorem complex_data : IsHermitianHopping 1 jumps complexHop := by
  intro z hz
  simp only [jumps, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rw [show -(![1] : Fin 1 → ℤ) = ![-1] by decide]
    simp [jumps, complexHop, Complex.ext_iff]
  · rw [show -(![-1] : Fin 1 → ℤ) = ![1] by decide]
    simp [jumps, complexHop, Complex.ext_iff]

theorem directed :
    periodTerm jumps complexHop ![6] ![2] ![3] (-1/10) 1 = ⟨1/5,-1/10⟩ := by
  unfold periodTerm jumps
  rw [Function.iterate_one, hopApply, Finset.sum_pair (by decide)]
  norm_num [complexHop, periodImpulse, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem collision :
    periodTerm jumps complexHop ![2] ![2] ![3] (-1/10) 1 = ⟨0,-1/5⟩ := by
  unfold periodTerm jumps
  rw [Function.iterate_one, hopApply, Finset.sum_pair (by decide)]
  norm_num [complexHop, periodImpulse, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem six_complex (hs : OrderPeriodStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 jumps complexHop (lp.single 2 ![2] 1) u ∧
      (hopApply 1 jumps complexHop)^[4] (periodImpulse ![6] ![2]) ![3] =
      (hopApply 1 jumps complexHop)^[4] (siteDelta 1 ![2]) ![3] ∧
      Summable (periodTerm jumps complexHop ![6] ![2] ![3] (-1/10)) := by
  have hw : PeriodWindow jumps ![6] ![1] ![2] ![3] 4 := by
    constructor
    · intro z hz i
      simp only [jumps, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> fin_cases i <;> decide
    · intro i
      fin_cases i
      decide
  have hm : |(-1/10 : ℝ)| * hopMass 1 jumps complexHop < (4 : ℕ) + (2 : ℝ) := by
    unfold hopMass jumps
    rw [Finset.sum_pair (by decide)]
    have h₁ := Complex.norm_le_abs_re_add_abs_im (complexHop ![1])
    have h₂ := Complex.norm_le_abs_re_add_abs_im (complexHop ![-1])
    norm_num [complexHop] at h₁ h₂ ⊢
    linarith
  have h := hs _ _ _ _ _ _ _ _ 4 complex_data hw hm
  obtain ⟨u, hu, _⟩ := h.2.2.1
  exact ⟨u, hu, h.1 4 (by decide), h.2.1⟩

end OscInt.API.SparseOrdersSanity
