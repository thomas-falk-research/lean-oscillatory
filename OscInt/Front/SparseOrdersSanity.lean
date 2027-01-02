/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import OscInt.Statements.SparseOrders
import OscInt.Front.FiniteRangePropagationSanity

/-! # Direct tests of the draft ORD statements, before any proof of them. -/

namespace OscInt.API.SparseOrdersSanity
open OscInt.Statements

def cols : Fin 2 → Fin 1 → ℤ := ![fun _ => 2, fun _ => 3]
def key : Fin 2 → ℤ := ![0,1]
def inv : Fin 2 → Fin 1 → ℤ := ![fun _ => -1, fun _ => 0]
def rhs : Fin 2 → ℤ := ![3,-2]

theorem inverse_ok : OrderInverse cols key inv rhs (-2) := by
  constructor
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

theorem sign_error : ¬ OrderInverse cols key inv ![-3,-2] (-2) := by
  intro h
  exact absurd (h.2 0 1) (by decide)

theorem singular : ¬ OrderInverse cols key 0 0 0 := fun h => h.1 rfl

theorem choices : orderAccept cols (fun _ => 1) key inv rhs (-2) 0 = false ∧
    orderAccept cols (fun _ => 1) key inv rhs (-2) (-1) = true ∧
    orderAccept cols (fun _ => 1) key inv rhs (-2) 1 = true ∧
    orderAccept cols (fun _ => 1) key inv rhs (-2) 3 = true := by decide

theorem raw_rows :
    orderRows cols (fun _ => 1) key inv rhs (-2) 2 = [![2,-1],![-1,1]] := by decide

theorem endpoints (hs : OrderIndexStatement) :
    ![2,-1] ∈ orderRows cols (fun _ => 1) key inv rhs (-2) 1 ∧
    ![-1,1] ∈ orderRows cols (fun _ => 1) key inv rhs (-2) 1 ∧
    ![-4,3] ∉ orderRows cols (fun _ => 1) key inv rhs (-2) 1 := by
  have h := (hs 1 2 cols (fun _ => 1) key inv rhs (-2) 1 inverse_ok).2.1
  rw [h, h, h]
  unfold orderMatches
  decide

theorem read_index (hs : OrderIndexStatement) (d m : ℕ) (Z : Fin m → Fin d → ℤ)
    (r : Fin d → ℤ) (t : Fin m → ℤ) (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ)
    (D : ℤ) (N : ℕ) (hi : OrderInverse Z t L b D) :
    (∀ k w, orderMatches Z r w ∧ orderKey t w = k ↔
      orderAccept Z r t L b D k = true ∧ orderCandidate r L b D k = w) ∧
    (∀ w, w ∈ orderRows Z r t L b D N ↔ orderMatches Z r w ∧ (orderKey t w).natAbs ≤ N) ∧
    (orderRows Z r t L b D N).Pairwise (fun u v => orderKey t u < orderKey t v) :=
  hs d m Z r t L b D N hi

theorem independent :
    orderRows (m := 1) (d := 2) ![![2,-1]] ![6,-3] ![0] ![![1,0]] ![0] 2 0 = [![3]] ∧
    orderRows (m := 1) (d := 2) ![![2,-1]] ![6,3] ![0] ![![1,0]] ![0] 2 0 = [] ∧
    orderAccept (m := 1) (d := 2) ![![2,-1]] ![6,-3] ![0] ![![1,0]] ![0] 2 1 = false := by
  decide

theorem no_columns : orderRows (m := 0) (d := 0) 0 0 0 0 0 1 0 = [0] := by decide

theorem bad_exterior : ¬ OrderBounds cols (fun _ => 1) key 0 (1/10) 100
    (fun _ _ => 1) (fun _ _ => 1) := by
  intro h
  obtain ⟨j, hj⟩ := (h.2.2.2 ![2,-1] (by unfold orderMatches; decide)).2.2 (by decide)
  rw [show (orderKey key ![2,-1]).natAbs = 1 by decide] at hj
  norm_num at hj

theorem bad_inside : ¬ OrderBounds cols (fun _ => 1) key 1 1 100
    (fun _ _ => 1) (fun _ _ => 0) := by
  intro h
  have a := (h.2.2.2 ![-1,1] (by unfold orderMatches; decide)).2.1 (by decide) 2
  norm_num at a

theorem read_sum (hs : OrderSumStatement) (d m : ℕ) (Z : Fin m → Fin d → ℤ)
    (r : Fin d → ℤ) (t : Fin m → ℤ) (L : Fin m → Fin d → ℤ) (b : Fin m → ℤ)
    (D : ℤ) (N : ℕ) (x g : ℝ) (A B : (Fin m → ℤ) → Fin (m+1) → ℂ)
    (hi : OrderInverse Z t L b D) (hb : OrderBounds Z r t N x g A B) :
    Summable (orderTerm Z r A) ∧
      ‖(∑' w, orderTerm Z r A w) -
        ((orderRows Z r t L b D N).map (fun w => ∏ j, B w j)).sum‖ ≤
        2 * x ^ (N+1) / (((N+1).factorial : ℝ) * (1 - x / ((N : ℝ) + 2))) +
          ((orderRows Z r t L b D N).length : ℝ) * ((1 + 3 / g) ^ (m+1) - 1) :=
  hs d m Z r t L b D N x g A B hi hb

noncomputable def factors (w : Fin 2 → ℤ) (j : Fin 3) : ℂ :=
  if j = 0 then (if (orderKey key w).natAbs = 1 then 1/10 else 0)
  else if j = 1 then Complex.I else -1

theorem bounds_ok : OrderBounds cols (fun _ => 1) key 0 (1/10) 100 factors factors := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro w _
  refine ⟨?_, by intros; norm_num, ?_⟩
  · intro j
    unfold factors
    split_ifs <;> norm_num [norm_div]
  · intro _
    refine ⟨0, ?_⟩
    simp only [factors, ite_true]
    split
    · next he => rw [he]; norm_num [norm_div]
    · rw [norm_zero]; positivity

theorem two_omissions (hs : OrderSumStatement) :
    ‖∑' w, orderTerm cols (fun _ => 1) factors w‖ ≤ 4/19 := by
  have h := (hs _ _ _ _ _ _ _ _ _ _ _ _ _ inverse_ok bounds_ok).2
  rw [show orderRows cols (fun _ => 1) key inv rhs (-2) 0 = [] by decide] at h
  norm_num at h
  exact h

theorem independent_round (hs : OrderSumStatement) :
    ‖(∑' w, orderTerm (m := 1) (d := 1) ![![2]] ![-4]
        (fun _ j => if j = 0 then Complex.I else -1) w) -
        Complex.I * (-1 + 1/100)‖ < 21/1000 := by
  have hi : OrderInverse (m := 1) (d := 1) ![![2]] ![0] ![![1]] ![0] 2 := by
    unfold OrderInverse
    decide
  have hb : OrderBounds (m := 1) (d := 1) ![![2]] ![-4] ![0] 0 0 300
      (fun _ j => if j = 0 then Complex.I else -1)
      (fun _ j => if j = 0 then Complex.I else -1 + 1/100) := by
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    intro w _
    refine ⟨?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp
    · intro _ j
      fin_cases j <;> norm_num [norm_div]
    · simp [orderKey]
  have h := (hs _ _ _ _ _ _ _ _ _ _ _ _ _ hi hb).2
  rw [show orderRows (m := 1) (d := 1) ![![2]] ![-4] ![0] ![![1]] ![0] 2 0 = [![-2]]
        by decide] at h
  simp only [List.map_singleton, List.sum_singleton] at h
  rw [Fin.prod_univ_two] at h
  norm_num at h ⊢
  exact lt_of_le_of_lt h (by norm_num)

theorem step_sign : pairStep 1 (1/100) 1 = -1/200 ∧ pairStep 0 0 0 = 1 := by
  norm_num [pairStep, Nat.factorial]

theorem complex_power :
    pairPower ⟨1,2⟩ (-1) = ⟨2,1⟩ ∧ pairPower ⟨1,2⟩ 1 = ⟨-2,1⟩ ∧
    pairPower 0 0 = 1 := by
  norm_num [pairPower, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem ratio_cases : PairDecreasing ⟨2,0⟩ 0 1 ∧ ¬ PairDecreasing ⟨2,0⟩ 0 0 := by
  norm_num [PairDecreasing, Complex.normSq_apply]

theorem tick_error : ¬ PairTicks 0 0 1 100 0 := by
  intro h
  have a := h.2.2.1
  norm_num [pairPartial, pairPower, pairStep] at a

theorem read_pair (hs : OrderPairStatement) (z : ℂ) (k : ℤ) (K : ℕ) :
    let f := pairTerm k.natAbs (Complex.normSq z)
    let exactValue := pairPower z k * ((∑' j, f j : ℝ) : ℂ)
    (∀ j, pairStep k.natAbs (Complex.normSq z) j = f j) ∧ Summable f ∧
    (PairDecreasing z k K →
      ‖exactValue - pairPartial z k K‖ ≤ ‖pairOmitted z k K‖ ∧
      ∀ (g : ℝ) (B : ℂ), PairTicks z k K g B → ‖exactValue - B‖ ≤ 3 / g) := hs z k K

theorem tiny_pair (hs : OrderPairStatement) :
    ‖pairPower ⟨0,1/10⟩ (-1) * ((∑' j, pairTerm 1 (1/100) j : ℝ) : ℂ) -
       ⟨101/1000,1/1000⟩‖ ≤ 3 / 1000 := by
  have a := (hs ⟨0,1/10⟩ (-1) 1).2.2 (by norm_num [PairDecreasing, Complex.normSq_apply])
  have b := a.2 1000 ⟨101/1000,1/1000⟩ (by
    norm_num [PairTicks, pairPartial, pairOmitted, pairPower, pairStep, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Nat.factorial])
  rw [show Complex.normSq ⟨0,1/10⟩ = 1/100 by norm_num [Complex.normSq_apply]] at b
  exact b

open OscInt.API.FiniteRangePropagationSanity

theorem image : periodImpulse (d := 1) ![5] ![0] ![-5] = 1 ∧
    periodImpulse (d := 1) ![6] ![0] ![-5] = 0 := by
  simp [periodImpulse]

theorem edge : ¬ PeriodWindow (d := 1) {![2],![-2]} ![5] ![2] ![0] ![1] 2 := by
  intro h
  exact absurd (h.2 0) (by decide)

theorem short_radius : ¬ PeriodWindow (d := 1) {![2],![-2]} ![6] ![1] ![0] ![1] 2 := by
  intro h
  exact absurd (h.1 ![-2] (by simp) 0) (by decide)

theorem read_period (hs : OrderPeriodStatement) (d : ℕ) (S : Finset (Fin d → ℤ))
    (h : (Fin d → ℤ) → ℂ) (P R : Fin d → ℕ) (y x : Fin d → ℤ) (t : ℝ) (N : ℕ)
    (her : IsHermitianHopping d S h) (hw : PeriodWindow S P R y x N)
    (ht : |t| * hopMass d S h < (N : ℝ) + 2) :
    (∀ j ≤ N, (hopApply d S h)^[j] (periodImpulse P y) x =
      (hopApply d S h)^[j] (siteDelta d y) x) ∧
    Summable (periodTerm S h P y x t) ∧
    (∃! u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u) ∧
    ∀ u : ℝ → LatticeL2 d, IsFiniteRangeSolution d S h (lp.single 2 y 1) u →
      ‖u t x - ∑' j, periodTerm S h P y x t j‖ ≤
        hopRadius (hopMass d S h) t N + (|t| * hopMass d S h) ^ (N+1) /
          (((N+1).factorial : ℝ) * (1 - |t| * hopMass d S h / ((N : ℝ) + 2))) :=
  hs d S h P R y x t N her hw ht

theorem ring_six (hs : OrderPeriodStatement) :
    ∃ u : ℝ → LatticeL2 1, IsFiniteRangeSolution 1 pmS pmH (lp.single 2 ![0] 1) u ∧
      ‖u (-1/10) ![1] - ∑' j, periodTerm pmS pmH ![6] ![0] ![1] (-1/10) j‖ < 1/100000 := by
  have hw : PeriodWindow pmS ![6] ![1] ![0] ![1] 4 := by
    constructor
    · intro z hz i
      simp only [pmS, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> fin_cases i <;> decide
    · intro i
      fin_cases i
      decide
  have h := hs _ _ _ _ _ _ _ (-1/10) 4 isHermitian_pm hw (by rw [hopMass_pm]; norm_num)
  obtain ⟨u, hu, _⟩ := h.2.2.1
  refine ⟨u, hu, lt_of_le_of_lt (h.2.2.2 u hu) ?_⟩
  norm_num [hopMass_pm, hopRadius, Nat.factorial]

end OscInt.API.SparseOrdersSanity
