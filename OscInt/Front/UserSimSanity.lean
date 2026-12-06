/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.UserSim

/-! # Sanity theorems for the batch-USIM statement constant

`UserSimOneStatement` (`OscInt/Statements/UserSim.lean`) is a closed proposition about one model, so this layer tests
the definitions it unfolds to and what the statement alone implies (lessons 33, 38, 44, 47; rules 8 and 9):
* form A, on the definitions: the offset set is exactly `{−1, 0, +1}`; the physical operator is the owner's
  `(H_phys g)(x) = (1/3) g(x) + (−1 + i/2) g(x − 1) + (−1 − i/2) g(x + 1)` in the orientation of `hopApply`; the
  statement's generator is its negation, with the values `h(0) = −1/3`, `h(+1) = 1 − i/2`, `h(−1) = 1 + i/2`; that
  generator is Hermitian, and the same coefficients without the conjugation are not (a bite of the hypothesis that
  HOP-E needs);
* bite of the solution notion: the constant curve `δ_{−2}` is not a solution, and it violates the lower real-part,
  lower imaginary-part and lower probability clauses at `u(1/5, −1)`;
* form B: the statement alone gives a solution with `0 < Re u(1/5, −1) < Im u(1/5, −1)` and positive squared modulus.

No theorem here proves the statement or its existence conjunct, uses `OscInt.API.hopEntry`,
`OscInt.API.finiteRangeExistsUnique` or any other proved theorem of batches FRG and PRP, or evaluates `gaussWalk` or
`gaussTaylorNum`. The planted controls of the batch are exact computations, recorded under
`docs/replay/plants/2026-12-05-USIM/`.
-/

namespace OscInt.API.UserSimSanity

open OscInt.Statements

theorem minus_ne_zero : (fun _ => (-1 : ℤ) : Fin 1 → ℤ) ≠ fun _ => 0 := by decide

theorem minus_ne_plus : (fun _ => (-1 : ℤ) : Fin 1 → ℤ) ≠ fun _ => 1 := by decide

theorem zero_ne_plus : (fun _ => (0 : ℤ) : Fin 1 → ℤ) ≠ fun _ => 1 := by decide

/-- The offset set has exactly three elements. -/
theorem userSimOffsets_card : userSimOffsets.card = 3 := by decide

theorem two_not_mem : (fun _ => (2 : ℤ) : Fin 1 → ℤ) ∉ userSimOffsets := by decide

theorem neg_two_not_mem : (fun _ => (-2 : ℤ) : Fin 1 → ℤ) ∉ userSimOffsets := by decide

/-- The offset set is closed under negation (the first half of `IsHermitianHopping`). -/
theorem neg_mem : ∀ z ∈ userSimOffsets, -z ∈ userSimOffsets := by decide

/-- The physical coefficients at the three offsets, and `0` elsewhere (here at `±2`). -/
theorem phys_zero : userSimPhysHopping (fun _ => 0) = 1 / 3 := by simp [userSimPhysHopping]

theorem phys_plus : userSimPhysHopping (fun _ => 1) = -1 + Complex.I / 2 := by simp [userSimPhysHopping]

theorem phys_minus : userSimPhysHopping (fun _ => -1) = -1 - Complex.I / 2 := by simp [userSimPhysHopping]

theorem phys_two : userSimPhysHopping (fun _ => 2) = 0 := by simp [userSimPhysHopping]

theorem phys_neg_two : userSimPhysHopping (fun _ => -2) = 0 := by simp [userSimPhysHopping]

/-- **Orientation**: the physical operator is the owner's, `(H_phys g)(n) = (1/3) g(n) + (−1 + i/2) g(n − 1)
+ (−1 − i/2) g(n + 1)`. -/
theorem hopApply_phys (g : (Fin 1 → ℤ) → ℂ) (x : Fin 1 → ℤ) :
    hopApply 1 userSimOffsets userSimPhysHopping g x =
      1 / 3 * g x + (-1 + Complex.I / 2) * g (x - fun _ => 1) + (-1 - Complex.I / 2) * g (x + fun _ => 1) := by
  rw [hopApply, userSimOffsets, Finset.sum_insert (by decide), Finset.sum_pair zero_ne_plus, phys_minus, phys_zero,
    phys_plus]
  have e0 : (x - fun _ => (0 : ℤ)) = x := by funext i; simp
  have e1 : (x - fun _ => (-1 : ℤ)) = x + fun _ => 1 := by funext i; simp
  rw [e0, e1]
  ring

/-- The statement's generator `h = −h_phys` at the three offsets: `h(0) = −1/3`, `h(+1) = 1 − i/2`,
`h(−1) = 1 + i/2`. -/
theorem gen_values :
    (fun z => -userSimPhysHopping z) (fun _ => 0) = -1 / 3 ∧
      (fun z => -userSimPhysHopping z) (fun _ => 1) = 1 - Complex.I / 2 ∧
      (fun z => -userSimPhysHopping z) (fun _ => -1) = 1 + Complex.I / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [phys_zero, phys_plus, phys_minus] <;> ring

/-- The conjugate of `−1 + i/2` is `−1 − i/2`. -/
theorem conj_plus : (starRingEnd ℂ) (-1 + Complex.I / 2) = -1 - Complex.I / 2 := by
  rw [map_add, map_neg, map_one, map_div₀, Complex.conj_I, map_ofNat]
  ring

/-- The statement's generator is Hermitian on `{−1, 0, +1}`. -/
theorem gen_hermitian : IsHermitianHopping 1 userSimOffsets (fun z => -userSimPhysHopping z) := by
  intro z hz
  refine ⟨neg_mem z hz, ?_⟩
  simp only [userSimOffsets, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · have : (-fun _ => (-1 : ℤ) : Fin 1 → ℤ) = fun _ => 1 := by funext i; simp
    dsimp only
    rw [this, phys_plus, phys_minus, map_neg, ← conj_plus, Complex.conj_conj]
  · have : (-fun _ => (0 : ℤ) : Fin 1 → ℤ) = fun _ => 0 := by funext i; simp
    dsimp only
    rw [this, phys_zero, map_neg, map_div₀, map_one, map_ofNat]
  · have : (-fun _ => (1 : ℤ) : Fin 1 → ℤ) = fun _ => -1 := by funext i; simp
    dsimp only
    rw [this, phys_plus, phys_minus, map_neg, conj_plus]

/-- **Bite of the Hermitian hypothesis**: the same coefficient `−1 + i/2` on both hops, without the conjugation, is not
Hermitian (its value at `−1` is not the conjugate of its value at `+1`). -/
theorem unconjugated_not_hermitian :
    ¬ IsHermitianHopping 1 userSimOffsets (fun z => if z 0 = 0 then (1 / 3 : ℂ) else -1 + Complex.I / 2) := by
  intro h
  have := (h (fun _ => 1) (by decide)).2
  have e : (-fun _ => (1 : ℤ) : Fin 1 → ℤ) = fun _ => -1 := by funext i; simp
  rw [e] at this
  have h1 : ((fun _ => (-1 : ℤ)) : Fin 1 → ℤ) 0 ≠ 0 := by decide
  have h2 : ((fun _ => (1 : ℤ)) : Fin 1 → ℤ) 0 ≠ 0 := by decide
  simp only [h1, h2, ↓reduceIte, conj_plus] at this
  have him := congrArg Complex.im this
  simp at him
  norm_num at him

/-- The datum evaluated: `δ_{−2}(−2) = 1`, `δ_{−2}(−1) = 0`. -/
theorem datum_source : (lp.single 2 (fun _ => -2) 1 : LatticeL2 1) (fun _ => -2) = 1 := by
  rw [lp.single_apply, Pi.single_eq_same]

theorem datum_detector : (lp.single 2 (fun _ => -2) 1 : LatticeL2 1) (fun _ => -1) = 0 := by
  rw [lp.single_apply, Pi.single_eq_of_ne (by decide)]

/-- **Bite of the solution notion**: the constant curve `δ_{−2}` is not a solution (its derivative `0` is not
`i H δ_{−2}`, which is `i (1 − i/2) = 1/2 + i` at the site `−1`). -/
theorem const_not_solution : ¬ IsUserSimSolution (fun _ => lp.single 2 (fun _ => -2) 1) := by
  rintro ⟨-, h⟩
  obtain ⟨w, hw, hwx⟩ := h 0
  have h0 : w = 0 := (hasDerivAt_const (0 : ℝ) (lp.single 2 (fun _ => (-2 : ℤ)) 1 : LatticeL2 1)).unique hw |>.symm
  have hx := hwx (fun _ => -1)
  have happ : hopApply 1 userSimOffsets (fun z => -userSimPhysHopping z)
      (fun y => (lp.single 2 (fun _ => (-2 : ℤ)) 1 : LatticeL2 1) y) (fun _ => -1) = 1 - Complex.I / 2 := by
    rw [hopApply, userSimOffsets, Finset.sum_insert (by decide), Finset.sum_pair zero_ne_plus]
    have a1 : ((fun _ => (-1 : ℤ)) - fun _ => -1 : Fin 1 → ℤ) ≠ fun _ => -2 := by decide
    have a2 : ((fun _ => (-1 : ℤ)) - fun _ => 0 : Fin 1 → ℤ) ≠ fun _ => -2 := by decide
    have a3 : ((fun _ => (-1 : ℤ)) - fun _ => 1 : Fin 1 → ℤ) = fun _ => -2 := by decide
    simp only [lp.single_apply, Pi.single_eq_of_ne a1, Pi.single_eq_of_ne a2, a3, Pi.single_eq_same, phys_plus]
    ring
  rw [h0, happ] at hx
  have := congrArg Complex.re hx
  norm_num at this

/-- The constant curve `δ_{−2}` violates the lower real-part, lower imaginary-part and lower probability clauses at
`(1/5, −1)` (its value there is `0`): the conclusions are not true of every curve. -/
theorem const_violates :
    ¬ (110297178 / 1000000000 : ℝ) ≤
        ((fun _ => lp.single 2 (fun _ => -2) 1 : ℝ → LatticeL2 1) (1 / 5) (fun _ => -1)).re ∧
      ¬ (188111587 / 1000000000 : ℝ) ≤
        ((fun _ => lp.single 2 (fun _ => -2) 1 : ℝ → LatticeL2 1) (1 / 5) (fun _ => -1)).im ∧
      ¬ (475514366 / 10000000000 : ℝ) ≤
        ‖(fun _ => lp.single 2 (fun _ => -2) 1 : ℝ → LatticeL2 1) (1 / 5) (fun _ => -1)‖ ^ 2 := by
  simp only [datum_detector, Complex.zero_re, Complex.zero_im, norm_zero]
  norm_num

/-- **Form B**: the statement alone gives a solution with `0 < Re u(1/5, −1) < Im u(1/5, −1)` and positive squared
modulus (the signs and the order that the physical sign, the time sign and the orientation must produce). -/
theorem re_pos_lt_im (h : UserSimOneStatement) :
    ∃ u : ℝ → LatticeL2 1, IsUserSimSolution u ∧ 0 < (u (1 / 5) (fun _ => -1)).re ∧
      (u (1 / 5) (fun _ => -1)).re < (u (1 / 5) (fun _ => -1)).im ∧ 0 < ‖u (1 / 5) (fun _ => -1)‖ ^ 2 := by
  obtain ⟨⟨u, hu, -⟩, hall⟩ := h
  obtain ⟨hre1, hre2, him1, -, hp1, -⟩ := hall u hu
  exact ⟨u, hu, by linarith, by linarith, by linarith⟩

end OscInt.API.UserSimSanity
