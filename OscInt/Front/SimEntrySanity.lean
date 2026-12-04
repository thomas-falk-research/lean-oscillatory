/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Statements.SimEntry

/-! # Sanity theorems for the batch-SIM statement constants

The two statements of `OscInt/Statements/SimEntry.lean` are closed propositions about one model, so this layer tests the
definitions they unfold to and the relations between them (lessons 33, 38, 44, 47; rules 8 and 9):
* form A, on the definitions: the offset set is exactly `{+1, −1}` (two elements, closed under negation, without `0`
  and `±2`), and the operator of `IsSimChainSolution` is `(H g)(x) = g(x − 1) + g(x + 1)`;
* bite of the solution notion: the constant curve `δ₀` is not a solution, and it violates the imaginary-part clause
  and the lower probability clause at `u(1/10, +1)` (both parts are needed: the conclusion is not true of every curve);
* form B: each statement constant, as the only hypothesis, gives a solution with `Im u(1/10, +1) > 0` (the sign the
  physical convention `H_phys = −H` must produce), and SIM-ENTRY-8 implies SIM-ENTRY-2 (the intervals are nested).

No theorem here proves either statement or their existence conjunct, uses `OscInt.API.hopEntry`,
`OscInt.API.finiteRangeExistsUnique` or any other proved theorem of batches FRG and PRP, or evaluates `gaussWalk` or
`gaussTaylorNum`. The implication SIM-ENTRY-8 ⇒ SIM-ENTRY-2 is compiled here before the freeze, and is disclosed as
such in `docs/statements.md`. The planted controls of the batch are exact computations, recorded under
`docs/replay/plants/2026-12-04-SIM/`.
-/

namespace OscInt.API.SimEntrySanity

open OscInt.Statements

/-- The two offsets are distinct. -/
theorem plus_ne_minus : (fun _ => (1 : ℤ) : Fin 1 → ℤ) ≠ fun _ => -1 := by decide

/-- The offset set has exactly two elements. -/
theorem simChainOffsets_card : simChainOffsets.card = 2 := by decide

theorem plus_mem : (fun _ => (1 : ℤ) : Fin 1 → ℤ) ∈ simChainOffsets := by decide

theorem minus_mem : (fun _ => (-1 : ℤ) : Fin 1 → ℤ) ∈ simChainOffsets := by decide

theorem zero_not_mem : (0 : Fin 1 → ℤ) ∉ simChainOffsets := by decide

theorem two_not_mem : (fun _ => (2 : ℤ) : Fin 1 → ℤ) ∉ simChainOffsets := by decide

theorem neg_two_not_mem : (fun _ => (-2 : ℤ) : Fin 1 → ℤ) ∉ simChainOffsets := by decide

/-- The offset set is closed under negation (the first half of `IsHermitianHopping`). -/
theorem neg_mem : ∀ z ∈ simChainOffsets, -z ∈ simChainOffsets := by decide

/-- The operator of `IsSimChainSolution`: `(H g)(x) = g(x − 1) + g(x + 1)`. -/
theorem hopApply_sim (g : (Fin 1 → ℤ) → ℂ) (x : Fin 1 → ℤ) :
    hopApply 1 simChainOffsets (fun _ => 1) g x = g (x - fun _ => 1) + g (x + fun _ => 1) := by
  rw [hopApply, simChainOffsets, Finset.sum_pair plus_ne_minus, one_mul, one_mul]
  congr 2

/-- The datum evaluated: `δ₀(0) = 1`, `δ₀(+1) = 0`. -/
theorem datum_zero : (lp.single 2 0 1 : LatticeL2 1) 0 = 1 := by
  rw [lp.single_apply, Pi.single_eq_same]

theorem datum_one : (lp.single 2 0 1 : LatticeL2 1) (fun _ => 1) = 0 := by
  rw [lp.single_apply, Pi.single_eq_of_ne (by decide)]

/-- **Bite of the solution notion**: the constant curve `δ₀` is not a solution (its derivative `0` is not
`i H δ₀`, which is `i` at the site `+1`). -/
theorem const_not_solution : ¬ IsSimChainSolution (fun _ => lp.single 2 0 1) := by
  rintro ⟨-, h⟩
  obtain ⟨w, hw, hwx⟩ := h 0
  have h0 : w = 0 := (hasDerivAt_const (0 : ℝ) (lp.single 2 (0 : Fin 1 → ℤ) 1)).unique hw |>.symm
  have hx := hwx (fun _ => 1)
  rw [h0, hopApply_sim] at hx
  have e1 : ((fun _ => (1 : ℤ)) - fun _ => 1 : Fin 1 → ℤ) = 0 := by decide
  have e2 : ((fun _ => (1 : ℤ)) + fun _ => 1 : Fin 1 → ℤ) ≠ 0 := by decide
  rw [e1, datum_zero, lp.single_apply, Pi.single_eq_of_ne e2] at hx
  norm_num at hx
  exact Complex.I_ne_zero hx.symm

/-- The constant curve `δ₀` violates the imaginary-part clause and the lower probability clause of SIM-ENTRY-2 at
`(1/10, +1)` (its value there is `0`): the conclusions are not true of every curve. -/
theorem const_violates_two :
    ¬ |((fun _ => lp.single 2 0 1 : ℝ → LatticeL2 1) (1 / 10) (fun _ => 1)).im - 1 / 10| ≤ 1 / 750 ∧
      ¬ (1369 / 140625 : ℝ) ≤ ‖(fun _ => lp.single 2 0 1 : ℝ → LatticeL2 1) (1 / 10) (fun _ => 1)‖ ^ 2 := by
  simp only [datum_one, Complex.zero_im, norm_zero]
  norm_num

/-- The same for SIM-ENTRY-8. -/
theorem const_violates_eight :
    ¬ |((fun _ => lp.single 2 0 1 : ℝ → LatticeL2 1) (1 / 10) (fun _ => 1)).im - 143281199 / 1440000000| ≤
        1 / 708750000000 ∧
      ¬ (1273149896618849362367881 / 128595600000000000000000000 : ℝ) ≤
        ‖(fun _ => lp.single 2 0 1 : ℝ → LatticeL2 1) (1 / 10) (fun _ => 1)‖ ^ 2 := by
  simp only [datum_one, Complex.zero_im, norm_zero]
  norm_num

/-- **Form B, SIM-ENTRY-2**: the statement alone gives a solution whose amplitude at `(1/10, +1)` has positive
imaginary part (the sign fixed by `u′ = i H u` with `H = −H_phys`), and positive squared modulus. -/
theorem two_im_pos (h : SimEntryTwoStatement) :
    ∃ u : ℝ → LatticeL2 1, IsSimChainSolution u ∧ 0 < (u (1 / 10) (fun _ => 1)).im ∧
      0 < ‖u (1 / 10) (fun _ => 1)‖ ^ 2 := by
  obtain ⟨⟨u, hu, -⟩, hall⟩ := h
  obtain ⟨-, him, hlo, -⟩ := hall u hu
  refine ⟨u, hu, ?_, by linarith⟩
  have := (abs_le.mp him).1
  linarith

/-- **Form B, SIM-ENTRY-8**: as `two_im_pos`. -/
theorem eight_im_pos (h : SimEntryEightStatement) :
    ∃ u : ℝ → LatticeL2 1, IsSimChainSolution u ∧ 0 < (u (1 / 10) (fun _ => 1)).im ∧
      0 < ‖u (1 / 10) (fun _ => 1)‖ ^ 2 := by
  obtain ⟨⟨u, hu, -⟩, hall⟩ := h
  obtain ⟨-, him, hlo, -⟩ := hall u hu
  refine ⟨u, hu, ?_, by linarith⟩
  have := (abs_le.mp him).1
  linarith

/-- **Form B, nesting**: SIM-ENTRY-8 implies SIM-ENTRY-2 (every interval of the first lies inside the corresponding
interval of the second: `1/10 − 143281199/1440000000 = 718801/1440000000 ≤ 1/750 − 1/708750000000`). -/
theorem eight_implies_two (h : SimEntryEightStatement) : SimEntryTwoStatement := by
  obtain ⟨hex, hall⟩ := h
  refine ⟨hex, fun u hu => ?_⟩
  obtain ⟨hre, him, hlo, hhi⟩ := hall u hu
  obtain ⟨him1, him2⟩ := abs_le.mp him
  refine ⟨hre.trans (by norm_num), abs_le.mpr ⟨by linarith, by linarith⟩, le_trans (by norm_num) hlo,
    hhi.trans (by norm_num)⟩

end OscInt.API.SimEntrySanity
