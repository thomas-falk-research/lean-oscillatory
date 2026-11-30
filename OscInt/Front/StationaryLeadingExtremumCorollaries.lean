/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.StationaryLeadingExtremumFinal

/-!
# Batch SPLX: corollaries (not pinned statements) and sharp controls of the value cell

Written after the post-proof reviews (`review/2026-11-30-SPLX-post-proof-answers.md`, findings C-M1, C-N4, B1, C-N6).
Not statements of the batch and not pinned: they make two claims of the records machine-checked instead of
numerical. `splx_kernel_le_U_sub`: `|κ| ≤ U − 10⁻¹⁵` on the real line, so the constant `U` of SPLX-K is not the best
constant. `splx_bestConstant_window`: the best constant of SPL-K is the least element of its set and lies in
`(L₋, U − 10⁻¹⁵]`. Two kernel-decided controls show that the value cell `[a, b]` passes at `U − 10⁻¹⁵` and fails at
`U − 27·10⁻¹⁶`, below the numerically computed maximum `U − 2.653·10⁻¹⁵`.
-/

namespace OscInt.SPLXAux

open OscInt.Statements OscInt.Blueprint.SPLN OscInt.SPLNAux MeasureTheory

/-- The value cell `[a, b]` passes at `U − 10⁻¹⁵`. -/
theorem splxW_value_true : splnC_cellOK (splxC_U - 1 / 10 ^ 15) (splxC_a, splxC_b) = true := by decide +kernel

/-- Control: the value cell fails at `U − 27·10⁻¹⁶`, which is below the maximum of `|κ|`. -/
theorem splxW_value_false : splnC_cellOK (splxC_U - 27 / 10 ^ 16) (splxC_a, splxC_b) = false := by decide +kernel

/-- `|κ| ≤ U − 10⁻¹⁵` on the real line: `U = 36098699949901/(5·10¹³)` is not the best constant. -/
theorem splx_kernel_le_U_sub (x : ℝ) :
    ‖splKernel x‖ ≤ 36098699949901 / 50000000000000 - 1 / 10 ^ 15 := by
  obtain ⟨xs, hxa, hxb, hmax⟩ := OscInt.API.splKernelArgmax
  have hxs0 : 0 < xs := splx_a_pos.trans hxa
  refine (hmax x).1.trans ?_
  rw [splx_norm_kernel xs, abs_of_pos hxs0]
  have ha : ((splxC_a : ℚ) : ℝ) = 446566817477 / 274877906944 := by norm_num [splxC_a]
  have hb : ((splxC_b : ℚ) : ℝ) = 1116417043693 / 687194767360 := by norm_num [splxC_b]
  have hU : ((splxC_U - 1 / 10 ^ 15 : ℚ) : ℝ) = 36098699949901 / 50000000000000 - 1 / 10 ^ 15 := by
    norm_num [splxC_U]
  rw [← hU]
  exact splnC_cell splnTaylor splnSecond splnInterp _ (splxC_a, splxC_b) splxW_value_true xs
    (by rw [ha]; exact hxa.le) (by rw [hb]; exact hxb.le)

/-- The best constant of SPL-K is the least element of its set and lies in `(L₋, U − 10⁻¹⁵]`. -/
theorem splx_bestConstant_window :
    ∃ k : ℝ, IsLeast {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
        ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} k ∧
      (72197399899801 / 100000000000000 : ℝ) < k ∧ k ≤ 36098699949901 / 50000000000000 - 1 / 10 ^ 15 := by
  obtain ⟨xs, -, -, hmaxx, hI⟩ := OscInt.API.stationaryLeadingBestConstant
  obtain ⟨ys, -, -, -, hL, -⟩ := OscInt.API.splKernelMaxValue
  exact ⟨‖splKernel xs‖, hI, hL.trans_le (hmaxx ys), splx_kernel_le_U_sub xs⟩

end OscInt.SPLXAux
