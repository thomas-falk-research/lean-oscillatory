/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.StationaryLeadingSharpFinal
import Blueprint.StationaryLeadingExtremum

/-!
# Batch SPLX, parts X1 and X2: the exclusion cells, the value cell and the lower point

Route `docs/proof-SPLX.md`, X1 and X2. The proved generic cell soundness of SPL-N (`splnC_cell`, coverage by
`splnC_chain_sound`) with the threshold `q = 72197399/10⁸` on the packet's 17 cells (8 on `[1/2, 8/5]`, 9 on
`[33/20, 4]`; the lists `CELLS_LEFT`, `CELLS_RIGHT` of `numerics/review/splx_exact_checks.py`) and with the threshold
`U` on the single cell `[a, b]`; the lower point `L < ‖κ₊(c)‖` by the argument of `splnC_lower_of` at `c`, the
midpoint of `[a, b]`. The Boolean checkers are evaluated by the kernel (`decide +kernel`), as in SPL-N part N7.
-/

namespace OscInt.SPLXAux

open OscInt.Statements OscInt.Blueprint.SPLN OscInt.Blueprint.SPLX OscInt.SPLNAux

/-- `q = 72197399/10⁸`. -/
def splxC_q : ℚ := 72197399 / 100000000

/-- The 8 cells covering `[1/2, 8/5]`. -/
def splxC_left : List (ℚ × ℚ) :=
  [(1/2, 31/40), (31/40, 21/20), (21/20, 53/40), (53/40, 117/80), (117/80, 49/32), (49/32, 501/320),
    (501/320, 1013/640), (1013/640, 8/5)]

/-- The 9 cells covering `[33/20, 4]`. -/
def splxC_right : List (ℚ × ℚ) :=
  [(33/20, 4271/2560), (4271/2560, 2159/1280), (2159/1280, 1103/640), (1103/640, 115/64), (115/64, 311/160),
    (311/160, 179/80), (179/80, 113/40), (113/40, 273/80), (273/80, 4)]

/-- All 17 cells pass at `q` and the two lists cover `[1/2, 8/5]` and `[33/20, 4]`. -/
def splxC_check : Bool :=
  splxC_left.all (splnC_cellOK splxC_q) && splnC_chain (1 / 2) splxC_left (8 / 5) &&
    splxC_right.all (splnC_cellOK splxC_q) && splnC_chain (33 / 20) splxC_right 4

theorem splxC_check_true : splxC_check = true := by decide +kernel

/-- `a = 446566817477/2³⁸`. -/
def splxC_a : ℚ := 446566817477 / 274877906944

/-- `b = 1116417043693/(5·2³⁷)`. -/
def splxC_b : ℚ := 1116417043693 / 687194767360

/-- `U = 36098699949901/(5·10¹³)`. -/
def splxC_U : ℚ := 36098699949901 / 50000000000000

/-- The value cell `[a, b]` passes at `U`. -/
theorem splxC_value_true : splnC_cellOK splxC_U (splxC_a, splxC_b) = true := by decide +kernel

/-- `c = 4465668174771/(5·2³⁹)`, the midpoint of `[a, b]`. -/
def splxC_c : ℚ := 4465668174771 / 2748779069440

/-- The threshold `L + 2 I_32(c) + (s₁ − s₀) c²/4` with `L = 72197399899801/10¹⁴`. -/
def splxC_T : ℚ :=
  72197399899801 / 100000000000000 + 2 * splnC_Iq 32 splxC_c + (splnC_s1 - splnC_s0) * splxC_c ^ 2 / 4

/-- The lower-point test `T² < ‖P(c, s_m)‖²`. -/
def splxC_lowOK : Bool :=
  decide (splxC_T ^ 2 < splnC_re splnC_sm splxC_c ^ 2 + splnC_im splnC_sm splxC_c ^ 2)

theorem splxC_lowOK_true : splxC_lowOK = true := by decide +kernel

/-- A list checker turns into a bound on every point it covers. -/
theorem splxC_list_bound (q : ℚ) (L : List (ℚ × ℚ)) (c d : ℚ) (hall : L.all (splnC_cellOK q) = true)
    (hch : splnC_chain c L d = true) (x : ℝ) (hcx : (c : ℝ) ≤ x) (hxd : x ≤ d) :
    ‖splKernelPos x‖ ≤ q := by
  obtain ⟨p, hp, h1, h2⟩ := splnC_chain_sound L c d hch x hcx hxd
  exact splnC_cell splnTaylor splnSecond splnInterp q p (List.all_eq_true.mp hall p hp) x h1 h2

/-- **X1** `‖κ₊‖ ≤ q` on `[1/2, 8/5]` and on `[33/20, 4]`. -/
theorem splxCells : SplxCellsFacts := by
  have h := splxC_check_true
  simp only [splxC_check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl, hlc⟩, hr⟩, hrc⟩ := h
  have hq : ((splxC_q : ℚ) : ℝ) = 72197399 / 100000000 := by norm_num [splxC_q]
  constructor
  · intro x h1 h2
    rw [← hq]
    exact splxC_list_bound _ _ (1 / 2) (8 / 5) hl hlc x (by norm_num; linarith) (by norm_num; linarith)
  · intro x h1 h2
    rw [← hq]
    exact splxC_list_bound _ _ (33 / 20) 4 hr hrc x (by norm_num; linarith) (by norm_num; linarith)

/-- The lower point: `L < ‖κ₊(c)‖` (the argument of `splnC_lower_of`). -/
theorem splxC_lower : (72197399899801 / 100000000000000 : ℝ) <
    ‖splKernelPos (4465668174771 / 2748779069440)‖ := by
  have h := splxC_lowOK_true
  simp only [splxC_lowOK, decide_eq_true_eq] at h
  have hx : ((splxC_c : ℚ) : ℝ) = 4465668174771 / 2748779069440 := by norm_num [splxC_c]
  rw [← hx]
  have hTx := splnTaylor (splxC_c : ℝ) (by rw [hx]; norm_num) (by rw [hx]; norm_num)
  have hlt : (splxC_T : ℝ) < ‖splnC_A splxC_c + (((splnC_sm : ℚ) : ℝ) : ℂ) * splnC_D splxC_c‖ := by
    apply splnC_lt_norm
    rw [splnC_AD_re, splnC_AD_im]
    exact_mod_cast h
  have hTd : (splxC_T : ℝ) = 72197399899801 / 100000000000000 + 2 * splnI 32 (splxC_c : ℝ) +
      ((splnC_s1 : ℚ) - (splnC_s0 : ℝ)) * (splxC_c : ℝ) ^ 2 / 4 := by
    simp only [splxC_T]
    push_cast [splnC_Iq_cast]
    ring
  have hm := splnC_centre_mid splxC_c
  have h1 := norm_sub_norm_le (splnC_A splxC_c + (((splnC_sm : ℚ) : ℝ) : ℂ) * splnC_D splxC_c)
    (splnCentre (Real.sqrt Real.pi) splxC_c)
  have h2 := norm_sub_norm_le (splnCentre (Real.sqrt Real.pi) splxC_c) (splKernelPos splxC_c)
  rw [norm_sub_rev] at h1 h2
  linarith

/-- **X2** `‖κ₊‖ ≤ U` on `[a, b]`, and `L < ‖κ₊(c)‖`. -/
theorem splxValue : SplxValueFacts := by
  refine ⟨fun x h1 h2 => ?_, splxC_lower⟩
  have ha : ((splxC_a : ℚ) : ℝ) = 446566817477 / 274877906944 := by norm_num [splxC_a]
  have hb : ((splxC_b : ℚ) : ℝ) = 1116417043693 / 687194767360 := by norm_num [splxC_b]
  have hU : ((splxC_U : ℚ) : ℝ) = 36098699949901 / 50000000000000 := by norm_num [splxC_U]
  rw [← hU]
  exact splnC_cell splnTaylor splnSecond splnInterp _ (splxC_a, splxC_b) splxC_value_true x
    (by rw [ha]; exact h1) (by rw [hb]; exact h2)

end OscInt.SPLXAux
