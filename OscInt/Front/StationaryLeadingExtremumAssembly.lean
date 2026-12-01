/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.StationaryLeadingSharpFinal
import Blueprint.StationaryLeadingExtremum

/-!
# Batch SPLX: the lead's assembly from the blueprint parts

The four statements from the parts of `Blueprint/StationaryLeadingExtremum.lean`, the proved batch SPL (SPL-S
`OscInt.API.stationaryLeading`, SPL-A `OscInt.API.stationaryLeadingAttained`) and the proved parts of batch SPL-N
(`splnTaylor`, `splnLower`, `splnSmall`, `splnTail`, `splnThirdPos`). Route `docs/proof-SPLX.md`, assembly section.
The implications SPLX-M ⇒ SPLX-B and SPLX-V ⇒ SPLX-K (clarification SPLX-a) are compiled here as
`stationaryLeadingBestConstant_of` and `stationaryLeadingTight_of`.
-/

namespace OscInt.SPLXAux

open OscInt.Statements OscInt.Blueprint.SPLX OscInt.SPLNAux MeasureTheory

/-- `‖κ(x)‖ = ‖κ₊(|x|)‖` (κ is odd). -/
theorem splx_norm_kernel (x : ℝ) : ‖splKernel x‖ = ‖splKernelPos |x|‖ := by
  unfold splKernel
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [norm_neg, abs_of_neg (not_le.mp h)]

/-- The left end of the bracket is positive. -/
theorem splx_a_pos : (0 : ℝ) < 446566817477 / 274877906944 := by norm_num

/-- From the parts: a point `x*` of `(a, b)` at which `‖κ₊‖` is strictly larger than at every other `x ≥ 0`. -/
theorem splx_max_of (hC : SplxCellsFacts) (hX : SplxSeriesFacts) (hS : SplxSignFacts) (hK : SplxCurvFacts)
    (hD : SplxCalcFacts) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      ∀ x : ℝ, 0 ≤ x → x ≠ xs → ‖splKernelPos x‖ < ‖splKernelPos xs‖ := by
  obtain ⟨hga, hgb⟩ := hS hX
  obtain ⟨xs, hxa, hxb, hmax⟩ := hD hga hgb (hK hX)
  refine ⟨xs, hxa, hxb, ?_⟩
  have hsq : ∀ x : ℝ, 8 / 5 ≤ x → x ≤ 33 / 20 → x ≠ xs → ‖splKernelPos x‖ < ‖splKernelPos xs‖ :=
    fun x h1 h2 hne => lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hmax x h1 h2 hne)
  have hq : (72197399 / 100000000 : ℝ) < ‖splKernelPos xs‖ := by
    have hl := splnLower splnTaylor
    by_cases h : (8123 / 5000 : ℝ) = xs
    · rw [← h]; exact hl
    · exact hl.trans (hsq _ (by norm_num) (by norm_num) h)
  intro x hx0 hne
  rcases le_or_gt x (1 / 2) with h1 | h1
  · exact lt_of_le_of_lt ((splnSmall x hx0 h1).trans (by norm_num)) hq
  rcases le_or_gt x (8 / 5) with h2 | h2
  · exact lt_of_le_of_lt (hC.1 x h1.le h2) hq
  rcases le_or_gt x (33 / 20) with h3 | h3
  · exact hsq x h2.le h3 hne
  rcases le_or_gt x 4 with h4 | h4
  · exact lt_of_le_of_lt (hC.2 x h3.le h4) hq
  · exact lt_of_le_of_lt ((splnTail x h4.le).trans (by norm_num)) hq

/-- SPLX-M from the parts. -/
theorem splKernelArgmax_of (hC : SplxCellsFacts) (hX : SplxSeriesFacts) (hS : SplxSignFacts)
    (hK : SplxCurvFacts) (hD : SplxCalcFacts) : SplKernelArgmaxStatement := by
  obtain ⟨xs, hxa, hxb, hlt⟩ := splx_max_of hC hX hS hK hD
  have hxs0 : 0 < xs := splx_a_pos.trans hxa
  refine ⟨xs, hxa, hxb, fun x => ?_⟩
  rw [splx_norm_kernel xs, abs_of_pos hxs0, splx_norm_kernel x]
  by_cases h : |x| = xs
  · rw [h]; exact ⟨le_rfl, ⟨fun _ => (abs_eq hxs0.le).mp h, fun _ => rfl⟩⟩
  · have hl := hlt |x| (abs_nonneg x) h
    exact ⟨hl.le, ⟨fun he => absurd he hl.ne, fun he => absurd ((abs_eq hxs0.le).mpr he) h⟩⟩

/-- SPLX-V from SPLX-M and the value part. -/
theorem splKernelMaxValue_of (hM : SplKernelArgmaxStatement) (hV : SplxValueFacts) :
    SplKernelMaxValueStatement := by
  obtain ⟨xs, hxa, hxb, hmax⟩ := hM
  have hxs0 : 0 < xs := splx_a_pos.trans hxa
  refine ⟨xs, hxa, hxb, fun x => (hmax x).1, ?_, ?_⟩
  · have h := (hmax (4465668174771 / 2748779069440)).1
    rw [splx_norm_kernel, abs_of_pos (by norm_num)] at h
    exact hV.2.trans_le h
  · rw [splx_norm_kernel, abs_of_pos hxs0]
    exact hV.1 xs hxa.le hxb.le

/-- SPLX-K from SPLX-V and SPL-S (clarification SPLX-a). -/
theorem stationaryLeadingTight_of (hV : SplKernelMaxValueStatement) : StationaryLeadingTightStatement := by
  obtain ⟨xs, -, -, hmax, -, hU⟩ := hV
  intro g g₁ g₂ g₃ lam hg hlam
  obtain ⟨τ, -, hτ⟩ := OscInt.API.stationaryLeading g g₁ g₂ g₃ lam hg hlam
  refine hτ.trans ?_
  have h0 : 0 ≤ ∫ t, ‖g₃ t‖ := integral_nonneg fun _ => norm_nonneg _
  have h1 : 0 ≤ lam ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hlam.le _
  have := (hmax τ).trans hU
  gcongr

/-- SPLX-B from SPLX-M, SPL-S, SPL-A and SPL-N part N10 (clarification SPLX-a). -/
theorem stationaryLeadingBestConstant_of (hM : SplKernelArgmaxStatement) :
    StationaryLeadingBestConstantStatement := by
  obtain ⟨xs, hxa, hxb, hmax⟩ := hM
  have hxs0 : 0 < xs := splx_a_pos.trans hxa
  refine ⟨xs, hxa, hxb, fun x => (hmax x).1, ?_, ?_⟩
  · intro g g₁ g₂ g₃ lam hg hlam
    obtain ⟨τ, -, hτ⟩ := OscInt.API.stationaryLeading g g₁ g₂ g₃ lam hg hlam
    refine hτ.trans ?_
    have h0 : 0 ≤ ∫ t, ‖g₃ t‖ := integral_nonneg fun _ => norm_nonneg _
    have h1 : 0 ≤ lam ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hlam.le _
    have := (hmax τ).1
    gcongr
  · intro c hall
    by_contra hck
    replace hck := not_le.mp hck
    set k := ‖splKernel xs‖ with hk
    obtain ⟨g, g₁, g₂, g₃, hg, hsm, hcs, hne, hA⟩ :=
      OscInt.API.stationaryLeadingAttained xs ((k - c) / 2) hxs0.le (by linarith)
    have hpos := splnThirdPos g g₁ g₂ g₃ hg hsm hcs hne
    have hub := hall g g₁ g₂ g₃ 1 hg one_pos
    rw [Real.one_rpow, mul_one] at hub
    have : (k - (k - c) / 2) * (∫ t, ‖g₃ t‖) ≤ c * (∫ t, ‖g₃ t‖) := hA.trans hub
    nlinarith

end OscInt.SPLXAux
