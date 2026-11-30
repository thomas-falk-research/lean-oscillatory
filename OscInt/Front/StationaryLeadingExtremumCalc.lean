/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import Blueprint.StationaryLeadingExtremum
import OscInt.Front.StationaryLeadingSharpFinal

/-!
# Batch SPLX, part X6: the calculus step (`SplxCalcFacts`)

`HasDerivAt κ₊ κ₁`, `HasDerivAt κ₁ κ₂` (proved here; `κ₁`, `κ₂` are the witnesses of SPL-N's N4) and the real- and
imaginary-part maps give `G′ = G₁` and `G₁′ = G₂` on all of `ℝ`. With `G₂ < 0` on `[A, B]`, `G₁` is strictly antitone
there; the intermediate value theorem on `[a, b]` gives `x*` with `G₁(x*) = 0`, so `G₁ > 0` on `[A, x*)` and `G₁ < 0`
on `(x*, B]`, and `G` is strictly monotone on `[A, x*]` and strictly antitone on `[x*, B]`: `G(x) < G(x*)` for `x ∈
[A, B]`, `x ≠ x*`.
-/

namespace OscInt.SPLXAux

open Set OscInt.Statements OscInt.Blueprint.StationaryLeading OscInt.Blueprint.SPLX
open OscInt.StationaryLeadingAux OscInt.SPLNAux

/-- The real part of a differentiable `f : ℝ → ℂ` has the derivative `Re f′`. -/
theorem splxD_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {u : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun x => (f x).re) f'.re u := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hf
  simpa only [Function.comp_def, Complex.reCLM_apply] using h

/-- The imaginary part of a differentiable `f : ℝ → ℂ` has the derivative `Im f′`. -/
theorem splxD_hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {u : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun x => (f x).im) f'.im u := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hf
  simpa only [Function.comp_def, Complex.imCLM_apply] using h

/-- `κ₊′ = κ₁` on `ℝ`. -/
theorem splxD_hasDerivAt_kernelPos (u : ℝ) : HasDerivAt splKernelPos (splxK1 u) u :=
  splKer_hasDerivAt_kernelPos splnT_fresnelFacts u

/-- `κ₁′ = κ₂` on `ℝ`. -/
theorem splxD_hasDerivAt_K1 (u : ℝ) : HasDerivAt splxK1 (splxK2 u) u := by
  have h := (splKer_hasDerivAt_fresnelE u).add (((splKer_hasDerivAt_ofReal u).const_mul Complex.I).mul
    ((splValue_prim_hasDerivAt u).const_sub fresnelLimit))
  have hfun : splxK1 = fun x => fresnelE x + Complex.I * (x : ℂ) * (fresnelLimit - fresnelPrim x) := rfl
  rw [hfun]
  convert h using 1
  unfold splxK2
  ring

/-- `G′ = G₁` on `ℝ`. -/
theorem splxD_hasDerivAt_G (u : ℝ) : HasDerivAt splxG (splxG1 u) u := by
  have hr := splxD_hasDerivAt_re (splxD_hasDerivAt_kernelPos u)
  have hi := splxD_hasDerivAt_im (splxD_hasDerivAt_kernelPos u)
  have h := (hr.mul hr).add (hi.mul hi)
  have hfun : splxG = fun x => (splKernelPos x).re * (splKernelPos x).re +
      (splKernelPos x).im * (splKernelPos x).im := by
    funext x
    rw [splxG, Complex.sq_norm, Complex.normSq_apply]
  rw [hfun]
  convert h using 1
  unfold splxG1
  ring

/-- `G₁′ = G₂` on `ℝ`. -/
theorem splxD_hasDerivAt_G1 (u : ℝ) : HasDerivAt splxG1 (splxG2 u) u := by
  have hr := splxD_hasDerivAt_re (splxD_hasDerivAt_kernelPos u)
  have hi := splxD_hasDerivAt_im (splxD_hasDerivAt_kernelPos u)
  have hr1 := splxD_hasDerivAt_re (splxD_hasDerivAt_K1 u)
  have hi1 := splxD_hasDerivAt_im (splxD_hasDerivAt_K1 u)
  have h := ((hr.mul hr1).add (hi.mul hi1)).const_mul (2 : ℝ)
  have hfun : splxG1 = fun x => 2 * ((splKernelPos x).re * (splxK1 x).re +
      (splKernelPos x).im * (splxK1 x).im) := rfl
  rw [hfun]
  convert h using 1
  unfold splxG2
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **X6** (`SplxCalcFacts`): the signs of `G₁` at `a`, `b` and `G₂ < 0` on `[A, B]` give the strict maximum. -/
theorem splxCalc : OscInt.Blueprint.SPLX.SplxCalcFacts := by
  intro ha hb hcurv
  set a : ℝ := 446566817477 / 274877906944 with ha_def
  set b : ℝ := 1116417043693 / 687194767360 with hb_def
  have hAa : (8 / 5 : ℝ) < a := by rw [ha_def]; norm_num
  have hab : a < b := by rw [ha_def, hb_def]; norm_num
  have hbB : b < (33 / 20 : ℝ) := by rw [hb_def]; norm_num
  have hcontG : Continuous splxG :=
    continuous_iff_continuousAt.2 fun u => (splxD_hasDerivAt_G u).continuousAt
  have hcontG1 : Continuous splxG1 :=
    continuous_iff_continuousAt.2 fun u => (splxD_hasDerivAt_G1 u).continuousAt
  -- (3) `G₁` is strictly antitone on `[A, B]`.
  have hanti : StrictAntiOn splxG1 (Icc (8 / 5 : ℝ) (33 / 20)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcontG1.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(splxD_hasDerivAt_G1 x).deriv]
    exact hcurv x hx.1.le hx.2.le
  -- (4) intermediate values on `[a, b]`.
  obtain ⟨xs, ⟨hxa, hxb⟩, hxs⟩ :=
    intermediate_value_Ioo' hab.le hcontG1.continuousOn (show (0 : ℝ) ∈ Ioo (splxG1 b) (splxG1 a) from ⟨hb, ha⟩)
  refine ⟨xs, hxa, hxb, ?_⟩
  have hAxs : (8 / 5 : ℝ) < xs := hAa.trans hxa
  have hxsB : xs < (33 / 20 : ℝ) := hxb.trans hbB
  have hxsI : xs ∈ Icc (8 / 5 : ℝ) (33 / 20) := ⟨hAxs.le, hxsB.le⟩
  -- (5) `G` is strictly monotone on `[A, x*]` and strictly antitone on `[x*, B]`.
  have hmonoL : StrictMonoOn splxG (Icc (8 / 5 : ℝ) xs) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcontG.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(splxD_hasDerivAt_G x).deriv, ← hxs]
    exact hanti ⟨hx.1.le, (hx.2.trans hxsB).le⟩ hxsI hx.2
  have hantiR : StrictAntiOn splxG (Icc xs (33 / 20 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcontG.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(splxD_hasDerivAt_G x).deriv, ← hxs]
    exact hanti hxsI ⟨(hAxs.trans hx.1).le, hx.2.le⟩ hx.1
  intro x hxA hxB hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmonoL ⟨hxA, hlt.le⟩ ⟨hAxs.le, le_rfl⟩ hlt
  · exact hantiR ⟨le_rfl, hxsB.le⟩ ⟨hgt.le, hxB⟩ hgt

end OscInt.SPLXAux
