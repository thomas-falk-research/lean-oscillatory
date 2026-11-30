/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/

import OscInt.Statements.StationaryLeadingExtremum
import OscInt.Front.StationaryLeadingSharpSanity
import OscInt.Front.StationaryLeadingSharpFinal

/-! # Sanity theorems for batch SPLX (SPLX-M, SPLX-V, SPLX-K, SPLX-B)

Draft, written before the statements are stamped, against `OscInt/Statements/StationaryLeadingExtremum.lean`, which
it does not change. No proof of a batch-SPLX statement exists in this file or is used by it. No theorem here locates
the maximiser of `|κ|` inside `[1/2, 4]` or bounds `|κ|` on the bracket; the one theorem whose conclusion is a
statement constant of the batch (`splx_tight_of_best_value`) takes two other statement constants of the batch as its
hypotheses. Two forms (`docs/lessons.md`, rules 8 and 9). Notation: `a = 446566817477/2³⁸`,
`b = 1116417043693/(5·2³⁷)`, `L = 72197399899801/10¹⁴`, `U = 36098699949901/(5·10¹³)`, and `S` is the set of
constants of SPLX-B, `{c | |R(g, λ)| ≤ c ‖g₃‖₁ λ^{−3/2} for every amplitude and every λ > 0}`, written out in full
wherever it occurs (no shared definition: the statement writes the set inline).

Proved repository theorems used as data: SPL-NU, SPL-NL, SPL-NK, SPL-NC (`splKernelCap`, `splKernelLower`,
`stationaryLeadingSharp`, `stationaryLeadingSharpness`); SPL-S, SPL-K, SPL-A (`stationaryLeading`,
`stationaryLeadingSevenEighths`, `stationaryLeadingAttained`); two proved parts of batch SPL-N, the branch facts
`OscInt.SPLNAux.splnSmall` (`|κ₊| ≤ 11/16` on `[0, 1/2]`) and `OscInt.SPLNAux.splnTail` (`|κ₊| ≤ 277/400` on
`[4, ∞)`); continuity of `κ` (`OscInt.StationaryLeadingAux.splKer_continuous_kernel` with the proved Fresnel facts);
and the sanity layers of batches SPL and SPL-N (the Gaussian family `G_s`, its remainder, `‖G_s‴‖₁`, oddness of `κ`,
`κ(0) = 0`, the two branches of `κ`). The only facts about the size of `κ` used are `|κ| ≤ 360987/500000`
everywhere, `|κ(8123/5000)| > 72197399/10⁸`, and the branch bounds off `[1/2, 4]`. The generic cell checker is not
used.

A. Unconditional, on closed data:
* The rationals: `a < b`, `b − a = 1/1374389534720 < 10⁻¹²`; `L < U`, `U − L = 10⁻¹⁴` (`10⁶` times narrower than
  SPL-N's window); `72197399/10⁸ < L`, `U < 360987/500000`; `8123/5000 < a`, within `10⁻⁶`; `1/2 < a`, `b < 4`.
* The kernel through proved theorems: SPL-NU, SPL-NL, `κ(0) = 0`, `|κ|` even, SPL-S/SPL-K/SPL-A. Every maximiser `y`
  of `|κ|` has `y ≠ 0`, `|κ(y)| > 72197399/10⁸`, and `−y` is a maximiser (`splx_maximiser_facts`).
* Bites of the maximiser clause and the bracket: `0` is not a maximiser; the swapped bracket `(b, a)` is empty; no
  maximiser lies in `(0, 1/2)` or in `(4, 5)` (branch facts with SPL-NL). A bracket `(0, 1)` is NOT refuted here: it
  would need `|κ| ≤ 72197399/10⁸` on `(1/2, 1)`, a cell bound on `[1/2, 4]` that this layer does not prove.
* Bites of the value clauses of SPLX-V: no maximiser has `|κ| ≤ 72197399/10⁸`, no point has `|κ| > 360987/500000`.
* Bites of SPLX-M's `iff`: its reverse implication holds at every datum (oddness, `splx_iff_reverse`); the disjunct
  `x = −x*` is needed for every `x* ≠ 0` (`splx_iff_needs_neg`); the forward implication fails at some datum: two
  points `0 < x₁ < 8123/5000 < x₂ ≤ 4` with `|κ(x₁)| = |κ(x₂)| = 7/10` (intermediate values, `splx_iff_forward_bite`).
* Data for SPLX-K: the Gaussian at `(s, λ) = (1, 4)`, where SPLX-K's bound is below the size of the leading term and
  strictly below the bounds of SPL-K and SPL-NK, within a factor `5/2` of the truth; bites at `λ = 0`, for the
  constant `1` (not an amplitude), and for every constant `c ≤ 72197399/10⁸` (proved SPL-NC).
* The set `S` of SPLX-B: closed upwards; every `c ∈ S` bounds `|κ|` everywhere (proved SPL-A); `360987/500000 ∈ S`,
  `7/8 ∈ S`, no `c ≤ 72197399/10⁸` in `S`; SPLX-K is `U ∈ S` (`Iff.rfl`). Bites: `IsLeast S` fails at
  `72197399/10⁸` (outside `S`) and at `7/8` (in `S`, not least); `IsGreatest S` fails everywhere; without `0 < λ`,
  or without `SplAmplitude`, the set is empty and `IsLeast` fails at every value.

B. Conditional, each statement constant as the only statement hypothesis (consistency theorems take two): SPLX-M at
the point `8123/5000` (strictly below the maximum), `x* ≠ 0`, `κ(x*) ≠ 0`, `−x*` a maximiser with the same clause,
uniqueness of a positive maximiser, every positive maximiser in the bracket, the set of maximisers `{x*, −x*}`, the
strict maximum, the value against SPL-NL and SPL-NU; SPLX-V against SPL-NL and SPL-NU, the cap `U` everywhere, the
point `8123/5000`, `L` not a cap, every maximiser's value in `(L, U]`, with SPL-A no `c ≤ L` in `S`, the negative
branch, and with SPLX-M (the two existentials name one point); SPLX-K implies SPL-NK, with SPL-A `|κ| ≤ U` everywhere, on the Gaussian family and at
`(1, 4)`, `(1/2, 1/16)` (`λ < 1`), `(1, 100)`, and with the proved SPL-NC; SPLX-B: membership, lower bound, no
`c ≤ 72197399/10⁸` in `S` (with SPL-NL), the value against SPL-NL and SPL-NK, `sInf S = |κ(x*)|`, the Gaussian at
`(1, 4)`, with SPLX-V SPLX-K's conclusion and no `c ≤ L` in `S`, and with SPLX-M (one point).

Planted copies: `docs/replay/plants/2026-11-30-SPLX/` (its `README.md` and `SHA256SUMS`; corrected after the blind
pre-proof reviews, finding A4: an earlier draft of this sentence named the sanity agent's scratch directory).
-/

namespace OscInt.API.StationaryLeadingExtremumSanity

open OscInt.Statements OscInt.API.StationaryLeadingSanity OscInt.API.StationaryLeadingSharpSanity MeasureTheory

/-! ## A. The rationals of the drafts -/

/-- The bracket is not empty: `a < b`. -/
theorem splx_bracket_lt : (446566817477 / 274877906944 : ℝ) < 1116417043693 / 687194767360 := by norm_num

/-- The bracket has width `b − a = 1/1374389534720` (`= 1/(5·2³⁸)`). -/
theorem splx_bracket_width :
    (1116417043693 / 687194767360 : ℝ) - 446566817477 / 274877906944 = 1 / 1374389534720 := by norm_num

/-- The width is below `10⁻¹²`. -/
theorem splx_bracket_width_lt : (1 / 1374389534720 : ℝ) < 1 / 1000000000000 := by norm_num

/-- The bracket lies in `(1/2, 4)`, the range of the 40 cells of SPL-N, at positive points. -/
theorem splx_bracket_inside :
    (0 : ℝ) < 446566817477 / 274877906944 ∧ (1 / 2 : ℝ) < 446566817477 / 274877906944 ∧
      (1116417043693 / 687194767360 : ℝ) < 4 := by norm_num

/-- The value bounds are ordered: `L < U`. -/
theorem splx_value_lt : (72197399899801 / 100000000000000 : ℝ) < 36098699949901 / 50000000000000 := by norm_num

/-- `U − L = 10⁻¹⁴`. -/
theorem splx_value_width :
    (36098699949901 / 50000000000000 : ℝ) - 72197399899801 / 100000000000000 = 1 / 100000000000000 := by norm_num

/-- The value window is `10⁶` times narrower than SPL-N's window `(72197399/10⁸, 360987/500000]`. -/
theorem splx_value_width_vs_spln :
    ((36098699949901 / 50000000000000 : ℝ) - 72197399899801 / 100000000000000) * 1000000 =
      360987 / 500000 - 72197399 / 100000000 := by norm_num

/-- `L` is above the value of SPL-NL: `72197399/10⁸ < L`. -/
theorem splx_lower_gt_spln : (72197399 / 100000000 : ℝ) < 72197399899801 / 100000000000000 := by norm_num

/-- `U` is below the cap of SPL-NU: `U < 360987/500000`. -/
theorem splx_upper_lt_spln : (36098699949901 / 50000000000000 : ℝ) < 360987 / 500000 := by norm_num

/-- The point `8123/5000` of SPL-NL lies to the left of the bracket, within `10⁻⁶` of `a`. -/
theorem splx_spln_point_left :
    (8123 / 5000 : ℝ) < 446566817477 / 274877906944 ∧
      (446566817477 / 274877906944 : ℝ) - 8123 / 5000 < 1 / 1000000 := by norm_num

/-! ## A. The kernel, through proved repository theorems only -/

/-- SPL-NU (proved, `splKernelCap`): `|κ(τ)| ≤ 360987/500000` for every real `τ`. -/
theorem splx_kernel_cap (τ : ℝ) : ‖splKernel τ‖ ≤ 360987 / 500000 := splKernelCap τ

/-- SPL-NL (proved, `splKernelLower`): `|κ(8123/5000)| > 72197399/10⁸`. -/
theorem splx_kernel_lower : (72197399 / 100000000 : ℝ) < ‖splKernel (8123 / 5000)‖ := splKernelLower

/-- `|κ(0)| = 0` and `|κ(−τ)| = |κ(τ)|` (batch-SPL sanity layer). -/
theorem splx_kernel_zero_even (τ : ℝ) : ‖splKernel 0‖ = 0 ∧ ‖splKernel (-τ)‖ = ‖splKernel τ‖ :=
  ⟨by rw [splKernel_zero, norm_zero], norm_splKernel_neg τ⟩

/-- SPL-S, and SPL-K with SPL-A (proved): `|κ(σ)| ≥ 3/10` at some `σ ≥ 0`, and `|κ| ≤ 7/8`; both weaker than SPL-NL
and SPL-NU. -/
theorem splx_kernel_spl (τ : ℝ) : (∃ σ : ℝ, 0 ≤ σ ∧ 3 / 10 ≤ ‖splKernel σ‖) ∧ ‖splKernel τ‖ ≤ 7 / 8 :=
  ⟨spln_kernel_large, spln_kernel_le_seven_eighths τ⟩

/-- **Bite** of the maximiser clause: `0` is not a maximiser of `|κ|` (`κ(0) = 0 < |κ(8123/5000)|`, SPL-NL). -/
theorem splx_zero_not_maximiser : ¬ ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel 0‖ := by
  intro h
  have h1 := h (8123 / 5000)
  rw [splKernel_zero, norm_zero] at h1
  have := splx_kernel_lower
  linarith

/-- Every maximiser `y` of `|κ|` has `y ≠ 0` and `|κ(y)| > 72197399/10⁸` (SPL-NL), and `−y` is a maximiser too
(oddness). -/
theorem splx_maximiser_facts (y : ℝ) (hy : ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel y‖) :
    y ≠ 0 ∧ (72197399 / 100000000 : ℝ) < ‖splKernel y‖ ∧ ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel (-y)‖ := by
  refine ⟨?_, splx_kernel_lower.trans_le (hy _), fun x => (hy x).trans_eq (norm_splKernel_neg y).symm⟩
  rintro rfl
  exact splx_zero_not_maximiser hy

/-- **Bite** of the bracket: with its ends swapped it is empty, so the existential fails there. -/
theorem splx_bracket_swapped_empty :
    ¬ ∃ xs : ℝ, (1116417043693 / 687194767360 : ℝ) < xs ∧ xs < 446566817477 / 274877906944 := by
  rintro ⟨xs, h1, h2⟩
  have := splx_bracket_lt
  linarith

/-- **Bite** of the bracket: no maximiser of `|κ|` lies in `(0, 1/2)` (proved branch fact `|κ₊| ≤ 11/16` on
`[0, 1/2]`, below SPL-NL's value). A bracket `(0, 1/2)` is false. -/
theorem splx_no_maximiser_small :
    ¬ ∃ xs : ℝ, 0 < xs ∧ xs < 1 / 2 ∧ ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel xs‖ := by
  rintro ⟨xs, h0, h1, h⟩
  have h2 := (splx_maximiser_facts xs h).2.1
  rw [spln_kernel_pos_branch h0.le] at h2
  have h3 := OscInt.SPLNAux.splnSmall xs h0.le h1.le
  linarith

/-- **Bite** of the bracket: no maximiser of `|κ|` lies in `(4, 5)` (proved tail fact `|κ₊| ≤ 277/400` on `[4, ∞)`,
below SPL-NL's value). A bracket `(4, 5)` is false. -/
theorem splx_no_maximiser_tail :
    ¬ ∃ xs : ℝ, 4 < xs ∧ xs < 5 ∧ ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel xs‖ := by
  rintro ⟨xs, h0, -, h⟩
  have h2 := (splx_maximiser_facts xs h).2.1
  rw [spln_kernel_pos_branch (by linarith)] at h2
  have h3 := OscInt.SPLNAux.splnTail xs h0.le
  linarith

/-- **Bite** of the value clauses of SPLX-V: no maximiser has `|κ| ≤ 72197399/10⁸` (SPL-NL) and no point has
`|κ| > 360987/500000` (SPL-NU); a value window outside `(72197399/10⁸, 360987/500000]` is false. -/
theorem splx_value_window_bite :
    (¬ ∃ xs : ℝ, (∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel xs‖) ∧ ‖splKernel xs‖ ≤ 72197399 / 100000000) ∧
      ¬ ∃ xs : ℝ, (360987 / 500000 : ℝ) < ‖splKernel xs‖ := by
  constructor
  · rintro ⟨xs, h, h1⟩
    have := (splx_maximiser_facts xs h).2.1
    linarith
  · rintro ⟨xs, h1⟩
    have := splx_kernel_cap xs
    linarith

/-! ## A. The `iff` of SPLX-M -/

/-- The reverse implication of SPLX-M's `iff` holds at every datum (`|κ|` is even): it carries no information. -/
theorem splx_iff_reverse (xs x : ℝ) (h : x = xs ∨ x = -xs) : ‖splKernel x‖ = ‖splKernel xs‖ := by
  rcases h with h | h
  · rw [h]
  · rw [h, norm_splKernel_neg]

/-- **Bite** of the disjunct `x = −x*`: for every `xs ≠ 0` the `iff` with `x = xs` alone fails at `x = −xs`. -/
theorem splx_iff_needs_neg (xs : ℝ) (hxs : xs ≠ 0) : ¬ ∀ x : ℝ, (‖splKernel x‖ = ‖splKernel xs‖ ↔ x = xs) := by
  intro h
  have h1 := (h (-xs)).1 (norm_splKernel_neg xs)
  exact hxs (by linarith)

/-- **Bite** of the forward implication of SPLX-M's `iff`: some datum `xs` has a point `x ≠ ±xs` with
`|κ(x)| = |κ(xs)|`. Intermediate values of the continuous `|κ|` at the level `7/10`, on `[0, 8123/5000]` (from
`κ(0) = 0` and SPL-NL) and on `[8123/5000, 4]` (from the proved tail fact at the single point `4`,
`|κ₊(4)| ≤ 277/400`). -/
theorem splx_iff_forward_bite : ∃ xs x : ℝ, ‖splKernel x‖ = ‖splKernel xs‖ ∧ x ≠ xs ∧ x ≠ -xs := by
  have hc : Continuous fun x => ‖splKernel x‖ :=
    (OscInt.StationaryLeadingAux.splKer_continuous_kernel (OscInt.StationaryLeadingAux.splFresnelFacts_of
      OscInt.StationaryLeadingAux.splFresnelTailFacts OscInt.StationaryLeadingAux.splFresnelValueFacts)).norm
  have hL := splx_kernel_lower
  have h4 : ‖splKernel 4‖ ≤ 277 / 400 := by
    rw [spln_kernel_pos_branch (by norm_num)]
    exact OscInt.SPLNAux.splnTail 4 le_rfl
  have h0 : ‖splKernel 0‖ = 0 := (splx_kernel_zero_even 0).1
  have m1 : (7 / 10 : ℝ) ∈ Set.Icc ‖splKernel 0‖ ‖splKernel (8123 / 5000)‖ := ⟨by rw [h0]; norm_num, by linarith⟩
  have m2 : (7 / 10 : ℝ) ∈ Set.Icc ‖splKernel 4‖ ‖splKernel (8123 / 5000)‖ := ⟨by linarith, by linarith⟩
  obtain ⟨x₁, ⟨hx₁0, hx₁1⟩, hx₁⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 8123 / 5000) hc.continuousOn m1
  obtain ⟨x₂, ⟨hx₂0, hx₂1⟩, hx₂⟩ :=
    intermediate_value_Icc' (by norm_num : (8123 / 5000 : ℝ) ≤ 4) hc.continuousOn m2
  have e₁ : ‖splKernel x₁‖ = 7 / 10 := hx₁
  have e₂ : ‖splKernel x₂‖ = 7 / 10 := hx₂
  have n₁ : x₁ ≠ 8123 / 5000 := by
    rintro rfl
    linarith
  have n₂ : x₂ ≠ 8123 / 5000 := by
    rintro rfl
    linarith
  have l₁ : x₁ < 8123 / 5000 := lt_of_le_of_ne hx₁1 n₁
  have l₂ : 8123 / 5000 < x₂ := lt_of_le_of_ne hx₂0 (Ne.symm n₂)
  refine ⟨x₁, x₂, by rw [e₁, e₂], ?_, ?_⟩ <;> intro h <;> linarith

/-! ## A. Data for SPLX-K -/

/-- **Non-trivial regime** of SPLX-K at `G_1`, `λ = 4`: its bound `U ‖G_1‴‖₁/8 = 0.3415…` is below the size
`√(2π/4) = 1.2533…` of the leading term and strictly below the bounds of SPL-K (`7/8`) and SPL-NK
(`360987/500000`). -/
theorem splx_tight_one_four_nontrivial :
    (36098699949901 / 50000000000000 : ℝ) * (2 + 8 * Real.exp (-(3 / 2))) * (1 / 8) < Real.sqrt (2 * Real.pi / 4) ∧
      (36098699949901 / 50000000000000 : ℝ) * (2 + 8 * Real.exp (-(3 / 2))) * (1 / 8) <
        7 / 8 * (2 + 8 * Real.exp (-(3 / 2))) * (1 / 8) ∧
      (36098699949901 / 50000000000000 : ℝ) * (2 + 8 * Real.exp (-(3 / 2))) * (1 / 8) <
        360987 / 500000 * (2 + 8 * Real.exp (-(3 / 2))) * (1 / 8) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi / 4) :=
      Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
    have := normThree_le
    linarith
  · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) normThree_pos) (by norm_num)
  · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) normThree_pos) (by norm_num)

/-- The bound of SPLX-K at `G_1`, `λ = 4` is within a factor `5/2` of the truth (`0.151 ≥ 0.1366`). -/
theorem splx_tight_one_four_within :
    2 / 5 * ((36098699949901 / 50000000000000 : ℝ) * (2 + 8 * Real.exp (-(3 / 2))) * (1 / 8)) ≤
      ‖splRemainder (gauss 1) 4‖ := by
  have h := splRemainder_gauss_one_four_bounds.1
  have := normThree_le
  linarith

/-- **Bite** of `0 < λ` in SPLX-K: at `λ = 0` its conclusion fails for `G_1` (`0^{−3/2} = 0` for `Real.rpow`, and
`|R(G_1, 0)| = √(2π)`). -/
theorem splx_tight_conclusion_fails_lam_zero :
    ¬ (‖splRemainder (gauss 1) 0‖ ≤
      (36098699949901 / 50000000000000 : ℝ) * (∫ t, ‖gauss3 1 t‖) * (0 : ℝ) ^ (-(3 : ℝ) / 2)) := by
  rw [Real.zero_rpow (by norm_num), mul_zero, norm_splRemainder_gauss_zero, not_le]
  exact Real.sqrt_pos.2 (by positivity)

/-- **Bite** of `SplAmplitude` in SPLX-K: the constant `1` with zero derivatives is not an amplitude, and the
conclusion fails for it at `λ = 1`. -/
theorem splx_tight_amplitude_bite :
    ¬ SplAmplitude (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
      ¬ (‖splRemainder (fun _ => 1) 1‖ ≤
        (36098699949901 / 50000000000000 : ℝ) * (∫ t, ‖(fun _ : ℝ => (0 : ℂ)) t‖) * (1 : ℝ) ^ (-(3 : ℝ) / 2)) := by
  refine ⟨one_not_splAmplitude, ?_⟩
  simp only [norm_zero, integral_zero, mul_zero, zero_mul, not_le]
  rw [norm_splRemainder_one]
  exact Real.sqrt_pos.2 (by positivity)

/-- **Bite** of the constant of SPLX-K: with any `c ≤ 72197399/10⁸` in place of `U` the bound is false (proved
SPL-NC). -/
theorem splx_tight_constant_bite (c : ℝ) (hc : c ≤ 72197399 / 100000000) :
    ¬ ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2) :=
  stationaryLeadingSharpness c hc

/-! ## A. The set of constants of SPLX-B -/

/-- SPLX-K is the statement `U ∈ S` (definitionally): the set of SPLX-B is the set of constants of SPLX-K. -/
theorem splx_tight_iff_mem :
    StationaryLeadingTightStatement ↔ (36098699949901 / 50000000000000 : ℝ) ∈ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ)
      (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
        ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} :=
  Iff.rfl

/-- `S` is closed upwards (`‖g₃‖₁ λ^{−3/2} ≥ 0`). -/
theorem splx_set_upward (c c' : ℝ) (hcc : c ≤ c')
    (hc : c ∈ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)}) :
    c' ∈ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} := by
  intro g g₁ g₂ g₃ lam hA hl
  refine (hc g g₁ g₂ g₃ lam hA hl).trans ?_
  have h0 : 0 ≤ ∫ t, ‖g₃ t‖ := integral_nonneg fun _ => norm_nonneg _
  have h1 : 0 ≤ lam ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hl.le _
  gcongr

/-- Every `c ∈ S` bounds `|κ|` everywhere (proved SPL-A: `g ≠ 0` with `(|κ(|τ|)| − ε) ‖g₃‖₁ ≤ |R(g, 1)|`, and
`‖g₃‖₁ > 0`; the argument of `spln_cap_of_sharp`). -/
theorem splx_set_bounds_kernel (c : ℝ)
    (hc : c ∈ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)}) (τ : ℝ) : ‖splKernel τ‖ ≤ c := by
  rw [← norm_splKernel_abs]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, g₁, g₂, g₃, hamp, -, -, hne, hle⟩ := stationaryLeadingAttained |τ| ε (abs_nonneg τ) hε
  have hK := hc g g₁ g₂ g₃ 1 hamp one_pos
  rw [Real.one_rpow, mul_one] at hK
  have hpos := integral_norm_pos_of_splAmplitude hamp hne
  have h1 := le_of_mul_le_mul_right (hle.trans hK) hpos
  linarith

/-- `S` contains `360987/500000` (proved SPL-NK) and `7/8` (proved SPL-K), and no `c ≤ 72197399/10⁸` (proved
SPL-NC). -/
theorem splx_set_data :
    (360987 / 500000 : ℝ) ∈ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} ∧
    (7 / 8 : ℝ) ∈ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} ∧
    ∀ c : ℝ, c ≤ 72197399 / 100000000 → c ∉ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ),
      SplAmplitude g g₁ g₂ g₃ → 0 < lam → ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} :=
  ⟨stationaryLeadingSharp, stationaryLeadingSevenEighths, fun c hc => stationaryLeadingSharpness c hc⟩

/-- **Bite** of `IsLeast`: it fails at `72197399/10⁸` (outside `S`, SPL-NC) and at `7/8` (in `S` but not least,
since `360987/500000 ∈ S`, SPL-NK). -/
theorem splx_isLeast_bite :
    ¬ IsLeast {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} (72197399 / 100000000) ∧
    ¬ IsLeast {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} (7 / 8) := by
  refine ⟨fun h => splx_set_data.2.2 _ le_rfl h.1, fun h => ?_⟩
  have := h.2 splx_set_data.1
  norm_num at this

/-- **Bite** of `IsLeast` against `IsGreatest`: `S` has no greatest element (closed upwards). -/
theorem splx_set_not_isGreatest (v : ℝ) :
    ¬ IsGreatest {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} v := by
  intro h
  have := h.2 (splx_set_upward v (v + 1) (by linarith) h.1)
  linarith

/-- **Bite** of `0 < λ` in SPLX-B: without it the set is empty (`spln_sharpness_needs_pos_lam`, `G_1` at `λ = 0`),
so `IsLeast` fails at every value. -/
theorem splx_set_needs_pos_lam (v : ℝ) :
    ¬ IsLeast {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} v :=
  fun h => spln_sharpness_needs_pos_lam v h.1

/-- **Bite** of `SplAmplitude` in SPLX-B: without it the set is empty (the constant `1` with zero derivatives at
`λ = 1`: `|R| = √(2π) > c · 0`), so `IsLeast` fails at every value. -/
theorem splx_set_needs_amplitude (v : ℝ) :
    ¬ IsLeast {c : ℝ | ∀ (g _g₁ _g₂ g₃ : ℝ → ℂ) (lam : ℝ), 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} v := by
  intro h
  have h1 := h.1 (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 one_pos
  simp only [norm_zero, integral_zero, mul_zero, zero_mul] at h1
  rw [norm_splRemainder_one] at h1
  exact absurd h1 (not_le.2 (Real.sqrt_pos.2 (by positivity)))

/-! ## B. SPLX-M through its statement constant -/

/-- SPLX-M at the point of SPL-NL: `|κ(8123/5000)| ≤ |κ(x*)|`, and strictly, because `8123/5000 < a` is neither `x*`
nor `−x*`. -/
theorem splx_argmax_spln_point (h : SplKernelArgmaxStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      ‖splKernel (8123 / 5000)‖ ≤ ‖splKernel xs‖ ∧ ‖splKernel (8123 / 5000)‖ < ‖splKernel xs‖ := by
  obtain ⟨xs, ha, hb, hx⟩ := h
  refine ⟨xs, ha, hb, (hx _).1, lt_of_le_of_ne (hx _).1 fun he => ?_⟩
  have hp := splx_spln_point_left.1
  rcases (hx (8123 / 5000)).2.1 he with h1 | h1 <;> linarith

/-- SPLX-M: `x* ≠ 0`, `−x* ≠ x*` and `κ(x*) ≠ 0` (from the maximiser clause and SPL-NL, not from the bracket). -/
theorem splx_argmax_ne_zero (h : SplKernelArgmaxStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      xs ≠ 0 ∧ -xs ≠ xs ∧ splKernel xs ≠ 0 := by
  obtain ⟨xs, ha, hb, hx⟩ := h
  obtain ⟨hne, hgt, -⟩ := splx_maximiser_facts xs fun x => (hx x).1
  refine ⟨xs, ha, hb, hne, fun h' => hne (by linarith), fun h0 => ?_⟩
  rw [h0, norm_zero] at hgt
  norm_num at hgt

/-- SPLX-M: `−x*` satisfies the same clause (on the negative branch), with the roles of `x*` and `−x*` exchanged. -/
theorem splx_argmax_neg (h : SplKernelArgmaxStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧ -xs < 0 ∧
      ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel (-xs)‖ ∧
        (‖splKernel x‖ = ‖splKernel (-xs)‖ ↔ x = -xs ∨ x = -(-xs)) := by
  obtain ⟨xs, ha, hb, hx⟩ := h
  have hp := splx_bracket_inside.1
  refine ⟨xs, ha, hb, by linarith, fun x => ?_⟩
  rw [norm_splKernel_neg, neg_neg, or_comm]
  exact hx x

/-- SPLX-M: a positive maximiser of `|κ|` is unique. -/
theorem splx_argmax_pos_unique (h : SplKernelArgmaxStatement) (y z : ℝ) (hy : 0 < y) (hz : 0 < z)
    (hmy : ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel y‖) (hmz : ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel z‖) : y = z := by
  obtain ⟨xs, ha, -, hx⟩ := h
  have hp := splx_bracket_inside.1
  have e1 : y = xs ∨ y = -xs := (hx y).2.1 (le_antisymm (hx y).1 (hmy xs))
  have e2 : z = xs ∨ z = -xs := (hx z).2.1 (le_antisymm (hx z).1 (hmz xs))
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> linarith

/-- SPLX-M: every positive maximiser of `|κ|` lies in the bracket. -/
theorem splx_argmax_pos_in_bracket (h : SplKernelArgmaxStatement) (y : ℝ) (hy : 0 < y)
    (hmy : ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel y‖) :
    (446566817477 / 274877906944 : ℝ) < y ∧ y < 1116417043693 / 687194767360 := by
  obtain ⟨xs, ha, hb, hx⟩ := h
  have hp := splx_bracket_inside.1
  rcases (hx y).2.1 (le_antisymm (hx y).1 (hmy xs)) with e | e
  · rw [e]
    exact ⟨ha, hb⟩
  · exact absurd hy (by linarith)

/-- SPLX-M: the set of maximisers of `|κ|` is exactly `{x*, −x*}`. -/
theorem splx_argmax_set (h : SplKernelArgmaxStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      {x : ℝ | ∀ y : ℝ, ‖splKernel y‖ ≤ ‖splKernel x‖} = {xs, -xs} := by
  obtain ⟨xs, ha, hb, hx⟩ := h
  refine ⟨xs, ha, hb, Set.ext fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hmx
    exact (hx x).2.1 (le_antisymm (hx x).1 (hmx xs))
  · intro hx' y
    rw [splx_iff_reverse xs x hx']
    exact (hx y).1

/-- SPLX-M with SPL-NL and SPL-NU: `72197399/10⁸ < |κ(x*)| ≤ 360987/500000`. -/
theorem splx_argmax_value (h : SplKernelArgmaxStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      (72197399 / 100000000 : ℝ) < ‖splKernel xs‖ ∧ ‖splKernel xs‖ ≤ 360987 / 500000 := by
  obtain ⟨xs, ha, hb, hx⟩ := h
  exact ⟨xs, ha, hb, (splx_maximiser_facts xs fun x => (hx x).1).2.1, splx_kernel_cap xs⟩

/-- SPLX-M: the maximum is strict off `±x*`. -/
theorem splx_argmax_strict (h : SplKernelArgmaxStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      ∀ x : ℝ, x ≠ xs → x ≠ -xs → ‖splKernel x‖ < ‖splKernel xs‖ := by
  obtain ⟨xs, ha, hb, hx⟩ := h
  refine ⟨xs, ha, hb, fun x h1 h2 => lt_of_le_of_ne (hx x).1 fun he => ?_⟩
  rcases (hx x).2.1 he with e | e
  · exact h1 e
  · exact h2 e

/-! ## B. SPLX-V through its statement constant -/

/-- SPLX-V against SPL-NL and SPL-NU: `72197399/10⁸ < |κ(8123/5000)| ≤ |κ(x*)|`, `L < |κ(x*)| ≤ U`, and
`|κ(x*)| ≤ 360987/500000` (proved SPL-NU, consistent with `U < 360987/500000`). -/
theorem splx_value_spln (h : SplKernelMaxValueStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      (72197399 / 100000000 : ℝ) < ‖splKernel (8123 / 5000)‖ ∧ ‖splKernel (8123 / 5000)‖ ≤ ‖splKernel xs‖ ∧
      (72197399899801 / 100000000000000 : ℝ) < ‖splKernel xs‖ ∧ ‖splKernel xs‖ ≤ 36098699949901 / 50000000000000 ∧
      ‖splKernel xs‖ ≤ 360987 / 500000 := by
  obtain ⟨xs, ha, hb, hm, hL, hU⟩ := h
  exact ⟨xs, ha, hb, splx_kernel_lower, hm _, hL, hU, splx_kernel_cap xs⟩

/-- SPLX-V gives the cap `U` everywhere (sharper than SPL-NU). -/
theorem splx_value_cap (h : SplKernelMaxValueStatement) (τ : ℝ) :
    ‖splKernel τ‖ ≤ 36098699949901 / 50000000000000 := by
  obtain ⟨xs, -, -, hm, -, hU⟩ := h
  exact (hm τ).trans hU

/-- SPLX-V at the point of SPL-NL: `72197399/10⁸ < |κ(8123/5000)| ≤ U`. -/
theorem splx_value_spln_point (h : SplKernelMaxValueStatement) :
    (72197399 / 100000000 : ℝ) < ‖splKernel (8123 / 5000)‖ ∧
      ‖splKernel (8123 / 5000)‖ ≤ 36098699949901 / 50000000000000 :=
  ⟨splx_kernel_lower, splx_value_cap h _⟩

/-- SPLX-V excludes the cap `L`. -/
theorem splx_value_excludes_cap (h : SplKernelMaxValueStatement) :
    ¬ ∀ τ : ℝ, ‖splKernel τ‖ ≤ 72197399899801 / 100000000000000 := by
  obtain ⟨xs, -, -, -, hL, -⟩ := h
  intro h1
  have := h1 xs
  linarith

/-- SPLX-V: every maximiser of `|κ|`, not only the one it names, has its value in `(L, U]`. -/
theorem splx_value_every_maximiser (h : SplKernelMaxValueStatement) (y : ℝ)
    (hy : ∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel y‖) :
    (72197399899801 / 100000000000000 : ℝ) < ‖splKernel y‖ ∧ ‖splKernel y‖ ≤ 36098699949901 / 50000000000000 := by
  obtain ⟨xs, -, -, hm, hL, hU⟩ := h
  have e : ‖splKernel y‖ = ‖splKernel xs‖ := le_antisymm (hm y) (hy xs)
  rw [e]
  exact ⟨hL, hU⟩

/-- SPLX-V with the proved SPL-A: no `c ≤ L` is in `S` (every `c ∈ S` bounds `|κ|`, and `|κ(x*)| > L`). The
packet's sharpness form "no constant below `L`" follows from SPLX-V alone, without SPLX-B. -/
theorem splx_value_excludes_set (h : SplKernelMaxValueStatement) (c : ℝ)
    (hc : c ≤ 72197399899801 / 100000000000000) :
    c ∉ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} := by
  obtain ⟨xs, -, -, -, hL, -⟩ := h
  intro hmem
  have := splx_set_bounds_kernel c hmem xs
  linarith

/-- SPLX-V on the negative branch: `−x* ∈ (−b, −a)` is a maximiser with the same value. -/
theorem splx_value_neg (h : SplKernelMaxValueStatement) :
    ∃ xs : ℝ, -(1116417043693 / 687194767360 : ℝ) < -xs ∧ -xs < -(446566817477 / 274877906944) ∧
      (∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel (-xs)‖) ∧
      (72197399899801 / 100000000000000 : ℝ) < ‖splKernel (-xs)‖ ∧
      ‖splKernel (-xs)‖ ≤ 36098699949901 / 50000000000000 := by
  obtain ⟨xs, ha, hb, hm, hL, hU⟩ := h
  refine ⟨xs, by linarith, by linarith, ?_⟩
  rw [norm_splKernel_neg]
  exact ⟨hm, hL, hU⟩

/-- **Consistency of SPLX-M with SPLX-V**: the two existentials name the same point (SPLX-V's point is a positive
maximiser, so it is SPLX-M's by the `iff`), which carries both clauses. -/
theorem splx_argmax_and_value (hM : SplKernelArgmaxStatement) (hV : SplKernelMaxValueStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      (∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel xs‖ ∧ (‖splKernel x‖ = ‖splKernel xs‖ ↔ x = xs ∨ x = -xs)) ∧
      (72197399899801 / 100000000000000 : ℝ) < ‖splKernel xs‖ ∧ ‖splKernel xs‖ ≤ 36098699949901 / 50000000000000 := by
  obtain ⟨xs, ha, hb, hx⟩ := hM
  obtain ⟨ys, hya, -, hym, hL, hU⟩ := hV
  have hp := splx_bracket_inside.1
  have e : ys = xs := by
    rcases (hx ys).2.1 (le_antisymm (hx ys).1 (hym xs)) with e | e
    · exact e
    · exact absurd hya (by linarith)
  rw [e] at hL hU
  exact ⟨xs, ha, hb, hx, hL, hU⟩

/-! ## B. SPLX-K through its statement constant -/

/-- SPLX-K implies SPL-NK (`U ≤ 360987/500000`). -/
theorem splx_tight_sharp (h : StationaryLeadingTightStatement) : StationaryLeadingSharpStatement := by
  intro g g₁ g₂ g₃ lam hA hl
  exact splx_set_upward _ _ splx_upper_lt_spln.le h g g₁ g₂ g₃ lam hA hl

/-- SPLX-K with the proved SPL-A: `|κ(τ)| ≤ U` for every real `τ`. -/
theorem splx_tight_cap (h : StationaryLeadingTightStatement) (τ : ℝ) :
    ‖splKernel τ‖ ≤ 36098699949901 / 50000000000000 :=
  splx_set_bounds_kernel _ h τ

/-- SPLX-K on the Gaussian family, with `‖G_s‴‖₁ = s²(2 + 8e^{−3/2})`. -/
theorem splx_tight_gauss (h : StationaryLeadingTightStatement) (s lam : ℝ) (hs : 0 < s) (hlam : 0 < lam) :
    ‖gaussRoot s lam - splLead lam‖ ≤
      36098699949901 / 50000000000000 * (s ^ 2 * (2 + 8 * Real.exp (-(3 / 2)))) * lam ^ (-(3 : ℝ) / 2) := by
  have h1 := h (gauss s) (gauss1 s) (gauss2 s) (gauss3 s) lam (gauss_splAmplitude s hs) hlam
  rw [splRemainder_gauss s hs, integral_norm_gauss3 s hs] at h1
  exact h1

/-- SPLX-K at `G_1`, `λ = 4`, written out (the non-trivial regime, `splx_tight_one_four_nontrivial`). -/
theorem splx_tight_one_four (h : StationaryLeadingTightStatement) :
    ‖splRemainder (gauss 1) 4‖ ≤ 36098699949901 / 50000000000000 * (2 + 8 * Real.exp (-(3 / 2))) * (1 / 8) := by
  have h1 := h (gauss 1) (gauss1 1) (gauss2 1) (gauss3 1) 4 (gauss_splAmplitude 1 one_pos) (by norm_num)
  rw [integral_norm_gauss3 1 one_pos, rpow_four, one_pow, one_mul] at h1
  exact h1

/-- SPLX-K at `G_{1/2}`, `λ = 1/16` (`λ < 1`, `(1/16)^{−3/2} = 64`). -/
theorem splx_tight_small (h : StationaryLeadingTightStatement) :
    ‖splRemainder (gauss (1 / 2)) (1 / 16)‖ ≤
      36098699949901 / 50000000000000 * ((1 / 2) ^ 2 * (2 + 8 * Real.exp (-(3 / 2)))) * 64 := by
  have h1 := h (gauss (1 / 2)) (gauss1 (1 / 2)) (gauss2 (1 / 2)) (gauss3 (1 / 2)) (1 / 16)
    (gauss_splAmplitude (1 / 2) (by norm_num)) (by norm_num)
  rw [integral_norm_gauss3 (1 / 2) (by norm_num), spln_rpow_sixteenth] at h1
  exact h1

/-- SPLX-K at `G_1`, `λ = 100`. -/
theorem splx_tight_hundred (h : StationaryLeadingTightStatement) :
    ‖splRemainder (gauss 1) 100‖ ≤ 36098699949901 / 50000000000000 * (2 + 8 * Real.exp (-(3 / 2))) * (1 / 1000) := by
  have h1 := h (gauss 1) (gauss1 1) (gauss2 1) (gauss3 1) 100 (gauss_splAmplitude 1 one_pos) (by norm_num)
  rw [integral_norm_gauss3 1 one_pos, rpow_hundred, one_pow, one_mul] at h1
  exact h1

/-- **Consistency of SPLX-K with the proved SPL-NC**: one amplitude and one `λ > 0` with
`(72197399/10⁸) ‖g₃‖₁ λ^{−3/2} < |R(g, λ)| ≤ U ‖g₃‖₁ λ^{−3/2}`. -/
theorem splx_tight_and_sharpness (h : StationaryLeadingTightStatement) :
    ∃ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ ∧ 0 < lam ∧
      72197399 / 100000000 * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2) < ‖splRemainder g lam‖ ∧
      ‖splRemainder g lam‖ ≤ 36098699949901 / 50000000000000 * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2) := by
  obtain ⟨g, g₁, g₂, g₃, lam, hA, hl, hlt⟩ := spln_sharpness_exists stationaryLeadingSharpness _ le_rfl
  exact ⟨g, g₁, g₂, g₃, lam, hA, hl, hlt, h g g₁ g₂ g₃ lam hA hl⟩

/-! ## B. SPLX-B through its statement constant -/

/-- SPLX-B, membership: the bound holds with the constant `|κ(x*)|`. -/
theorem splx_best_mem (h : StationaryLeadingBestConstantStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      (∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel xs‖) ∧
      ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
        ‖splRemainder g lam‖ ≤ ‖splKernel xs‖ * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2) := by
  obtain ⟨xs, ha, hb, hm, hI⟩ := h
  exact ⟨xs, ha, hb, hm, hI.1⟩

/-- SPLX-B, lower bound: every `c ∈ S` is at least `|κ(x*)|`. -/
theorem splx_best_lower (h : StationaryLeadingBestConstantStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      ∀ c : ℝ, (∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
        ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)) → ‖splKernel xs‖ ≤ c := by
  obtain ⟨xs, ha, hb, -, hI⟩ := h
  exact ⟨xs, ha, hb, fun c hc => hI.2 hc⟩

/-- SPLX-B with SPL-NL: no `c ≤ 72197399/10⁸` is in `S` (through `|κ(x*)| ≥ |κ(8123/5000)|`, not through SPL-NC). -/
theorem splx_best_excludes (h : StationaryLeadingBestConstantStatement) (c : ℝ) (hc : c ≤ 72197399 / 100000000) :
    c ∉ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} := by
  obtain ⟨xs, -, -, hm, hI⟩ := h
  intro hmem
  have h1 := hI.2 hmem
  have h2 := hm (8123 / 5000)
  have h3 := splx_kernel_lower
  linarith

/-- SPLX-B against SPL-NL and SPL-NK: `72197399/10⁸ < |κ(x*)| ≤ 360987/500000` (the upper bound through the lower
bound of `IsLeast` at the proved `360987/500000 ∈ S`, not through SPL-NU). -/
theorem splx_best_value_spln (h : StationaryLeadingBestConstantStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      (72197399 / 100000000 : ℝ) < ‖splKernel xs‖ ∧ ‖splKernel xs‖ ≤ 360987 / 500000 := by
  obtain ⟨xs, ha, hb, hm, hI⟩ := h
  exact ⟨xs, ha, hb, (splx_maximiser_facts xs hm).2.1, hI.2 splx_set_data.1⟩

/-- SPLX-B: `|κ(x*)|` is the infimum of `S`. -/
theorem splx_best_sInf (h : StationaryLeadingBestConstantStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      sInf {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
        ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} = ‖splKernel xs‖ := by
  obtain ⟨xs, ha, hb, -, hI⟩ := h
  exact ⟨xs, ha, hb, hI.csInf_eq⟩

/-- SPLX-B at `G_1`, `λ = 4`: `|R(G_1, 4)| ≤ |κ(x*)| (2 + 8e^{−3/2})/8`. -/
theorem splx_best_one_four (h : StationaryLeadingBestConstantStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      ‖splRemainder (gauss 1) 4‖ ≤ ‖splKernel xs‖ * (2 + 8 * Real.exp (-(3 / 2))) * (1 / 8) := by
  obtain ⟨xs, ha, hb, -, hI⟩ := h
  have h1 := hI.1 (gauss 1) (gauss1 1) (gauss2 1) (gauss3 1) 4 (gauss_splAmplitude 1 one_pos) (by norm_num)
  rw [integral_norm_gauss3 1 one_pos, rpow_four, one_pow, one_mul] at h1
  exact ⟨xs, ha, hb, h1⟩

/-- **SPLX-B with SPLX-V gives SPLX-K's conclusion**: `|κ(x*)| ≤ U` for SPLX-B's point (both points are
maximisers, so they have the same value), and `S` is closed upwards. -/
theorem splx_tight_of_best_value (hB : StationaryLeadingBestConstantStatement) (hV : SplKernelMaxValueStatement) :
    StationaryLeadingTightStatement := by
  obtain ⟨xs, -, -, -, hI⟩ := hB
  exact splx_set_upward _ _ (splx_value_cap hV xs) hI.1

/-- **SPLX-B with SPLX-V**: no `c ≤ L` is in `S` (the packet's form "no constant below `L`", here also at `L`). -/
theorem splx_best_value_excludes (hB : StationaryLeadingBestConstantStatement) (hV : SplKernelMaxValueStatement)
    (c : ℝ) (hc : c ≤ 72197399899801 / 100000000000000) :
    c ∉ {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
      ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} := by
  obtain ⟨xs, -, -, hm, hI⟩ := hB
  intro hmem
  have h1 := hI.2 hmem
  have h2 := (splx_value_every_maximiser hV xs hm).1
  linarith

/-- **Consistency of SPLX-M with SPLX-B**: the two existentials name the same point, which carries both clauses. -/
theorem splx_argmax_and_best (hM : SplKernelArgmaxStatement) (hB : StationaryLeadingBestConstantStatement) :
    ∃ xs : ℝ, (446566817477 / 274877906944 : ℝ) < xs ∧ xs < 1116417043693 / 687194767360 ∧
      (∀ x : ℝ, ‖splKernel x‖ ≤ ‖splKernel xs‖ ∧ (‖splKernel x‖ = ‖splKernel xs‖ ↔ x = xs ∨ x = -xs)) ∧
      IsLeast {c : ℝ | ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (lam : ℝ), SplAmplitude g g₁ g₂ g₃ → 0 < lam →
        ‖splRemainder g lam‖ ≤ c * (∫ t, ‖g₃ t‖) * lam ^ (-(3 : ℝ) / 2)} ‖splKernel xs‖ := by
  obtain ⟨xs, ha, hb, hx⟩ := hM
  obtain ⟨ys, hya, -, hym, hI⟩ := hB
  have hp := splx_bracket_inside.1
  have e : ys = xs := by
    rcases (hx ys).2.1 (le_antisymm (hx ys).1 (hym xs)) with e | e
    · exact e
    · exact absurd hya (by linarith)
  rw [e] at hI
  exact ⟨xs, ha, hb, hx, hI⟩

end OscInt.API.StationaryLeadingExtremumSanity
