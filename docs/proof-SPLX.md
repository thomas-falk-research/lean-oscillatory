<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Proof route of batch SPLX (SPLX-M, SPLX-V, SPLX-K, SPLX-B)

Written by the lead after the blind pre-proof reviews (answers `review/2026-11-30-SPLX-preproof-answers.md`, stamped
`stamps/20261130T050335Z-c71b293f3409`; a draft of the mathematics, kept in the lead's scratch, predates that stamp and
was not committed before it). Every Mathlib name below is checked at the pin with its full signature in
`MathlibNames.lean` before any part is proved. The blueprint `Blueprint/StationaryLeadingExtremum.lean` states each part
as a proposition, and the lead's assembly `OscInt/Front/StationaryLeadingExtremumAssembly.lean` derives the four
statements from them; both compile, with no proof of any part, before any part is assigned. Source: the session-20 packet's work package SPLX
(`review/2026-11-30-session20-packet-answers.md`, section 4), with two deviations decided there before the freeze:
the curvature cell is handled by a Lipschitz argument from point values at `13/8` instead of a polynomial interval
bound, and the 32 series terms of SPL-N are used instead of 48. Every rational inequality below was checked in exact
arithmetic before the freeze (`numerics/review/splx_exact_checks.py`; output
`numerics/results-splx-exact-checks-2026-11-30.txt`). That script was a feasibility check, not evidence: its controls
perturb thresholds and bracket positions, never the encoding, and a post-proof referee found encoding faults (fewer
series terms with the 32-term radius, a smaller Taylor radius, a dropped `√π` half-width, sign flips in high-order
terms) that it would still pass (finding B1). The evidence is the Lean proof, in which every rational evaluator is
tied to the real quantity by a proved lemma; two referees also recomputed the kernel-decided rationals exactly and
compared them with the Lean values.

Notation: `κ₊ = splKernelPos`, `E(x) = e^{ix²/2}` (`fresnelE`), `F = fresnelPrim`, `L = fresnelLimit = s(1 + i)/2`,
`s = √π`, `s₀ ≤ s ≤ s₁` the bracket of SPL-N (`splnC_s0`, `splnC_s1`, `splnC_sqrtPi`), `s_m = (s₀ + s₁)/2`,
`h_s = (s₁ − s₀)/2`. The derivatives, for every real `x` (revised after the route referee, finding M1: SPL-N's
`SplnSecondFacts` is an existential, so the explicit functions are not taken from `splnSecond`):
`κ₊′ = κ₁ = E + ix(L − F)` is `splKer_hasDerivAt_kernelPos splnT_fresnelFacts x`; `κ₁′ = κ₂ = i(L − F)` is re-proved
as in the proof of `splnSecond`; `κ₂′ = −iE` from `splValue_prim_hasDerivAt`; and `‖κ₂(x)‖ ≤ 2/x` for `x > 0` from
`splnT_fresnelFacts`. `G = ‖κ₊‖² = (Re κ₊)² + (Im κ₊)²`, `G₁ = 2(Re κ₊ Re κ₁ + Im κ₊ Im κ₁)`,
`G₂ = 2(‖κ₁‖² + Re κ₊ Re κ₂ + Im κ₊ Im κ₂)`. `A = 8/5`, `B = 33/20`, `m = 13/8`, `h = 1/40`, `q = 72197399/10⁸`;
`a, b, c, L₋, U` as in the statements and the blueprint (`L₋ = 72197399899801/10¹⁴` is the value bound, not
`fresnelLimit`; `c = 4465668174771/2748779069440`, strictly between `a` and `b`).

## 1. Plan

| Part | Proposition (`Blueprint/StationaryLeadingExtremum.lean`) | Content |
|---|---|---|
| X1 | `SplxCellsFacts` | from N1+N2, N4, N5: `‖κ₊‖ ≤ q` on `[1/2, A]` and on `[B, 4]` |
| X2 | `SplxValueFacts` | from the same: `‖κ₊‖ ≤ U` on `[a, b]`, and `L₋ < ‖κ₊(c)‖` |
| X3 | `SplxSeriesFacts` | for `0 ≤ x ≤ 4`: 32-term enclosures of `E(x)` and `F(x)` |
| X4 | `SplxSignFacts` | X3 implies `G₁(a) > 0` and `G₁(b) < 0` (with the proved N1+N2, N3, N4) |
| X5 | `SplxCurvFacts` | X3 implies `G₂(x) < 0` for `x ∈ [A, B]` (with the proved N1+N2, N3, N4) |
| X6 | `SplxCalcFacts` | real analysis: the signs of X4 and the curvature of X5, as hypotheses, imply a `x* ∈ (a, b)` with `G(x) < G(x*)` for `x ∈ [A, B]`, `x ≠ x*` |
| A | assembly (compiled) | the four statements from X1–X6, the proved SPL-N parts (`splnTaylor`, `splnLower`, `splnSmall`, `splnTail`, `splnThirdPos`), SPL-S, SPL-A and oddness |

## 2. Mathematics per part

**X1.** The generic proved cell soundness `splnC_cell` with the threshold `q` and the packet's 17 cells (8 on
`[1/2, A]`, 9 on `[B, 4]`, listed in `numerics/review/splx_exact_checks.py` as `CELLS_LEFT` and `CELLS_RIGHT`),
coverage by `splnC_chain_sound`; the Boolean checker evaluated by `decide +kernel` as in
SPL-N part N7. No new mathematics.

**X2.** The same `splnC_cell` with the threshold `U` on the single cell `[a, b]`; the lower point by a clone of
`splnC_lower_of` with `x₀ = c` (the midpoint of `[a, b]`) and threshold `L₋`: `‖κ₊(c)‖ ≥ ‖P(c, s_m)‖ − 2I₃₂(c) − (s₁ − s₀)c²/4 > L₋`.

**X3.** For `0 ≤ x ≤ 4`, `‖ix²/2‖ = x²/2 ≤ 8` and `8/33 ≤ 1/2`, so `Complex.exp_bound'` gives
`‖E(x) − Σ_{n<32} (ix²/2)ⁿ/n!‖ ≤ 2(x²/2)³²/32!`. For `F`, integrate the same bound for `0 ≤ v ≤ x` (term by term with
`integral_pow` for `∫₀ˣ v^{2n}`): `‖F(x) − Σ_{n<32} iⁿ x^{2n+1}/(2ⁿ n! (2n + 1))‖ ≤ 2x⁶⁵/(2³² 32! 65)`.

**X4.** At a rational `x ∈ [1/2, 4]` define the rational centres at `s_m`: `P₀ = P(x, s_m)` (SPL-N's centre),
`P₂ = (−s_m/2 + Im F_x, s_m/2 − Re F_x)` with `F_x` the 32-term polynomial, `P₁ = E_x + x P₂` with `E_x` the 32-term
polynomial, and radii (bounds of Euclidean norms; the ℓ¹ norm `|·|₁ ≥ ‖·‖` is used only for the centres and the
`s`-terms; route referee, finding N1) `r₀ = 2I₃₂(x) + h_s x²/2`, `r₂ = e_F(x) + h_s`, `r₁ = e_E(x) + x r₂`. Then
`‖κ₊(x) − P₀‖ ≤ r₀`, `‖κ₂(x) − P₂‖ ≤ r₂`, `‖κ₁(x) − P₁‖ ≤ r₁` (triangle inequality; `L` depends affinely on `s` with
`|∂/∂s|₁ = 1`). Hence `|G₁(x) − 2Re(conj P₀ · P₁)| ≤ 2(r₀(|P₁|₁ + r₁) + |P₀|₁ r₁)`, and the rational inequalities at
`a` and at `b` give the signs (margins: `G₁(a) ∈ [4.06, 4.11]·10⁻¹³` (rounded outward; the exact enclosure is `[4.0663, 4.1088]·10⁻¹³`), `G₁(b) ∈ [−2.98, −2.55]·10⁻¹⁴`).

**X5.** For `x ∈ [A, B]`, `|x − m| ≤ h`. Mean-value bounds for vector functions on the segment: `‖κ₂(x) − κ₂(m)‖ =
‖F(x) − F(m)‖ ≤ h` (`F′ = E`, `‖E‖ = 1`); `‖κ₁(x) − κ₁(m)‖ ≤ (2/A) h` (`‖κ₂‖ ≤ 2/x ≤ 2/A`); then
`K₁ := |P₁(m)|₁ + r₁(m) + (2/A)h ≥ ‖κ₁‖` on the cell and `‖κ₊(x) − κ₊(m)‖ ≤ K₁ h`. Split
`conj κ₊(x) κ₂(x) − conj κ₊(m) κ₂(m) = conj(κ₊(x) − κ₊(m)) κ₂(x) + conj κ₊(m) (κ₂(x) − κ₂(m))`, so
`Re(conj κ₊ κ₂)(x) ≤ U_m + K₁h · (2/A) + (|P₀(m)|₁ + r₀(m)) h` (using `‖κ₂(x)‖ ≤ 2/x ≤ 2/A` for the first product and
`‖κ₊(m)‖ ≤ |P₀(m)|₁ + r₀(m)` for the second), with `U_m = Re(conj P₀ P₂) + r₀(|P₂|₁ + r₂) + |P₀|₁ r₂` at `m`, the rational upper
bound of `Re(conj κ₊ κ₂)(m)` from the enclosures at `m`. With `‖κ₁(x)‖² ≤ K₁²`: `G₂(x) ≤ 2(K₁² + U_m + K₁h(2/A) + (|P₀(m)|₁ + r₀(m))h)`, which is exactly the
quantity `G2_cell_upper(13/8, 1/40)` of the exact check, `≤ −0.348`.

**X6.** For every real `x`, `HasDerivAt G (G₁ x) x` and `HasDerivAt G₁ (G₂ x) x`, from the explicit derivatives of
the notation paragraph: the real and imaginary parts are differentiated through `Complex.reCLM` and `Complex.imCLM`
(`HasFDerivAt.comp_hasDerivAt`), then product and sum rules (as proved; the earlier draft of this sentence proposed
`HasDerivAt.norm_sq`, which the proof does not use). `G₂ < 0` on `[A, B]` gives `G₁` strictly antitone on `[A, B]` (`strictAntiOn_of_deriv_neg` on
the convex set `[A, B]`, `G₁` continuous). Intermediate values on `[a, b]` (`G₁(a) > 0 > G₁(b)`) give `x* ∈ (a, b)`
with `G₁(x*) = 0`; strict antitonicity gives `G₁ > 0` on `[A, x*)` and `< 0` on `(x*, B]`, so `G` is strictly
monotone on `[A, x*]` and strictly antitone on `[x*, B]` (`strictMonoOn_of_deriv_pos`, `strictAntiOn_of_deriv_neg`):
`G(x) < G(x*)` for `x ∈ [A, B] \ {x*}`.

**Assembly.**
- SPLX-M with this `x*`: for `0 ≤ x ≤ 1/2`, `‖κ₊(x)‖ ≤ 11/16 < q` (N8); for `x ∈ [1/2, A] ∪ [B, 4]`, `≤ q` (X1); for
  `x ≥ 4`, `≤ 277/400 < q` (N8); and `q < ‖κ₊(8123/5000)‖ ≤ ‖κ₊(x*)‖` (SPL-NL; `8123/5000 ∈ [A, B]`, X6). So
  `‖κ₊(x)‖ < ‖κ₊(x*)‖` for `x ≥ 0`, `x ≠ x*`; for `x < 0`, `κ(x) = −κ₊(−x)`. Equality iff `x = ±x*`.
- SPLX-V: X2 gives `‖κ₊(x*)‖ ≤ U` (`x* ∈ [a, b]`) and `L₋ < ‖κ₊(c)‖ ≤ ‖κ₊(x*)‖`.
- SPLX-K from SPLX-V: as `stationaryLeadingSharp_of`, with the cap `U` from SPLX-V's conclusion
  (`stationaryLeadingTight_of`).
- SPLX-B from SPLX-M: membership as SPLX-K with `‖κ(x*)‖`; lower bound: for `c` in the set with `c < ‖κ(x*)‖`, SPL-A
  at `τ = x*` with `ε = (‖κ(x*)‖ − c)/2` and N10 (`‖g₃‖₁ > 0`) give a contradiction, as in
  `stationaryLeadingSharpness_of` (`stationaryLeadingBestConstant_of`). These two are the implications of
  clarification SPLX-a, now compiled.

Mathlib names the route uses, each checked at the pin with its signature (and added to `MathlibNames.lean`):
`Complex.exp_bound'` (`‖x‖/(n+1) ≤ 1/2 → ‖exp x − Σ_{m<n} x^m/m!‖ ≤ ‖x‖ⁿ/n! · 2`), `strictAntiOn_of_deriv_neg`,
`strictMonoOn_of_deriv_pos` (convex domain, continuity on it, sign of `deriv` on the interior),
`intermediate_value_Ioo'`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`,
`norm_image_sub_le_of_norm_deriv_le_segment'`, `HasDerivAt.norm_sq`, `HasFDerivAt.comp_hasDerivAt`,
`HasDerivAt.mul`, `intervalIntegral.norm_integral_le_of_norm_le`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
`lt_of_pow_lt_pow_left₀`. Two names an earlier draft guessed do not exist at the pin (`HasDerivAt.re`,
`StrictAntiOn.lt_iff_lt`) and are not used. Of the names above, `norm_image_sub_le_of_norm_deriv_le_segment'`,
`HasDerivAt.norm_sq` and `intervalIntegral.integral_eq_sub_of_hasDerivAt` were checked but are used by no SPLX
module (post-proof finding A-3).

## 3. Revision after the route referee (2026-11-30)

The route referee (answers `review/2026-11-30-SPLX-route-answers.md`) found the route sound, with one MINOR finding and
six NIT. The text above is revised for M1 (where the explicit derivatives come from), N1 (the radii bound Euclidean
norms), N2 (`U_m` written out) and N3 (`L₋` for the value bound). No proposition of the blueprint and no number of
the certificate changes. The parts as proved: X1, X2 and X3 by the lead (X1 and X2 before the route referee ran, as
committed in ba515dd; X3 in scratch while it ran), X4 and X5 by one proof agent and X6 by another, in their own
scratch directories while it ran; none entered the tree before the referee ended.

## 4. Revision after the post-proof reviews (2026-11-30)

Answers `review/2026-11-30-SPLX-post-proof-answers.md`. Wording only: X3 names `integral_pow`; X6 describes the proof
as compiled; the margin of `G₁(a)` is rounded outward; the names checked but unused are marked; the role of the
exact-check script is stated (paragraph after the plan's sources). Two non-pinned corollaries were added afterwards in
`OscInt/Front/StationaryLeadingExtremumCorollaries.lean`: `|κ| ≤ U − 10⁻¹⁵` on the real line (one more kernel-decided
value cell, at `U − 10⁻¹⁵`), and the window `(L₋, U − 10⁻¹⁵]` for the best constant, with a control showing that the
value cell fails at `U − 27·10⁻¹⁶`.

