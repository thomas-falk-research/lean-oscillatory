<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Proof route of batch SPLIT (SPLIT-T, SPLIT-G, RES-M)

Written by the lead after the blind pre-proof reviews (answers `review/2026-11-30-CHEB-SPLIT-preproof-answers.md`,
stamped `stamps/20261130T161335Z-485d68e7c3d1`). Every Mathlib name below is checked at the pin with its full
signature in `MathlibNames.lean` (section "Batch SPLIT"; names used by earlier batches are listed there already) before
any part is proved; one name the lead first considered, `lp.norm_sq_eq_inner`, does not exist at the pin and is not
used. The blueprint `Blueprint/SplitTaylor.lean` states each part as a proposition, and the lead's assembly
`OscInt/Front/SplitTaylorAssembly.lean` derives the three statements from them; both compile, with no proof of any
part, before any part is assigned. Source of the statements: the session-20 packet's work packages WP-SPLIT and
WP-RESIDUAL; the arguments below are the classical ones (self-adjointness; Taylor's remainder with the
Cauchy–Schwarz inequality), written for this repository's definitions.

Notation (batches FRG and PRP). `A` is an operator of F-op (`OscInt.FiniteRangeAux.opFacts`): a bounded operator on
`ℓ²(ℤ^d)` with the coordinate formula `(A g)(x) = hopApply d S h g x` (`IsHopOp`) and `‖A‖ ≤ hopMass d S h`;
`δ_y = lp.single 2 y 1`, whose coordinates are `siteDelta d y` and whose norm is 1 (P-delta, `deltaFacts`); `H^k` the
iterates of `hopApply`; `R_m(x) = hopReach d S x m`; `⟪a, b⟫` Mathlib's inner product, conjugate-linear in `a`. For
a solution `u` with datum `f`, `R_N[f, u](t) = u(t) − Σ_{k ≤ N} (it)^k/k! A^k f` in `ℓ²`.

## 1. Plan

| Part | Proposition (`Blueprint/SplitTaylor.lean`) | Content |
|---|---|---|
| S1 | `WalkPairFacts` | SPLIT-T itself, from the proved F-op, F-sym, F-pow, P-delta and P-supp |
| S2 | `MomentTaylorFacts` | FRG-T with `‖A^{N+1} f‖` in place of `M^{N+1} ‖f‖`: `‖R_N[f, u](t)‖ ≤ \|t\|^{N+1}/(N+1)! ‖A^{N+1} f‖` |
| S3 | `MomentPairFacts` | given S2: `\|u(t, x) − p_{N+M+1}(x)\| ≤ \|t\|^{N+M+2}/(N+M+2)! ‖A^{N+1} δ_y‖ ‖A^{M+1} δ_x‖` for a Hermitian hopping |
| S4 | `NormSumFacts` | `‖A^k δ_y‖ = √(Σ_{s ∈ R_k(y)} \|(H^k δ_y)(s)\|²)` |
| A | assembly (compiled) | SPLIT-T = S1; SPLIT-G from S1 and the proved P-walk; RES-M from S2, S3, S4 and F-op |

## 2. Mathematics per part

**S1 (SPLIT-T).** Take `A` from F-op. By F-pow and P-delta, `(H^{p+q} δ_y)(x) = (A^{p+q} δ_y)(x)`, and by
`lp.inner_single_left` this is `⟪δ_x, A^{p+q} δ_y⟫` (the inner product of `1` with a complex number is that number).
F-sym (`symmFacts`, for the Hermitian `h`) moves one factor `A` at a time to the left: `⟪δ_x, A^{p+q} δ_y⟫ =
⟪A^p δ_x, A^q δ_y⟫` (induction on `p`). By `lp.inner_eq_tsum` this is `Σ'_s conj((A^p δ_x)(s)) (A^q δ_y)(s)`, and by
P-supp (`suppFacts`: `(H^p δ_x)(s) = 0` for `s ∉ R_p(x)`) and `tsum_eq_sum` the sum is over `R_p(x)`. Coordinates by
F-pow and P-delta again. No new analysis.

**S2 (moment form of FRG-T).** The proof of F-taylor (`OscInt/Front/FiniteRangeTaylor.lean`) with one change: the
claim is proved for all data at once, by induction on `N`, as `‖R_N[f, u](t)‖ ≤ t^{N+1}/(N+1)! ‖A^{N+1} f‖` for
`t ≥ 0`. Two facts make the induction close. (a) If `u` is a solution with datum `f`, then `A ∘ u` is a solution with
datum `A f`: `A` is continuous linear, so `A ∘ u` has derivative `A w`, and the coordinates of `A w` are
`hopApply (i · H u(t)) = i · H (A u(t))` by `IsHopOp` twice and `Finset.mul_sum`. (b) `A R_{N−1}[f, u](t) =
R_{N−1}[A f, A ∘ u](t)` (linearity; `A` commutes with its powers). Then `R_N′(t) = i A R_{N−1}[f, u](t)` (and
`R_0′(t) = i A u(t)`, with `‖A u(t)‖ = ‖A f‖` by the norm hypothesis applied to `A ∘ u`), so
`‖R_N′(t)‖ ≤ t^N/N! ‖A^N (A f)‖`, and `image_norm_le_of_norm_deriv_right_le_deriv_boundary` with the boundary
`B(t) = t^{N+1}/(N+1)! ‖A^{N+1} f‖`, `R_N(0) = 0`, gives the claim. Negative `t` (revised after the route referee,
finding SP-1): not by reflecting the solution, whose reflection solves the equation for `−h`, but by a comparison
lemma for real-variable functions that reflects `s ↦ G(−s)` once; the norm hypothesis, stated for every solution and
used at every real time through the induction over `(A f, A ∘ u)`, is then all that is needed (no mass bound). The constant is `1/(N+1)!` with no loss (referee C, finding
C1: RES-M has no slack, so neither may this).

**S3 (the pairing bound).** Fix the Hermitian `h`, `A`, `y`, the solution `u` with datum `δ_y`, `N`, `M`, `x`, and
write `R_j = R_j[δ_y, u]`, `C = ‖A^{N+1} δ_y‖ ‖A^{M+1} δ_x‖`. For `0 ≤ m ≤ M + 1` let
`G_m(s) = ⟪A^{M+1−m} δ_x, R_{N+m}(s)⟫` (a complex function of real `s`). Then:
- `G_m(0) = 0` (every `R_j(0) = 0` for `j ≥ 0`);
- for `m ≥ 1`, `G_m′(s) = ⟪A^{M+1−m} δ_x, i A R_{N+m−1}(s)⟫ = i ⟪A^{M+2−m} δ_x, R_{N+m−1}(s)⟫ = i G_{m−1}(s)`
  (the derivative of `R_{N+m}` as in S2; `inner_smul_right`; F-sym once);
- `|G_0(s)| ≤ ‖A^{M+1} δ_x‖ ‖R_N(s)‖ ≤ |s|^{N+1}/(N+1)! · C` (`norm_inner_le_norm`, then S2 with `f = δ_y`, whose
  norm hypothesis is F-norm, `normFacts`, from F-sym).
Induction on `m` with the same comparison lemma (a scalar reflection suffices, since the induction bounds `G_{m−1}`
at every real time; finding SP-2) gives
`|G_m(s)| ≤ |s|^{N+m+1}/(N+m+1)! · C`. At `m = M + 1`, `G_{M+1}(t) = ⟪δ_x, R_{N+M+1}(t)⟫ = R_{N+M+1}(t)(x)` by
`lp.inner_single_left`, and its coordinates are `u(t, x) − hopTaylor d S h (siteDelta d y) t (N + M + 1) x` by F-pow and
P-delta. The constant is exact: no factor is lost anywhere (finding C1).

**S4 (the norm as a finite sum).** For `g ∈ ℓ²`, `‖g‖^2 = Σ'_s ‖g(s)‖^2` (`lp.norm_rpow_eq_tsum` with `p = 2`); for
`g = A^k δ_y` the coordinates are `(H^k δ_y)(s)` (F-pow, P-delta), which vanish off `R_k(y)` (P-supp), so the sum is the
finite one (`tsum_eq_sum`), and `‖g‖ = √(…)` by `Real.sqrt_eq_iff_mul_self_eq` (both sides nonnegative).

**Assembly (compiled before any part).** `splitWalk_of` is S1. `splitGaussWalk_of`: with `h = c` as complex numbers
(`D = 1`), the hypothesis on `c` is `IsHermitianHopping` of `h` (`GaussianInt.toComplex_star`), P-walk gives
`toComplex (W_k^{(w)}(s)) = (H^k δ_w)(s)`, and SPLIT-T transported through the injective ring homomorphism `toComplex`
(`GaussianInt.toComplex_inj`, `map_sum`, `map_mul`, `toComplex_star`) is SPLIT-G. `splitMoment_of`: the operator of
F-op, S3 (given S2), and S4 at `(y, N + 1)` and `(x, M + 1)`.

## 3. As compiled (added after the post-proof reviews)

S4 closes with `Real.sqrt_sq` instead of `Real.sqrt_eq_iff_mul_self_eq`; S3's induction runs over every vector `g` with
the factor `‖A^m g‖` and is specialised to `g = δ_x`, `m = M + 1` (the route's `G_m` is its case
`g = A^{M+1−m} δ_x`). `MathlibNames.lean` lists the names this route cites; the compiled files' names are checked by
Lean.

## 4. Risks

- S2's negative times: settled by the comparison lemma above (route referee, SP-1); no mass bound is needed.
- Differentiability of `G_m`: `HasDerivAt.inner` or the derivative of a continuous linear functional applied to the
  curve (`innerSL`); the agent checks the names at the pin before using them.
