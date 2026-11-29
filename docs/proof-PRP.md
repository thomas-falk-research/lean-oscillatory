<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch PRP: the proof route (session 18, 2026-11-29)

Written by the lead after the stamp of the pre-proof answers (`stamps/20261129T131153Z-865ea680ab04`, `review/2026-11-29-PRP-preproof-answers.md`); a first draft of the table and of the blueprint propositions (no proof) was written in the session scratch during the review window and is committed here unchanged except where this file says. Statements:
`OscInt/Statements/FiniteRangePropagation.lean`; blueprint `Blueprint/FiniteRangePropagation.lean` (one proposition per
part); the lead's assembly `OscInt/Front/FiniteRangePropagationAssembly.lean`, compiled before any part against
`import OscInt` and `import Blueprint`. The proved batch-FRG theorems are used as they are: `OscInt.API.finiteRangeExistsUnique`
(FRG-E), `finiteRangeNorm` (FRG-N), `finiteRangeTaylor` (FRG-T); FRG's internal parts
(`OscInt.FiniteRangeAux.solution_hasDerivAt`, `frgHopOperator`, `frgHopOperator_isHopOp`,
`frgHopOperator_norm_le`) may be reused by the parts. No novelty is claimed (`docs/statements.md`, "Batch PRP").

| Part | Statement (blueprint) | Route |
|---|---|---|
| P-delta | `DeltaFacts`: the coordinates of `lp.single 2 y 1` are `siteDelta d y`, and its norm is 1 | `lp.single_apply`, `Pi.single_apply`, `lp.norm_single` |
| P-enc | `EncFacts` = PROP-P | from FRG-T (disk bound `‖u − p‖ ≤ ρ` at the site), `Complex.abs_re_le_norm`/`abs_im_le_norm`-type bounds of the parts, `norm_sub_norm_le` both ways, `lp.norm_apply_le_norm` with FRG-N for the cap; squares by monotonicity on `[0, ∞)` (both ends are nonnegative) |
| P-supp | `SuppFacts`: `(hopApply)^[k] (siteDelta d y) x = 0` for `x ∉ hopReach d S y k`, `hopReach d S y k ⊆ hopReach d S y N` for `k ≤ N`, and `y ∈ hopReach d S y N` (the last added when the assembly was written: it gives m ≥ 0, finding B-3) | induction on k: a nonzero term `h z · g(x − z)` needs `x − z ∈ R_k`, so `x ∈ R_k + S ⊆ R_{k+1}` (`Finset.mem_image₂`); monotonicity from the union in the definition |
| P-walk | `WalkFacts`: under `h = c/D` on S, `toComplex (gaussWalk k x) = D^k · (hopApply)^[k] (siteDelta d y) x` | induction on k, `map_sum`, `map_mul`, `Function.iterate_succ_apply'`, `Finset.sum_congr` with the hypothesis on S |
| P-rec | `RecFacts` = PROP-R | induction on N: `toComplex (A_N x) = (bD)^N N! · p_N(x)`, the step `(bD)^{N+1}(N+1)! (ia/b)^{N+1}/(N+1)! = (ia)^{N+1} D^{N+1}`, with P-walk; `field_simp` with `b ≠ 0`, `D ≠ 0`, `N! ≠ 0`; then divide |
| P-lip | `LipFacts`: for Hermitian h and a solution u, `‖u t − u s‖ ≤ \|t − s\| · M · ‖f‖` | the mean-value inequality on the segment (`norm_image_sub_le_of_norm_deriv_le_segment'`-type) with the derivative `(I • A)(u σ)`, `‖A‖ ≤ M` and `‖u σ‖ = ‖f‖` (FRG-N) |
| P-duh | `DuhamelFacts`: for Hermitian h, g on S and solutions u, v from f, `‖u s − v s‖ ≤ \|s\| · M_{h−g} · ‖f‖` | the curve `σ ↦ exp((s − σ)•(I•A)) (v σ)` on `[0, s]` (or `[s, 0]`): derivative `exp((s − σ)•(I•A)) (I • (B − A))(v σ)` (`HasDerivAt.clm_apply`, `hasDerivAt_exp_smul_const'`), norm ≤ `M_{h−g} ‖f‖` since `exp(τ • (I • A))` preserves norms (FRG-N applied to the datum `w`, the solution `τ ↦ exp(τ • (I • A)) w`) and `B − A` is the hop operator of `g − h` (`hopMass d S (g − h) = hopMass d S (h − g)`); the end points are `u s` (FRG-E uniqueness) and `v s` |
| P-mass | `MassFacts`: `hopMass d S (c/D) ≤ gaussMass d S c D` and `hopRadius` is monotone in M ≥ 0 | `Complex.norm_le_abs_re_add_abs_im`, `GaussianInt.toComplex_def`, `Finset.sum_le_sum`, `pow_le_pow_left` |

Assembly: PROP-P = P-enc; PROP-S from P-supp, P-enc (at f = δ_y, with P-delta) and `m ≥ ‖p_N(y)‖ ≥ 0` (y ∈ R_N;
referee finding B-3); PROP-U from FRG-N (the bound `2‖f‖`), P-lip, P-duh and the triangle inequality (both orders);
PROP-R = P-rec; HOP-E from FRG-E, P-delta, P-rec (the centre), P-enc at δ_y (radius with M), P-mass (radius with M').

Order and risk: P-delta, P-supp, P-walk, P-rec, P-mass, P-enc are algebra (low risk; P-rec's casts are the friction).
P-lip is short. P-duh is the analytic part (medium: the derivative of an operator-valued exponential applied to a
moving vector). The batch can be accepted in two steps: PROP-P, PROP-S, PROP-R, HOP-E need neither P-lip nor P-duh.
