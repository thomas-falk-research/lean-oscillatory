<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch PRP: answers to the route referee (2026-11-29, session 18)

Written by the lead, in the lead's words (lessons 46). One referee from a fresh context, of the lead's model family
(brief SHA-256 a359658c…0228), read the route `docs/proof-PRP.md`, the blueprint and the lead's assembly on a read-only
snapshot of a254eb8 (`git archive`, SHA-256 manifest; it checked five files against the manifest and the working tree),
13:15:34Z–13:23:31Z, while the proof agents worked in their own directories (it did not see them). It ran read-only
Lean probes (`#check`, `#print axioms`) through the session lock and wrote no proof.

**Outcome: no FATAL; all eight parts TRUE and provable at the pin; the assembly sound, not vacuous, not circular (only
P-enc and P-rec name PRP statement constants, being PROP-P and PROP-R themselves); one MAJOR against the route's
wording of the P-duh step, two MINOR, five NIT.**

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| MAJOR-1 | MAJOR | The route's P-duh step uses `HasDerivAt.clm_apply` on the ℂ-linear operator curve `σ ↦ exp((s − σ)•(I•A))`; at the pin that lemma needs the operators linear over the variable's field (ℝ), so the step does not go through as written. The proposition is unaffected. | Accepted. Proof agent P3, working at the same time without the report, met the same obstacle and used the operator restricted to ℝ, `X = (I•A).restrictScalars ℝ`, with the exponential in the ℝ-algebra of ℝ-linear operators, the referee's fix (and FRG's `expOrbit_hasDerivAt` device). Correction to the route recorded here. |
| MINOR-1 | MINOR | The route's reuse list omits FRG's `expSolutionFacts` / `expOrbit_hasDerivAt` and `uniqueFacts`, which the norm-preservation and end-point steps of P-duh need. | Accepted. As built, P3 built its own ℝ-linear exponential solution (`expR_solution`, as FRG's `expOrbit_hasDerivAt`) and used FRG-E's uniqueness through `OscInt.API.finiteRangeExistsUnique`; `expSolutionFacts` is not used. |
| MINOR-2 | MINOR | "B − A is the hop operator of g − h" gives the coordinate formula, not the norm bound; that needs `lp.ext` to `frgHopOperator d S (g − h)` and `frgHopOperator_norm_le`. | Accepted; that is how P3 did it (`iHopR_sub_norm_le`). |
| NIT-1 | NIT | `pow_le_pow_left` does not exist at the pin; `pow_le_pow_left₀` does. | Accepted (the assembly and the parts use `pow_le_pow_left₀`). |
| NIT-2 | NIT | `GaussianInt.toComplex_re`/`_im` do not exist; `toComplex_def` does, and the sanity layer uses `GaussianInt.intCast_re`/`_im`. | Noted (the session log already lists the two missing names). |
| NIT-3 | NIT | The segment form of the mean-value inequality is one-sided; `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `univ` gives both orders. | Accepted; P3 used the latter for P-lip and P-duh. |
| NIT-4 | NIT | `E(0) = 1` meets the known `zero_smul` friction (two ℝ-actions). | Noted; P3 proved it pointwise (`expR_zero`), as FRG did. |
| NIT-5 | NIT | Some conjuncts of P-delta, P-supp and P-mass are already compiled in the sanity layer; the route does not say whether parts may reuse them. | Answer: parts may import the sanity module (it takes PRP statements only as hypotheses; the facts reused are about definitions). Whatever P1 uses is stated in its report and in the proofs commit. |

**Corrections to `docs/proof-PRP.md`** (recorded here instead of a revision of the route): P-duh is built with the
ℝ-restricted operator `X = (I • A).restrictScalars ℝ` and its exponential in `LatticeL2 d →L[ℝ] LatticeL2 d`; the
mean-value inequality used for P-lip and P-duh is `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `univ`;
`B − A` is identified with `frgHopOperator d S (g − h)` by `lp.ext` and bounded by `frgHopOperator_norm_le`;
`pow_le_pow_left` reads `pow_le_pow_left₀`.

Order: P2 and P3 were complete (13:23:12Z and 13:24:19Z by their records) at about the time the referee ended
(13:23:31Z), before these answers were written; no part changed in response to the report (deviation recorded in the
session log, as for batches LOC2 and FRG).
