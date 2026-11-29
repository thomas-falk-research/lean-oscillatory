<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch PRP: answers to the post-proof reviews, the claims review, and the owed plants (2026-11-29, session 18)

Written by the lead, in the lead's words (lessons 46). Three referees from fresh contexts, all of the lead's model
family, read a read-only snapshot of 95b472d (`git archive`, SHA-256 manifest of 4083 files; each checked the whole
manifest): post-proof referees A (13:38:35Z–13:43:39Z) and B (13:38:36Z–13:44:12Z), fidelity and soundness, separate
briefs of one text; the adversarial claims referee C for the session from e1114ab (13:38:35Z–13:53:04Z). None ran
Lean. An owed-plants agent (finding F1 of the pre-proof review) ran at the same time with Lean through the session
lock (generator 13:48:28Z–13:49:50Z).

**Outcome: PROP-P, PROP-S, PROP-U, PROP-R, HOP-E FAITHFUL and SOUND (A and B); no BLOCKER; eight NIT of A and B
against the route's wording; one MAJOR and seven MINOR of C against records and process, answered below; the five
owed plants DETECTED.**

## 1. Referees A and B (fidelity and soundness)

Both: the statement file is byte-identical to the stamped one (482be4be…a157), and so is its whole import closure
(B; a trailing attribution block of `LatticeGroup.lean` is the one stripped byte range); the five final theorems have
exactly the statement constants as types (the syntactic `#assert_type_is`); the challenge and the comparator are the
stamped ones; no forbidden construct in any PRP proof file; no definition the statements unfold to is redefined; the
assembly is not circular (only P-enc and P-rec are statement constants, each proved from FRG and from P-walk); every
division is by a quantity proved nonzero; no `tsum` or integral is used. Both checked the `linear_combination` step of
P-rec independently (A numerically with independent atoms for the inverses, B exactly over ℚ(i)), and the
ℝ-restricted exponential of P-duh with its end points by reading.

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| A-N1, B-N1, B-N4 | NIT | The route still names `field_simp` for P-rec (the proof uses `push_cast` and `linear_combination`), `hasDerivAt_exp_smul_const'` for the Duhamel curve (the proof uses the unprimed lemma there), the segment mean-value lemma and `pow_le_pow_left`; the route answers corrected only some of these. | Accepted; the complete list of corrections to `docs/proof-PRP.md` is below. |
| A-N2 | NIT | The route answers attribute the ℝ-restriction to "FRG's `expOrbit_hasDerivAt`"; that lemma is batch LS's, and it restricts the evaluation map, not the operator; P3's device is closer to FRG's `FiniteRangeUnique`. | Accepted as a correction of the route answers' wording. |
| A-N3, B-N3 | NIT | The route's reuse list omits `frgHopLinear_bound`, which P-lip uses (a pointwise bound, not `‖A‖ ≤ M`). | Accepted; in the corrections below. |
| B-N2 | NIT | The route says the assembly was compiled against `import OscInt` and `import Blueprint`; it imports `Blueprint.FiniteRangePropagation` and `OscInt.Front.FiniteRangeFinal`. | Accepted; in the corrections below. |
| B-N5 | NIT | The STATUS Proof cells of PRP list the parts but not the proved FRG theorems the proofs depend on. | Noted (as the other rows); the dependencies are in the route. |

**Corrections to `docs/proof-PRP.md`** (recorded here and in the route answers, not by a revision of the route): the
assembly imports `Blueprint.FiniteRangePropagation` and `OscInt.Front.FiniteRangeFinal`; P-rec is closed by
`push_cast`, `div_eq_mul_inv` and `linear_combination` (not `field_simp`); P-lip uses `frgHopLinear_bound` and
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `univ`; P-duh uses `X = (I • A).restrictScalars ℝ`,
`hasDerivAt_exp_smul_const` (unprimed) for the curve and the primed lemma for `expR_solution`; `pow_le_pow_left₀`.

## 2. Referee C (claims and process)

C found the order claim holds (the first PRP proof text is a254eb8, 13:14:26Z, after the stamp commit 3b38638,
13:12:26Z; the first Lean job of a proof agent is 13:22:02Z), that every referee reviewed a `git archive` snapshot of
the commit named, that no commit falls inside a review window, that the status words follow rule 20, and that the
counts reproduce (tests, cases, theorems 3440 → 3446 → 3477, files, the registered test's hashes and output).

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| M1 | MAJOR | At 95b472d the contract said version 0.4.0 of both checkers implements section 8, and the design note that hop-entry "is gated in the checkers' code", but both checkers were 0.3.0 without hop-entry; revision 2 was committed before it was implemented; and the envelope was then corrected in scratch (item 4′) without the contract or the log saying so. No false CERTIFIED was possible. | Accepted. Corrected: the 0.4.0 implementations are integrated (9cbe4e4), so the sentence is now true; the contract states the envelope as implemented and records the withdrawn first form; the design note says when the gate became code; the session log's correction row records the envelope change and the implementer rounds. A claim written before its evidence (lessons 48), as finding C-6 of batch FRG. |
| m1 | MINOR | Four log rows give time windows that contradict the commit times and the lock log, and some rows are out of order. | Accepted; the correction row in the session log gives the times from the reflog and the lock log and marks the estimated rows. |
| m2 | MINOR | The implementers' revision-2 rounds (about 12:02–12:55Z, and Python again 13:14–13:23Z, overlapping the route review and the proof agents) and four push gates are not in the log. | Accepted; in the correction row. |
| m3 | MINOR | Lean ran inside review windows without being called a deviation: push gates during the engineering review and during the PRP pre-proof review, and the REP-B measurement holding the lock from 11:43:50Z during referee A's review (A's second probe waited at most about 31 minutes, not "about 40"). | Accepted as rule-4-type deviations (as FRG C-1), recorded in the correction row; the tree did not change in those windows; that no verdict depended on A's second probe rests on A's own report, which says so. |
| m4 | MINOR | Before the stamp of the pre-proof answers the sanity layer already proved P-delta (`siteDelta_eq_single`, `norm_single_one`) and conjuncts of P-supp (`mem_hopReach_self`) and P-mass (`hopMass_le_gaussMass`); the route presents `y ∈ R_N(y)` as added for the assembly. | Accepted. The order claim, worded exactly: no Lean proof of a PRP statement and no proof module of a part existed before the stamp; facts that coincide with P-delta and with one conjunct each of P-supp and P-mass were compiled in the sanity layer before it, as sanity theorems about the definitions; the parts do not import or use the sanity layer. |
| m5 | MINOR | "Found independently" (P3 and MAJOR-1) is not supported by the timestamps: P3's last write of the Duhamel module was about 10 s after the route referee ended; and the log says P-lip uses the ℝ-restricted operator, which it does not. | Accepted. P3 had no access to the referee's report (separate contexts, no shared directory), but the timestamps alone cannot show it; the claim is withdrawn as worded, and the log's correction row corrects the P-lip sentence. |
| m6 | MINOR | CHANGELOG and the hand-off were stale at 95b472d (contract 0.1 rev 3, two open disagreements; E-3, E-5, E-6 open). | Accepted; both are updated with these answers. |
| m7 | MINOR | The design note quoted the owner's decision verbatim (rule 19). | Accepted; paraphrased in this commit. |
| n1–n8 | NIT | A commit 12 s before the pre-proof referees' launch against "nothing committed between 11:35Z and their end"; REP-B's start time given two ways (11:43:50Z per the lock log); section 9 of the contract without the round-2 numbers; the blueprint draft dated after referee A ended and holding more than "the table"; "about 10:46Z" for a reviewer's end; PRP-a's "item 1" quote; S-c "TRUE WEAKENING" and "equivalent on paper" together; the commit message of 7e77c24 saying "E-6 closed" before the review found M-1 and M-2. | Noted; section 9 now has the round-2 and 0.4.0 numbers; the others stand as recorded, with this table as their correction. |

## 3. The owed plants (pre-proof finding F1)

`docs/replay/plants/2026-11-29-PRP-owed/` (generator run 13:48:28Z–13:49:50Z, exit 0; 26 witness theorems, each with
exactly propext, Classical.choice, Quot.sound; guard 0 violations).

| Plant | Mutation | Outcome |
|---|---|---|
| O-a | `hopRadius` exponent N + 1 ↦ N | DETECTED in PROP-P, PROP-S and HOP-E (d = 0, h = 1, t = 2, N = 4: the cap clause would claim 1 ≤ 3/4 + 2/15) |
| O-b | `hopTaylor` k! ↦ (k+1)! | DETECTED in PROP-P, PROP-S and PROP-R |
| O-c | `hopTaylor` (it)^k ↦ (−it)^k | DETECTED in PROP-P and PROP-R; the planted PROP-S is true (for Hermitian h, conj u(t, x) = u(−t, 2y − x), a paper argument; no compiled witness either way) |
| O-d | `siteDelta` x = y ↦ x = 0 | DETECTED in PROP-S and PROP-R |
| O-e | `gaussMass` \|Re\| + \|Im\| ↦ \|Re\| | DETECTED in HOP-E (a purely imaginary hop gives M′ = 0) |
