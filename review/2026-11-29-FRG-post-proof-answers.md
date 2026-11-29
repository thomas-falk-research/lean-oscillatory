<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch FRG: answers to the post-proof reviews, the claims review, and the owed plants (2026-11-29, session 18)

Written by the lead, in the lead's words (lessons 46). Three referees from fresh contexts, all of the lead's model
family, reviewed commit dea3bd8 (the four FRG statements proved in Lean): referees A and B (fidelity and soundness,
the same brief, independent readers; brief SHA-256 4428ab12…d14a) and the adversarial claims referee C (brief
eb8a85d2…a066), all launched at about 03:53Z; A 03:53:16Z–03:57:36Z, B 03:53:15Z–03:56:43Z, C 03:53:15Z–04:02:22Z
(their own records). None ran Lean. An owed-plants agent (brief cc00b713…f276) ran at the same time, with Lean
through the session lock (generator 04:00:10Z–04:01:02Z).

**Outcome: FRG-E, FRG-N, FRG-T, FRG-K FAITHFUL and SOUND (A and B); no BLOCKER; two MAJOR findings of referee C
against the records and the process, both answered below (one corrected, one recorded); the four owed plants
DETECTED.**

## 1. Referees A and B (fidelity and soundness)

Both: the statement file is byte-identical to the stamped one (8f044e19…6067) and nothing it unfolds to changed
since the freeze; the four final theorems have exactly the statement constants as types (`StatementTypes.lean`, the
challenge and the comparator agree); no forbidden construct in any FRG file; every `tsum` used carries its
summability, every integral an integrable integrand, the only divisions are by factorials and `(2π)^d`; the
assembly is neither vacuous nor circular; the t < 0 branch of F-taylor and the orientations in F-conv check by hand.

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| A-1 | MINOR | A third name the route cites, `Finset.sum_neg_index`, does not exist at the pin (marked "-type", as `tsum_comm'`); the route's correction named only two. | Accepted; the correction below names it. |
| A-2, B-1 | NIT | The F-op row names `ContinuousLinearMap.opNorm_le_bound`; the part uses `LinearMap.mkContinuous_norm_le`. | Accepted; correction below. |
| A-3, B-2 | NIT | The F-conv row names `NormedSpace.exp_eq_tsum`, `MeasureTheory.integral_tsum` and finite support of the stencil; the part uses LS's `exp_coordinate_series`, dominated convergence, and ℓ¹ bounds only. | Accepted; correction below. |
| A-4 | NIT | FRG-K's Hermitian hypothesis is unused; the STATUS row lists it without saying so. | Noted; clarification FRG-b in `docs/statements.md`. |
| A-5 | NIT | `TaylorAux.sol_deriv` duplicates `solution_hasDerivAt`. | Noted; disclosed (route answers m1). |
| B-3 | NIT | The "built, axiom-checked, leanchecker by the lead" cells rest on the commit message and the log, not on a replay record. | Accepted as stated; the replay will cite its own record. |
| B-4 | NIT | The log row "03:39–03:46" was committed at 03:44:10Z. | Accepted; see C-7. |

**Corrections to `docs/proof-FRG.md`** (recorded here instead of a further revision of the route): three cited names
do not exist at the pin (`tsum_sum`, `tsum_comm'`, `Finset.sum_neg_index`); F-op is built as a sum of linear maps
with `LinearMap.mkContinuous` and `LinearMap.mkContinuous_norm_le`; F-conv uses batch LS's `exp_coordinate_series`,
`MeasureTheory.hasSum_integral_of_dominated_convergence` and ℓ¹ bounds of the stencils, not `NormedSpace.exp_eq_tsum`,
`MeasureTheory.integral_tsum` or finite support.

## 2. Referee C (claims and process)

The order claim held: every FRG proof module was created in dea3bd8, after the stamp of the pre-proof answers
(`stamps/20261129T031608Z-b821660f557a`, RFC 3161 03:16:17Z, manifest lists no proof file), and the earliest proof
source in the agents' scratch directories is from 03:27:40Z; the sanity layer and the plant witnesses take the
statements only as hypotheses. Status words follow rule 20. The counts it re-derived (tests, corpus, modules,
theorems, statements) agree with the cited files.

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| C-1 | MAJOR | Rule 4 was broken while the route referee and the proof agents ran: commit e782271 (03:28:04Z) changed `docs/proof-FRG.md`, the file under review (it escaped two pipe characters in table cells), and two push gates ran Lean (03:27:13–03:27:16Z and 03:28:04–03:36:41Z, holding the session lock for 8.5 minutes); neither record said so. | Accepted; recorded now in the session log. The change to the route was the escape of two `\|` characters, no content; the referee read 66657ae, whose route text differs from e782271 only in those two cells. The push gates did not write proof files; their Lean jobs delayed the agents' jobs. A process deviation, not undone. |
| C-2 | MAJOR | README said "106 pinned statements, all proved in Lean and machine-checked as stated" while `stamps/statements.json` held 110, four with replay pending; its advice to pin `statements.json` at an unreleased commit did not say that such a list can contain unreplayed statements. | Accepted and corrected in this commit: the cell now says 110 proved in Lean, 106 machine-checked as stated, FRG's four with replay and post-proof answers pending; the pinning paragraph tells a user to rely only on rows that say "machine-checked as stated". `make docs-check` did not catch this (its status check reads STATUS, not README's prose); recorded as a gap. |
| C-3 | MINOR | The coordination ledger was not updated after a775140. | Accepted; updated in this commit. |
| C-4 | MINOR | Rule 4 was also broken during the engineering review: a775140 was committed 40 s after the reviewer's launch, and a push gate with Lean overlapped its end; no reviewed file changed. | Accepted; recorded in the log. |
| C-5 | MINOR | The list of deviations in the log's header was incomplete (task texts of the proof agents and route referee, the engineering reviewer's brief, C-1, C-4). | Accepted; the log's correction row lists them. |
| C-6 | MINOR | The proofs commit (dea3bd8) claimed `#print axioms` of every final theorem and a push gate "run on this commit before the push" before both had run; the lead's probes before the commit covered the eight parts and the E and N assemblies; the axiom audit covering the final theorems (3357/3357) and the push gate ran 03:44:18–03:51:37Z, after the commit, both exit 0. | Accepted: a claim written before its evidence (lessons 48). The evidence then came out as claimed; recorded. |
| C-7 | MINOR | Two log rows end after their own commit (written ahead of time), and some rows are out of order or were committed late. | Accepted; the correction row says which rows are estimates. |
| C-8 | MINOR | "The names the parts use are in `MathlibNames.lean`" was too strong; e.g. `hasDerivAt_neg`, `ContinuousLinearMap.le_opNorm`, `norm_tsum_le_tsum_norm`, `Summable.of_nonneg_of_le` were missing. | Accepted; those four added in this commit. The section is a list of the names the route and the reports name, not an exhaustive extraction from the proofs; worded so here. |
| C-9 | MINOR | `docs/statements.md` item 2 gives a wrong reason for FRG-K's Hermitian hypothesis. | Accepted; clarification FRG-b. |
| C-10 | MINOR | The registration (7449a88) cites the heading "Batch FRG" of `docs/statements.md` before it existed (rule 14). | Accepted; recorded. |
| C-11 | MINOR | The packet record says the reasons for unstarted lanes are in the session log; they are in the ledger. | Accepted; recorded (the ledger is the place). |
| C-12 | MINOR | The log calls the elan installer a deviation (from the master branch, not the pinned v4.2.4 script), but the downloaded file's SHA-256 is the pinned one. | Accepted: checked now, `sha256sum` gives a620ff16…bf53, equal to `toolchain.sha256` line 1. The deviation was in the URL, not in the bytes; the earlier wording overstated it. |
| C-13 | MINOR | "71 first undecided were decided at higher precision (240 of 240)" does not add up. | Accepted as a wording fault: referee B's targeted run re-ran the 240 tiny-t cases (a superset that contains the 71) at 3000 bits; all 240 were certified. |
| C-14 to C-19 | NIT | Launch times differ by seconds between records (task records vs the lead's launch file); the numeric run's end time (01:29:06Z by the file time, 01:29:13Z as recorded, the waiter's time); "all 14 FRG modules" counts parts, assembly and final only; stamp process windows; the pre-review `#check` probe was the route's names; a plant README paraphrases a brief. | Noted. |

Not covered by any record so far, as C says: the CI results of this session's pushes. The branch has no pull request,
so `ci.yml` and `verify.yml` did not run on it; this is said in the final report and is the next step.

## 3. The owed plants (pre-proof findings A2 and A3)

`docs/replay/plants/2026-11-29-FRG-owed/` (generator run 04:00:10Z–04:01:02Z, exit 0; 32 witness theorems, each with
exactly propext, Classical.choice, Quot.sound; guard 0 violations). The copy sets had to include all four statement
constants, since the copied sanity theorems use FRG-E and FRG-K; still one textual mutation per plant.

| Plant | Mutation | Outcome |
|---|---|---|
| A2-a | solution notion `I * hopApply` ↦ `−I * hopApply` | DETECTED through the planted FRG-T and FRG-K (d = 0, h(0) = 1, planted solution e^{−it}δ₀); TRUE (a relabelling h ↦ −h) for the planted FRG-E and FRG-N, compiled from the proved theorems |
| A2-b | FRG-T `(I t)^k` ↦ `(−I t)^k` | DETECTED |
| A2-c | FRG-T `^[k]` ↦ `^[k+1]` | DETECTED |
| A3 | `hopApply` `g(x − z)` ↦ `g(x + z)` | DETECTED through the planted FRG-K, from the proved FRG-E and FRG-K (d = 1, complex hop: the derivatives at t = 0 would force h(−e) = h(e)); TRUE (relabelling) for the planted FRG-E, N, T |

The rule 4 slip of this phase: the owed-plant records were copied into the tree at about 04:01:30Z while referee C
was still running, seen by C at 04:02:18Z, and moved back to scratch at 04:02:36Z; they enter the tree with this
commit.
