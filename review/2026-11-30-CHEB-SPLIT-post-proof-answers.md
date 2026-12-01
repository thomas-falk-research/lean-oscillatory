<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batches CHEB and SPLIT: answers to the post-proof reviews (2026-11-30, session 20)

Written by the lead, in the lead's words (lessons 46). Three referees from fresh contexts, all of the lead's model
family, reviewed the proved batches on the commit 2f895fd (the proofs, bbe86a6, plus the guard fix), reading files with
`git show 2f895fd:<path>` only and nothing under `review/`, `docs/progress/` or `docs/replay/`; each ran read-only Lean
probes and its own computations in its own directory. Referee A (fidelity; brief 0c375821…43a7) 17:45:20Z–18:00:17Z;
referee B (soundness; b8dda589…b019) 17:45:19Z–17:55:05Z; referee C (adversarial; 34166cdb…5982) 17:45:22Z–18:47:24Z
(their records). The lead checksummed their files after they ended (lists ef18cd6d…64b3, 14 files; 74784ebc…5193, 30
files; 9f5ddf11…0994, 37 files; virtual environments and build directories excluded). None wrote in the repository.

**Outcome: all ten FAITHFUL (A); every part SOUND (B); no failing regime found (C); no BLOCKER, no MAJOR; four MINOR
(one of A, three of C) and nine NIT, all against records, docstrings or prose, none against a statement or a proof.**
Independently of each other, A and C re-elaborated the committed text of every batch file in one file importing only
the proved FRG/PRP modules and found the ten theorems with types `Expr`-equal to the frozen constants and only the
three standard axioms; B re-elaborated the nine part modules and mirrored the definitions exactly in Python (C1 as a
polynomial identity for `M ≤ 20`, the Pell identity for `n ≤ 50`, X1, R1, S1 on several stencils, mutations detected);
B and C confirmed at 300 digits and in exact arithmetic that the radii of CHEB-P, CHEB-E and RES-M are approached in
their limits with no constant lost, and that the opposite gauge sign fails.

## Referee A (fidelity)

| # | Finding (lead's words) | Severity | Answer |
|---|---|---|---|
| A-F1 | A heading of `docs/statements.md` ("CHEB-M (composite, kind `hop-cheb-modulus`)") and the M1 docstring name the kind without "proposed"; beside HOP-E's implemented kind it reads like an existing one. | MINOR | Agreed. The M1 docstring and the Final docstring now say "the proposed kind … (no checker implements it)"; the stamped heading stays, and clarification CS-c (1) says it. |
| A-F2 | The Final docstrings of `splitWalk`, `splitMoment` and `chebPropagation` omit "for a Hermitian hopping" (and `u(0) = δ_y` for RES-M). | NIT | Agreed; added. |
| A-F3 | The CHEB blueprint's docstring says the assembly uses FRG/PRP theorems (only parts do); the frozen statement file's docstring says every statement reuses FRG/PRP definitions (CHEB-C and CHEB-P do not). | NIT | Agreed; the blueprint docstring is corrected; the frozen file stays, and CS-c (2) says it. |
| A-F4 | The routes name some lemmas the compiled proofs replaced (`normFacts`, `Real.sqrt_eq_iff_mul_self_eq`, `T_mul_T`). | NIT | Agreed; each route gains a section "As compiled". |
| A-F5 | A comma before the changelog's list. | NIT | Fixed. |

A also compiled two clarifications that `docs/statements.md` had marked as read from the definitions or checked
separately: CS-a (4) (`chebScale`, `chebStep`, `chebApply` agree on `S` and `S \ {0}`) and CS-a (7), CS-b (2).

## Referee B (soundness)

| # | Finding (lead's words) | Severity | Answer |
|---|---|---|---|
| B-PP-1 | Helper lemmas duplicated across the parallel agents' files (the split at `N`, the vanishing coefficients, the Hermitian filter, `chebScale = R′/D`, two proofs that `T_n(B)` is symmetric). | NIT | Noted; accepted as they are (each prefixed by its part). A shared module is a later cleanup, not done now, so that the replayed files are the reviewed ones. |
| B-PP-2 | The routes do not record where the proofs used other lemmas or techniques. | NIT | As A-F4. |

## Referee C (adversarial)

Its least-margin regimes, none failing: CHEB-P as `a → 0` at `|x| = 1`, `N ≥ M` (`1 − error/radius` of order `a²`);
CHEB-E over wave packets at the spectral edge (ratio 0.99984); RES-M as `t → 0` at `x = y`, `N = M` (`2.5·10⁻²¹`);
`R = 0`, `R′ = 0`, `d = 0`, `S = ∅`; CHEB-M on 120 random Gaussian-integer stencils; CHEB-X failing at `R′ = 0`, `x = y`,
as stated and excluded. It confirmed that SPLIT-G follows from SPLIT-T through `toComplex`, that CHEB-M's `R′ = 0` case
does not use CHEB-X, that the gauge sign is right, and that "proved in Lean; replay pending" is the strongest claim
made.

| # | Finding (lead's words) | Severity | Answer |
|---|---|---|---|
| C-M1 | The STATUS rows say the lead checked the proofs with `leanchecker` and the comparator, but cite no output a reader can find. | MINOR | Agreed. The rows now point to the session log's row 17:00–17:30, which records the commands and results; the replay record will replace it. |
| C-M2 | The records read as if the proofs followed the route review, but the parts were drafted while the route referee ran; a reader cannot tell whether the provers saw the revised route. | MINOR | Agreed; the STATUS rows and the changelog now say so. The facts: S1–S4, X1, C2, C1 and N1–N3 were finished before the route referee's report (16:57:52Z); the referee's findings on them were SP-1, SP-2 (S2, S3, already proved by a comparison lemma that does what the findings ask) and CH-3 (a risk for C1, which did not materialise). The P1/E1/R1/M1 agent was running when the report came and was sent CH-1, CH-2 and CH-4 at about 16:58Z, which it applied. Nothing entered the repository before the route answers' commit 04690fc (17:00:14Z). |
| C-M3 | Item 6's sentence on the conjugate centre is literally wrong (a modulus cannot see a conjugate) and disagrees with the sanity header ("real or bipartite"); measured: invisible on complex bipartite stencils, visible on a non-bipartite one. | MINOR | Agreed; CS-c (3) states it correctly. |
| C-N1 | A module-level closure audit lists sanity modules only through auto-generated equation lemmas; no sanity theorem is used and no proof module imports a sanity module. | NIT | Noted for the replay record's wording. |
| C-N2 | "Much lower polynomial degree" is not quantified. | NIT | CS-c (4) gives C's figures. |
| C-N3 | `docs/HANDOFF.md`'s resume section is stale. | NIT | It is updated at the hand-off of this session. |

## What these reviews do and do not establish

They establish, at the level of three fresh readings with independent re-elaboration and exact and high-precision
computations, that the ten theorems are the frozen statements, proved by sound arguments with the three standard axioms
and no lost constant. They are not a replay: "machine-checked as stated" waits for the full isolated replay of the
commit that carries these answers' corrections (docstrings only; no statement and no proof term changes). The
referees are instances of the lead's model family, not humans or other families.
