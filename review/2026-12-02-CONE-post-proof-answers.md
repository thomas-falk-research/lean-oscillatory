<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch CONE: answers to the post-proof review (session 21, 2026-12-02)

Written by the lead, in the lead's words (rule 19, lessons 46); the referees' reports and briefs are not reproduced
and are kept outside the tree. Subject: commit e3cc2fd (the five statements proved in Lean; not replayed), read by
both referees as a snapshot directory made with `git archive e3cc2fd`. Neither referee ran Lean: the kernel replay,
the axiom audit on the full build and the comparator are evidence of other records, not of this review.

## Provenance

- Two fresh-context agents of the lead's model family: one for fidelity and soundness by reading (A and B in one
  report), one adversarial (C). Launched together; the `date` call after the launch reads 2026-12-02T19:32:37Z. Run
  times from the task records: 203.5 s (22 tool calls) and 375.1 s (18 tool calls).
- The main checkout was not changed while they ran (HEAD e3cc2fd; the lead wrote notes in scratch only). A second
  agent used Lean in a separate worktree during that time (the sanity layer of another batch); no acceptance replay
  was running.
- Python 3.13.18, standard library, for hashes, scans and numerics.

## Verdicts

| Statement | A, fidelity | B, soundness by reading | C, adversarial |
|---|---|---|---|
| CONE-W | FAITHFUL | SOUND | no failing regime found |
| CONE-T | FAITHFUL | SOUND | no failing regime found |
| CONE-A | FAITHFUL | SOUND | no failing regime found |
| CONE-X | FAITHFUL | SOUND | no failing regime found |
| CONE-E | FAITHFUL | SOUND | no failing regime found |

No BLOCKER. Two MAJOR findings, both against documents, none against a statement or a proof.

What the fidelity review established: the five final theorems are declared with the frozen statement constants as
their types, without binders, under the names the challenge file and the comparator configuration require; each of
the thirteen statement and definition names is defined once in the tree; the statement file's SHA-256
(0976100a…fb94) equals the registry entries and the freeze stamp's manifest, as do the challenge, the comparator
configuration and the reused statement files; `proved_by` and the `#assert_type_is` lines name the same theorems. In
the seven new files and the sanity layer it counted no occurrence of any forbidden construct, no instance, notation,
attribute or variable block, and in the 96 modules they import nothing that could change the meaning of the
statements. What it read as mathematics: the sign and both time directions of K3, the reindexing of K2, the cast
and the tail comparison of K4, the identification for an arbitrary solution, the summability of the weighted series
from one `HasSum`, and that `0 < D` is discarded in CONE-E.

What the adversarial review covered beyond the pre-proof sweep (its double-precision quadrature unless said
otherwise; no ratio of left to right side above 0.105): non-product stencils in `d = 3, 4, 5`; product stencils up to
`2|t| B_q = 3000`; weights `10⁶` and `10⁻⁶`; `q = 1 + 10⁻⁹` with `t = 10⁹`; range 20; exact checks of the Bessel identity
to 44 digits at four `(q, t)`, of the periodic-ring counterexample (`N = 3`: the infinite-lattice bound fails on a
ring, as the prose warns), and of CONE-X at the edge of its hypothesis.

## Findings and answers

| # | From | Severity | Finding, in the lead's words | Answer |
|---|---|---|---|---|
| 1 | C | MAJOR | The prose says the bound is "sharp in the rate" and that the Fourier-multiplier rate can be smaller "in `d ≥ 2`". Sharpness is shown only for one-dimensional nearest-neighbour hopping; the multiplier rate is strictly smaller already in `d = 1` for a stencil with two pairs of offsets, and the bound is then exponentially loose in `t`. | Accepted. A finding against the prose only: dated clarification in `docs/statements.md` (owner decision 2026-11-09 on such findings), with the referee's numbers labelled as uncertified. No statement changes: CONE-W is an upper bound with the rate `B_q`. |
| 2 | C | MAJOR | The prior-art entry for the batch omits the closest prior statement, which the prose itself names as the source (Cedzich, Joye, Werner and Werner, arXiv:2408.02108, eq. (3.6) and Lemma 3.2), and lists three papers by title only. | Accepted. Correction appended to `docs/prior_art.md` with that source, the works the referee named from memory (labelled unverified), and the fact that two identifiers of the earlier search were never opened. The lead's entry of 16:58Z was written from one search and did not carry over what session 20 had read. |
| 3 | A | MINOR | The STATUS rows say "built, axiom-checked and checked by per-module `leanchecker` by the lead" and cite no evidence file. | Accepted: `docs/replay/2026-12-02-session21-CONE-integration-checks.txt`, raw outputs; the rows cite it. |
| 4 | A | MINOR | Three Lean header comments say "the lead's assembly"; STATUS and the route answers say an agent wrote it. | Accepted: an agent wrote route, blueprint and assembly on the lead's outline. The three comments are corrected (none is a frozen file); the modules were rebuilt and checked again before the replay. |
| 5 | A, C | MINOR | `docs/statements.md` still says no proof exists; the route's first section still says no route referee has read it. | Accepted: a dated paragraph in the prose; the route's sentence now points to its section 7. |
| 6 | C | MINOR | The identification `q_j = e^{μ_j}`, `B_q = Σ \|h(z)\| \|sinh(μ·z)\|` is never stated; for fixed `q` there is decay in the weight, not in the distance; no optimised amplitude bound is given. | Clarified in the prose. An optimised bound is a consumer's computation and is not stated. |
| 7 | C | MINOR | The warning about combining weights gives no instance where omitting the union bound fails. | The referee's instance (`d = 4`, `t = 1/100`) is added to the clarifications. |
| 8 | C | MINOR | The registered test of 2026-11-30: two cases are one instance up to gauge and scaling; the summary lines for CONE-T at the smallest level test the norm cap, not CONE-T; four cases read `1 ≤ 1`; `d ≥ 2` reaches `2\|t\| B_q ≤ 4.7`. | Accepted as a description of what that record shows; the record is not edited, and the prose says so. The pre-proof and post-proof sweeps cover the regimes it does not. |
| 9 | A | NIT | The assembly's header lists `norm_single_one` under this batch's sanity layer; it is in batch PRP's. | Corrected in the comment. |
| 10 | A | NIT | The route answers say the assembly's three helper lemmas have "no Hermitian hypothesis"; `defect_sum_coneHopping` has one. | The sentence meant the proved theorems the helpers use. Stated here; the route answers are a record and stay. |
| 11 | C | NIT | Interface numerics, second run: the rate-comparison line has no control and repeats a compiled lemma; one phrase of the route's section 7 ("below 1; equality in exact arithmetic") contradicts itself. | Noted; the line is redundant, not wrong. The phrase means the printed ratio rounds to 1 and the exact value is 1. |
| 12 | C | NIT | API index: CONE-E's "uniform over" omitted `h` and `u`; the summaries of CONE-T and CONE-A (the frozen docstrings) state neither Hermitian nor the datum. | The annotation is corrected and the index regenerated. The docstrings are frozen; hypotheses are in the annotations. |
| 13 | C | NIT | The rational rate can cost a factor up to `exp(2\|t\| B_q (√2 − 1))`; a correct form for data other than `δ_y` is not given. | Both added to the clarifications as remarks. |
| 14 | A | NIT | The frozen file's header on "before any Lean proof" against the two derivations compiled before the freeze. | Already disclosed (pre-proof answers, finding 1). |

Not verifiable from the snapshot, and not claimed as reviewed: times and counts of earlier referees, commit
identities, that the tree builds, the numeric result tables, the timestamp tokens.

## Outcome

The statements and proofs stand. Status: proved in Lean; replay pending. The documents are corrected by dated
additions before the acceptance replay, so that the replayed commit is the one that carries them.
