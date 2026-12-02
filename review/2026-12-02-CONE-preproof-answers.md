<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch CONE: answers to the blind pre-proof review (session 21, 2026-12-02)

Written by the lead, in the lead's words (rule 19, lessons 46); the referees' reports and briefs are not reproduced
and are kept outside the tree. Subject: the frozen file `OscInt/Statements/FiniteRangeCone.lean` (SHA-256
0976100a…fb94) at the freeze commit 567ca1d, stamp `stamps/20261202T165633Z-21affbe4ee5e`, against the prose of
`docs/statements.md`, "Batch CONE". No Lean proof of CONE-W, CONE-X or CONE-E exists in the tree or in scratch; the
derivations of CONE-T and CONE-A from CONE-W in the sanity layer are older than the freeze and are disclosed in the
prose (item 8(a)).

## Provenance

- Both referees are fresh-context agents of the lead's model family, not humans and not another model family.
- Each was given a snapshot directory of six files taken with `git show 567ca1d:` (the statement file, the three
  statement files whose definitions it reuses, and the sections "Batch CONE" and "Batch FRG" of the prose) and was
  told to open nothing else, to run no Lean, and to prove neither the statements nor lemmas towards them (rule 3).
  Neither saw the sanity layer, the plant record, the registration or the research packet.
- Launch: both at 2026-12-02T16:59:57Z (the `date` call that followed the launch), on commit 567ca1d. Run times from
  the session's task records: referee A 159.5 s (5 tool calls), referee B 883.1 s (17 tool calls).
- While they ran, the main checkout was not changed (HEAD 567ca1d, clean; a push gate ran on it).
- Interpreter of both referees' scripts: the session's Python 3.13.18, standard library only (referee B reports that
  neither `scipy` nor `mpmath` was used).

## Verdicts

| Statement | Referee A (fidelity) | Referee B (truth, numerical refutation) |
|---|---|---|
| CONE-W | FAITHFUL | no counterexample |
| CONE-T | FAITHFUL | no counterexample |
| CONE-A | FAITHFUL | no counterexample |
| CONE-X | FAITHFUL | no counterexample (decided in exact rationals) |
| CONE-E | FAITHFUL | no counterexample for the bounds; uniqueness not testable numerically |

No BLOCKER and no MAJOR from either referee. The four auxiliary definitions were found to match the prose.

## What referee B ran

- Exact Gaussian-integer Taylor numerators with a weighted tail bound; relative weighted truncation error at most
  `e⁻²⁷` in every row. Engine checked against `i^x J_x(2t)` to `4·10⁻⁷¹`.
- 2232 rows over `d = 0, 1, 2, 3` (8, 1744, 437, 43): empty and onsite-only stencils, real and complex Hermitian
  hoppings, ranges up to 7, weights from `1/1000` to `1000` including `q_j = 1`, both signs of `t`, `t = 0`, `|t|` up to
  300 in one dimension, shifted centres; each row tests W, T at every attained level `Q` (event `Q ≤ w`), A at every
  reached site, and E for eight `(n, j)` pairs. 700 random Hermitian stencils. 108 cases of CONE-E with its hypothesis
  nearly violated. 864 + 216 cases of CONE-X in exact arithmetic, `j` up to 200.
- Tightness: equality at `t = 0`, at `B_q = 0` and for CONE-X at `x = 0`; otherwise the largest ratio of left to right
  side tends to 1 only as `2|t| B_q → 0` (0.99996 at `t = 1/1000`, `q = 101/100`) and falls like `I₀(x) e⁻ˣ` (0.036
  at `2|t| B_q > 100`).
- Planted variants, each caught with a rigorous margin, so the search could fail: the rate halved in W (smallest
  instance on its grid `q = 2`, `t = 11/12`), in T and in A; the signed `w − w⁻¹`; `1/w²` in A; the non-Hermitian
  shift (`Σ|u|² = I₀(2|t|)`); three weakened majorants in CONE-X and the dropped hypothesis.
- Limits it states: rational data only; 723 parameter pairs skipped as infeasible (large weights with large times;
  `d = 3` only up to `2|t| B_q ≈ 4`; `d ≥ 4` untested); sweep ratios are floating-point logarithms of exact sums, only
  the plant and prose instances are rigorous; T and A are bounded termwise by W on the same data and add little
  independent evidence; summability as such and uniqueness were not tested.

## Findings and answers

Severity as the referee gave it. The statement file is frozen and is not edited for any of them (rule 11); findings
against the prose are answered by a dated clarification in `docs/statements.md`.

| # | From | Severity | Finding, in the lead's words | Answer |
|---|---|---|---|---|
| 1 | A | MINOR | The Lean header says the statements were written and stamped before any Lean proof of them exists, while the implications W ⇒ T and W ⇒ A, and the `D = 0` case of CONE-E, were compiled in the sanity layer before the freeze. | True, and already disclosed in the prose (items 8(a), 8(b)): for T and A "statement before proof" holds only relative to CONE-W. The header cannot change. The clarification repeats the disclosure next to the freeze note, and STATUS will carry it when the batch is proved. |
| 2 | A | MINOR | The first paragraph of the prose still says the statements are not frozen and nothing is claimed; the paragraph after it says the files are back. | Clarification added: frozen on 2026-12-02 with the stamp named; the first paragraph is the record of release 0.8.0. |
| 3 | B | MINOR | Item 8(c) reads as if the factor 2 of CONE-T and the constant 1 of CONE-A bite at `q = 100`, `t = 1/50`; at that instance they do not (`sup_Q Q²·tail = 4.0 < 7.39`; `sup w\|u\| = 2.0 < 2.72`). | Accepted. The sanity layer's instances are different ones: `bite_tail_factor` at `q = 100`, `t = 1/20`, `Q = 10⁶`, and `bite_amp_half` at `q = 100`, `t = 3/50`, site 3; the referee's own rigorous instances are `t = 1/25` (T: 113.7 > 54.58; A: 10.66 > 7.39). The clarification names the instances and that the hopping is `h(±1) = 1`. No statement changes. |
| 4 | A | NIT | The header lists `GaussianInt.toComplex` among frozen FRG and PRP definitions; it is Mathlib's, and CONE-X reuses none of them. | Accepted as a wording slip of the header; it cannot change. Noted in the clarification. |
| 5 | A | NIT | Item 1: `I₀(2\|t\|) > 1` needs `t ≠ 0`. | Clarified. |
| 6 | A | NIT | Item 8(d) omits that CONE-T's positivity hypothesis also bites only from `d = 2`; and for CONE-W a negative nonzero `q` gives the same weights squared, so positivity is stronger than needed there. | Clarified; the hypothesis stays as frozen (a stronger hypothesis is a weaker statement, and true). |
| 7 | A | NIT | Item 8(c), "CONE-A's constant 1" is ambiguous. | Clarified: the coefficient 1 of `\|t\| B_q` in the exponent, against 1/2. |
| 8 | A, B | NIT | Item 8(g): `E_{1,2}(10) = 62742241/256 = 245086.88`, which is `2.5·10⁵` rounded, not `2.4·10⁵`. | Corrected in the clarification. |
| 9 | A | NIT | The bold prose of CONE-E omits `D > 0`, which the Lean text has. | Clarified. |
| 10 | A | NIT | The exponent `2 ^ j` of the majorant was read as a natural number without compiling. | Checked by the lead at the pin: the sanity layer's `bite_exp_hyp` evaluates `coneExpMajorant 2 0 0` with a natural exponent, and the file compiles in `make quick`. No change. |

Referee A also judged the prose's eight notes one by one: accurate where checkable from the six files; not
verifiable there (and not claimed as reviewed): the remark that the Fourier-multiplier rate can be smaller in
`d ≥ 2`, the owner decisions cited, the packet's claims, the counts of the sanity layer, and "compiled" for the
derivations it was not shown.

## Outcome

The five statements stand as frozen. The proof work of the batch is CONE-W (a weighted bounded-operator argument),
CONE-X and the assembly of CONE-E; CONE-T and CONE-A follow from CONE-W by the derivations already compiled. Next:
the stamp of these answers, then the route and blueprint with a route referee, then proofs.
