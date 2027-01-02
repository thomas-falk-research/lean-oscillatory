<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Answers to the first blind SPARSE reviews, 2026-12-31

> A BLOCKER or MAJOR means a new statement (back to 2), never an edit.

This is the rule in CONTRIBUTING.md, step 5. The prose exception cannot answer a finding
against a sanity layer. See also `docs/decisions/2026-11-19-step5-waiver-six-batches.md`,
section 1. The major finding below triggers a new statement. No waiver is taken.

## Scope and timing

The reviewed commit was `668931a16246af7299bb6c09a1671422c15c191c`, with statements frozen in
`stamps/20261231T064217Z-3cc34d185806`. The checkout stayed unchanged until both referees
ended. There was no Lean solution for these statements. Earlier numerical work and the
conditional tests are described in the session start record. The reviews used exact computation,
source inspection and additional numerical comparisons. Neither referee compiled new proofs
or reran the compiler controls. An interrupted first attempt at each review supplied no verdict
and is excluded. Each replacement began in a separate fresh context.

| Role | Launch record UTC | Referee start UTC | Referee end UTC | Referee elapsed | Lead observed completion UTC |
|---|---|---|---|---|---|
| A, fidelity | 07:22:05 | 07:22:17 | 07:24:24 | 127 s | 07:24:50 |
| B, falsification | 07:22:15 | 07:22:28 | 07:26:16 | 228 s | 07:26:40 |

The launch and observation records are the lead's checkout and clock samples bracketing the
calls. Run times use the referees' own clock samples. The tested sources matched the two input
hashes of the initial plant record. AI use included two fresh contexts of the same model family
as the lead. This provides independent work within a family, with no human review implied.
The findings and answers below are the lead's account.

## Findings and disposition

**TAIL, minor from both referees.** Both found the statement faithful. Neither found a false
conclusion. The first controls only had zero or one retained order. Capping the count at one
agrees there. With orders −1 and 1, N = 1, x = 0, g = 300 and two factors per row, make each
exact product one and scale each factor by 101/100. The total error 201/5000 exceeds both
the capped bound 201/10000 and the linearized bound 4/100. Accepted. The new conditional
`two_orders` uses different phases on the two rows and the second control run mutates the
cardinality. This is supplementary evidence after the first freeze.

**BOX, minor from A and major from B.** The mathematics agrees with the prose. The original
`box_read` still took the unit and coordinate inequalities as input. All positive test centres
had nonnegative imaginary part, and the lower clip at −1 was never necessary. B identified
two separate false changes. A zero lower clip would admit [0,0] for the real part of −1.
Dropping the imaginary absolute value above would admit probability ticks [249860,249981]
at p = 2 for the corner (0.3001,−0.4001) about (0.3,−0.4) with radius 0.0001. Its squared
modulus is 0.25014002. A also found this defect with a smaller negative imaginary component.

Accepted at the higher severity. Return to step 2 with **SPARSE-READ** in
`OscInt/Statements/SparseReading.lean`. It retains the three interval guarantees, names and
tests the remaining unit and coordinate hypotheses together, and adds bounds on midpoint
error. The new controls in `OscInt/Front/SparseReadingSanity.lean` discharge all premises
on data including the signed corner. The checks include each sign of each coordinate at the
disk boundary, signed axes, crossing zero, equality, tick and precision limits, and a midpoint
between ticks. Fresh freeze and blind review are required. The frozen BOX entry stays for
compatibility. Its conclusion is to be recovered only as a corollary of the reviewed successor.
The new tests also exercise the shared predicates used by ENTRY.

**ENTRY, no defect.** The source and detector, time sign, Hermitian condition, Gaussian
recurrence and solution quantifiers agree with HOP-E. Both reviewers recovered the signed
degree-eight detector case. A reproduced higher-precision fits and checked source reversal.
B found 19 sufficient fits among 22 valid solver results at the degrees tried. Three failures
involved exact unit probability for a diagonal rotation or exact zeros off source and outside
the reachable sublattice. A positive radius may rule out a point output. Such cases remain
unresolved by this test. There is no claim of a complete decision procedure.

## Strength of the evidence

The lead separately reran B's three numerical programs and matched their outputs byte for
byte (CPython 3.12.14, mpmath 1.3.0). This is reproduction of the same computations.
The tests included 1,536 finite-support inputs with 120 nonzero equalities and 95,814 eligible
points for the tick inequalities. The 17 one-dimensional Fourier comparisons and 372
factor and phase comparisons at two precisions are numerical diagnostics only. In particular,
a largest observed scaled discrepancy near 1.947 does not prove a bound of 3. The exact
witnesses and compiler controls for the revision are in
`docs/replay/plants/2026-12-31-SREAD/`. The first controls and their limitations remain recorded.
