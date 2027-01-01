<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->


# ORD blind statement review answers, 2027-01-01

Both fresh reviews covered `e1a1ac5453a3ab363bed628149ad3677de97b4a7`,
with the four claims and the ORD challenge frozen in
`stamps/20270101T030558Z-fea92d219d9c`.
The checkout remained unchanged until both referees had finished. The
[opening record](../docs/progress/2027-01-01-session25-ORD-start.md) identifies
the pre-existing work. The two referees worked from sources and independent
computations. Neither wrote a proof, compiled Lean or saw a proposed solution.
No general Lean proof of the ORD statements was written before these answers.

## Timing and checks

Clock samples in UTC on 2027-01-01. The outer samples bracket the individual
reviews. Elapsed times use each referee's own start and end. Both ran CPython
3.12.14 with only the standard library.

| Role | Launch record | First sample | Last sample | Elapsed | Completion observed |
|---|---|---|---|---|---|
| A, fidelity | 03:28:59 | 03:29:12 | 03:31:46 | 154 s | 03:32:04 |
| B, truth | 03:28:59 | 03:29:20 | 03:32:04 | 164 s | 03:32:23 |

A checked 26,928 keys, 11,968 windows, 240 sum radii and 9,333 recurrence
values. Additional comparisons included 1,477 remainders, 5,908 rounding
corners, 153 numerical Fourier checks and 454 short walk coefficients.
B tested 406,796 keys, 125,168 windows, 1,152 finite-support sums,
45,300 recurrence values, 27,488 rounding cases and 759 walk coefficients.
B found 105 cases in which one further walk power changed the answer.
These are the referees' counts. Finite sums and numerical checks cannot
establish infinite series identities. The [initial controls](../docs/replay/plants/2027-01-01-ORD/README.md)
were also inspected.

## Findings and responses

A judged each statement faithful. B found no false statement. There was no
blocker or major finding. All the following test improvements were accepted.
The [additional controls](../docs/replay/plants/2027-01-01-ORD-supplement/README.md)
run after the initial stamp are separate from the original tests.

* **INDEX, minor from A.** Projection keys hide the error of ignoring the
  signs in the linear form. The new test uses a genuine mixed observable and
  a negative scale. The key at the left endpoint changes from −4 to zero
  when the two signs are treated alike.
* **SUM, minor from A.** Invoking the sum estimate can leave its summand
  unevaluated. We now check both an included and an excluded tuple at the
  term level. A constant one outside the displacement fiber fails the second
  test and would prevent summability in this example.
* **PAIR, minor from A and B.** Agreement with a symbolic series can hide an
  incorrect closed form. In addition to testing the recurrence itself we now
  evaluate the term at positive order and index. Removing the alternating
  sign and changing the second factorial are separately detected. The dated
  clarification in the statement prose also makes explicit that the
  decreasing-tail test applies to the rounded conclusion.
* **PERIOD, minor from A and B.** The unit-weight example cannot distinguish
  the orientations of the stencil. A translated Hermitian example with
  nonreal distinct weights now exercises the statement. Direct first-power
  checks distinguish a reversed direction at period six and require both
  contributions to be added at period two. The collision check is on the
  definition itself. It does not invoke a no-image conclusion at that power.

The added tests are in `OscInt/Front/SparseOrdersControls.lean`. The unchanged
combination of all three source files compiled. The five additional mutated
copies failed at the intended checks with independent arithmetic witnesses.
These controls preserve the frozen targets. The application still needs to
identify the series with the evolution and discharge the exterior and other
factor hypotheses for the chosen model.

## AI use

Codex assisted with drafting and checking. A and B used separate fresh
contexts from the same model family. The accounts and dispositions here
are the lead's own. No human or cross-family review is implied.
