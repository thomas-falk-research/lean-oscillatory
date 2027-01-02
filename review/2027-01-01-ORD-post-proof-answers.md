<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->


# ORD post-proof answers

The subject is `7de80f906bb6618b544da1904031d7ee89883cf0`.
Two blind readers and an adversarial referee accepted all four statements
and their proofs. I found no blocker or major issue in the mathematical
reviews. The first replay attempt failed a separate acceptance check.
The [replay record](../docs/replay/2027-01-01-session25-ORD-verify-all.txt)
accounts for both attempts.

## Provenance

Each review used a fresh context, the pinned clean checkout and separate
scratch space. The first three ran after the first make process finished
and ended before the second registration. There was no concurrent referee
during either make run. The first and last times below are host observations
of the same clean commit bracketing each assignment. The middle times and
durations come from the individual reviews. Times are UTC in January 2027.

| Role | Day | Launch record | Start | Finish | Seconds | Completion observed |
|---|---:|---|---|---|---:|---|
| A, fidelity | 1 | 18:14:04 | 18:14:18 | 18:16:47 | 149 | 18:18:34 |
| B, soundness | 1 | 18:14:04 | 18:14:28 | 18:17:28 | 180 | 18:18:34 |
| C, adversarial | 1 | 18:14:04 | 18:14:35 | 18:17:57 | 202 | 18:18:34 |
| D, evidence | 2 | 06:02:14 | 06:02:31 | 06:09:41 | 430 | 06:10:01 |

A, B and C used CPython 3.12.14 with bytecode writes off. A and B inspected
sources and ran arithmetic tests. A and B reported Git 2.56.1. C also used
Lean 4.35.0 and Lake 5.0.0-src+eb6cafb on a generated instance.
D used CPython 3.12.14, Git 2.56.1 and OpenSSL 3.5.7 on Linux 6.18.64
without invoking Lean.

## Answers on the mathematics

* **INDEX.** The exact left inverse and the two residual checks both
  matter. Cancelling the common scale uses only its nonvanishing. A
  tested 496 invertible augmented systems, half with negative determinant,
  on 52,080 keys and 20,832 windows. C checked 29,568 signed systems and
  339 more boundary cases against an independent enumeration. Off-window
  coordinates were allowed when the key stayed in the window. One key
  can remove at most one free direction. The theorem gives no enumeration
  method for a higher-dimensional nullspace.
* **SUM.** The proof uses a bijection of nonzero supports, so zero products
  and infeasible keys are harmless. The nodup argument is essential to
  the length charge. A exercised 1,000 finite examples, including 192 empty
  lists with nonzero sums. Of C's 2,592 cases, 552 attained the bound with
  nonzero error. Removing one sign failed 708 tests and excluding the
  rotation from the error allowance failed 1,274. These checks do not
  establish the assumptions for arbitrary inputs.
* **PAIR.** The alternating estimate starts at the first omitted term,
  after absolute convergence has been proved. The ratio guard applies
  even to the rounded conclusion. A checked 5,175 directed coefficients
  and 1,214 allowed cutoffs, including 48 at equality. C reached absolute
  order 256. B checked the orientation against the generator. The theorem
  concerns exact real arithmetic subject to the stated tick inequalities.
* **PERIOD.** The strict window alone controls the short powers. The mass
  test enters the remainder. Periodic images are bounded pointwise and
  the uniqueness result concerns the infinite solution. A found failure
  in 54 of 92 tests on the equality boundary. B ran 5,679 periodic
  comparisons. C tested 690 walks, including 81 with folded collisions.
  The degree-two coefficient for period five differs from the infinite
  one by (64 − 120i)/900 before the time multiplier. The packet's
  independent rational walk calculation also distinguishes five from
  six. This test checks the separation condition where it can fail.
* **Consumer boundary.** B checked 24 full and four conditional generated
  examples. C compared 40 candidates with walk enclosures, including
  four empty lists with nonzero signals. All 200 corruptions were refused.
  A two-dimensional signed input also compiled for C with only the three
  permitted axioms. The finite number of agreement tests cannot prove
  equality between the series and the evolution.

## Minor findings and actions

1. A observed that the original exterior example allows the same factor
   to be small on both signs. I checked separate consumer lemmas with
   the small factor at index two for negative keys and zero otherwise.
   The two feasible keys −1 and 1 rule out every common choice. ORD-SUM
   still gives the 4/19 bound.
2. A noted that a real perturbation alone cannot distinguish a missing
   imaginary check or a change to the omitted norm. At z = 1/2 + i/4,
   k = K = 1, the omitted coordinates have magnitudes 5/128 and 5/64.
   Each fits 1/9, and their sum exceeds it. With g = 8 an imaginary
   perturbation of 1/4 fails even with exact real part. A real error
   of 1/16 and imaginary error of 1/8 pass together.
3. B found the fourth unit-step power vanishes by parity in one prefix
   example. The new consumer check proves equality to 15 + 30i at
   degree three on both lattices. It uses the public theorem for the
   comparison and evaluates the free coefficient directly.
4. C flagged stale counts in the entry guides. I reconciled the working
   counts separately from the v0.8.0 release totals.

The extra Lean checks are in the companion packet's `lab/Additional.lean`
and preserved in the accepted results as `Additional.lean.txt`.
All five printed dependencies contain only the permitted axioms. They
are independent consumer tests outside the library count. The frozen
tests, statements and subject were left intact.

## Replay review

D accepted the second attempt only. The first run's supplementary
checker failure was major for acceptance. The original registration,
raw and timestamped output, failed assertion and diagnostic from the
corrected script are retained. The same subject and inventory were
used for the newly registered complete run. All controls then passed.

D independently reconstructed 6,233 tracked entries, the 72 historical
manifests and 438 build hashes for the accepted attempt. The signed
ORD challenge contains all four target types. All 145 public theorem
types and pairs of commitments and all 40 challenges were covered.
The 216 historical tokens and the six new registration tokens were
checked. For the latter use the direct subprocess verification in
`verify_reg.py` for both status and text. The shell submission helper
alone uses a pipeline. The reference run used `a790848`. Its record
entered history at `0dc4e5e`.

Of the 438 build files only the Lake kernel transcript differed, in
the timings of the same ten declarations. The A13 control changes
the subject count to 71 instead of the calibration's 65. No catch
changed and no credit is assigned to the two known binding crashes.

The standalone nanoda output reports a printing error. I reproduced
it for a small natural-number export and a permitted axiom. When
propext was forbidden the latter was rejected. The library export
has 79,091 declarations including 1,253 constructors and 1,146
recursors. Omitting those gives 76,692, the count reported by both
Con checkers. Excluding the three axioms as well gives 76,689,
matching lean4lean. These are count reconciliations. The 4,229
audited theorem names are checked individually in the export.
Both attempts used local warm caches and sampling. The accepted
run confers no hosted verdict or device validation.

## AI use

Codex assisted with the implementation, checks and drafting. Each referee
used a fresh context from the same model family. The accounts above are
the lead's own dispositions. There was no independent human review here.
