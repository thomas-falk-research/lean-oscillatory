<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# SPARSE-READ blind pre-proof answers

## Evidence and order

Two fresh-context referees reviewed `ad924f5595ff7a12ef92757a8ec2873ce5213b45` on 2026-12-31.
The freeze `stamps/20261231T082605Z-b743353cd9e2` includes the successor, the first answers
and the original statements. Neither reviewer was given earlier findings or any proof. The
tree remained fixed until both had ended. Only the paper argument, conditional sanity layer,
controls and prior OSCINT results predate the reviews. No Lean solution of any of the four
statements had been written.

| Role | Launch sample UTC | Start UTC | End UTC | Elapsed | Completion sample UTC |
|---|---|---|---|---|---|
| A, fidelity | 08:59:03 | 08:59:20 | 09:00:42 | 82 s | 09:00:55 |
| B, adverse cases | 08:59:16 | 08:59:30 | 09:01:15 | 105 s | 09:01:36 |

The two outer columns of times are the lead's checkout and time records. The inner times and
elapsed durations are from the referees. A's run times come from its clock report only.
AI use included separate contexts in the same model family. This was no human review.
Both reviewers inspected the recorded diagnostics without running Lean. Their independent
numerical checks used CPython 3.12.14.

## Disposition

Both found the specification faithful, with no blocker or major issue. The named unit and
coordinate conditions have the intended meaning. The inclusions retain the observable order,
scale, sign and widths. The midpoint is a rational point even for odd widths. The new controls
exercise the previously missed clipping branches and the coherent two-order error. The BOX
compatibility goal keeps exactly the interval projections of READ.

A checked the original counterexamples and reported 18,240 grid cases at precisions 1, 2
and 18. B evaluated 361,833 accepted instances across the full precision range, including
repetition, with 1,085,499 readings. The lead reproduced the latter output byte for byte.
No universal claim rests on either count. B included 468,549 odd tick widths, 389,997
maximal widths and 113,877 centres outside the unit disk. The unit constraint is on the
amplitude.

## Minor findings and answers

* **A and B, probability.** The magnitude of the real component in the upper bound could
  be lost without changing the existing fit classifications. Dropping either zero clamp
  below could also escape. Accepted. For (−0.3001,0.4001), a proposed upper 250021 at
  scale one million falls below the exact 250140.02 ticks. At (0,0.499) the value 249001
  ticks falls below an altered lower endpoint 249002. Interchanging coordinates exposes
  the other clamp. Both original lower checks use zero when the coordinate interval crosses
  zero.
* **B, midpoint.** A right-endpoint estimate happens to work on both unconditional positive
  readings in the first READ layer. Accepted. At −0.200001 in [−0.200001,−0.2], that estimate
  misses by a full tick against a half-tick allowance.

The supplementary run at `docs/replay/plants/2026-12-31-SREAD-supplement/` is after the
successor freeze. Reproduce it from the root with
`python3 -IB docs/replay/plants/2026-12-31-SREAD-supplement/supplement.py.txt` once the
statement module is built. The identical script ran from a temporary path. Four compiled
witnesses distinguish the frozen predicates from altered copies on these data. Each has
only the permitted axiom dependencies. These are additional tests of definitions. No
statement, prior record or proof obligation changed.
