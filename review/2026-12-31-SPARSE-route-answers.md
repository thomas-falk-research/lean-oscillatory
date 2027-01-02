<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# SPARSE route review, 2026-12-31

A fresh-context route referee reviewed `4c7fc5c62e940f6ec9ef51a0b15eb14b146f83de`.
The lead sampled the frozen tree at 09:32:37 and 09:34:23 UTC. The referee recorded
09:32:50 to 09:33:50 UTC, 60 seconds. The assembly had compiled against the interfaces
and both roots before the review. The reviewer saw no part proofs. Work on the parts
during the review stayed outside the checkout. AI use included a separate context in
the same model family. The review used source inspection and exact numerical controls
with CPython 3.12.14, including reproduction of the interface counts.

The referee accepted the route with no major finding. BOX follows by projection and
ENTRY preserves the time sign and all solution quantifiers. TAIL assumes its term
representation and factor tolerances. Three observations led to changes.

* **Reuse.** The earlier cone majorant already bounds a single omitted term with the
  correct order of the summands in the index. Use it directly, keeping convergence and
  the two-sided reindexing separate.
* **Minor, S1.** Doubling one prefix does not test the negative index map. The referee
  found 225 of 400 finite tests distinguished a negative start one term too late.
  The lead added 288 asymmetric finite sums whose first negative term is nonzero.
  All 288 detect the shifted start.
* **Minor, S4.** The first tests passed through the decoded endpoints directly. The
  referee found 60 cases in 400 that excluded an integer midpoint rounded down.
  The lead added 450 strictly interior range cases. All meet the true bound and
  60 miss the altered midpoint bound.

The supplementary script and its output are under
`docs/replay/plants/2026-12-31-SPARSE-route/`. Use
`python3 -IB docs/replay/plants/2026-12-31-SPARSE-route/edge.py.txt` from the root.
The recorded command ran the same bytes in a scratch directory. These finite checks
cannot validate convergence or all possible roundings.
