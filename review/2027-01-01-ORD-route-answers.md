<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->


# ORD route review answers, 2027-01-01

A fresh route referee read `5261b7eb3cc144fb4181f6f7c875748bff3f78eb`,
including the [assembly](../OscInt/Front/SparseOrdersAssembly.lean) before
integration of any part. The lead's launch and completion samples on that
unchanged checkout were 04:02:19 and 04:05:06 UTC. The referee measured
04:02:33 to 04:04:30 UTC, 117 seconds. Proof drafts during the review
stayed outside the repository. The referee ran CPython 3.12.14 with
assertions and the standard library, without running Lean.

The route was judged viable. Neither the eight interfaces nor their assembly
attracted a blocker or major finding. Separate finite tests included 2,249
fibers, 173 sum transfers, 1,038 windows, 2,275 recurrence steps, 557 complex
remainder and rounding cases, 230 walk comparisons and 404 periodic tails.
These counts are the referee's and give no convergence guarantee.

Two minor findings were accepted.

* The product bound in O4 needs monotonicity of multiplication only by
  nonnegative elements. The original lemma required it for every real.
  Use `Finset.prod_le_one₀` with norm nonnegativity. The lead also encountered
  the type mismatch in the draft. The new name is checked in `MathlibNames.lean`.
* The initial controls counted 88 transfer assertions but used 11 input
  pairs with only two totals. Testing the equation on the proposal also
  missed a direct comparison with every reference fiber. An [additional
  check](../docs/replay/2027-01-01-ORD-transfer.py.txt) compares all 187
  fibers and tests 88 distinct functions using both coordinates, with
  distinct totals. The original control remains available.

## AI use

Codex assisted with the route, proof drafts and independent fresh-context
review. Both contexts are from the same model family. This record gives
the lead's account of the findings and their resolution.
