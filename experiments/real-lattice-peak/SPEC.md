# Question and acceptance tests

12 December 2026 · Research experiment outside the frozen Lean statements.

For the exact normalization in [T0E′](../../OscInt/Statements/LatticeCubeRoot.lean), determine
the best constant for all positive real times and all real frequencies. The earlier B3 search
reported a value near 5.04957853 at (5.795076136, 4.403053993). Treat it as a lower-bound
candidate. Test for larger values, ties, boundary maxima and a different integer optimum.

1. Bound the unbounded complement analytically with strict slack, including the turning point.
2. Enclose the maximum and both coordinates to at least 30 decimal places. Prove uniqueness up
   to reflection or report unresolved boxes. Require coverage between samples. No floating-point
   decisions in the primary checker. Use explicit error budgets.
3. Recheck by a distinct numerical method, including the fractional-order endpoint correction,
   the local derivatives, the compact search, integer modes and the thresholds. Attempt to break
   the checker with incorrect data and near-degenerate inputs.
4. Measure the cost of computing complex amplitudes for a fractional-frequency sweep. Require
   agreement and comparable accuracy for every timing comparison. Include setup and report
   the fastest competing method tested. Separate mathematical bounds from measured timings.

This is a computer-assisted argument for review. A library theorem would require separate
statement review, proof and replay. No priority claim follows from a literature search.
