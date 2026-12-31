<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Route for SPARSE and the SPARSE-READ successor

The frozen statements are in `OscInt/Statements/SparseSeries.lean` and
`OscInt/Statements/SparseReading.lean`. The record in `review/2026-12-31-SREAD-pre-proof-answers.md`
is covered by `stamps/20261231T092611Z-6ec34b04cb7b`. The earlier answers are covered by
`stamps/20261231T082605Z-b743353cd9e2`. The new compatibility theorem will project from the
stronger successor. The four interfaces of `Blueprint/SparseSeries.lean` correspond to
four separate modules. Their assembly is in `OscInt/Front/SparseSeriesAssembly.lean`.
The following names were checked against the pinned toolchain. See `MathlibNames.lean`.

## S1. Zero window and two factorial tails

Use $a_j=x^{N+1+j}/(N+1+j)!$ and $q=x/(N+2)$. The strict hypothesis on x gives
$0\le q<1$ by `div_lt_one`. From `Nat.factorial_succ`, `Nat.cast_mul`, `pow_succ` and
`div_mul_div_comm` obtain $a_{j+1}=a_j x/(N+2+j)$, with no division by x.
Use `div_le_div_of_nonneg_left` and induction to obtain $a_j\le a_0 q^j$.
Both the first omitted term and $x=0$ matter.

For a natural sequence with norm bounded by $a_j$, use `summable_geometric_of_lt_one`,
`Summable.mul_left`, `Summable.of_norm_bounded` (completeness of the complex numbers),
`norm_tsum_le_tsum_norm`, `Summable.norm` and `Summable.tsum_le_tsum`.
Use `tsum_mul_left` and `tsum_geometric_of_lt_one` to obtain $a_0/(1-q)$.
Apply this estimate to both natural sequences after their zero prefixes. The maps
$n\mapsto n$ and $n\mapsto -(n+1)$ have prefix lengths $N+1$ and $N$, respectively.
Use `Int.natAbs_neg` and `Int.natAbs_natCast` for the first omitted order on each
side, `summable_nat_add_iff`, `Summable.sum_add_tsum_nat_add` and `Finset.sum_eq_zero`
for the prefixes. Combine with `Summable.of_nat_of_neg_add_one`,
`tsum_of_nat_of_neg_add_one` and `norm_add_le`. Each integer occurs exactly once.

## S2. Error per retained row

A simultaneous induction on a finite subset of the row indices gives an exact product
of norm at most one and an error at most $(1+ε)^k-1$ for k factors. With new factors
A and B and old products X and Y write $AX-BY=(A-B)X+B(X-Y)$.
Use `norm_le_insert'` and `norm_sub_rev` to bound the norm of B by $1+ε$.
Then `norm_mul`, `norm_add_le` and `mul_le_mul` give
$ε+(1+ε)((1+ε)^k-1)=(1+ε)^{k+1}-1$. The empty product starts with zero error.
Use `Finset.induction_on`, `Finset.prod_insert`, `Finset.card_insert_of_notMem`,
`Finset.card_univ` and `Fintype.card_fin`.

The assembly subtracts the exact retained rows, extended by zero, from f. The remainder
vanishes throughout the window by the gap hypothesis and agrees with f outside by the
retained-set restriction. Apply S1 to it. Use `hasSum_sum_of_ne_finset_zero` and
`Summable.tsum_add` to put the finite rows back. Use `Finset.sum_sub_distrib`,
`norm_sum_le_of_le`, `Finset.sum_const` and `nsmul_eq_mul` on S2 with $ε=3/g$.
No assumption about the convergence of f or the magnitude of approximate products enters.

## S3. Geometry before rounding

From `Complex.abs_re_le_norm` and `Complex.abs_im_le_norm`, intersect the coordinate
error intervals with [−1,1] using `abs_le`, `max_le` and `le_min`. For each coordinate
value v and centre a use `abs_abs_sub_abs_le` and `abs_nonneg` to get
$\max(0,|a|-r)\le|v|\le|a|+r$. Square only nonnegative quantities by `sq_le_sq₀`.
Combine both squares using `sq_abs`, `Complex.sq_norm`, `Complex.normSq_apply` and
`pow_two`. Bound the sum above also by one using the unit hypothesis.

## S4. Decode, then report the exact midpoint

Take an arbitrary covered real range and a value in it. Transitivity gives inclusion
in the decoded endpoints. Cast the integer width bound with `Int.cast_le` and
`Int.cast_sub`. Rewrite the scale using `Nat.cast_pow` and `pow_add` to get
$10^p\cdot10000$. This is positive for every natural p, including zero.
Use `div_sub_div_same` or `sub_div` and `div_le_iff₀` to compare the widths.
The two inclusive inequalities give both sides of the error bar by `abs_le` and
linear arithmetic after factoring out the common denominator. No integer division is used.

## Assembly and numerical controls

Apply S4 once per S3 range. Project the first component of each reading to recover BOX.
For ENTRY, `OscInt.API.hopEntry` supplies existence, uniqueness, the two coordinate errors
and the upper norm estimate for every solution. Its `min` bound gives the unit hypothesis
via `min_le_left`. Apply BOX. This path allows checking a single output without the
factorization and recurrence hypotheses required to apply TAIL to a solver.

Run `python3 -IB docs/replay/plants/2026-12-31-SPARSE-interfaces/interfaces.py.txt` for
exact finite controls. The stored output covers 2,600 factorial prefixes including ratios near
one, 1,900 products with 111 nonzero equalities, 4,964 geometry cases including 1,824 centres
outside the disk and 1,350 signed readings. The recorded run used the identical file at a
temporary path. Prefix comparisons cannot test summability. The earlier controls of signed
time and clipping are in the SPARSE and SREAD plant directories.

## Revision after the route referee

Use `OscInt.FiniteRangeConeAux.exp_tail_term_le` from
`OscInt/Front/FiniteRangeConeExpMajorant.lean` directly for the S1 majorant. It requires
only $0\le x$ and is already indexed by $j+(N+1)$, the order produced by the shift
on the positive side. The existing result uses `Nat.factorial_mul_pow_le_factorial` and
does not divide by x. The strict ratio test still belongs to S1. This replaces the
separate induction proposed above.

Use asymmetric inputs to exercise the negative starting index and strictly interior
covered ranges to exercise both transitivity steps in S4. The supplementary controls
and their negative cases are recorded in `review/2026-12-31-SPARSE-route-answers.md`.
