<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->


# Proof route for ORD

The [statement freeze](../stamps/20270101T030558Z-fea92d219d9c/manifest.txt)
and [answered blind reviews](../review/2027-01-01-ORD-pre-proof-answers.md)
precede proof work. The answers are covered by
`stamps/20270101T035657Z-a1a517a839a6`. The
[interfaces](../Blueprint/SparseOrders.lean) and
[assembly](../OscInt/Front/SparseOrdersAssembly.lean) come before the parts.
See [the specification](statements.md#batch-ord-signed-order-certificates-factor-evaluation-and-periodic-comparisons)
for the notation. The referenced Mathlib signatures were checked at the project
pin in `MathlibNames.lean`. Existing OSCINT facts are imported from their modules.

## O1 and O2. From a signed inverse to a canonical list

For O1 expand the displacement and key in the numerator of the candidate.
Use `Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_comm` and
`Finset.sum_congr` to collect the coefficient of each component of the
tuple. The inverse identity leaves just D times the desired component
(`Finset.sum_ite_eq`). Use `Int.mul_ediv_cancel_left` with the nonzero
scale, including negative D. Acceptance follows by substitution into the
two original equations. Conversely read both equations from the Boolean
test. No quotient argument applies to rejected proposals.

For O2 put the integer k at natural position k+N. Use `List.mem_range`,
`List.mem_map`, `List.mem_filter` and integer arithmetic for membership.
Transport `List.pairwise_lt_range` through the shift and filter using
`List.pairwise_map`, `List.Pairwise.imp` and `List.Pairwise.filter`.
Strict order gives `List.Pairwise.nodup`. Membership of a tuple uses O1
in both directions. In `List.Pairwise.imp_of_mem`, replace the keys of
the two proposals by the actual accepted integers. INDEX now combines O1 and O2.

## O3 and O4. Sum transport and truncation

O3 uses `hasSum_iff_hasSum_of_ne_zero_bij` with the signed sum as f and the
tuple sum as g. Send each point of the support of g to its key. Nonzero
implies feasibility, so O1 recovers the original point. This gives injectivity
and equality of summands. A nonzero signed term forces acceptance. Its candidate
is feasible with the same key and the same nonzero product. Thus the map covers
the support of f even when some feasible products vanish. No appeal to a
default value for a divergent series is needed.

O4 applies O2 to turn `List.mem_toFinset` into a bound and an acceptance
test. On accepted keys, O1 supplies feasibility and the key equality.
Gaps give zero. On either exterior side split off the small factor with
`norm_prod` and `Finset.mul_prod_erase`. Bound the remaining product by
one with `Finset.prod_le_one₀` and nonnegativity. The assembly uses `OscInt.API.sparseTail`,
O3 and `HasSum.tsum_eq`. O2 justifies `List.sum_toFinset` and
`List.toFinset_card_of_nodup` for the actual list, with `List.map_map`
and `List.length_map` for its image. No injectivity away from accepted
keys is assumed.

## O5 and O6. Direction and accuracy

For O5 expand the two factorial successors with `Nat.factorial_succ`
and the powers with `pow_succ`. Positivity of all factorials and both
successor denominators permits field arithmetic. Induct from the constant
term. Bound the norm by q^j/j! using `abs_neg_one_pow` and the second
factorial being at least one. Apply `Summable.of_norm_bounded` to
`OscInt.FiniteRangeConeAux.hasSum_pow_div_factorial_exp`.

For O6 apply `alternating_series_error_bound` at **zero** to the sequence
of absolute terms shifted by K. It is summable by O5, `Summable.abs` and
`summable_nat_add_iff`. Use `antitone_nat_of_succ_le` with the recurrence
and the ratio hypothesis extended to larger indices, allowing equality.
Pull the fixed initial sign through the sum by `pow_add` and
`tsum_mul_left`. Split the full series at K with
`Summable.sum_add_tsum_nat_add`. The complex multiplier is common to
both terms (`norm_mul`, `Complex.norm_real`, `Complex.ofReal_sub`).
No division by it is needed, even at zero. The assembly adds one tick
for omission and two for the coordinates by
`Complex.norm_le_abs_re_add_abs_im` and `norm_sub_le_norm_sub_add_norm_sub`.

## O7 and O8. Periodic lift

For O7 induct on the walk length with the detector allowed to vary and
the separation condition stated at that length. At degree zero an image
inside the strict window equals the source axis by axis, by
`Int.eq_zero_of_dvd_of_natAbs_lt_natAbs`. For a last hop z use
`Int.natAbs_sub_le` on (x−y)−z and `Nat.succ_mul` to pay for the shift.
Apply `Function.iterate_succ_apply'` and `Finset.sum_congr`. Monotonicity
gives every shorter length. No reduction modulo a period discards a hop.

For O8 the periodic impulse has pointwise norm at most one. Iteration
is bounded by the corresponding power of the mass, uniformly over all
sites, by `norm_sum_le`, `Finset.sum_le_sum`, `norm_mul` and
`Finset.sum_mul`. Thus terms have the factorial majorant by
`norm_div`, `norm_pow`, `Complex.norm_natCast` and `Complex.norm_I`.
Use `OscInt.SparseSeriesAux.oneSide` starting at N+1, then
`summable_nat_add_iff` and `Summable.sum_add_tsum_nat_add`.
The assembly invokes `OscInt.API.finiteRangeExistsUnique` for the infinite
problem, uses `OscInt.FiniteRangePropagationAux.P1.deltaFacts` in
`OscInt.API.finiteRangeTaylor` and identifies the two polynomials with
O7. The triangle inequality adds the radii. No infinite-lattice norm
is assigned to the periodic lift.

## Interface controls before the parts

Run `python3 -I docs/replay/2027-01-01-ORD-route.py.txt` with assertions.
CPython 3.12.14 checked 187 fibers, 88 windows, 88 transfer assertions on 11 inputs, 88
truncation estimates with three perturbed factors, 7,200 recurrence terms,
983 alternating estimates (12 ratio equalities), 319 walk equalities
and 315 finite periodic tails. The last two compare direct signed paths
and cyclic updates, with exact rational arithmetic. The sum checks use
finite support and the tail comparisons stop at explicit finite cutoffs.
Only the proofs can justify the limiting claims.

## Revision after the route referee

The [answers](../review/2027-01-01-ORD-route-answers.md) record both minor
findings. O4 now uses `Finset.prod_le_one₀` because real multiplication
requires a sign check. The initial transfer assertions had only two distinct
totals. Run `python3 -I docs/replay/2027-01-01-ORD-transfer.py.txt` to
check every fiber against an independent search, including all ten accepted
endpoints, and compare 88 distinct finite source maps with 88 distinct sums.
The additional run used CPython 3.12.14.

The scan elaborates with a list coercion from naturals to integers.
`List.map_eq_flatMap` and `List.map_map` expose the single shift of
the natural range. This is relevant to reduction of the literal lists.
