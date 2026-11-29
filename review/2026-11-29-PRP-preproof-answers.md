<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch PRP: answers to the blind pre-proof reviews (2026-11-29, session 18)

Written by the lead, in the lead's words (lessons 46). Two referees from fresh contexts, both of the lead's model
family, reviewed the frozen statements of batch PRP (`OscInt/Statements/FiniteRangePropagation.lean`, SHA-256
482be4be…a157; stamp `stamps/20261129T112906Z-0ccafd7f37d8`) on a read-only snapshot of the freeze commit ac90b58, made
by `git archive` with a SHA-256 manifest of its 4060 files; each verified files of its choice against the manifest.
Referee A (fidelity; brief a122ce91…0cee) 11:35:37Z–12:16:19Z; referee B (truth and counterexamples; brief
582e88e4…26ab) 11:35:36Z–11:44:21Z (their own records). Neither wrote a proof. The tree was frozen while they ran
(nothing was committed between 11:35Z and their end).

**Outcome: PROP-P, PROP-S, PROP-U, PROP-R and HOP-E FAITHFUL (A) and TRUE (B); no BLOCKER, no MAJOR; one MINOR
(owed plants), eight NIT.**

Evidence the referees produced, in brief. A: Lean probes of the definitions (`GaussianInt.toComplex` sends i to
`Complex.I`; `(⟨0, −3⟩)^2 = ⟨−9, 0⟩`; `#eval` of `gaussTaylorNum`, `gaussWalk` and `hopReach` on a Hermitian d = 1 model
with an on-site term at t = −3/5, N = 3; S = ∅ and a = 0 give `A_3 = (bD)^3 3!`), an independent exact check of PROP-R
at 7 sites, and 340 checks of the six HOP-E inequalities against an order-60 reference (0 violations, largest ratio
0.283). B: 400 exact random checks of PROP-R (d = 0 to 3, non-symmetric S, S = ∅, wrong values of h and c off S, a in
{0, ±1, 2, −3, 5, −7}, b not in lowest terms, D not the least common denominator), the support claim of PROP-S in every
case; PROP-P, PROP-S and HOP-E on 178 cases and PROP-U on 150 cases in rigorous ball arithmetic (python-flint 0.9.0,
tail bound below 2^−150; the smallest slacks are equality cases within the ball width); PROP-U for f = δ₀ on ℤ by an
independent Fourier computation on 300 cases; a Lean `#eval` of the recurrence on a non-symmetric S agreeing with its
Python values. B also confirmed the docs' counterexample for the Hermitian hypothesis (d = 0, h(0) = −i).

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| F1 (A) | MINOR | No plant mutates the shared definitions `hopTaylor`, `hopRadius`, `siteDelta`, and `gaussMass` has only a weakening plant; a mutation that makes the radius or M' smaller (e.g. the exponent N + 1 ↦ N in `hopRadius`, or `\|Re\| + \|Im\|` ↦ `\|Re\|` in `gaussMass`) is not shown to be caught. | Accepted. Owed plants, generated with the post-proof reviews as for batch FRG: `hopRadius` exponent, `hopTaylor` (the factorial, `(it)^k` ↦ `(−it)^k`), `siteDelta` (x = y ↦ x = 0), `gaussMass` (`\|Re\| + \|Im\|` ↦ `\|Re\|`). |
| F2 (A) | NIT | A few elementary steps between HOP-E and the numbers of a `hop-entry` checker stay on the checker's side (outward widening L ≤ \|P\| ≤ U and monotonicity of the squares; `max(0, ·)`; parsing the hop list into S, h, c, D and t into a, b); the contract's phrase "with L and U replaced by \|P\|, which only widens them" reads backwards. | Accepted: the contract's sentence is corrected in revision 2 of section 8 (it is using L and U in place of \|P\| that widens); the steps are checker correctness, rung L1/L2, as the contract says (ASSUMED(L4)). |
| F3 (A) | NIT | HOP-E restates `∃! u` inside `∀ N x`; PROP-S's support conjunct needs neither the Hermitian hypothesis nor u. | Noted (the prose says the second); frozen text unchanged. |
| F4 (A) | NIT | Prose "integer D > 0", Lean `D : ℕ` with `0 < D` (and b likewise). | Noted; equivalent. |
| F5 (A), B-2 | NIT | PROP-U fixes one S; two hoppings with different supports are covered by the union with zero coefficients (still symmetric). | Accepted; clarification PRP-a in `docs/statements.md`. |
| B-1 | NIT | "No commutation assumed" (prose item 1, the PROP-U docstring) is empty: on ℤ^d any two scalar translation-invariant hoppings commute (both are convolutions). | Accepted; clarification PRP-a. The route does not use commutation; the remark only says so. |
| B-3 | NIT | PROP-S forces m ≥ 0 because y ∈ R_N(y); that is what makes the bound true off R_N. | Accepted; it is the step the route uses (the route document of this batch, written after the stamp of these answers: the assembly of PROP-S). |
| B-4 | NIT | The equality cases (t = 0, d = 0, S = ∅, h = g with t = s) make several inequalities tight; all are stated with ≤. | Noted. |

Process note: from 11:43:55Z the session lock was held by the measurement of REP-B (a scratch replay of the per-module
step on the real workload), so referee A's second Lean probe waited about 40 minutes and was abandoned by A; no verdict
depended on it. The referees' Lean probes were read-only (`#check`, `#print`, `#eval` of definitions).
