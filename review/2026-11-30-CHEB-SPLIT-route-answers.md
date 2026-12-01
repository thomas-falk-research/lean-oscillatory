<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batches CHEB and SPLIT: answers to the route referee (2026-11-30, session 20)

Written by the lead, in the lead's words (lessons 46). One referee from a fresh context, of the lead's model family
(brief 30ef6ba8…329e), reviewed the proof routes of batches CHEB and SPLIT on the commit 5fe2c0d (`docs/proof-CHEB.md`,
`docs/proof-SPLIT.md`, the blueprints `Blueprint/ChebPropagation.lean` and `Blueprint/SplitTaylor.lean`, the compiled
assemblies, the frozen statements and the definitions and proved FRG/PRP parts they cite, and the batches' prose in
`docs/statements.md`), reading files with `git show 5fe2c0d:<path>` only, from 16:42:33Z to 16:57:52Z (its record). It
read nothing under `review/` or `docs/progress/`, wrote nothing in the repository, and ran read-only Lean probes and
exact or 50-to-150-digit checks in its own directory; the lead checksummed its files after it ended (10 files, list
SHA-256 13dea980…bedc, its virtual environment excluded). It wrote scratch Lean lemmas to test doubts
(`RouteLemmas.lean`: S2's fact (a); the norm hypothesis at every power and every real time; the sharp scalar remainder
from FRG-T at `d = 0`), none of them a part or a frozen statement.

While it ran, proof agents drafted parts in their own scratch directories (lessons 42): S1 and S4, S2 and S3, X1 and
C2, C1, N1 to N3 had finished before its report, and P1, E1, R1, M1 were in progress; none was in the repository. The
referee was not told of them and did not read them.

**Outcome: all fourteen parts and both assemblies SOUND; no FATAL, no MAJOR; four MINOR and four NIT.** Its checks:
the names the routes cite exist at the pin with the assumed signatures (and `Complex.exp_bound` and
`taylor_mean_remainder_bound` lose a constant, so P1 needs FRG-T); verbatim copies of both assemblies compile with the
three standard axioms; C1's expansion and exchange against `chebCoeff` exactly (sympy, `j ≤ 15`, symbolic `a` for
`M ≤ 12`), C2, the Pell identity for `n ≤ 40` (also at `n = 0` with Mathlib's `U_{−1} = 0`), R1's doubling identities,
`c_n(0, M) = [n = 0]`; CHEB-R with R1's support lemma, CHEB-X with X1's scale, SPLIT-T, exactly in `d = 1, 2`; S2's and
S3's bounds (worst ratios 0.99786 and 0.99794, negative times included), CHEB-E through the E1 chain (0.793; the
opposite gauge sign fails in 228 cases), E1's key identity exactly, and P1's sharp scalar bound at 150 digits (a first
run at 50 digits reported a violation at the `10⁻⁵¹` floor of its own arithmetic; re-run, none).

| # | Finding (lead's words) | Severity | Answer |
|---|---|---|---|
| SP-1 | S2's negative times "exactly as F-taylor does (its parts m1, m2)": the reflected curve solves the equation for `−h`, not `h`, so a `t ≥ 0` induction stated for solutions of `h` cannot be applied to it as such; F-taylor's remainder lemma carries a mass bound; and `FiniteRangeTaylor.lean` has no parts named m1, m2 (the labels are the post-proof review's). The stated hypothesis suffices through a generic-curve formulation. | MINOR | Agreed. The route's sentence is corrected (`docs/proof-SPLIT.md`, S2, "revised after the route referee"). The S2 proof, drafted before this report, already does what the finding asks in a different form: a generic comparison lemma reflects the real-variable function once, so S2 holds for every real `t` with only the stated hypothesis and no mass bound. |
| SP-2 | S3 needs only a scalar reflection, since the induction already bounds `G_{m−1}` at every real time. | NIT | Agreed; the S3 proof uses the same comparison lemma. Route sentence corrected. |
| CH-1 | E1 uses "the operator `A′` of N1", but N1 exports only some `B` with the `chebStep` coordinates; `(R : ℂ) • B` has norm bound `R`, not the `hopMass d S′ h` that F-taylor needs. E1 must take `A′` from F-op on `S′` and prove `A′ = (R : ℂ) • B` from the coordinates (and `h = 0` on `S′` when `R = 0`). | MINOR | Agreed; route corrected (E1). Sent to the P1/E1/R1/M1 proof agent while it ran (16:58Z). No proposition changes. |
| CH-2 | R1 uses the symmetry of `T_m(𝒮)` "as in N3", but no proposition supplies it; R1 must prove it itself, or a shared part N0 should. | MINOR | Agreed; the lead keeps the split and accepts the duplicate lemma inside R1 (route corrected; sent to the agent). A shared part would change two propositions and the assembly after N3 was already proved. |
| CH-3 | C1's regrouping and exchange of sums is the longest algebra of the batch and the route gives it one sentence; a recipe (split, reflect, reindex, `sum_Ico_Ico_comm`). | MINOR | Agreed as a risk. C1 was proved before the report (by `Finset.sum_fiberwise_of_maps_to` over the fibres of `k ↦ \|j − 2k\|` and `Finset.sum_comm'`); the risk did not materialise. |
| CH-4 | `expSol` is not in the FRG sanity layer but in `OscInt/Front/FiniteRangePropagationSanity.lean`; FRG-E is not needed, since FRG-T holds for every solution: apply it to a locally proved solution `t ↦ e^{it} • δ₀`. | NIT | Agreed (the lead had found the wrong location too and told the agent before the report). Route corrected; the agent was told to prefer the local solution, which avoids importing a sanity module into a proof. |
| CH-5 | Duplicated small lemmas: `chebScale = R′/D` (X1, M1) and the Hermitian property on `S.filter (· ≠ 0)` (N1, E1). | NIT | Accepted as duplicates (a few lines each, with part prefixes). |
| CH-6 | E1 does the most work in one part; it could split into the gauge and the bound. | NIT | Noted; left to the agent (told). |

## What this review does and does not establish

It establishes, at the level of one fresh reading with exact and high-precision checks, that the routes are sound and
that parts proving exactly their propositions close the ten statements through the compiled assemblies. It does not
prove anything; the parts are proved by the proof agents and checked by the guard, the axiom audit, a full isolated
replay and post-proof reviews. The referee is an instance of the lead's model family, not a human or another family.
