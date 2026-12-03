<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch CONE: answers to the route referee (session 21, 2026-12-02)

Written by the lead, in the lead's words (rule 19, lessons 46); the referee's report and brief are not reproduced and
are kept outside the tree. Subject: the route `docs/proof-CONE.md`, the blueprint `Blueprint/FiniteRangeCone.lean`
(parts K1 `ConjugationFacts`, K2 `DefectFacts`, K3 `GrowthFacts`, K4 `ExpMajorantFacts`) and the compiled assembly
`OscInt/Front/FiniteRangeConeAssembly.lean`, as written by an agent in a worktree at its commit e1d2670 (not yet in
this branch when this record was written; it enters with the proofs). The frozen statements are those of stamp
`stamps/20261202T165633Z-21affbe4ee5e`, their pre-proof answers those of stamp
`stamps/20261202T180034Z-4ba28023dd56`.

## Provenance

- The route follows the lead's outline (conjugated hopping `h_w(z) = h(z) w_q(z)`; identification of `w·u` with the
  FRG-E solution for `h_w`; growth of `‖v‖²` through the anti-Hermitian part; real analysis for CONE-X). The agent
  made four changes, which the lead accepts: the identification needs no part (the coordinate series of batch LS and
  the exponential form, uniqueness and powers of batch FRG give it for every hopping, compiled in the assembly); K1
  needs no finite support; the energy step is split into K2 (algebra on shifts) and K3 (growth for any bounded
  operator with a bound on its quadratic-form defect); the rate comparison and the weight's multiplicativity are
  reused from the sanity layer.
- The referee is a fresh-context agent of the lead's model family; launched 2026-12-02T18:52:21Z (the `date` call
  after the launch) on e1d2670, read-only; run time 447.8 s, 19 tool calls (task record). It ran no Lean (the build
  tree belonged to another agent) and wrote exact-rational Python checks in scratch. It was told not to prove the
  parts.
- No proof of K1 to K4 existed when it ran: it found the four names only as definitions and as hypotheses of the
  assembly, and the statement, challenge and comparator files and the sanity layer byte for byte those of the
  answers' stamp manifest.

## Verdict

No BLOCKER and no MAJOR. Each part is true as far as tested, with every planted variant caught:

| Part | What was run | Plants caught |
|---|---|---|
| K1 | 384 exact instances, `d = 0` to `3`, empty and non-symmetric `S`, `k ≤ 3`, data that are not finitely supported | weight centred wrongly; `h·w⁻¹`; `h·w²`; wrong side; the other hop convention |
| K2 | 258 cases; the defect identity exact; the bound attained to ratio 1.00000 on plane waves | `g(z) + conj g(−z)`; `conj g(z)`; `g(z) − g(−z)`; half the sum; unsquared norm |
| K3 | 572 matrix cases with a rigorous Taylor tail, both signs of `t`, `β = 0`; the bound attained to 1.000000000 | `exp(\|t\|β)`; no absolute value on `t`; hypothesis `4β`; unsquared datum; generator without `i`; the opposite defect |
| K4 | 216 points against an independent upper bound of `exp`, including the edge of the hypothesis | `n + 3`; `(n + 2)!`; no tail; wrong tail power; power `2j`; misparsed division |

Constants: `Σ_z |h_w(z) − conj h_w(−z)| = 2 B_q` termwise on 455 offsets; on the chain `h(±1) = 1`, `q = 100`,
`t = ±1/50` the weighted norm is at least 11.298, between `e^{|t| B_q} ≤ 7.388` and `e^{2|t| B_q} ≤ 54.58`. The
assembly's three helper lemmas use proved theorems only, none with a Hermitian hypothesis; the identification holds
for every time, site and solution. The Mathlib signatures the route cites match their uses.

## Findings and answers

| # | Severity | Finding, in the lead's words | Answer |
|---|---|---|---|
| 1 | MINOR | The author's numeric line for K3 tests K2 followed by K3 on hoppings, counts vacuous passes, has one control and no tightness figure. | Accepted. The interface program is revised (general matrices with an exact or certified `β`, no vacuous case counted, four more controls, largest ratio printed); its second run is a new result file, and the first stays as a record. The referee's own K3 checks stand in the meantime. |
| 2 | MINOR | The author's bound line for K2 has no negative control and no near-extremal vector; a case count is hard-coded. | Accepted; revised with a failing control on plane waves and counted cases. |
| 3 | MINOR | The author's line for K4 compares the majorant with a partial sum of `exp`, a lower bound. | Accepted; revised to a certified upper bound of `exp`. The PASS of the first run is not relied on for K4. |
| 4 | MINOR | The referee did not compile anything. | The lead's `make quick` and the acceptance replay do; nothing is claimed from the referee about compilation. |
| 5 | NIT | For `β < 0` the hypothesis of K3 is unsatisfiable (every `ℓ²(ℤ^d)` has a nonzero vector); the route's wording "forces `u = 0`" is imprecise. | Corrected in the route's revision section. |
| 6 | NIT | K1 assumes `q_j > 0` where nonzero would do. | Kept: a stronger hypothesis makes the part weaker, and the assembly has it. |
| 7 | NIT | `docs/statements.md` changed after the freeze. | Yes: the dated clarifications after the pre-proof review; no Lean byte changed. |

## Outcome

The parts stand as stated. Proofs of K1 to K4 and the five final theorems were started after this review
(2026-12-02T19:00Z), in the same worktree, under an instruction never to restate a part.
