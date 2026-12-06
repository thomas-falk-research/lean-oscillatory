<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch USIM: answers to the route referee (session 23, 2026-12-05)

Written by the lead, in the lead's words (rule 19, lessons 46). The referee's report and brief are not reproduced here
and are kept outside the tree. Subject: the route `docs/proof-USIM.md` and the blueprint `Blueprint/UserSim.lean`
(parts U1 `UsimDataFacts`, U2 `UsimNumeratorFacts`, U3 `UsimMassFacts`, U4 `UsimArithmeticFacts`), together with the
compiled assembly `OscInt/Front/UserSimAssembly.lean`, at commit a44af1b. The frozen statement is that of stamp
`stamps/20261205T170834Z-299b747f7623`, and its pre-proof answers are those of stamp
`stamps/20261205T175339Z-195a9dc214b1`.

## Provenance

- The route, blueprint and assembly are the lead's.
- The referee is a fresh-context agent of the lead's model family. It worked read-only in a detached clone of a44af1b
  outside the tree. It was launched after 18:14:33Z (the clone's creation), and its own clock readings run from
  18:14:40Z to 18:17:54Z. Task record: 269.1 s, 14 tool calls. It ran no Lean and was told not to prove the parts. It
  wrote one exact-rational Python check in its own scratch directory. Its file write of the report was refused, so the
  report reached the lead as its final message only; the lead kept a summary outside the tree. The clone was clean at
  the end.
- While it ran, the main checkout was not changed, and a push gate ran on it read-only. As rule 1 allows, the lead
  drafted the parts in scratch while the referee ran (section "Proof drafts" below); nothing of them entered the tree
  before these answers.

## Verdict

Route accepted. Neither a BLOCKER nor a MAJOR was raised.

## What the referee checked

- The call to `hopEntry` passes its arguments in the binder order of `HopEntryStatement`. `IsUserSimSolution` unfolds
  to the solution notion that HOP-E uses, with the frozen datum. The three rewrites (mass, time, numerator) act on
  closed subterms only. After the numerator rewrite, the hypothesis matches U4's premise, and U4's conclusion at
  `w = u(1/5, −1)` is the frozen conclusion clause by clause.
- Every part is true by its own exact transcription of the frozen recurrences. U2: `A₈(−1) = 2917798169286576 +
  4976296804995312 i`, cross-checked against the degree-8 Taylor polynomial computed directly from `hopApply`. U3:
  `2 + 9 + 9 = 20` over `6`. U1: `c/6` is `−1/3`, `1 − i/2`, `1 + i/2`, and the generator is Hermitian. U4: the centre
  and radius, the four rectangle ends as exact outward roundings, and the two corner sums
  (`47551436638422253/10¹⁸ ≥ 475514366/10¹⁰` and `4755152280078269/10¹⁷ ≤ 475515229/10¹⁰`).
- It counted 14,756 walk evaluations for the unmemoised recurrence at `N = 8` with three offsets, about 15 times SIM's
  workload, with components below `5·10¹⁵`.

## Findings and answers

| # | Severity | Finding, in the lead's words | Answer |
|---|---|---|---|
| 1 | MINOR | The fallback for U2 states the walk values as "small lemmas, each by `decide`"; a bare `decide` on one value re-walks all paths. Each lemma has to unfold one step and rewrite with the previous level's values, and the zero values off the support are needed too. | Accepted for the text. The fallback was not needed: plain `decide` closes U2 (below). |
| 2 | MINOR | The plan's table calls plain `decide` "kernel evaluation"; plain `decide` evaluates in the elaborator as well (accepted earlier, SIM post-proof answers, item 6). It suggests trying `decide +kernel` first, given the workload. | Accepted for the text. Measured instead of estimated: plain `decide` closes U2 in about 36 s of wall time on this machine, with no option raised (`lake env lean` on a scratch file, 18:15:48Z-18:16:24Z, while a push gate ran). It is kept; `decide +kernel` is not needed. |
| 3 | MINOR | The method for U3 omits `← Int.cast_sum`, which SIM's mass part needed, since `gaussMass` sums casts. | Accepted. The proof uses it, as SIM's did. |
| 4 | MINOR | The denominator of `P` is a product of two casts, not one cast; the route should name the step that reads off `P.re` and `P.im`. | Accepted. The proof computes `P.re` and `P.im` directly with `GaussianInt.toComplex_def'` and `norm_num [Nat.factorial, Complex.div_re, Complex.div_im, Complex.normSq_apply]`. |
| 5 | NOTE | "Up to about 35 digits" overstates the size; the numbers have 16 to 18 digits. | Accepted for the text. |
| 6 | NOTE | The parts import the sanity layer, which puts it on the proof's trust path. | Noted. The sanity layer holds proved theorems only and is checked by the same build, axiom check and kernel replay. |
| 7 | NOTE | The time rewrite in the assembly also rewrites the time inside the radius. The declared type keeps the cast form, which is why U4 states it that way. | Accepted for the text. |
| 8 | NOTE | U4 uses only HOP-E's first two clauses. | Confirmed; the route says so. |
| 9 | NOTE | The route's estimate of the workload agrees with the referee's count. | Noted. |

The route text is not rewritten. These answers and a dated note in `docs/proof-USIM.md`, section 5, are read with it.

## Proof drafts

While the referee ran, the lead drafted U1 to U4 and the final theorem in scratch and compiled them there with
`lake env lean` (18:14:44Z-18:17:18Z). They compile with no warnings, and `#print axioms OscInt.API.userSimOne` gives
`propext`, `Classical.choice` and `Quot.sound`. They enter the tree after these answers, in their own commit.
