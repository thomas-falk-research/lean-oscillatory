<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch SIM: answers to the route referee (session 22, 2026-12-04)

Written by the lead, in the lead's words (rule 19, lessons 46). The referee's report and brief are not reproduced here
and are kept outside the tree. Subject: the route `docs/proof-SIM.md` and the blueprint `Blueprint/SimEntry.lean`
(parts S1 `SimDataFacts`, S2 `SimNumeratorFacts`, S3 `SimMassFacts`, S4 `SimArithmeticFacts`), together with the
compiled assembly `OscInt/Front/SimEntryAssembly.lean`, at commit 5e6ce08. The frozen statements are those of stamp
`stamps/20261204T143951Z-b0ce22d0ae83`. Their pre-proof answers are those of stamp
`stamps/20261204T152441Z-2510460a7767`.

## Provenance

- The route, blueprint and assembly are the lead's.
- The referee is a fresh-context agent of the lead's model family. It worked read-only in a detached checkout of
  5e6ce08 outside the tree. Launch: after the commit time of 5e6ce08 (15:50:00Z). Run time 206.8 s, 14 tool calls
  (task record). It ran no Lean and was told not to prove the parts. It wrote exact-rational Python checks in its own
  scratch directory.
- No proof of S1 to S4 existed when it ran, in the tree or in scratch. While it ran, the main checkout was not
  changed. A push gate ran on it read-only.

## Verdict

Route accepted. Neither a BLOCKER nor a MAJOR was raised.

## What the referee checked

- The assembly's theorem types are literally `SimEntryTwoStatement` and `SimEntryEightStatement`. The final names
  match the challenge file.
- The instantiation of `hopEntry` passes its arguments in the right order, and the rewrites act on closed subterms
  only.
- From its own transcription of the frozen recurrence, it found:
  - `A₂(+1) = ⟨0, 20⟩` and `A₈(+1) = ⟨0, 401187357200⟩`, the mass `2`, and the radii `1/750` and `1/708750000000`;
  - the same values as the CHEB sanity layer's proved instances `pm_eighth` and `pm_one`, run through its
    transcription.
- In exact rationals, it found that S4 holds at both degrees: `q − r > 0`, `q + r < 1`, and `(q ∓ r)²` equals each
  frozen endpoint.

## Findings and answers

| # | Severity | Finding, in the lead's words | Answer |
|---|---|---|---|
| 1 | MINOR | `decide` at `N = 8` evaluates the recurrence twice, once in the elaborator and once in the kernel. The work is about four times that of `pm_one`: 1012 against 246 evaluations of `gaussWalk`. The repository already uses `decide +kernel` (kernel only; not `native_decide`), and that is the better first fallback. | Accepted. The order of attempts is plain `decide`, then `decide +kernel`, then per-site walk lemmas. `#print axioms` must show only the standard three, whichever is used. The route records this (section 5). |
| 2 | MINOR | The route calls the denominator of `P` "a natural number cast to `ℂ`". It is a cast power times a cast factorial, so it needs the cast lemmas, or `norm_num [GaussianInt.toComplex_def', Nat.factorial, map_ofNat]` as in `pm_eighth`. | Accepted. Section 5 names the `pm_eighth` method for `P.re` and `P.im`. |
| 3 | NOTE | `Complex.sq_norm` is not needed. Both sides of the squared clauses already use `‖w‖ ^ 2`. | Accepted. It remains in the list as an option only. |
| 4 | NOTE | The route writes `hopRadius 2 (1/10) N`, but the term carries the casts of HOP-E. The blueprint is right. | Accepted. Section 5 notes it. |

## Outcome

The parts may now be proved: S1, S3 and S4 by the lead, and S2 by `decide` (with the fallbacks above). Then come the
final theorems, their registration in `StatementTypes.lean`, the build and audits, the comparator, the replay and the
post-proof reviews.
