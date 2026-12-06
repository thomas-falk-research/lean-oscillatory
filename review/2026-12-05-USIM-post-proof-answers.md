<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch USIM: answers to the post-proof reviews (session 23, 2026-12-05)

Written by the lead, in the lead's words (rule 19, lessons 46). The referees' reports and briefs are not reproduced
here and are kept outside the tree. Subject: the proof of USER-SIM-1 at commit 08b2352. The final theorem is
`OscInt.API.userSimOne` in `OscInt/Front/UserSimFinal.lean`, the parts are in `OscInt/Front/UserSimParts.lean`, the
assembly is in `OscInt/Front/UserSimAssembly.lean`, and the integration checks are in
`docs/replay/2026-12-05-session23-USIM-integration-checks.txt`. The records of the proof and integration commits are
reviewed too.

## Provenance

- Three fresh-context agents of the lead's model family worked read-only, each in its own detached clone of 08b2352
  outside the tree. They were launched after 18:52:39Z (the clones' creation). From their own clock readings:
  - Referee A (fidelity): 18:52:47Z-18:55:13Z; task record 177.4 s, 34 tool calls.
  - Referee B (soundness by reading): 18:52:48Z-18:54:21Z; task record 125.7 s, 14 tool calls.
  - Referee C (adversarial): 18:52:48Z-18:55:22Z; task record 188.3 s, 20 tool calls.
- None ran Lean. Their statements about compilation, axioms, kernels and the comparator rest on the lead's runs,
  which they cross-checked by reading the integration record and the session log.
- Each re-derived the numbers in exact rationals with its own scripts. A and C computed the true value independently:
  A by an order-40 Taylor series of the owner's `H_phys`; C by a Taylor series, the Bessel closed form after a gauge
  transform, and a Fourier integral. All agree on `u(1/5, −1) = 0.110297250920032776… + 0.188111660104949364… i`.
- All three clones were clean at the end. While they ran, the main checkout was not changed. A push gate ran on it
  read-only and failed at `api-check` (see the last section).

## Verdicts

| Statement | A (fidelity) | B (soundness) | C (adversarial) |
|---|---|---|---|
| USER-SIM-1 | FAITHFUL | SOUND | no failing case found |

None of the three raised a BLOCKER or a MAJOR. A and C each raised one MINOR, both against records. The rest were NITs
and notes.

## What the referees checked

- The final theorem's type is the frozen constant `UserSimOneStatement`. The statement, challenge and comparator files
  are byte-identical to the stamp's manifest. The statement file's SHA-256 (22a88539…6041) and the commitment agree
  with `stamps/statements.json`. No frozen file changed after the freeze commit 1fda583.
- The call to HOP-E establishes each of its hypotheses: `0 < 6` and `0 < 5`, `h = c/D` on the offsets and
  Hermiticity from U1, with the frozen datum and solution notion. The rewrites (mass, time, numerator) act on closed
  terms.
- U1 to U4 are valid as written. B recomputed every number of U4 in exact rationals: the centre, the radius
  `4/55801305`, the outward ends (smallest margin `4.6·10⁻¹¹`, at the upper imaginary end) and the corner sums
  (margins `3.8·10⁻¹¹` and `9.9·10⁻¹¹`).
- None of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern` or `set_option` occurs in
  the USIM modules.
- C confirmed the thresholds of the pre-proof clarification (open boxes containing `[−4, 1]`, rings of 8 or more
  sites) and the reflections, and found that every wrong convention it tried fails the real and imaginary clauses.

## Findings and answers

| # | From | Severity | Finding, in the lead's words | Answer |
|---|---|---|---|---|
| 1 | A | MINOR | The STATUS row's proof column names only the parts and the assembly. It cites neither the build and axiom check nor the per-module kernel check and the comparator, which the ledger already records. | Accepted. The row now cites the session log and the integration record, as the SIM rows do. Its replay column reads "full replay pending". |
| 2 | C | MINOR | The STATUS row and the API annotation say "one amplitude only" but not what that hides. The probability clause cannot see the physical sign, the time sign, the orientation, conjugation or a global phase, and reflections and large enough finite boxes or rings give amplitudes inside every clause. A reader of STATUS or the API alone could take the probability clause as a check of a convention. | Accepted. The STATUS row and the annotation's conclusion now name these blind spots and point to the clarifications, as SIM's do. `docs/api.json` is regenerated. |
| 3 | C | NIT | The annotation says "(HOP-E at N = 8, rounded outward)". The probability ends come from the corners of the rectangle, which is wider than HOP-E's own modulus enclosure (`8.63·10⁻⁸` against about `6.25·10⁻⁸`). | Accepted. The annotation now says the ends are the sums of the squares of the rectangle's corners. |
| 4 | A, B | NIT | The route says that U1 uses the sanity lemmas `phys_*` and that U4 uses `pow_le_pow_left₀` and `norm_num` comparisons. The proof unfolds the definitions directly and uses `mul_le_mul` with `linarith` and `nlinarith`. B adds that `linarith` would close the probability clauses. | Accepted as a difference of description only; the mathematics is the same. The route keeps its text, and these answers record the difference. The proof is not changed after its review. |
| 5 | A | NIT | In `docs/statements.md`, the paragraph "Proved in Lean on 2026-12-05" stands before the earlier-dated clarification, whose words "the prose above, which is not edited" now also cover it. | Noted. The clarification's sentence refers to the batch's prose before its date; the proof paragraph carries its own date. Nothing is moved. |
| 6 | A | NOTE | `docs/HANDOFF.md` still lists USER-SIM as awaiting authorisation. | Accepted. It is updated at the session's hand-off, with the rest of that file. |
| 7 | B | NOTE | The comparator configuration has no `definition_names`. The frozen definitions are protected by the challenge export's hash in the stamp's manifest. | Noted. This is the arrangement of every configuration since SIM. |
| 8 | B | NOTE | The comparator's export list includes the core declaration `eagerReduce`. | Noted. It is a declaration of Lean's core library, not of the project. |
| 9 | A | NOTE | Most `statement_files` hashes in `stamps/statements.json` differ from the raw files' SHA-256, by design (the attribution block is stripped). The USIM file has no block, and both agree. | Noted. |
| 10 | C | NOTE | The original prose's "boundary at least three hops away" for the box `[−5, 1]` is loose. The dated threshold supersedes it. | Noted. The clarification stands. |

## The push gate

The push gate on 08b2352 failed at `api-check`: `docs/api.json` was out of date, because the lead ran `make api`
before `make statements` set `proved_by`. No referee was affected, since the API index is generated from files they
read. It is regenerated in the commit of these answers, together with the record changes above.

## Outcome

USER-SIM-1 is proved in Lean, its proof is accepted by the comparator on six kernels, and the three post-proof
reviews raise no BLOCKER and no MAJOR. Next come the stamp of these answers and the isolated replay, with its
pre-registration.
