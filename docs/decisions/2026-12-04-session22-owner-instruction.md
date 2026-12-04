<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner instruction of 2026-12-04 (session 22): implementation phase; first concrete instance statement

Recorded by the lead, in the lead's words (rule 19, lesson 46), from the owner's Session 22 maintainer instruction and
covering message received at the start of session 22 on 2026-12-04, with the final Session 22 research packet and its
delivery receipt. Where this record and the instruction differ, the instruction governs; the lead corrects this record.
The instruction and the packet stay outside the repository (owner privacy rule). Earlier decisions in force:
`docs/decisions/2026-12-02-session21-g0-development-authorisation.md`,
`docs/decisions/2026-12-02-session21-owner-decisions-3.md`, `docs/decisions/2026-12-03-session21-pr32-milestone.md`.

## What is decided

1. **Session designation and scope.** The session is session 22, the implementation phase after the research cycle;
   it is not a further general packet expansion. The packet is input, not an accepted specification; current
   repository rules and owner decisions govern, and the instruction is not a blanket authorisation for new
   statements, dependencies, merges, acceptance, activation or releases.
2. **S0-A authorised through the gates.** The owner asks the lead to propose a narrowly scoped concrete statement
   instantiating the proved HOP-E on the nearest-neighbour chain (suggested identifier SIM-ENTRY-2: `d = 1`, offsets
   `±1`, hopping `1`, `c = 1`, `D = 1`, datum `δ₀`, `a = 1`, `b = 10`, detector `+1`, `N = 2`), with sanity and
   discriminating controls, challenge and comparator, freeze, commitments, timestamps, blind pre-proof review and a
   reviewed route in the repository's order, and only then the proof; an `N = 8` instance is optional afterwards.
   The lead reads this as authorising the statement design, the freeze and the reviews of that batch, and the proof
   once the gates are answered; it authorises nothing else (no certificate kind, no activation, no general RESG step).
3. **Still binding, unchanged:** statement before proof and the exclusive Lean lock; no reserved RESG-v3 protocol run
   before its registration and freeze; no pull request before ledger row G0-CI closes (decision of 2026-12-02), no
   merge, tag, release, publication or certificate activation; the local push gate before every push; the Python and
   Rust implementations stay independent; development calculations are never labelled certified; private material
   stays out of the repository and its history.
4. **Parallel lanes.** Reversible isolated development continues beside S0-A: G0 diagnosis of the failed post-merge
   CI of `main` 406e3fa, residual-evaluator parity and packaging qualification, a thin typed scientific interface on
   the existing v0 evaluator, and the research lanes of the packet in dependency order.

## How the lead applies it

- Point 2: the lead includes the `N = 8` instance in the same batch (SIM-ENTRY-8), because the plant record shows that
  SIM-ENTRY-2 alone does not distinguish the one-sided stencil `{+1}` (`docs/statements.md`, "Batch SIM"); it is one
  more closed statement of the same form, not a widening of scope. The lead also adds the real- and imaginary-part
  clauses of HOP-E to both statements, because the squared modulus alone does not see the sign of `t` or of `h`.
- Referees in this session are fresh-context instances of the same model family as the lead (Claude, Anthropic), not
  humans; the records say so.
