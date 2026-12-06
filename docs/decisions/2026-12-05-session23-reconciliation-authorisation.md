<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decision of 2026-12-05 (session 23): reconciliation, records and design preparation

Recorded by the lead, in the lead's words (rule 19, lesson 46), from the owner's message received after the lead
reported the reconciliation findings of session 23. The first clock reading after it arrived was 2026-12-05T14:07:17Z
(`date -u`). Where this record and the owner's message differ, the message governs; the lead corrects this record by
an appended note. Earlier decision in force: `docs/decisions/2026-12-05-session23-owner-instruction.md` and the
decisions it lists.

## What is decided

1. **Ledger continuity.** The lead reconciles the outstanding obligations across the ledgers of sessions 20, 21, 22 and
   23, and earlier ledgers where provenance needs them. Named in particular: ACCEPT-M, ACCEPT-R2, ADOPT-M1, the Rust
   part of ADOPT-T, DEVICE, OPT, QUOTIENT-REGION, and the obligations partly consolidated into ANALYTIC.
   1. Each missing or consolidated obligation that is not terminal gets its actual disposition from the evidence and
      the owner decisions.
   2. Unresolved obligations go back into the current authoritative ledger, with provenance and dependencies.
   3. Where the current status cannot be established, the row says so ("unresolved" or "awaiting reconciliation"); it
      is not guessed.
   4. Completed work is not reopened without need, superseded obligations are not duplicated, and completion is never
      inferred from an absent row.
   5. ACCEPT-M stays an explicit acceptance dependency. No acceptance or activation gate is waived.
   6. The lead proposes a design for a deterministic ledger continuity verifier, with semantic negative controls for
      dropped obligations, orphaned dependencies and unsupported closure. Implementing it, and making it a mandatory
      gate, needs a separate decision.
2. **Convention.** The lead writes a concise translation between the evolution convention of research revision 5 and
   the repository's.
   1. It covers primal and dual evolution, residuals, Taylor coefficients, piecewise jumps, observable corrections and
      parameter sensitivity.
   2. It is checked against the pinned definitions, with nontrivial complex Hermitian controls that detect sign and
      conjugation errors.
   3. The research archive stays unchanged. The reconciliation is a separate, dated implementation-intake finding.
3. **Research capabilities.** The lead separates:
   - machine-checked statements;
   - proved supporting lemmas;
   - development implementations;
   - unfrozen drafts;
   - research-only proposals.

   GOAL and balanced-moment methods are not described as existing infrastructure unless the repository supports it.
   The proposed dependency and implementation sequence is updated accordingly, and the mathematics is kept even where
   its implementation prerequisites are absent.
4. **Execution and authority.**
   1. The post-merge reconciliation is completed from the actual hosted evidence, with an accurate chronology and every
      outstanding obligation preserved.
   2. The decision covers reconciliation, records and design preparation only. It does not authorise:
      - new formal proof batches;
      - acceptance or certificate activation;
      - a release, or a merge by the lead;
      - new dependencies;
      - any weakening of an existing safeguard.
   3. This work must not become an indefinite delay to the first authorised user-specific HOP-E/SIM result.
   4. One authoritative ledger; private material stays outside the repository and its history.

## How the lead applies it

- The reconciled ledger is `docs/progress/2026-12-05-session23-ledger.tsv`, the only authoritative ledger. Its
  restored rows name the ledger and row they come from, and the evidence of their status.
- The convention finding and the capability reconciliation are recorded under `review/`, and the verifier design under
  `docs/design/`. The convention's exact controls live in `experiments/convention/` (standard library only; no new
  dependency).
- Row USER-SIM stays awaiting the owner's explicit authorisation and exact request. This decision does not give it.
