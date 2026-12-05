<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner instruction of 2026-12-05 (session 23): intake of research revision 5 and baseline reconciliation

Recorded by the lead, in the lead's words (rule 19, lesson 46), from the owner's baseline reconciliation supplement
received at the start of session 23. The supplement came with a research packet (research revision 5 of session 23,
delivered as a compact transport derivative with a separate transport receipt and an opening note). The first clock
reading after it arrived was 2026-12-05T13:41:13Z (`date -u`). Where this record and the owner's message differ, the
message governs; the lead corrects this record by an appended note. The supplement, the packet and its receipts stay
outside the repository (owner privacy rule). Earlier decisions in force:
`docs/decisions/2026-12-05-session22-integration-authorisation.md`,
`docs/decisions/2026-12-05-session22-postmerge-followup-authorisation.md` and the decisions they list.

## What is decided

1. **The packet is input.** Research revision 5 stays unchanged, as a historical research artefact identified by its
   content digest. It is not an authorisation, a frozen statement, a proof or a certificate release.
2. **Baseline.** The owner states these observed identities: previous `main` f8fe070571dc808278d2bf54f4f9dfac6ca2aed1;
   pull request 36 head 00bbdfda44bb6150c0288a1d87937cb1037fa72c; new `main`
   f13cf784fd9b472004f0665310bafc6145e150ea; the tree of both, 78c3d867b5b927e256caa3897166c9318060d26c. The
   post-merge workflows of f8fe070 and the workflows of 00bbdfd succeeded. The post-merge `ci` 47523825131 and
   `verify` 47523825176 of f13cf78 were still running when the supplement was written.
3. **At intake, the lead:**
   1. reads the remote state again;
   2. inspects the completed workflow evidence of f13cf78;
   3. reconciles the final merge subject;
   4. records the disposition of ledger row POSTMERGE-22 under the repository's rules.
4. **Preserved.** PR34-NOOP stays a distinct, unresolved obligation. Every outstanding session-22 item stays: the
   engineering, mathematical, packaging and acceptance items, and the owner decisions.
5. **No inference from CI.** A successful CI run implies no acceptance, activation, release or implementation
   authorisation.
6. **Private reading and reconciliation.** The lead reads the session-22 continuity material and the packet privately,
   and reconciles the inherited research against the repository's pinned interfaces and its single ledger.
7. **First scientific item, subject to explicit authorisation.** If the owner authorises it explicitly, the existing
   user-specific closed theorem on the HOP-E/SIM route comes before the packet's new research lanes. This supplement
   states the priority. It does not give the authorisation.
8. **Objective.** Rigorous, independently replayable, model-bound result assurance, with no weakening of the trust
   chain. The packet's other intake requirements stay in force, and actual owner decisions govern.

## How the lead applies it

- The session is session 23. Its records are the log `docs/progress/2026-12-05-session23-log.md` and the ledger
  `docs/progress/2026-12-05-session23-ledger.tsv`, which carries every row of the session-22 ledger and supersedes it.
- Point 7: the lead writes no statement, challenge, freeze or proof for the user-specific theorem, and no Lean code for
  it in the tree or in scratch, until the owner authorises it and names the exact request (ledger row USER-SIM).
- Point 3: the records of this session reach `main` only through a pull request. This instruction does not ask for
  one, so the lead commits and pushes them to the session branch and asks the owner.
- No release, tag, publication, package upload, merge or certificate activation is authorised.
