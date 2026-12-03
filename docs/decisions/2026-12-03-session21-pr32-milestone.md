<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decisions of 2026-12-03 (session 21): preservation, PINS-TXN round 4, and the milestone of pull request 32

Recorded by the lead, in the lead's words (rule 19, lesson 46), from four owner directives received on 2026-12-03
(the times are in the session log). Where this record and a directive differ, the directive governs; the lead
corrects this record. Earlier decisions of the session:
`docs/decisions/2026-12-02-session21-g0-development-authorisation.md`,
`docs/decisions/2026-12-02-session21-owner-decisions-2.md`,
`docs/decisions/2026-12-02-session21-owner-decisions-3.md`.

## What is decided

1. **Preservation is not a waiver.** The owner's request for frequent backups, made when the session neared a usage
   limit, waives no privacy restriction, no mandatory push gate, no independent review and no acceptance
   requirement. The backup pushes that went out without the push gate are recorded as narrowly scoped process
   deviations (session log; the five branches are listed in the hand-off). The work-in-progress branches are never
   merged wholesale: what enters `main` enters through its own gated, reviewed pull request. Public pushes stay
   subject to the prescribed gates; when an isolated acceptance replay prevents a gate from running, the lead
   preserves work in private archives held by the owner instead. History is not rewritten and no further private
   material is exposed.
2. **PINS-TXN round 4.** An independent adversarial harness supplied by the owner (kept outside the repository)
   found three BLOCKER and one MAJOR defect in round 3; the lead's internal review found two MAJOR. Both sets are
   resolved in the same round. The transaction validates the actual stage-zero index objects and the working-tree
   bytes; it revalidates the live index under the lock; it preserves competing staged changes; signal handlers only
   request cancellation. Qualification needs the external controls, the full case suite and the internal
   regressions, then a focused independent review. PINS-TXN is not integrated until no blocking or major finding
   is open, and it gets its own pull request.
3. **Scope of pull request 32 is frozen** at the deliverables of session 21 that it already holds. It does not
   receive the global residual batch (RESG), the lattice-complement batch (LCOMP), PINS-TXN, the portability change
   to `tools/publish_release.sh`, or the implementation of REP-C item 5. Those are preserved outside it and continue
   afterwards, each through its own gates; release portability gets its own narrow pull request.
4. **Finishing pull request 32.** The running acceptance replay of batch CONE completes without interruption; its
   evidence is preserved and validated; the status records, stamps, anchors, ledger and hand-off are completed; the
   description is updated; the local push gate runs on the final candidate; the pull request is prepared for full
   verification and a final independent review. The exact tested subject, every mandatory obligation and all 35
   comparator acceptances are confirmed, by identity and not by an aggregate green result. Four identities are kept
   apart: the commit of the local replay, the evidence-only commits after it, the head of the pull request, and the
   merge-test commit that CI builds.
5. **No second local replay for evidence-only commits.** The owner does not require another full local replay
   solely because the replay record, the status updates and other evidence-only commits follow the replayed commit.
   The lead establishes the equivalence of replay inputs by an exact review of the difference and records it; the
   new stamps are verified separately; if any substantive replay input changes, the lead reassesses.
6. **No circular evidence commits.** CI results and the final independent review of the final head are preserved
   in the pull request or outside the repository, not by further commits that would move the head they describe.
7. **Anchors.** The OpenTimestamps anchors of the stamps made on 2026-12-03 may stay explicitly pending within the
   deadline of rule 21; the obligation is tracked in the ledger and the hand-off until it is done.
8. **Merge, tag and release.** The lead brings the pull request to a merge-ready state and reports. The owner
   decides the merge; nothing merges automatically. No release and no tag is authorised. No acceptance, privacy,
   provenance or publication requirement is weakened.

## How the lead applies it

- Point 4: the record of the replay is `docs/replay/2026-12-03-session21-CONE-verify-all.txt`; the review of the
  difference between the replayed commit and the final head is in the session log, with the commands.
- Point 6: the final CI run, the comparator auditor's output on the final head and the final review are posted as
  comments on pull request 32 and kept in the owner's private continuity archive.
- Point 7: ledger row ANCHOR-S21-2; the hand-off names the stamp directories and the date from which
  `make anchors` can complete them.
