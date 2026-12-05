<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decision of 2026-12-05 (session 22): one follow-up pull request for the post-merge record

Recorded by the lead, in the lead's words (rule 19, lesson 46), from the owner's message received after the merge of pull request 35. The first clock reading after the message arrived was 2026-12-05T08:19:56Z (`date -u`).

Where this record and the owner's message differ, the message governs; the lead corrects this record by an appended note. The earlier decision of the same day, `docs/decisions/2026-12-05-session22-integration-authorisation.md`, stays in force.

## Why

Pull request 35 was merged into `main` as f8fe070 at 2026-12-05T08:00:13Z. Under that earlier decision, ledger row G0-CI-22 closes only once the lead has inspected and recorded the post-merge `ci` and `verify` evidence on the actual `main` commit.

Some session-22 records were not in the tree when pull request 35 was opened:
- that record of the post-merge evidence;
- the log row of the push gate on cf3e2e4, which pull request 35's first comment held in the meantime;
- the final hand-over state.

They can reach `main` only through a pull request.

## What is decided

1. **Scope.** The lead may prepare and open one narrowly scoped follow-up pull request. It records:
   - the post-merge verification evidence;
   - the outstanding gate-log entry;
   - the disposition of G0-CI-22;
   - the final hand-over state.
2. **Conditions:**
   1. both post-merge workflows completed on the actual `main` commit and were inspected in substance;
   2. every expected comparator configuration verified against its pinned subject;
   3. the G0 regression evidence and the release-pin test results confirmed;
   4. every remaining open obligation preserved accurately, with its correct status. This includes:
      - PR34-NOOP;
      - the packaging gaps;
      - the unexecuted Arb differential tests;
      - anchors;
      - the acceptance obligations;
      - the owner-controlled decisions;
   5. the applicable local verification and push gates completed.
3. **Limits.**
   - The follow-up changes no mathematical statement, proof, production implementation or verification semantics.
   - If either post-merge workflow fails, the lead investigates and reports the failure instead of closing G0-CI-22.
   - The follow-up pull request needs the owner's separate merge authorisation.
4. **Archive.** The lead completes a final private continuity archive, or a verified supplementary archive, holding:
   - the hosted logs of pull request 35 and the post-merge logs, with their complete digests;
   - the final qualification records;
   - the exact repository identities;
   - every outstanding research and engineering obligation.
5. **What this does not do.** It does not start another implementation programme. It authorises no release, tag, package publication or certificate activation. The next steps are a fresh independent research cycle and then a fresh session. The designation stays session 22.

## How the lead applies it

- The follow-up branch is `claude/beautiful-mayer-24iku4`, fast-forwarded to the merged `main` (no force push, no history rewrite).
- It touches only these records:
  - this decision record;
  - the session log;
  - the ledger;
  - the hand-off;
  - the changelog.
- It is opened ready for review, so that `ci` and `verify` run on it. A failing hosted result is reported, not worked around.
