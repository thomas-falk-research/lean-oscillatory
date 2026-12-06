<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decisions of 2026-12-06 (session 23): approval of pull request 37, closeout archive, replay checks version 2, the follow-up pull request

Recorded by the lead, in the lead's words (rule 19, lesson 46), from the owner's message received after the hosted
results of pull request 37 were reported. The first clock reading after the message arrived was 2026-12-06T10:25:11Z
(`date -u`). Where this record and the message differ, the message governs; the lead corrects this record by an
appended note. The decisions of 2026-12-05 (`docs/decisions/2026-12-05-session23-owner-instruction.md`,
`docs/decisions/2026-12-05-session23-reconciliation-authorisation.md` and
`docs/decisions/2026-12-05-session23-owner-decisions-after-reconciliation.md`) stay in force.

## What is decided

1. **Pull request 37 is approved for integration at head `ebe7b721e418470f6e3dcbe4d6dbfd192540e5d7`.**
   - The owner reviewed the Session 23 qualification evidence.
   - The owner merges it, keeping the existing commit history. The lead does not merge.
2. **A private continuity archive before closeout.**
   - The lead prepares and delivers it, with an exact manifest and an external SHA-256 receipt.
   - It holds:
     - the auditor's alteration script and all 16 altered logs;
     - the push-gate logs and the replay run directory;
     - the original referee and auditor reports;
     - the other relevant private session evidence.
   - It stays outside the repository.
3. **The replay checks are revised for the next replay.**
   - The strict structural check is pre-registered with the three existing checks.
   - The tree after the run is recorded and verified.
   - The existing records stay unchanged, and all 67 adversarial controls are kept.
   - The revised method is qualified under the repository's rules.
   - It is not presented as exhaustive protection against manipulated evidence.
4. **After the owner's merge, the lead verifies `main` and records the result.**
   - The checks are the actual `main` commit, its tree identity, and the complete hosted `ci` and `verify` results.
   - The post-merge disposition is recorded under the existing rules.
5. **Unchanged.**
   - Every outstanding ledger obligation and owner decision is preserved.
   - Not authorised: a release, tag, publication, certificate activation, new trusted dependency, or any weakening of
     the assurance architecture.
6. **R7 is not started.**
   - The owner will separately reconcile the R7 research packet against the integrated Session 23 baseline.
   - The next implementation priorities are decided then.

## Second message: the merge, the follow-up pull request and the closeout

Received while the lead was waiting for the merge; the first clock reading after it arrived was 2026-12-06T12:34:19Z
(`date -u`). The owner merged pull request 37 at 2026-12-06T12:33:58Z (GitHub) as an ordinary merge commit.

7. **Pull request 37 is approved again at the reviewed head `ebe7b72`.** The owner merged it with an ordinary merge
   commit, keeping the history.
8. **One narrowly scoped follow-up pull request is authorised.** It holds only:
   - the post-merge qualification record;
   - replay checking method version 2, with its complete tests, calibration, mutation evidence, review dispositions
     and documentation;
   - this decision record, the ledger, the session log and the hand-off.

   Every repository rule, check and push gate applies. The owner keeps the decision to merge it.
9. **What must be preserved:**
   - the 91 planted controls and all 37 condition-level mutation results;
   - the registration verifier's controls and the runner's dry runs;
   - the original auditor's alterations;
   - every remaining undetected alteration.
10. **The 21 remaining undetected alterations are not to be eliminated in this session.**
    - Each is recorded individually, with its scientific or assurance significance.
    - A traceable outstanding obligation covers future evidence-binding work.
    - That work puts proof-critical identity and execution integrity before incidental telemetry.
    - It should consider structured, content-addressed execution evidence as a longer-term alternative to ever more
      elaborate log parsing.
11. **Wording.** Method version 2 is not described as exhaustive protection against manipulated evidence. Its
    integration is not a successful use of it on a new full scientific replay.
12. **The closeout archive.** Before session 23 closes, the lead delivers the complete private continuity archive. It
    includes:
    - all 13 subagent reports, the transcripts and the original audit material;
    - the undetected alterations and the final method files;
    - the gate logs, the replay directories and the post-merge evidence.

    The lead verifies a fresh extraction, exact manifest membership and the SHA-256 identities, and supplies a separate
    transport receipt. If needed, the archive is divided into independently identified transport volumes.
13. **Unchanged:**
    - Every outstanding obligation and owner decision is preserved.
    - Not authorised: a release, tag, publication, certificate activation, new trusted dependency, or any weakening of
      the trust architecture.
    - No further research and no R7 implementation. The session ends with this bounded closeout and a final hand-over
      for the next research and implementation session.

## How the lead carries it out

- **Point 3 and points 9 to 11:** `docs/replay/method/2026-12-06-replay-checks-v2/`.
  - `METHOD.md` is the method, its acceptance rule and its limits.
  - `KNOWN-UNDETECTED.md` records the undetected alterations, U1 to U22: the reviewers' 21, plus one the second review
    found.
  - `REVIEWS.md` records the review findings and their dispositions.
  - `calibration/` holds every control's output.
  - The 67 controls the owner named are the 51 registered plants and the audit's 16 alterations, which the lead wrote
    anew. The auditor's script stays private.
  - Two fresh-context reviews of the drafts led to these additions:
    - a registration verifier (step 0);
    - the working-tree content after the run, and its tree id on disk;
    - explicit time bindings;
    - condition-level intended reasons, with a coverage check and a mutation test;
    - 24 more plants: nine for the record after the run, twelve for the time records and three for the remaining
      conditions. That makes 91.
- **The obligation of point 10:** ledger row EVID-BIND.
- **Point 4:** the post-merge record of 6315fa9, in the session log and in ledger row POSTMERGE-23.
- **Point 8:** one pull request from the working branch, restarted from `main` at 6315fa9 by a fast-forward (no history
  rewritten).
- **Points 2 and 12:** the archive and its receipt stay outside the repository. The final hand-over cites their
  SHA-256.
