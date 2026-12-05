<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decision of 2026-12-05 (session 22): pull request before G0-CI-22 closes, for integration only

Recorded by the lead, in the lead's words (rule 19, lesson 46), from the owner's message received during the session-22
closeout audit; the first clock reading after it arrived was 2026-12-05T00:14:50Z (`date -u`). Where this record and
the owner's message differ, the message governs; the lead corrects this record by an appended note. Earlier decisions
in force: `docs/decisions/2026-12-04-session22-owner-instruction.md` and the decisions it lists.

## Why

The decision of 2026-12-02 (repeated in point 3 of the session-22 instruction) forbids a pull request before ledger row
G0-CI closes. Row G0-CI-22 can close only on green post-merge CI of `main`, and the fix of its cause (commit 3378e48 on
the working branch) can reach `main` only through a pull request. The two conditions were circular. Rule 18 also asks
for an open pull request so that CI runs on every push; without one, no commit of session 22 ran on a CI runner.

## What is decided

1. **Scope.** For the single purpose of resolving G0-CI-22 and integrating the qualified session-22 work, the lead may
   open a pull request from `claude/beautiful-mayer-24iku4` to `main` before G0-CI-22 closes.
2. **Conditions, in order, before and after opening it:**
   1. all six fresh-context closeout reviews completed;
   2. every BLOCKER and MAJOR finding resolved, and every other finding given an explicit disposition;
   3. the successful replay subject (eb0fb79) reconciled with the final branch head under the repository's rules;
   4. every applicable local verification and push gate run on the final subject;
   5. confirmation that the branch contains no unauthorised change, no private material and no assurance-policy
      violation;
   6. the pull request opened, and every required hosted CI and verification result obtained;
   7. the pull request submitted to the owner for final review. Merging needs a separate authorisation from the owner.
3. **G0-CI-22 stays open** until the authorised merge has happened and the lead has inspected and recorded the
   post-merge verification and CI evidence on the actual `main` commit.
4. **What this does not do.** It resolves only the circular ordering of the pull request and G0-CI-22. It waives no
   mathematical, formal, engineering, review, timestamping, replay, acceptance or activation obligation. No merge by
   the lead, release, tag, package publication, certificate activation or further research implementation is
   authorised.

## How the lead applies it

- The pull request is opened ready for review (not as a draft), so that both `ci.yml` and `verify.yml` (the
  clean-runner replay, verdict in `verify / verdict`) run on it, as CONTRIBUTING describes.
- A failing hosted result is reported to the owner with its evidence. It is not worked around: no test or obligation
  is weakened, and nothing is skipped to get green.
- The pull request's text, the closeout findings and the qualification procedure are in
  `review/2026-12-05-session22-closeout-answers.md`.
