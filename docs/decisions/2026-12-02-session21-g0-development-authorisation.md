<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decision of 2026-12-02 (session 21): development authorisation is not acceptance authorisation

Recorded by the lead, in the lead's words (rule 19, lessons 46), from an owner directive received at about 16:02Z on
2026-12-02, after the lead had held all implementation because the post-merge CI of `main` b7d1db1 was still running
and had asked whether that reading of the release-transition gate should stand. Where this record and the directive
differ, the directive governs; the lead corrects this record.

## What is decided

1. **The gate is reinterpreted.** The reading "no implementation until the post-merge CI ends", taken from the external
   research packet and from the session's supplement, is superseded as unnecessarily restrictive. Authorisation to
   develop and authorisation to accept are distinct. The post-merge CI stays mandatory evidence; it does not stop
   reversible, isolated development on the tree that was already verified before the merge (the tree of b7d1db1 is
   the one `verify` run 46890243040 checked).
2. **Authorised at once:** PINS-TXN with transactional semantics, interruption recovery and adversarial tests; REP-C
   item 7 and the preparation of item 5; the timeout and retries of the `setup-lean` `apt-get` step; independent
   Python and Rust development evaluators for global residual bounds, with no new certificate kind and no CERTIFIED
   verdict; clean-install adoption testing and interface development; computational optimisation research, exact
   reference implementations, counterexamples, benchmark preparation, mathematical statement design and literature
   research; preparation of the later research work packages and their dependency graph. Isolated scratch worktrees
   where appropriate; no conflicting edits and no duplicated work between agents.
3. **Still binding, in full:**
   1. no acceptance obligation is weakened, skipped or replaced;
   2. ledger row G0-CI stays pending until the actual post-merge results and the comparator acceptance are checked
      and recorded;
   3. no merge, tag, publication, premature pull request, activation of an acceptance manifest, or unsupported
      verification claim;
   4. statement before proof, blind review, the freeze requirements and the exclusive Lean lock stay; no Lean proof
      is written early, in the tree or in scratch;
   5. the inputs of a running baseline build do not change while it runs; parallel agents must not contend for its
      resources, leave stale build products or contaminate a verification environment;
   6. the Python and Rust implementations stay independent; a development evaluator gains no certification authority
      from passing numerical tests;
   7. if the post-merge CI fails: investigate and classify at once, quarantine the affected work, decide which lanes
      can safely continue, and do not discard unrelated research;
   8. the local push gate stays mandatory, with the right toolchain environment, on the exact committed subject;
   9. results are recorded when observed; a pending run is never described as passed.
4. **Scheduling.** Research and implementation keep moving while an external verification dependency is pending;
   long verification windows are used for compatible isolated work that neither compromises the verification
   environment nor breaks review blindness; independent work packages are not chained serially. The mathematical
   research, the computational optimisation, Python and Rust adoption and the scientific workflows proceed beside the
   assurance engineering. The aim is more verified research per unit of time, not CI that merely looks faster.

## How the lead applies it

- "Premature pull request": no pull request is opened before the G0-CI row is closed. Until then a push to the
  working branch runs no CI (rule 18 asks for an open pull request so that CI runs on every push; that part of the
  rule resumes when the row closes). The local push gate runs before every push regardless.
- Agents that do not need Lean work in separate git worktrees or scratch directories and run no `lake`, `lean` or
  `leanchecker`; one Lean build at a time runs in the main checkout, under the lead's control.
- The packet's stop-gate text and the lead's first reading of the supplement are kept in the intake record and the
  log as they were; this record supersedes them from 16:02Z.
