<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decisions of 2026-12-02 (session 21, second directive): REP-C item 5, lessons, FRG C-1, CI evidence

Recorded by the lead, in the lead's words (rule 19, lessons 46), from an owner directive with an external review
supplement, received at about 19:41Z on 2026-12-02 while the lead was applying the post-proof answers of batch CONE.
Where this record and the directive differ, the directive governs; the lead corrects this record. Earlier decisions
of the session: `docs/decisions/2026-12-02-session21-g0-development-authorisation.md`.

## What is decided

1. **CI evidence.** The external review read pull request 32 at dcb082b: `ci` run 46949275624 (`tools` passed,
   `quick` failed, `consumer` running), `verify` run 46949275575 (static passed; the full jobs skipped on a draft).
   The lead re-fetches the current results, records the exact tested commits and investigates the documentation
   failure, without rewriting a record and without weakening the path check. `tools/check_docs.py` searches history
   with `--all`, so a reference that exists only on a local scratch branch satisfies a check that fails in a clean
   checkout: the history check becomes relative to the subject, with a regression for a path that exists only on an
   unrelated local branch. No empty commit to start CI; stable checkpoints, so that qualification runs can finish.
2. **REP-C item 5, the six questions of `docs/design/2026-12-02-repc5-consumer-coverage.md`:**
   1. Option (ii): the coordinated harness runs the stronger positive invocation once and validates its live
      evidence. A receipt generated earlier never replaces that execution.
   2. An opt-in structured evidence mode in `tools/oscint_check.py`: default output, exit semantics and documented
      legacy behaviour stay, except for the pinning corrections of point 5. It records exact statement and module
      identities, per-module kernel results, dependency closures, commitment results, the invocation and the observed
      exit status; identity sets are checked, not counts alone. `--fast` does not print its dependency-closure
      lists today: the verifier must actually obtain that evidence, not assume it.
   3. The additional positive invocation stays in the release-candidate path until that path is qualified and
      separately approved; both invocations stay during development qualification; release publication
      requirements do not change.
   4. Existing controls may be strengthened: the attribution-block mutation must succeed and the removal of the
      intended bytes is verified; exact full-positive verdict semantics and complete evidence; for a negative control
      the intended failure class or expected failure set, not a blanket single-error requirement. Every control
      keeps its purpose, its expected outcome and its ability to detect defects.
   5. Independent digest checking: in development CI the expected registry bytes come from the exact immutable Git
      subject, independently of the working-tree file, with the subject and the success of the Git operation
      validated; for release candidates the validated release-notes pin; external consumers keep independently
      obtained release pins. An explicitly supplied empty expected digest is rejected; documented omission semantics
      stay; the same byte buffer is hashed and parsed; committed-byte identity is kept apart from independent
      acceptance authorisation.
   6. Three representative successful qualification runs, on clean runners where feasible; no premature merge or
      release to obtain other event types; the old invocation stays until coverage equivalence, the required
      mutations and actual results are established; raw evidence, structured records and measured overhead are kept
      as artifacts, which are records and not authorisation for a later shortcut. The job identity, trust
      boundaries, permissions and the 180-minute timeout stay until measured qualification justifies a change.
3. **Additional requirement for item 5.** The checker runs `lake exe oscint-commit-env` after the kernel replay,
   which can rebuild products. Statement checks, kernel replay and commitment calculation must concern the same
   identified compiled inputs: the commitment executable is prepared before the verification boundary where
   appropriate, the relevant inputs are verified unchanged, and an unexplained rebuild or substitution is rejected;
   the same for the later control-library build. No wider trust boundary for the sake of run time.
4. **CONE and RESG.** CONE continues through proof, replay, post-proof review, anchoring and acceptance, with
   "proved in Lean; replay pending" until the evidence exists. Exclusive verification and review windows are
   protected; the actual Lean process intervals of the isolated worktrees are reconciled against the rules and the
   decision on the gate, and any deviation is recorded. RESG continues through sanity controls, registration,
   numeric test, freeze and blind review; the separately supplied causal residual refinement is reconciled before
   the relevant statement is frozen, without modifying a frozen specification or a registered protocol. The residual
   evaluators stay development backends; the version-0 fixtures and the independence of the implementations are
   preserved.
5. **PINS-TXN.** The fix round and a fresh independent review continue; the two BLOCKER and two MAJOR findings bind.
   Recovery must not race a surviving child that can update the live index; preferred: the candidate index prepared
   completely in private, then a controlled transaction and index-lock protocol. Absence is distinguished from I/O
   failure; recovery journals and permitted paths are validated; a moved HEAD and external modifications are
   detected; recoverable evidence is kept on ambiguous failures; the corrected recovery protocol is fault-injected at
   its boundaries. No push until the findings are resolved.
6. **Lessons.** The five lessons proposed in the hand-off are approved through the rule-file procedure. Two more
   are to be addressed: a producer's exit status is preserved through logging pipelines; and subject-specific
   evidence checks cannot be satisfied by unrelated scratch references. Earlier deviations stay visible; a failed
   run is neither erased nor reread as success.
7. **FRG C-1.** The external review compared 66657ae and e782271: the second changes only `docs/proof-FRG.md`, eight
   Markdown escape characters on two lines; removing them restores the lines exactly; no Lean source changed. A
   case-specific disposition of C-1 is authorised for continued acceptance-provenance qualification. It is not a
   general waiver of rule 4, and the recorded process breach stays. The fresh acceptance review confirms the affected
   evidence, the exact subject identities, the review provenance and the absence of contamination of acceptance
   inputs. The FRG proof programme is not repeated.
8. **HOP-E stays gated.** Activation needs ACCEPT-R14, the accepted scoped manifest, contract conformance,
   activation-build evidence, independent implementations and every other approved condition, actually satisfied.
9. The owner's REP-C order continues beside the mathematical research, the computational optimisation and adoption;
   later independent work is prepared without blocking on unrelated verification. Merge, tag, publication and
   release authorisation stay the owner's.

## How the lead applies it

- Point 1: the failure on dcb082b is the lead's rule-14 breach on two intermediate commits (the route answers cited
  two files that entered with the next commit); the record is not rewritten, and the current head has the files.
  The check's change and its regression go in with their own review.
- Point 4, "separately supplied causal residual refinement": the lead has, in this session, only the revised packet,
  whose mathematical-extension addendum gives the piecewise causal forms (start bounds `B_j`, jumps, and the dual
  bound `Σ_j √D_j (B_j + √(E_j/2))`). If the owner means another document, it has not reached the session; the lead
  asks, and freezes no residual statement before the answer.
- Point 7: recorded in the ledger (OWNER-OPEN) as decided; the disposition is applied when the acceptance producer's
  fresh review runs, which still waits for the R14 archive.
