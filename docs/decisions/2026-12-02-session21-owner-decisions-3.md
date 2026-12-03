<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Owner decisions of 2026-12-02 and 2026-12-03 (session 21, later directives): residual batch, portability, PINS-TXN, LCOMP, preservation

Recorded by the lead, in the lead's words (rule 19, lessons 46), from owner messages received during the acceptance
replay of batch CONE (about 20:55Z, 21:12Z, 22:05Z, 22:15Z and 22:20Z on 2026-12-02) and written into the tree on
2026-12-03, after the replay had been cut off. Where this record and the messages differ, the messages govern; the
lead corrects this record. Earlier: `docs/decisions/2026-12-02-session21-owner-decisions-2.md`.

## What is decided

1. **Residual batch RESG.** The "separately supplied causal residual refinement" is a new external contribution,
   delivered as a private supplement with a companion script (intake:
   `review/2026-12-02-session21-supplements-answers.md`). The lead's partial-time form of RES-G and weighted-energy
   form of RES-D are approved for the unfrozen batch. The supplement's causal cross-energy `J` is complementary to
   the weighted bound; both within-cell inequalities go into RESG if the formal route is tractable, otherwise `J`
   becomes a later extension. The lead's reconciliation (both in the batch) was accepted on 2026-12-02 ("retain the
   current draft scope"). The piecewise construction is a separate extension; the sharper sensitivity coupling
   `1/√3` goes to the SWEEP/SENS lane. The earlier sanity and exploration evidence stays as evidence about its own
   subject; the affected sanity interfaces, plants and the numeric test are updated before registration and the
   first registered run. No change to the frozen evaluator specification, its fixtures, any certificate kind or gate.
2. **Release portability.** The stricter checksum grammar of the reworked `tools/publish_release.sh` is approved if
   it accepts the exact `SHA256SUMS` files of the last two release candidates, keeps every trust and publication
   check and passes a fresh independent review. Exact asset identity and safe filesystem types are required
   (symlinks, directories, unexpected files and traversal refused); the Git-subject byte comparisons and the
   attestation checks stay. Simulated BSD userlands do not establish macOS compatibility: that limit is recorded and
   an offline self-test is prepared for the owner's Mac. The unrelated hunk in `release-candidate.yml` is dropped;
   the release workflow's verification semantics do not change. `tools/release_preflight.sh` is a separate follow-up.
3. **PINS-TXN.** Round 3: the candidate index is prepared completely in private and installed by a controlled
   index-lock protocol; no live `git add -A` in the commit phase. The cleanup of an unarmed journal rests on the
   invariant that no live mutation happens before a complete, validated journal is armed; that ordering is tested;
   process-crash recovery is kept apart from any filesystem-durability claim. `recover --abandon` is not a
   release-check bypass: it is neither rollback nor completion, evidence is preserved or quarantined, and validation
   or manual repair is required before an ambiguous checkout counts as safe. Controls: abandonment of a mixed state;
   malformed or forged journals; wrong created-file records; index-lock conflicts; interrupted journal publication;
   disk-full failures; a moved HEAD; external modifications. Fresh review and crash-state enumeration continue; no
   push until the blocking and major findings are resolved.
4. **LCOMP.** The unfrozen preparation continues. For the structural-zero statement without a Hermitian hypothesis
   the projection argument is to be investigated when Lean is free (the indicator of a lattice coset is a bounded
   projection that commutes with `H`; FRG-E uniqueness); no proof code before the freeze. Composite-modulus
   witnesses stay, with a control such as `L = 4ℤ`, displacement 2. Off-coset structural zeros are kept apart from
   cancellations within a component. A further private reference result (integer witness: with `F = W/m`,
   `WB = mI`, `R = mI − BW`, membership iff `Rx = 0` and `m ∣ Wx`, and `(Rx, Wx mod m)` as a complete coset key) is
   used in the design if useful, without widening the immediate proof batch. Prior art named by the owner: Song and
   Lin, arXiv:2608.10643; Sett and others, doi:10.1007/s11128-019-2267-9; Kannan and Bachem,
   doi:10.1137/0208040. No novelty is claimed; the prior-art investigation is completed before any such claim.
5. **Scheduling.** Compatible non-Lean work continues during an isolated replay; no stand-in Lean or Lake
   executables then. REP-C item 5, the qualification after it, RESG, LCOMP and the other approved lanes continue in
   dependency order without further approval cycles.
6. **Preservation (weekly limit).** Durable preservation took priority: frequent commits and pushes; PINS-TXN and a
   session continuity archive exported privately to the owner, with manifest, checksums, identities and restart
   instructions, verified before hand-over; a read-only snapshot of the running replay labelled in progress and not
   acceptance evidence, without interrupting the replay or changing its checkout. This authorises preservation, not
   acceptance, integration or publication. The request for frequent backups is **not** a general waiver of the
   privacy restrictions, the push gate, independent review or acceptance requirements: the ungated backup pushes are
   recorded as narrowly scoped process deviations; the backup branches are audited for private material, their
   history is not rewritten, and they are not merged wholesale; public pushes stay subject to the gates, and private
   owner-held archives are used when an isolated replay prevents the gates from running. After the replay ends, its
   complete evidence and the hand-off come before another expensive verification cycle.

## How the lead applied it

- Point 6: five backup branches were pushed without the gate between 22:05Z and 22:20Z on 2026-12-02 (session log);
  the PINS-TXN snapshot among them was pushed publicly on the owner's "save/push immediately", before the owner's
  preference for a private archive arrived. The audit found no personal data and no private text, and
  container-local paths in two files. Three private archives were delivered and verified. Deleting a backup branch
  is the owner's decision.
- Points 1 to 4: see the session log rows of 2026-12-02 entered on 2026-12-03, and the ledger.
