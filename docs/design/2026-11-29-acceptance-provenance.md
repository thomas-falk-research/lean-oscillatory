<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Design: acceptance provenance, so that `proved_by` alone is never read as acceptance (2026-11-29, for the owner)

Written by the lead after the owner's decision of 2026-11-29 (item 3 of that decision asks for a design under which a
statement's proving theorem alone is never taken for a completed acceptance; paraphrased here, finding m7 of the PRP
claims review). Status: design; nothing below changes a checker, the statement list's
format or a trust rule until the owner decides. What is already in force is listed in section 4.

## 1. The gap

`stamps/statements.json` (format `oscint-statements 1`) gives each pinned statement a `proved_by` name. `make
statements` sets it as soon as a theorem of that name exists in the build and has the statement's type: in batch FRG
that was commit dea3bd8, before the post-proof reviews (answered at d634a12) and before the isolated replay (record
`docs/replay/2026-11-29-session18-verify-all.txt`, of 8240068). The certificate contract (0.1 rev 3, 0.2) treats a
non-empty `proved_by` as "machine-checked" (rule 5) and prints rung L4. So a checker given the list of dea3bd8 would
have certified against a statement that was proved in a build but not yet replayed by six kernels, compared by the
comparator in isolation, or reviewed after its proof. `docs/STATUS.md` records the difference ("proved in Lean;
replay pending" against "machine-checked as stated"), and `make docs-check` ties those words to replay records, but no
machine-readable artifact that a checker or a downstream consumer reads carries it.

Three facts make the gap real rather than theoretical: the README told users to pin `stamps/statements.json` at an
unreleased commit (corrected in session 18, finding C-2); a release is cut from main, which only receives replayed
work, but a commit on a development branch is not; and the next kinds (`hop-entry`) are meant for consumers who will
not read STATUS.

## 2. Options

**A. A field in the statement list** (`oscint-statements 2`): each entry gains `accepted: {record, commit,
log_sha256, answers, answers_stamp}` or `null`. Simple for a consumer (one file, one hash). Cost: a format change of
the list every consumer pins; the list's hash then changes at every acceptance, after the proofs, so a list pinned in
release notes is a different artifact from the one the proofs produced; the generator must verify replay records,
which moves trust into `tools/src/bin/statements.rs`.

**B. A separate acceptance manifest**, a file `acceptance.json` beside the statement list in `stamps/` (format `oscint-acceptance 1`), append-only: one entry
per accepted statement, `{label, name, commitment, proved_by, record, replay_commit, log_sha256, answers,
answers_stamp}`, added only in a commit after the replay record is committed. A tool `acceptance check` verifies each
entry from the repository alone: the record exists and its embedded log hashes to `log_sha256`; `replay_commit` is
an ancestor of HEAD and the statement file's SHA-256 at `replay_commit` equals the pinned one; the log has the
statement's `commit: … matches its stamp` line, its `TYPE-OK <proved_by> : <name>` line and `RESULT PASS`; the
answers file and its stamp exist and the stamp verifies. Checkers of a later contract version take an optional pinned
manifest (`--acceptance FILE --expect-acceptance-sha256 HEX`) and print a verdict key `accepted` (`true`, `false`, or
`null` when no manifest was given); a kind may require `accepted: true` for CERTIFIED.
Cost: a second pinned file for consumers that want acceptance; a contract version (0.3).

**C. Status quo plus controls:** keep the list as it is, rely on STATUS.md and docs-check, and gate new kinds in code
(section 4). Cost: nothing machine-readable for a consumer; acceptance of a new statement still needs a code change
to un-gate a kind.

## 3. Recommendation

B. It leaves the format and the hash of `stamps/statements.json` unchanged (every v0.1 and v0.2 consumer is
unaffected), makes acceptance an artifact of its own with its own pin, written only after the evidence exists, and
checkable by a stranger from the repository. Order of work after an owner decision: (1) the manifest format and
`acceptance check` with planted controls (a record with a tampered log, a replay commit that is not an ancestor, a
statement file changed after the replay, a missing TYPE-OK line, an unverifiable answers stamp); (2) backfill entries
for the 110 statements from the existing replay records (each statement is covered by at least one record that
`docs/STATUS.md` cites); (3) contract 0.3: the `accepted` verdict key, required for CERTIFIED by kinds added from 0.3
on (`hop-entry` first), optional for the four kinds of 0.1 so that their verdicts do not change; (4) the release
procedure pins both files.

What B cannot do: it records that the project's own acceptance protocol ran and passed; it does not make the
statements' fidelity reviews human, it does not prove the checkers, and a manifest pinned by hash is only as good as
the source of the hash (as for the statement list, contract section 1).

## 4. In force now, without an owner decision

- The new kind `hop-entry` is gated in the checkers' code (from version 0.4.0, commit 9cbe4e4; when this section was
  first written the gate was only specified): until its statement HOP-E has passed the whole acceptance protocol
  (post-proof and claims reviews answered and stamped, an isolated replay record) and the owner has decided this
  design, a checker never answers CERTIFIED for it, whatever `proved_by` says (`docs/contract/certificate-v0.2.md`,
  section 8). The case is already real: the proofs commit of batch PRP set `proved_by` for HOP-E before its replay.
- `make docs-check` gains a control that the README's statement counts and its proved-versus-replayed wording agree
  with `stamps/statements.json` and `docs/STATUS.md`.
- `docs/STATUS.md` remains the place where a statement's acceptance is stated, derived from evidence files.
