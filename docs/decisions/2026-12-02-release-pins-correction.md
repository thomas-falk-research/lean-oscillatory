<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Release pins: the correction of pull request 31 (2026-12-02)

Written by the lead. The owner's decisions of 2026-12-02 are given in the lead's words (rule 19).

## What happened

Release v0.8.0 was published on 2026-12-02 at 05:16:49 UTC (tag `v0.8.0` on ba6df4c). `post-release.yml` run
46815947021 then opened pull request 31 with one commit, 0dc4d35, on `main` at ba6df4c. The commit recorded
`docs/release-notes/v0.8.0.commit` and moved the pin to v0.8.0 in `README.md`, `docs/downstream.md`,
`docs/policy.md` and `examples/consumer-release/lakefile.toml`. These five changes were correct and stay.

It also changed a record. Row "01:31–01:45" of `docs/progress/2026-11-30-session20-log.md` (line 201) says that
during the release preparation the install lines kept the v0.7.0 pin until the release existed, as they had for
v0.7.0. The commit turned both mentions of v0.7.0 into v0.8.0, which made the row false. CONTRIBUTING.md
("Hard rules") says that records are never edited. The SHA-256 of the row's bytes (without the newline) is
806392fb…9d77 as written and ca5cc474…b037 after the commit. All checks of the pull request were green. The lead
found the change by reading the diff when the owner asked whether to merge, and the owner held the merge.

## Why

- **Two scope rules, both wider than the live pins.** The rewrite in `post-release.yml` took every tracked
  `README.md` and `docs/**/*.md` outside `docs/release-notes/` that held a `rev = "vX.Y.Z"` line. On each such
  line it replaced every version number, not only the pin. `tools/check_docs.py` used the same scope for its pins
  check. Because the check required the same scope, putting the old row back alone would have failed it.
- **The scope included records.** Session logs, decision memos, pre-registrations and similar records sat inside
  that scope. No record had quoted the pin syntax before: the pins commits of v0.4.0 to v0.7.0 changed no record.
  The lead's own row of 2026-12-01 was the first to do so.
- **A third, separate list.** `tools/check_release_pin.sh` scanned a fixed list of four files, which left out
  `docs/downstream.md`. That file was also missed by the v0.5.0 pins pull request.
- **Two live instructions no rule saw.** Comment lines in `examples/consumer/lakefile.toml` and
  `examples/consumer-release/lakefile.toml` still named v0.3.0. One told a downstream project which pin to write;
  the other named the release notes that the CI job checks against.

## The owner's decisions of 2026-12-02

1. Correct pull request 31 before it is merged. Do not merge it as it stood. The published release, its tag and
   its assets do not change. The five correct changes stay.
2. Restore the session-20 log byte for byte from ba6df4c, with equal blob identity. The pull request's final diff
   against `main` contains no change to that record.
3. Define the managed release pins once. The post-release rewrite and the documentation check both use that
   definition, rather than two separate scope rules that drift apart.
4. Protect every class of historical and immutable record, consistent with CONTRIBUTING.md and earlier owner
   decisions.
5. Change only the live OscInt pin and the release-note references tied to it. Other version numbers, historical
   quotations and third-party pins on the same line or in the same file stay as they are.
6. Fail closed on any pin that has no class, so that a new installation instruction cannot be missed silently.
7. Bring `tools/check_release_pin.sh` in line with the definition, `docs/downstream.md` included, and keep every
   check it already makes.
8. Write adversarial regression tests that run the real rewrite on disposable repositories.
9. Put the correction in one new commit. No force-push, no rewritten history, no moved tag, no republication, no
   edit of stamped evidence.
10. Run every applicable check, get fresh `ci` and `verify` runs on the corrected head, and confirm that each
    comparator was actually accepted.
11. Write this record. The owner keeps the merge decision. Session-21 research and wider restructuring stay out
    of this pull request.

## The correction

**One definition: `tools/release_pins.py`.** It holds the managed lines, the classes, the check and the rewrite.
Three consumers use it:

- **The check of `tools/check_docs.py`.** Its pins check calls the module's `check`. It no longer has a rule of its
  own.
- **The rewrite in `post-release.yml`.** The pins job runs the module's `rewrite`, stages the result, then runs
  `check`. It refuses to commit if any staged file is outside the managed files and the new
  `docs/release-notes/<tag>.commit`.
- **The file list of `tools/check_release_pin.sh`.** It now reads the managed files from `release_pins.py files`,
  which adds `docs/downstream.md`. Every check the script already made is unchanged, and three new self-test cases
  cover `docs/downstream.md`.

**Classes.** A pin is a Lake pin, written as `rev = …` or `@ git …`, whose value is a release tag or a 40-hex commit.
Every pin in a tracked text file has exactly one class, or the check fails:

- **Managed.** Six whole lines, each with a template. The template is the full text of the line; only its `{tag}`
  slots vary, and all slots on a line must hold the same tag. The six lines are:
  - the pin lines of `README.md`, `docs/downstream.md` and `docs/policy.md`;
  - the pin line and the release-notes comment of `examples/consumer-release/lakefile.toml`;
  - the instruction comment of `examples/consumer/lakefile.toml`.

  The check requires each template to match exactly one line of its file. Every managed line must name the
  latest release recorded by a tracked `docs/release-notes/<tag>.commit`, and every release-notes file a managed
  line names must be tracked. A line that resembles a template but does not match it exactly is reported as
  malformed.
- **Record.** These are the record kinds that CONTRIBUTING.md says are never edited, and the frozen evidence:
  - session logs: `docs/progress/`;
  - decision memos: `docs/decisions/`;
  - pre-registrations: `docs/prereg/`;
  - replay records: `docs/replay/`;
  - release notes: `docs/release-notes/`;
  - review answers: `review/`;
  - result files: `numerics/results-*`;
  - frozen evidence: `OscInt/Statements/`, `Challenge.lean`, `Challenge/`, `stamps/` and `anchors/`.

  These match the kinds of files in the attribution-block list of 2026-11-19
  (`docs/replay/2026-11-19-attribution-blocks.txt`). Their pins are history: they are never rewritten and never
  checked for currency.
- **Tooling.** Named files whose pins are test data: `tools/check_release_pin.sh` and `tools/test_release_pins.py`.
- **Third-party.** `lakefile.toml`, whose pin is Mathlib's.

**The rewrite.** It validates the tag (vX.Y.Z) and every managed location first, and writes nothing if anything is
wrong. It then replaces each managed line with its template filled in with the new tag. No other line or file is
written, and a second run changes nothing.

**Kept as it was.** The `consumer-release` job of `post-release.yml` still edits the pin value with `sed` in its
throwaway checkout of the tag. A re-check of an older tag runs on a tree that does not have `release_pins.py`.

**Changes to the tree, against 0dc4d35:**

- `docs/progress/2026-11-30-session20-log.md` restored from ba6df4c. Its blob is e6806c3c, the same as at
  ba6df4c; it was 302450cb at 0dc4d35. The file no longer differs from `main`.
- The two stale comment lines set to v0.8.0, by running `release_pins.py rewrite v0.8.0` itself. It changed those
  two lines and nothing else.
- New files: `tools/release_pins.py` and `tools/test_release_pins.py`.
- Changed: `tools/check_docs.py`, `tools/check_release_pin.sh`, `.github/workflows/post-release.yml`, the `Makefile`
  (`docs-check` runs the new tests) and one sentence of CONTRIBUTING.md.

## Evidence

All of these ran on the tree of the commit that adds this record, before it was made:

- **`python3 -I tools/test_release_pins.py`: 48 of 48 cases pass, in about 8 seconds.** Every rewrite and check in it
  runs the real command line on a disposable git repository. A scope oracle written in the test, independently of
  the module, judges each rewrite against the committed state. The cases:
  - the definition and the `files` list;
  - a valid tree, a rewrite, and a second rewrite that changes nothing;
  - historical pins in progress, decision, pre-registration, replay, review and result records, which are
    classified and left byte for byte;
  - a stale pin at each of the six managed lines;
  - six unclassified new pin locations, in different syntaxes, and a second pin in a managed file;
  - placeholders, which are not pins;
  - unrelated version numbers on a managed file's other lines and inside a managed line;
  - missing, malformed, mismatched, duplicated and reworded managed lines, and five invalid tags; in every one of
    these the rewrite writes nothing;
  - missing release notes and missing commit records;
  - a full copy of this tree, rewritten to a release v9.9.9. Only managed lines change, the session-20 record stays
    byte for byte, the check passes, and a second run changes nothing.

  The control runs the rewrite `post-release.yml` used until now, kept verbatim in the test, on the same tree with
  the pins at v0.7.0. It reproduces the corrupted row byte for byte (ca5cc474…b037). The scope oracle flags the
  record, and the new check rejects the result. On the same state the new rewrite keeps the row as written
  (806392fb…9d77).
- **A mutation run of the test suite: 8 of 8 planted defects detected.** Each defect was planted in a disposable copy
  of the repository and had to compile. The defects:
  - a line-wide substitution inside managed lines;
  - no record class for session logs;
  - unclassified pins ignored;
  - staleness not checked;
  - the first match winning on a duplicated line;
  - a rewrite that writes every managed file and appends a newline;
  - `docs/downstream.md` dropped from the definition;
  - release-notes references not checked.

  A first version of the harness counted a mutant that failed to compile as detected. The lead found this and made
  compilation a precondition.
- **The pins lines of `post-release.yml`, run verbatim.** The lines were extracted from the workflow and run in
  disposable copies of this tree, starting from the state `main` was in before the pins job (pins at v0.7.0, no
  `v0.8.0.commit`), with `TAG` v0.8.0 and `SHA` ba6df4c:
  - exit 0. The commit would hold exactly `README.md`, `docs/downstream.md`, `docs/policy.md`,
    `docs/release-notes/v0.8.0.commit` and the two consumer lakefiles, and the session-20 log is unchanged;
  - with an unrelated file also edited, the guard stops the job with exit 1 and names the file;
  - with an unclassified new pin in a document, the check stops the job with exit 1.
- **`tools/check_docs.py --self-test`: 10 of 10.** The pins control now uses the real definition and covers one stale
  managed line and one unclassified pin.
- **`tools/check_docs.py .`: all six checks pass.** `tools/release_pins.py check`: PASS, with 6 managed lines and
  latest recorded release v0.8.0. All 42 pins in tracked files are classified:
  - 5 on managed lines (the sixth managed line, the release-notes comment, holds no pin);
  - 9 in records: the restored session-20 row, the six release notes and two replay records;
  - 27 test data in the two tooling files;
  - 1 third-party: Mathlib.
- **`tools/check_release_pin.sh --self-test`: 39 cases pass.** The real run against `origin` passes: tag `v0.8.0` →
  ba6df4c as recorded, contained in HEAD, and the notes' SHA-256 rows match.
- **actionlint v1.7.7, the version CI pins: no finding on any workflow.** Standalone shellcheck 0.9.0 reports the same
  findings for `tools/check_release_pin.sh` as for `main`'s copy; none is at warning level.

## Subject and later evidence

The correction is one new commit on `release/v0.8.0-pins`, with 0dc4d35 as its parent. Four things can only be
recorded after the commit exists: its hash, the push gate, the `ci` and `verify` runs of the pull request's new
head, and the comparator check of that verify run (every comparator accepted against its pin). Owner decision 3 of
2026-12-01 says CI results are never recorded as a claim inside the commit they test. They are recorded in the
session log on the branch `claude/nice-johnson-1vq2nh`.

## Not in this pull request

- A lesson on records and repository-wide rewrites. Rule files change through their own procedure.
- The wider post-release work (REP-C) and the research programme.
