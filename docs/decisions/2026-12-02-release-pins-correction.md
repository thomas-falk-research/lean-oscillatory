<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Release pins: the correction of pull request 31 (2026-12-02)

Written by the lead. The owner's decisions of 2026-12-02 are given in the lead's words (rule 19). The record was
first written with the commit 4f3fecd. It was revised before the merge, in the follow-up commit, after an
independent review of that commit found gaps and claims the code did not support (section "Independent review").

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
- **Two live comments no rule saw.** Comment lines in `examples/consumer/lakefile.toml` and
  `examples/consumer-release/lakefile.toml` still named v0.3.0. The second also described CI jobs, `release-pin`
  and `consumer-release` of `ci.yml`, that the CI redesign of 1cc4921 had removed.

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
9. Put the correction in a new commit. No force-push, no rewritten history, no moved tag, no republication, no
   edit of stamped evidence.
10. Run every applicable check, get fresh `ci` and `verify` runs on the corrected head, and confirm that each
    comparator was actually accepted.
11. Write this record. The owner keeps the merge decision. Session-21 research and wider restructuring stay out
    of this pull request.

## The correction

The correction is two commits on `release/v0.8.0-pins`: 4f3fecd, and a follow-up that answers the independent
review. Both are fast-forwards; nothing was force-pushed.

**One definition: `tools/release_pins.py`.** It holds the managed lines, the classes, the check, the rewrite and
the pins job. Three consumers use it:

- **The check of `tools/check_docs.py`.** Its pins check calls the module's `check`. It no longer has a rule of its
  own.
- **The pins job of `post-release.yml`.** The job now makes one call, `record-release TAG SHA`, which does six
  things:
  1. writes `docs/release-notes/<tag>.commit`; if that file already exists, it must already hold the same commit,
     because a record is never rewritten;
  2. sets the managed lines to the tag;
  3. stages everything;
  4. runs the check;
  5. refuses unless the staged change, compared line by line with HEAD, is exactly that record plus managed lines
     set to the tag;
  6. writes nothing at all if the tag or a managed line is wrong.
- **The file list of `tools/check_release_pin.sh`.** It now reads the managed files from `release_pins.py files`,
  which adds `docs/downstream.md`. Every check the script already made is unchanged, and three new self-test cases
  cover `docs/downstream.md`. The script keeps its own value rule for those files, which is stricter: a value there
  that is neither a tag nor a 40-hex commit is an error. A branch name in one of these files therefore now fails
  both this script and the docs check.

**What counts as a pin.** A pin is a Lake dependency pin with a quoted value, in any form Lake reads:

- the TOML key `rev`, `"rev"` or `'rev'`, then `=` or `:=`, then a basic, literal or multi-line string;
- in a lakefile.lean, `@ git "…"` anywhere;
- in a lakefile.lean, `from git "<url>" @ "…"`.

Whitespace between the parts may include newlines. Every value counts except a placeholder: an empty value, or one
containing `X.Y.Z`, an ellipsis, or one of the characters `<>{}$%*`. Branch names, short or upper-case hashes and
tags are all pins. Every tracked file is scanned as bytes, with no text-or-binary filter.

**Classes.** Every pin has exactly one class, or the check fails:

- **Managed.** Six whole lines, each with a template. The template is the full text of the line; only its `{tag}`
  slots vary, and all slots on a line must hold the same tag. The six lines are:
  - the pin lines of `README.md`, `docs/downstream.md` and `docs/policy.md`;
  - the pin line and the release-notes comment of `examples/consumer-release/lakefile.toml`;
  - the instruction comment of `examples/consumer/lakefile.toml`.

  The check requires each template to match exactly one line of its file. Every managed line must name the latest
  release recorded by a tracked `docs/release-notes/<tag>.commit`, and every release-notes file a managed line
  names must be tracked. A line that differs from its template only inside the `{tag}` slots is reported as
  malformed; any other difference is reported as a missing managed line.
- **Record.** These are the record kinds that CONTRIBUTING.md says are never edited, and the frozen evidence:
  - session logs: `docs/progress/`;
  - decision memos: `docs/decisions/`;
  - pre-registrations: `docs/prereg/`;
  - replay records: `docs/replay/`;
  - release notes: `docs/release-notes/`;
  - review answers: `review/`;
  - result files: `numerics/results-*` and `python/tests/differential-*.txt`;
  - frozen evidence: `OscInt/Statements/`, `Challenge.lean`, `Challenge/`, `stamps/` and `anchors/`.

  The attribution-block list of 2026-11-19 (`docs/replay/2026-11-19-attribution-blocks.txt`) contains these kinds.
  It also names `tools/src/sys.rs` and `tools/attribution_blocks.py`, which are living source files that carry the
  attribution constants, not records. Record pins are history: they are never rewritten and never checked for
  currency.
- **Tooling.** Named files whose pins are test data: `tools/check_release_pin.sh` and `tools/test_release_pins.py`.
- **Third-party.** `lakefile.toml`, whose pin is Mathlib's.

The check does not detect an edit to a record; it only classifies pins. Records are protected because the rewrite
never writes them, and because `record-release` refuses any staged change outside the managed lines and the new
commit record.

**Two limits, by design.**

- Main's pins must name the latest recorded release. The pins job for an older release (a backport, which this
  repository has not had) therefore stops at the check rather than moving the pins backwards.
- The `consumer-release` job of `post-release.yml` still edits the pin value with `sed` in its throwaway checkout of
  the tag. A re-check of an older tag runs on a tree that does not have `release_pins.py`.

**Changes to the tree, against 0dc4d35:**

- `docs/progress/2026-11-30-session20-log.md` restored from ba6df4c. Its blob is e6806c3c, the same as at
  ba6df4c; it was 302450cb at 0dc4d35. The file no longer differs from `main`.
- The two example comments updated. `examples/consumer/lakefile.toml` now names v0.8.0. In
  `examples/consumer-release/lakefile.toml` the comment now describes the job that actually builds this example:
  `consumer-release` of `post-release.yml`, run after its `check` job, which runs the checker on every proved
  statement. It also names the v0.8.0 release notes.
- New files: `tools/release_pins.py` and `tools/test_release_pins.py`.
- Changed: `tools/check_docs.py`, `tools/check_release_pin.sh`, `.github/workflows/post-release.yml`, the `Makefile`
  (`docs-check` runs the new tests) and one sentence of CONTRIBUTING.md.

## Independent review

A fresh-context reviewer read 4f3fecd against the owner's requirements, without the lead's conclusions. It found no
blocker. Its findings, in the lead's words, and what changed:

1. **MAJOR: the scan missed pin forms Lake reads.** These passed undetected:
   - a lakefile.lean `@` with its value on the next line;
   - `@ git"…"` with no space;
   - quoted TOML keys;
   - triple-quoted strings;
   - `:=`;
   - non-tag values (a branch name, a short or upper-case hash).

   Its `git grep -I` prefilter also skipped files that git treats as binary. **Changed:** the definition of a pin
   above, and a scan of every tracked file as bytes.
2. **MAJOR: the tests could pass with key behaviour broken.** Three mutants survived the suite: bare `@ "…"` not
   counted, only the first pin of a line counted, and frozen evidence dropped from the record classes. The
   workflow's own lines were not tested. **Changed:**
   - cases for every pin form above and for files that are not UTF-8, hold a NUL byte or are marked `-diff`;
   - two pins on one line;
   - every frozen-evidence and result-record class;
   - `record-release` end to end and its refusals;
   - a check that the workflow changes pins only through `record-release`.
3. **MAJOR: a result-record class was missing.** `python/tests/differential-*.txt` is in the 2026-11-19 list. A pin
   there was reported as unclassified, with advice to make it managed, which is the wrong fix. **Changed:** the
   class was added.
4. **MINOR: two rules for what a pin value is.** **Changed:** documented as above, and the module's docstring
   corrected. It had claimed both used the same rule.
5. **MINOR: the managed consumer comment described CI that no longer exists.** **Changed:** rewritten as described
   above.
6. **MINOR: this record implied that the check detects edits to records.** **Changed:** it says above what protects
   records.
7. **MINOR: the workflow's guard compared file names only.** An extra edit inside a managed file passed, and an
   existing commit record holding another commit was overwritten. **Changed:** the line-level guard and the record
   rule of `record-release`. The backport limit is now documented.
8. **NIT: a non-UTF-8 tracked file crashed the check.** **Changed:** files are now scanned as bytes, and a managed
   file that is not UTF-8 is reported as a problem.
9. **NIT: the tag pattern accepted non-ASCII digits.** **Changed:** ASCII digits only.
10. **NIT: this record overstated what the check reports as malformed.** **Changed:** worded as above.

## Evidence

All of these ran on the tree of the follow-up commit, before it was made:

- **`python3 -I tools/test_release_pins.py`: 79 of 79 cases pass, in about 30 seconds.** Every rewrite and check in it
  runs the real command line on a disposable git repository. The test only reads the checkout it runs in, to copy
  its files. A scope oracle written in the test, independently of the module, judges each rewrite against the
  committed state. On a full copy of this tree:
  - the check passes;
  - a rewrite to a release v9.9.9 changes only managed lines and leaves the session-20 record byte for byte;
  - `record-release v9.9.9` stages exactly the commit record and the five managed files, and the session-20 record
    stays byte for byte;
  - a second run of either changes nothing.

  The control runs the rewrite `post-release.yml` used until now, kept verbatim in the test, on the same tree with
  the pins at v0.7.0. It reproduces the corrupted row byte for byte (ca5cc474…b037). The scope oracle flags the
  change to the record. The new check also rejects that result, but only because two managed lines the old rewrite
  never touched are stale. On the same state the new rewrite keeps the row as written (806392fb…9d77).
- **A mutation run of the test suite: 18 of 18 single defects detected.** Each defect was planted in a disposable copy
  of the repository and had to compile. The run includes:
  - the review's three surviving mutants;
  - disabling the guard;
  - accepting an existing record of another commit;
  - any-Unicode-digit tags;
  - skipping files with a NUL byte;
  - unread multi-line strings;
  - branch names taken for placeholders;
  - unread quoted keys.

  The harness is outside the tree (SHA-256 36fd88e7…). Two earlier mistakes:
  - A first harness, for 4f3fecd, counted a mutant that did not compile as detected; compilation is now a
    precondition.
  - The digits mutant showed that one case ran `rewrite` on the checkout the test runs in. A regression there would
    have rewritten that checkout. The case now uses a disposable repository.
- **`tools/check_docs.py --self-test`: 10 of 10, and all six checks of `tools/check_docs.py .` pass.**
  `tools/release_pins.py check`: PASS, with 6 managed lines and latest recorded release v0.8.0. All 66 pins in the
  5217 tracked files are classified:
  - 5 on managed lines (the sixth managed line, the release-notes comment, holds no pin);
  - 9 in records: the restored session-20 row, the six release notes and two replay records;
  - 51 test data in the two tooling files;
  - 1 third-party: Mathlib.
- **`tools/check_release_pin.sh --self-test`: 39 cases pass.** The real run against `origin` passes: tag `v0.8.0` →
  ba6df4c as recorded, contained in HEAD, and the notes' SHA-256 rows match.
- **actionlint v1.7.7, the version CI pins: no finding on any workflow.** Standalone shellcheck 0.9.0 reports the same
  findings for `tools/check_release_pin.sh` as for `main`'s copy; none is at warning level.

## Subject and later evidence

Four things can only be recorded after a commit exists: its hash, the push gate, the `ci` and `verify` runs of the
pull request's final head, and the comparator check of that verify run (every comparator accepted against its pin).
Owner decision 3 of 2026-12-01 says CI results are never recorded as a claim inside the commit they test. They are
recorded, for 4f3fecd and for the final head, in the session log on the branch `claude/nice-johnson-1vq2nh`.

## Not in this pull request

- A lesson on records and repository-wide rewrites. Rule files change through their own procedure.
- The wider post-release work (REP-C) and the research programme.
