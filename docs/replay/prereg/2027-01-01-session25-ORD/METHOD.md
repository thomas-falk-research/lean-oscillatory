<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Replay checks, version 2: a verified registration, four registered checks, the record after the run, 91 planted controls

Written by the session-23 lead on 2026-12-06, under the owner's decision of the same day
(`docs/decisions/2026-12-06-session23-owner-approval-and-closeout.md`, point 3). This directory is the checking method
for the next acceptance replay. A replay registers copies of these files, with its own subject and configuration, as
the session-23 replay registered version 1. The session-23 registration
(`docs/replay/prereg/2026-12-05-session23-USIM/`), its results and its post-hoc check stay as they are.

Two fresh-context reviews examined drafts of version 2 on 2026-12-06. The first found four major and six minor problems;
the second, of the amended draft, found five minor ones and no major one. Each finding was answered, by a change or by
a stated limit: `REVIEWS.md` gives each finding and its disposition in the lead's words, and `KNOWN-UNDETECTED.md`
records, one by one, the alterations that still pass. The reports themselves are private.

Integrating version 2 into the repository is not a use of it: no new full replay has been run under it. The first
acceptance replay that registers it is its first real use.

## 1. What changed from version 1

Version 1 was the session-23 registration: `run.py`, three checks and 51 planted controls (families A to D). The
fresh-context audit of 2026-12-06 built 16 altered copies of the session-23 run that pass all three checks. The addendum
`docs/replay/2026-12-05-session23-USIM-verify-all-addendum.txt` records them. Version 2 changes:

1. **The registration is verified before anything else (`verify_reg.py`, step 0).**
   - V1: `PREREG-HASHES.txt` and the registration directory agree exactly. The directory holds only regular files (no
     subdirectory, link or other entry). Every file but the list and the three named tokens is listed, once, on a
     well-formed line, and its SHA-256 matches. Nothing listed is missing.
   - V2: the list holds every file of the method, `tsa.sh`, this text and the reference log included.
   - V3: the copy of `verify_reg.py` that runs is the registration's own.
   - V4: the three RFC 3161 tokens verify over `PREREG-HASHES.txt` against the pinned roots.
   - Version 1 checked the registration's hashes only inside the runner, and never checked the tokens' signatures.
2. **The strict structural check is registered.** `strict.py` is the post-hoc check of session 23
   (`docs/replay/prereg/2026-12-05-session23-USIM-posthoc/strict.py`). It becomes the fourth registered check, with
   nine obligations, S1 to S9. It changes as follows:
   - Each obligation is a list of named conditions, 37 in all (`strict.py --labels`), and a BAD line names the
     conditions that failed.
   - S1 also requires the reference log to be a regular file directly in the registration directory. With V1, that
     binds the reference log to the time-stamped list.
   - S7 also binds the record after the run (item 3).
   - S8 also binds the time records to each other:
     - `ts.log`'s times parse and never decrease, and the last one is at most 120 s before the end and 1 s after it;
     - the recorded wall time equals end minus start within 0.1 s;
     - each ISO time (start and end in `meta-after.json`, start in `pids`) is its epoch time rounded down;
     - the watcher's first timed line is within 120 s of the start;
     - its last timed line is at or after the end's second and at most 300 s later.
   - The section test of S2 to S4 is explicit. Only a missing or misplaced section is a finding, reported as one
     obligation (so that run shows 7 obligations); any other exception is a crash. Version 1 caught one audit case only
     through a caught internal exception.
3. **The record after the run is extended and verified.**
   - `run.py` writes `tree_after` (`git rev-parse HEAD^{tree}` after make ends) into `meta-after.json`.
   - It also writes `worktree_after`. Every entry of `git ls-tree -r HEAD` is hashed on disk as a git blob, with its
     mode and link target, without git's index or stat cache. The field holds the entry count, the mismatch count, the
     first 20 mismatches, and `tree_on_disk`: the git tree id that the content on disk gives, computed without writing
     to the repository.
   - `check.py` has two new obligations. The tree after must equal the registered tree. The working tree after must
     match HEAD's tree in every entry, and its tree on disk must equal the registered tree. An absent field fails
     either one. `check.py` now has 39 obligations.
   - `strict.py` S7 requires all of these, read against the commit with git, and the entry count to equal the
     commit's.
4. **The planted controls are kept and extended.** `plants.py` has 91 plants:
   - **A to D:** the 51 plants of version 1, unchanged.
   - **E:** the audit's 16 alterations. The lead wrote them anew as general patterns; they do not reuse the auditor's
     script.
   - **G (9):** the record after the run: another tree, the tree absent, a file that differs, too few entries, the
     working-tree field absent, another tree on disk, another HEAD, a dirty status, exit 2.
   - **H (12):** the time records:
     - `ts.log`: every time equal to the first; one line that differs from `raw.log`; two times out of order; one
       time that is not a number;
     - `meta-after.json`: an end 61 s after the start; the wall time plus 1 s; the ISO start a day early; the ISO end
       three days late;
     - `pids`: the ISO start a month early; the start 10 s later in both forms;
     - `watch.log`: the first three samples deleted; the end line 5 s before the end.
   - **J (3):** the reference log outside the registration; one line dropped from a stamp block; a launch before the
     tokens.
5. **Each plant has an intended reason, and the calibration requires it.**
   - **A to D:** at least one of `check.py`, `supplement.py` and `binding.py` catches each plant, as registered for
     version 1.
   - **E, G, H, J:** `strict.py` names each intended condition among the conditions that failed. Where a plant targets
     a field that `check.py` reads, the `check.py` obligation of that name must also fail.
   - **Coverage:** every one of the 37 conditions is the intended reason of at least one plant, or the calibration
     fails. So a condition removed from `strict.py` makes the plant that intends it fail.
     `calibration/mutate.py` shows this directly: for each condition, a copy of `strict.py` with that condition
     always true no longer names it on any plant that intends it.
6. **The `ts.log` rebuild.** When a plant alters `raw.log`, `plants.py` rebuilds `ts.log` to match it, so S8 cannot
   catch a plant merely through a mismatch. Unchanged lines keep their times, and inserted or changed lines take the
   time of the line before.
7. **`tsa.sh` takes the roots directory as an argument** (`tsa.sh DIR ROOTS`) instead of a fixed path.

`supplement.py`, `binding.py` and `expect.py` are byte-identical to version 1. `binding.py` still crashes, failing
closed, on plants A3 and A6, whose stamp path does not exist at the commit. `check.py` catches both. A crash is not
counted as a catch.

## 2. The checks (arguments as in `plants.py`)

| Step | Arguments | What it binds |
|---|---|---|
| `verify_reg.py` | REGDIR ROOTS REFLOG_NAME | V1 to V4 above: the scripts, the data and the reference log the replay uses are the ones time-stamped before the launch. |
| `check.py` | EXPECTED OUT GUARD_FILES GUARD_THMS CONFIG REGDIR | 39 obligations: the subject's identity (HEAD and tree before; HEAD, tree and working-tree content after; a clean status; exit 0), the configuration and registration in force at the launch, and each set the log names as an exact bijection with `expected.json`. |
| `supplement.py` | EXPECTED OUT REPO COMMIT | Block-level obligations: kernel lines, stamp blocks, the watcher. |
| `binding.py` | OUT/raw.log REPO COMMIT REFLOG REFCOMMIT | Ties each comparator block to its configuration, pin and stamped export, and each stamp block to its manifest at COMMIT. |
| `strict.py` | OUT REPO COMMIT REFLOG REGDIR | S1 to S9, 37 conditions: line shapes and the reference log's place, skeleton and order, comparator and stamp block templates against the reference log, build jobs, metadata bound to the commit and the registration, the record after the run, the time records, the watcher's exact forms. |

REFLOG is an accepted earlier replay log. For a replay that registers version 2, it is a file directly in the
registration directory, listed in `PREREG-HASHES.txt` and so covered by the tokens.

## 3. Acceptance rule for a replay that registers version 2 (template)

The statement under replay is called machine-checked as stated only if all of these hold:
0. `verify_reg.py`, run as REGDIR's own copy, prints `REGISTRATION ALL OK` and exits 0. Every later step runs the
   copies in REGDIR, never another copy. REFLOG is REGDIR's file (S1 checks its place), and the replay record names it.
1. Each of the four checks prints its "ALL OK" summary and exits 0 on the real output directory.
2. `plants.py`, run on the real output directory with the registered CFG, STAMPDIR and MODULE, prints `PLANTS ALL OK`:
   - the unaltered copy passes all four checks;
   - each of the 91 plants is caught for its intended reason;
   - every condition of `strict.py` is some plant's intended reason.
3. The catch pattern is reported plant by plant. A difference from this calibration is a finding, and it changes the
   verdict only if condition 2 fails.
4. The tokens' times precede the launch. S6 checks this, and S8 ties the launch time to three other records of the
   start.

A crash of a check on the real output, any BAD line, or an interrupted run is recorded as such, and the replay is
repeated on a clean head.

Before the launch, the registration also confirms that the plants' preconditions hold for the subject (section 4), and
that the reference log fits the subject's stages and line forms.

## 4. What the checks do not establish

**Not exhaustive.** These checks are not exhaustive protection against manipulated evidence. They compare the evidence
with git objects, with `expected.json`, with the registration and with one accepted reference run. An alteration that
keeps every line's shape, every order, every count and every binding they read passes all of them. So does a log
written consistently by someone who controls the machine and the scripts. All the records come from the machine that
ran the replay, the new working-tree record included.

**Known passing alterations** (each recorded in `KNOWN-UNDETECTED.md`, U1 to U22, with its significance, a priority and
the binding that would catch it; the outstanding obligation is ledger row EVID-BIND). The first reviewer built 24
further alterations of the calibration base that passed the draft's four checks. The lead re-ran them against the final version 2, with the base's new fields added. 21 still pass
all four checks; the reviewer's two time alterations and its combined case are now caught by S8 (plants H1 and H2
reproduce the first two). The 21 fall into three classes:
- **A value inside a line whose shape is fixed:**
  - kernel acceptance counts in the whole-library stage and in one configuration;
  - the whole-library export reduced to the targets;
  - kernel and leanchecker timings;
  - the build's job count, just above the module count or 1 for a configuration;
  - an export hash;
  - constant counts in the gamma controls and the closure check;
  - a filtered test count;
  - the disk figures of the preflight and the watcher.
- **An identity inside a line that is not compared with the commit:** the verified toolchain's version and archive
  hash; the lean that lake reports in meta-before; the module a configuration exports or builds; the declarations an
  export lists.
- **Process records:** the watcher's pid; the rusage of make's children.

The root cause is the same for all three classes. To let a good run with other numbers pass, S1 and S2 replace numbers,
hashes and most names by placeholders. Only the fields that a named condition reads are bound to an expected value.
Binding more fields means one condition per field, each with its own plant. That is future work for the owner to
prioritise, not part of version 2. Proof-critical identity and execution integrity come first. A longer-term
alternative is structured, content-addressed execution evidence in place of more log parsing (`KNOWN-UNDETECTED.md`).

Of the second reviewer's alterations, the moved ISO times and the changed wall time are now caught (S8). One more still
passes (U22): every `ts.log` time but the last two set to the first. S8 binds the middle of `ts.log` only by its order and its
two ends.

**Intended reasons are exact for `strict.py` only.** For `strict.py`, every condition has a plant that requires it.
For the other three checks, plants A to D require only that one of them catches each plant, as registered for version
1. Removing a single obligation from `check.py`, `supplement.py` or `binding.py` is not shown to fail the calibration.

**The tree after is redundant with HEAD.** Git trees are content-addressed, so `tree_after` follows from `head_after`.
It is kept as a consistency check of the record only. `worktree_after` is what adds evidence: it reads the tracked
content on disk without git's index, and its `tree_on_disk` can be compared with the commit's tree directly. The dry
run shows a build that changes a tracked file and then hides the change from `git status` with `git update-index
--assume-unchanged`. The status after is clean, and `worktree_after` still reports the file and a tree on disk that
differs from the commit's. Neither field covers untracked or ignored files, such as build products under `.lake/`.
`make inventory` and the per-module replay cover those.

**Reference-log fragility.** S1, S2 and S5 read the reference log's forms, so a good run can fail them:
- a toolchain, Makefile or tool change that alters a line's shape, or adds a warning the reference lacks;
- a cold build: the reference has no per-module "Built" lines, so the subject must be built warm, as in sessions 22
  and 23, or the reference must be one with a cold build;
- a lean stage whose "Build completed" line comes more than 400 lines after its `lake build` line (S5's window);
- `binding.py`'s tools-test obligation requires the Rust sources and tests under `tools/` to be the same at COMMIT as
  at REFCOMMIT, so a change there needs a reference from a commit with the same tools.

The registration must choose a reference whose stages and line forms match the subject, and list any expected
difference before the launch, with the reason. If no such reference exists, the strict check cannot be registered for
that replay unchanged, and the registration says so.

**Plant preconditions.** A precondition that fails either stops `plants.py` (each plant asserts that it changed
something) or leaves the plant uncaught. Either way condition 2 fails; it never passes silently. These preconditions
are known:
- E16 needs at least 3000 s of watcher log;
- B8 deletes watcher lines 50 to 249, so it needs more than 50 lines, and more than 250 to keep the end line;
- E7 needs a stamp time early enough that moving it does not cross midnight;
- H4 needs two adjacent `ts.log` lines with different times in the second half;
- H10 needs the fourth watcher line to be more than 120 s after the start (samples are 60 s apart).

**Other limits.**
- S6 requires the launch to be strictly later than each token's time, to the second, so a launch in the same second
  as a token fails closed.
- Isolation is sampled: the watcher samples once a minute, so a foreign process shorter than a sample can go unseen.
- Planted controls show catches, not coverage of all faults. Version 1 caught all 51 of its plants and still missed
  the audit's 16 alterations.

**Where the assurance comes from.** It rests on several independent things together:
- the hosted `verify` replay on a clean runner;
- six kernels;
- the comparator against stamped challenges;
- time stamps before the launch;
- blind review;
- a fresh-context audit of each acceptance record.
These checks are one part of that.

## 5. Qualification evidence (`calibration/`)

Calibration base:
- The session-23 run's evidence as committed: the raw log, the watcher log and the samples from the record, and the rest
  from `docs/replay/prereg/2026-12-05-session23-USIM-results/`.
- `meta-after.json` adds two fields that runner version 2 writes and version 1 did not:
  - `tree_after` = 435d65b22a44271575564d3eaffcf873acc7ac34, the tree of a790848;
  - `worktree_after` = 5606 entries (the entry count of that tree), 0 mismatches, and `tree_on_disk` equal to that
    tree.
- HEAD a790848 and a clean status were recorded after that run, so these are the values version 2 would have written.
  They were not measured during the run.
- The file is committed as `calibration/base-meta-after.synthetic.json`, and the name says so.

Calibration registration directory:
- The version-2 scripts, with the session-23 registration's data: `PREREG-HASHES.txt`, the three tokens,
  `expected.json` and `config.json`.
- The reference log is added under the name `ref-session22.log`.
- The base run recorded that registration at its launch. That registration predates version 2, so step 0 does not apply
  to it. `verify_reg.py` has its own controls.

Results, each committed with its output:
- **Positive control** (`base-*.out`). On the base, `check.py` passes 39 of 39, `supplement.py` 6 of 6, `binding.py`
  6 of 6 and `strict.py` 9 of 9.
- **Negative control on the exact path** (`unaug-*.out`). The base without the two new fields (the session-23
  `meta-after.json` as committed) fails exactly the two new obligations in `check.py` (37 of 39). In `strict.py` it
  fails only S7 (8 of 9), with the conditions of the absent fields. The other two checks pass.
- **Plants** (`calibration-plants.out`). `PLANTS ALL OK`: each of the 91 plants is caught for its intended reason,
  and every one of the 37 conditions of `strict.py` is some plant's intended reason. Catches by check:
  - `check.py` 39;
  - `supplement.py` 19;
  - `binding.py` 16;
  - `strict.py` 67.
  The only crashes are the two known `binding.py` cases, A3 and A6. The 16 plants of family E each pass the first three
  checks, which is what the audit found.
- **Mutation** (`mutate.py`, `mutation.out`). For each of the 37 conditions, a copy of `strict.py` with that condition
  always true no longer names it on any plant that intends it: `MUTATION ALL KILLED`, 37 of 37.
- **Fidelity of family E** (`family-E-identity.txt`). With the session-23 targets (CFG `comparator-USIM.json`,
  STAMPDIR `stamps/20261205T170834Z-299b747f7623`, MODULE `OscInt.Front.UserSimFinal`), each of the 16 plants writes
  files identical to the auditor's copy: `raw.log`, `meta-before.json` and `watch.log` byte for byte, and
  `meta-after.json` as parsed JSON apart from the two fields of the base. The auditor's script and copies are in the
  owner's private archive, not here.
- **Registration verifier** (`verify-reg-controls.sh`, `verify-reg-controls.txt`). A test registration of the
  version-2 files and the reference log was stamped by the three authorities. The control script checks it as made,
  and fourteen cases, each a fresh copy, and records the exit status and the BAD conditions of each:
  - the stamped registration as made passes (exit 0);
  - a changed script, an added file, a removed file, an added subdirectory, a file replaced by a link to a copy of
    itself, and an unlisted file named like a token each fail V1;
  - asking for a reference log that is not registered fails V2;
  - a reference log left out of the list (list and file both changed) fails V2 and V4;
  - a line of the list repeated, and a blank line added to the list, each fail V1 and V4;
  - a script changed with the list rewritten to match fails V4;
  - another registration's tokens, and a missing token, each fail V4;
  - the verifier run from a copy outside the registration fails V3.
- **Runner** (`dryrun.sh`, `dry-run-v2.txt`). On throwaway repositories with stand-in `verify-all` targets:
  - the good case exits 0, with `tree_after` equal to the repository's tree, no mismatch, and a tree on disk equal to
    the tree;
  - a build that changes a tracked file leaves a dirty status, one mismatch and a tree on disk that differs;
  - a build that also hides the change from git leaves a clean status, and still one mismatch and a tree on disk that
    differs;
  - a dirty tree, a set `OSCINT_REPLAY_JOBS` and a changed registration file are each refused with exit 2.
- **The tree on disk computed by `run.py`** equals `git rev-parse HEAD^{tree}` on the repository's clean checkout at
  ebe7b72 (5641 entries; a check run once while writing it, not committed). The dry run shows it equal on a clean
  throwaway repository and different after a change.

Commands, run from the repository root:

```
python3 -I CALREG/plants.py BASE OUTROOT CALREG CALREG/expected.json CALREG/config.json . a790848b1bf91da38138a38b503ac81be632d295 365 4101 comparator-USIM.json stamps/20261205T170834Z-299b747f7623 CALREG/ref-session22.log eb0fb796161598ce88eeaf2ea3e7c9b2037dbfcc OscInt.Front.UserSimFinal
python3 -I M/calibration/mutate.py CALREG OUTROOT M/calibration/calibration-plants.out . a790848b1bf91da38138a38b503ac81be632d295 CALREG/ref-session22.log
bash M/calibration/verify-reg-controls.sh TESTDIR stamps/roots SESSION23-REGDIR M
```

Here:
- M is this directory. CALREG holds copies of its version-2 scripts next to the session-23 registration data.
- BASE is the calibration base.
- The reference log is the session-22 log, extracted from `docs/replay/2026-12-04-session22-SIM-verify-all.txt` between
  "# ---- log of the run ----" and "# ---- watcher log ----" (SHA-256 128df112…decd).
- TESTDIR holds `reg`, the stamped test registration.

**Rung reached:** L1, property and mutation tests. Every condition of `strict.py` has a planted control and a mutant
that the plants kill. Every obligation added to `check.py` has a planted control and a negative control on the exact
path. The registration verifier has fourteen negative controls. All of it was run on one base, whose two new fields are
synthetic. The method has not yet been used on a real replay. The next acceptance replay that registers it is its
first real use, and its record says so.
