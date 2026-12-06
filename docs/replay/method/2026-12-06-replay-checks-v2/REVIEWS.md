<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Replay checks, version 2: review findings and their dispositions

Two fresh-context reviews, each a single agent with no access to the lead's reasoning, examined drafts of version 2 on
2026-12-06. The first ran from 10:37:23Z to 10:47:18Z and the second from 11:07:37Z to 11:17:01Z, by the session
transcript's timestamps. The findings are summarised here in the lead's words (rule 19). The reports themselves, with
the reviewers' scripts and altered copies, are in the owner's private archive.

## First review (draft with 69 plants)

| Finding | Severity | Disposition |
|---|---|---|
| 24 alterations of the base pass all four checks. They change values inside lines whose shapes are checked: kernel and export counts, times, toolchain lines, the preflight, the watcher, the pid, rusage, the wall time, the `ts.log` times, and the end time. | MAJOR | Two (all `ts.log` times equal; an end 61 s after the start) are now caught by S8, and plants H1 and H2 reproduce them. The remaining 21 are recorded one by one in `KNOWN-UNDETECTED.md` (U1 to U21), with an outstanding obligation (ledger row EVID-BIND). |
| The reference log's identity is unchecked: a plant's own log, given as the reference, passes `strict.py` and `binding.py`. | MAJOR | `verify_reg.py` V2 requires the reference log to be registered. `strict.py` S1.reflog requires it to be a regular file directly in the registration directory. Plant J1. |
| The registration directory's scripts are not verified, and the tokens' signatures are not checked. | MAJOR | `verify_reg.py` (step 0), V1 to V4, with its own controls. |
| `tree_after` is redundant with HEAD, since trees are content-addressed. | MAJOR | Kept only as a consistency check of the record, and said so. `worktree_after` adds the content on disk, read without git's index, and its tree id (`tree_on_disk`). Plants G1 to G9, and the dry run's hidden-change case. |
| One audit case (E12) is caught only through a caught internal exception. | MINOR | An explicit `SectionError`; any other exception is a crash. |
| "Intended reason" is overstated. | MINOR | Condition-level reasons, the coverage requirement, and `calibration/mutate.py` (see the second review). |
| Time records are unbound, and no negative control tests S8's line equality. | MINOR | The S8 conditions and plants H1 to H12 (H3 tests line equality). |
| The reference log is fragile: warning shapes, no "Built" lines (a warm build is required), S5's 400-line window, and the tools-test comparison with REFCOMMIT. | MINOR | Documented in `METHOD.md` section 4, with what the registration must do. |
| The synthetic field of the base is not labelled in the file. | MINOR | The file is named `base-meta-after.synthetic.json` and described in `METHOD.md` section 5. |
| Docstrings are out of date. | MINOR | Updated. |
| `tsa.sh` hardcodes the roots path; some plant preconditions are implicit; the rung label is generous; S6's comparison is strict. | NOTE | `tsa.sh DIR ROOTS`. The preconditions are listed. The rung is L1, stated with its limits. S6's strictness is documented as failing closed. |

## Second review (amended draft with 76 plants)

| Finding | Severity | Disposition |
|---|---|---|
| The ISO times in `meta-after.json` and `pids` are not compared with their epoch times; moved dates pass. | MINOR | S8.iso_start, S8.iso_end and S8.iso_pids; plants H6 to H8. The reviewer's two cases now fail. |
| No check enforces which reference log is used. | MINOR | S1.reflog with V1 and V2; plant J1. |
| S8 can fail a good run: the watcher's end time is rounded down to the second. | MINOR | The end is compared to the second (S8.watch_end). The reviewer's genuine edge case now passes. |
| Intended reasons work only at the level of obligations: removing one condition of S7 or S8 leaves every plant caught. | MINOR | Each obligation is a list of 37 named conditions, and every condition must be some plant's intended reason. `calibration/mutate.py` kills all 37 conditions. The reviewer's wall-time case now fails S8.wall (plant H5). |
| The documented command for the verifier's controls fails with a relative roots path. | MINOR | The control script makes its arguments absolute, and the recorded run used relative arguments. |
| V1 accepts subdirectories, links, token-named files, repeated lines and blank lines. | NOTE | V1 rejects them all; controls N10 to N14. |
| The middle of `ts.log` is bound only by order. | NOTE | Recorded as U22 in `KNOWN-UNDETECTED.md`. |
| Wording: the count of copies in the controls, B8's precondition, the obligation count on a section error, and V2's file list. | NOTE | Corrected. V2 now also requires `tsa.sh` and `METHOD.md`. |
| `worktree_after` holds counts only, with no digest. | NOTE | `tree_on_disk` added, and bound by `check.py` and S7.disk_tree (plant G6). |

No further fresh-context review followed the second review's dispositions. The final files were re-run end to end
(`calibration/`), and the session-23 log records each run.
