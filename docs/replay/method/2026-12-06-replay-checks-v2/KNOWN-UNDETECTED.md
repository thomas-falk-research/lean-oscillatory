<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Replay checks, version 2: alterations known to pass all four checks

Recorded by the session-23 lead on 2026-12-06, under the owner's instruction of the same day. The owner asked for each
remaining undetected alteration to be recorded individually, with its significance, and for a traceable outstanding
obligation. The obligation is ledger row EVID-BIND (`docs/progress/2026-12-05-session23-ledger.tsv`). These
alterations are not to be eliminated in session 23. This file describes them in the lead's words. The reviewers'
scripts and altered copies are in the owner's private archive.

## Where they come from, and how they were checked

- **U1 to U21:** 21 of the 24 alterations built by the first fresh-context review of 2026-12-06 (its labels X1 to
  X23, less X17 and X19).
- **U22:** one alteration of the second fresh-context review (its label t5).

Each alteration is a copy of the calibration base (`calibration/base-meta-after.synthetic.json` and the session-23
run evidence) changed in one way. Where `raw.log` changes, `ts.log` is rebuilt as `plants.py` does. The lead re-ran
every one against the final version-2 scripts, run from the calibration registration directory, after adding the
base's new fields (2026-12-06, 11:30:59Z to 11:32:10Z by `date -u`). For each, `check.py`, `supplement.py`,
`binding.py` and `strict.py` all exit 0.

Seven other reviewer alterations fail at least one check:
- **First review:** X17 (every `ts.log` time equal to the first) fails S8.last. X19 (an end 61 s after the start) fails
  S8.last and S8.watch_tail. X24 combines several U-class changes with X17's `ts.log` change and fails S8.last. Its
  log changes, taken alone, pass, as U1 to U21 show.
- **Second review:**
  - t1 (moved ISO start and end) fails S8.iso_start and S8.iso_end.
  - t2 (moved ISO start in `pids`) fails S8.iso_pids.
  - t10 (a changed wall time) fails S8.wall.
  - t6 fails `supplement.py`.
  - Its t9, a genuine timing edge case, rightly passes. Under the draft it failed: that was a false alarm on a good
    run, which version 2 fixed.

## Why they pass

To let a good run with other numbers pass, `strict.py` S1 and S2 replace numbers, hashes and most names in each line
by placeholders, and compare the resulting shapes with the reference run. A value inside a line is bound only if some
condition reads it and compares it with an expected value. None of the values below is read that way.

These alterations need someone able to edit the evidence of a local run. They do not affect the hosted `verify` replay
on a clean runner, which produces its own log. These checks do not read that log either.

## The alterations

Priority, for the future work the owner asked for:
- **P1:** proof-critical identity or execution integrity. A real case would mean that what was checked, or by what,
  is not what the record says.
- **P2:** execution integrity shown only indirectly, through telemetry that a real failure would distort.
- **P3:** incidental telemetry.

| Id | Reviewer label | What is altered | What a real case would hide | Priority | A binding that would catch it |
|---|---|---|---|---|---|
| U1 | X1 | The whole-library stage's con-leche and con-ron lines say each accepted 1 declaration instead of 76383. | Two independent kernels checked almost nothing of the library, while the stage still reads PASS. | P1 | The whole-library kernel counts equal the export's declaration count, and the export's count equals an expected value for the commit. |
| U2 | X2 | In one comparator configuration, the lean4lean, con-leche and con-ron counts are set to the length of the export list plus one. | The kernels checked only the listed targets and almost none of their dependencies. S3.counts asks only for "more than the list". | P1 | Each configuration's kernel counts equal an expected count for that configuration (recorded with the stamped challenge, or recomputed from a deterministic export). |
| U3 | X3 | The whole-library export, nanoda and both con kernels report 4101 declarations (the target theorems only) instead of 78782. | The whole-library export left out the dependencies, so the "whole library" was not checked. | P1 | The export's declaration count equals an expected value for the commit. |
| U4 | X4 | The six whole-library kernel lines report 0.0 s each. | Implausible times that would suggest the kernels did not run. | P2 | Better replaced by content-addressed kernel outputs (below) than by time thresholds. |
| U5 | X5 | The build of the lean stage reports 364 jobs (the module count is 363) instead of 9413, with a matching progress line. | A partial build: most of the dependency graph was not built in this run. | P2 | The job count is within a stated tolerance of the reference's, or a hash of lake's build trace is recorded and compared. |
| U6 | X6 | verify-toolchain reports version 4.20.0 instead of 4.35.0. | The installed toolchain that was checked is not the one the commit pins. | P1 | The version in the verify-toolchain lines equals the commit's `lean-toolchain`. |
| U7 | X7 | verify-toolchain reports an archive SHA-256 of all zeros. | The toolchain archive's identity is not the pinned one. | P1 | The hash equals the pin recorded in the repository at the commit. |
| U8 | X8 | The leanexport line reports a SHA-256 of all zeros for the whole-library export. | The identity of what the kernels checked is unbound. | P1 | The export hash equals the hosted `verify` replay's export hash at the same tree (both runs export deterministically; on pull request 37 they agreed, 87c39290…). |
| U9 | X9 | In one configuration, the export line says the export came from Mathlib instead of the solution module. | The kernels checked a different module's export from the one the configuration names. | P1 | The export's source module equals the configuration's solution module, read from the configuration at the commit. |
| U10 | X10 | In one configuration, "Building OscInt" becomes "Building Challenge". | The solution was not built; the challenge was built twice. | P1 | The built target equals the configuration's solution target. |
| U11 | X11 | In one configuration, the export list also names `Lean.ofReduceBool` and `Lean.trustCompiler`. | The export includes declarations that extend trust beyond the three permitted axioms. | P1 | The export list equals the configuration's theorem list exactly. |
| U12 | X12 | `pids` and the watcher's end line both name another process id (4242), consistently. | The isolation evidence describes a different process from the one that ran make. | P2 | Needs evidence outside the runner's own records (an OS process accounting record, or a signed execution attestation). |
| U13 | X13 | The gamma-free negative controls each report 0 forbidden constants but still say "rejected as expected". | A negative control that rejects for no stated reason, so the checker's ability to reject is not shown. | P2 | Each control's forbidden-constant count is positive, and equals an expected value. |
| U14 | X14 | The preflight reports 1.2 GB free and still passes. | Only a resource figure; the guard's threshold is not re-checked. | P3 | The preflight's figure is at least its threshold. |
| U15 | X15 | One tools test binary reports 41 tests filtered out, instead of 0. | Tests were skipped while the stage counts as passed. | P2 | Filtered-out counts are 0, or equal the reference's. |
| U16 | X16 | The rusage of make's children is 0.6 s of CPU for a 5.5-hour run. | Implausible: the recorded processes did almost no work. | P2 | A lower bound on child CPU, tied to the build; better, content-addressed outputs. |
| U17 | X18 | Every gamma-free OK line reports a closure of 0 constants. | The gamma-free check examined nothing, so its OK is vacuous. | P1 | Each closure count is positive and equals an expected value for the theorem. |
| U18 | X20 | In one configuration, the build reports 1 job, with a matching progress line. | The configuration's solution build did not really run. | P2 | The job count matches the reference configuration's, within a tolerance. |
| U19 | X21 | Ten watcher samples report 0 bytes free, and nothing aborts. | Only a resource figure; the disk guard did not act. | P3 | Every sample's free space is above the guard's threshold. |
| U20 | X22 | Every per-module leanchecker line reports 0.1 s. | Implausible times that would suggest the per-module replay did not run. | P2 | As U4. |
| U21 | X23 | meta-before records lake as reporting Lean 4.20.0. | The build tool reported a different Lean from the pinned one. | P1 | The Lean version in the lake line equals the commit's `lean-toolchain`. |
| U22 | t5 | Every `ts.log` time except the last two is set to the first. | Only the line timing inside the run. S8 binds `ts.log` by its order and its two ends only. | P3 | Bound the gaps between `ts.log` times by the watcher's samples. |

Summary:
- 11 of P1: U1, U2, U3, U6, U7, U8, U9, U10, U11, U17, U21.
- 8 of P2: U4, U5, U12, U13, U15, U16, U18, U20.
- 3 of P3: U14, U19, U22.

## Direction for the future work (ledger row EVID-BIND)

1. **P1 first, as conditions of the existing kind.** Each P1 binding above compares a value with something fixed
   before the run: the commit, the configuration, the pins, or the hosted replay at the same tree. Each new condition
   gets its own plant (an alteration from this list) and its mutation result. Only then do P2 bindings follow. P3
   bindings follow only where they are cheap.
2. **Longer term: structured, content-addressed execution evidence instead of more log parsing.** Each stage would
   write a small machine-readable record, for example JSON: its inputs by hash (commit tree, toolchain archive,
   configuration, export file), its outputs by hash (the export, each kernel's verdict and declaration count), and its
   exit status. The run would end with a manifest of these records, hashed and time-stamped. The checks would then
   compare hashes and counts with expected values, with no shapes to normalise. The hosted replay would write the same
   records, so the two runs could be compared value by value. This changes the Makefile and the tools, so it needs its
   own design, review and owner decision. It is not part of version 2.
3. **What no check on the run's own records can establish.** A machine that writes its records can write them
   consistently. Independent replays (hosted and local), time stamps before the launch, and review remain the
   assurance. A signed attestation of the runner environment would be a new trusted dependency, which needs the
   owner's authorisation.

## Not claimed

Version 2 is not exhaustive protection against manipulated evidence. This list holds the alterations found so far,
not all that exist. Integrating version 2 is not a successful use of it on a new full replay: the first acceptance
replay that registers it is its first real use.
