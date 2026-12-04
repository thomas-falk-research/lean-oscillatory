<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Where the six hours go: measurements of the SIM acceptance replay, for REP-C (2026-12-04, for the owner)

Status: measurements and options only. No tool, workflow, Makefile target or obligation is changed by this document,
and none should be changed without the owner's decision. Source: the replay of eb0fb79 recorded in
`docs/replay/2026-12-04-session22-SIM-verify-all.txt`. That record holds the unedited log, the watcher log and the
resource samples, and every number below is computed from it or from the runner's files named there. Method: the runner
recorded the wall-clock time at which each output line was read, and sampled every 30 s the system CPU counters,
available memory, free disk and the process tree under `make`. One run on one machine (4 CPUs, 15.7 GiB, no other Lean
process): the numbers are VALIDATED as measurements of this run only. They are not a distribution, and the variance
between runs is unknown. The CONE replay of 2026-12-03 (6 h 1 min, with other work on the machine) is the only earlier
comparison.

## 1. Measured

| Stage | Wall s | Share | CPU use (of 4 CPUs) | Notes |
|---|---:|---:|---:|---|
| verify-toolchain | 67 | 0.4 % | 22 % | download and byte comparison of the toolchain |
| tools-test | 16 | 0.1 % | | |
| guard | 2 | 0.0 % | | |
| lean | 550 | 2.9 % | 25 % | warm `lake build` 20 s; `Axioms.lean` (prints the axioms of 4070 theorems) 495 s |
| lean-replay | 3992 | 21.3 % | 29 % | per-module leanchecker 2180 s (357 modules); whole-library export 69 s; six kernels 1741 s, lean4lean 948 s of it |
| commit | 582 | 3.1 % | 25 % | the commitment environment and 136 commitments |
| comparator | 12945 | 69.2 % | 32 % | 36 configurations, 151 to 581 s each, mean 360 s |
| stamp-verify | 555 | 3.0 % | 25 % | 63 stamp directories |
| statements-check | < 1 | 0.0 % | | |
| **whole run** | **18709.5** | | 31 % | 5 h 11 min 50 s |

- **CPU accounting.** The CPU column comes from the system's own counters over each stage, which is valid here
  because no other workload ran. The runner's rusage of make (user 4914 s, system 1659 s) is much lower. It counts only
  descendants that were waited for along the whole chain, and it evidently misses most of the sandboxed and re-executed
  processes, so it is not used.
- **Single-core work.** Every long stage used about one of the four CPUs (22 % to 32 %). The machine was idle for about
  69 % of the run (VALIDATED for this run, from the system CPU counters: 31 % busy over the whole run).
- **Per-module leanchecker** (357 modules): from 3.7 s to 8.3 s each, median 6.3 s, 90th percentile 6.9 s. The six SIM
  modules took 6.1 s to 7.1 s. The smallest statement modules take 3.7 s, which bounds the fixed cost of a process (load
  the environment, start the checker): 357 × 3.7 s = 1321 s, at least 61 % of the 2180 s.
- **Comparator.** The 36 configurations together re-check 1,705,067 declarations (con-leche's count per configuration, 26438
  to 61614), against 76,314 for the whole library checked once in `lean-replay`: about 22 times the library. Most of
  them belong to the Mathlib closure that every configuration shares. The comparator's own output reaches the log only
  when a configuration ends, so its split over kernels comes from the 30 s samples of the largest process (432 samples):
  `lake` 34 % (the build that `lake comparator` runs before it exports the solution), lean4lean 23 %, leanchecker 20 %,
  leanexport 9 %, con-leche 6 %, con-ron 4 %, nanoda 3 %. This split is approximate: the largest process by resident
  memory is not always the one using the CPU.
- **Memory.** The largest resident sets: leanexport 6.67 GiB, lean 6.49 GiB, the commitment environment 6.02 GiB,
  leanchecker 5.89 GiB; the kernels 0.8 GiB to 1.2 GiB. The sum over make's descendants peaked at 7.96 GiB. Yet available
  memory never went below 13.30 GiB (15.1 GiB at the start). This suggests that most of the resident set is read-only
  mapped `.olean` files, which other processes would share, not duplicate (CONJECTURED: resident sets count shared pages
  in full; per-process proportional sets were not measured).
- **Disk.** Free space went from 37.38 GB to 36.10 GB; the preflight margin was never approached.

## 2. The pre-registered predictions

The predictions were registered before the launch (`PREREGISTRATION.md`, time-stamped, in the owner's private archive).

| | Prediction | Outcome |
|---|---|---|
| P1 | wall time 4 to 6.5 h | confirmed: 5.20 h |
| P2 | the comparator takes more than half | confirmed: 69.2 % |
| P3 | `lean-replay` and `comparator` use under 40 % of 4 CPUs | confirmed: 29 % and 32 % |
| P4 | most per-module leanchecker time is fixed cost per process | supported: at least 61 % by the 3.7 s floor; the rest is not split by this run |
| P5 | much comparator work re-checks the same Mathlib closure | confirmed as a count (about 22 times the library); the share of time it costs is not measured |

## 3. Options that keep every obligation

Each option keeps every check of the current run: the same kernels on the same exports, the same per-module replay, the
same commitments, the same comparator configurations against the same stamps, the same stamp and statement checks, and
an obligation check by sets as in this run. The savings are CONJECTURED estimates from the measurements above. Each
needs a qualification run (the replay of a fixed commit at 1, 2 and 3 workers, with per-process proportional memory and
the obligation check) before anything changes.

| # | Option | REP-C item | Where | Estimated saving on this machine | Risk to control |
|---|---|---|---|---|---|
| O1 | Bounded parallel comparator: 2 to 3 configurations at a time, at most one export at a time | 8 | comparator, 12945 s | 1.8 to 2.4 h | memory if two exports coincide; the scheduler must preserve per-configuration verdicts and the exact (file, stamp) set |
| O2 | Parallel per-module leanchecker (`make lean-replay JOBS=2` or `3`, already implemented, not yet qualified) | REPB-Q | per-module leanchecker, 2180 s | 18 to 25 min | memory, to be measured as proportional sets; the default stays sequential until qualified |
| O3 | Run the five shorter whole-library kernels alongside lean4lean (948 s) | 8 | six kernels, 1741 s | about 13 min | memory; each kernel's verdict line stays separate |
| O4 | Split `Axioms.lean` into a few files run in parallel; the audit reads their concatenated output | new | 495 s | about 5 min | the audit must still see every one of the 4070 theorems exactly once (its existing check) |
| O5 | Verify stamp directories in parallel | new | 555 s | about 6 min | none beyond ordering of output; the summary line is unchanged |

With O1 to O5 together, the run on this machine would take about 2.5 to 3 h instead of 5.2 h (CONJECTURED). The CPUs
are idle 69 % of the time, so the gain comes from using them, not from checking less.

Two larger reductions would change the form of the evidence, not just its schedule. They are listed for a later owner
decision, not proposed:

- **The build inside `lake comparator`** (about a third of the comparator stage) runs once per configuration. Whether it
  can be shared between configurations is a question about the comparator's sandbox and trust argument. It needs a
  reading of the comparator's source first.
- **Content-addressed reuse** (REP-C item 9, research only): the 36 configurations re-check overlapping closures, about
  22 times the library. A kernel verdict reused by declaration hash would remove most of that, but a reused verdict is
  a different claim from a re-check, and the owner's decision 9 keeps this at research stage.

## 4. What this run does not show

- Variance: one run. The CONE run took 6 h 1 min with other processes on the machine; this one 5 h 12 min without.
- The CI runners have their own CPU and memory figures; no timing here transfers to them without a measurement there.
- The comparator's per-kernel times are approximate (section 1).
- Proportional memory per process was not measured; it decides how far O1 to O3 can go.
