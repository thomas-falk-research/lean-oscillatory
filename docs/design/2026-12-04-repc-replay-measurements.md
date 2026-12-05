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

Revised on 2026-12-04, before its first push, after a fresh-context audit
(`docs/replay/2026-12-04-session22-SIM-verify-all-addendum.txt`, corrections 2 to 7): the lean4lean attribution, the
reading of the `lake` samples, predictions P4 and P5, the total of the options, and small figures.

## 1. Measured

| Stage | Wall s | Share | CPU use (of 4 CPUs) | Notes |
|---|---:|---:|---:|---|
| verify-toolchain | 67 | 0.4 % | about 16 % (two samples) | download and byte comparison of the toolchain |
| tools-test | 16 | 0.1 % | | |
| guard | 2 | 0.0 % | | |
| lean | 550 | 2.9 % | 25 % | warm `lake build` 20 s; `Axioms.lean` (prints the axioms of 4070 theorems) 495 s |
| lean-replay | 3992 | 21.3 % | 29 % | per-module leanchecker 2180 s (357 modules); whole-library export 69 s; five standalone kernel runs 793 s; the paranoid `lake check` 948 s, which runs all six kernels in turn (11 kernel runs on the export in all) |
| commit | 582 | 3.1 % | 25 % | the commitment environment and 136 commitments |
| comparator | 12945 | 69.2 % | 32 % | 36 configurations, 151 to 581 s each, mean 360 s |
| stamp-verify | 555 | 3.0 % | 25 % | 63 stamp directories |
| statements-check | < 1 | 0.0 % | | |
| **whole run** | **18709.5** | | 31 % | 5 h 11 min 50 s |

- **CPU accounting.** The CPU column comes from the system's own counters over each stage, which is valid here
  because nothing else heavy ran (the lead's light Python and the session's agent harness did run). The
  pre-registration defined CPU use from the CPU ticks of make's descendants; using the system counters instead is a
  deviation, and P3 holds under either measure. The runner's rusage of make (user 4914 s, system 1659 s) is much lower. It counts only
  descendants that were waited for along the whole chain, and it evidently misses most of the sandboxed and re-executed
  processes, so it is not used.
- **Single-core work.** Every long stage used about one of the four CPUs (25 % to 32 %). The machine was idle for about
  69 % of the run (VALIDATED for this run, from the system CPU counters: 31 % busy over the whole run).
- **Per-module leanchecker** (357 modules): from 3.7 s to 8.3 s each, median 6.3 s, 90th percentile 6.9 s. The six SIM
  modules took 6.1 s to 7.1 s. The fastest module (3.7 s, `OscInt.Front.KusminLandauFinal`) bounds the fixed cost of a
  process from above: at most 357 × 3.7 s = 1321 s, 60.6 % of the 2180 s. How much of each run is fixed cost is not
  measured.
- **Comparator.** The 36 configurations together re-check 1,705,067 declarations (con-leche's count per configuration, 26438
  to 61614), against 76,314 for the whole library checked once in `lean-replay`: about 22 times the library. This is
  consistent with large overlap between the configurations' closures; the overlap itself was not measured. The comparator's own output reaches the log only
  when a configuration ends, so the only view of its split is the 30 s samples of the process with the largest resident memory (432 samples):
  `lake` 34 %, lean4lean 23 %, leanchecker 20 %, leanexport 9 %, con-leche 6 %, con-ron 4 %, nanoda 3 %. `lake` is that
  process whenever it wraps a child, so its 34 % does not say what ran. In each configuration it is a block of 1.5 to 2
  minutes between the export and lean4lean, where by the order of the log lines the comparator runs its paranoid
  Lean kernel (PLAUSIBLE, not measured); a warm build of the
  library took 20 s in the `lean` stage. The split by kernel is not measured.
- **Memory.** The largest resident sets: leanexport 6.67 GiB, lean 6.49 GiB, the commitment environment 6.02 GiB,
  leanchecker 5.89 GiB; the kernels 0.8 GiB to 1.2 GiB. The sum over make's descendants peaked at 7.96 GiB. Yet available
  memory never went below 13.30 GiB (14.78 GiB at the start). This suggests that most of the resident set is read-only
  mapped `.olean` files, which other processes would share, not duplicate (CONJECTURED: resident sets count shared pages
  in full; per-process proportional sets were not measured).
- **Disk.** Free space went from 37.38 GiB to 36.10 GiB, with a dip to 33.86 GiB at 17:34:20; the preflight margin was
  never approached.

## 2. The pre-registered predictions

The predictions were registered before the launch (`PREREGISTRATION.md`, time-stamped, in the owner's private archive).

| | Prediction | Outcome |
|---|---|---|
| P1 | wall time 4 to 6.5 h | confirmed: 5.20 h |
| P2 | the comparator takes more than half | confirmed: 69.2 % |
| P3 | `lean-replay` and `comparator` use under 40 % of 4 CPUs | confirmed: 29 % and 32 % |
| P4 | most per-module leanchecker time is fixed cost per process | not tested: the fastest module bounds the fixed share from above (at most 60.6 %), not from below |
| P5 | much comparator work re-checks the same Mathlib closure | not tested: the count, about 22 times the library, is consistent with it; the time it costs is not measured |

## 3. Options that keep every obligation

Each option keeps every check of the current run: the same kernels on the same exports, the same per-module replay, the
same commitments, the same comparator configurations against the same stamps, the same stamp and statement checks, and
an obligation check at least as strict as this run's pre-registered and supplementary checks. The savings are CONJECTURED estimates from the measurements above. Each
needs a qualification run (the replay of a fixed commit at 1, 2 and 3 workers, with per-process proportional memory and
the obligation check) before anything changes.

| # | Option | REP-C item | Where | Estimated saving on this machine | Risk to control |
|---|---|---|---|---|---|
| O1 | Bounded parallel comparator: 2 to 3 configurations at a time, at most one export at a time | 8 | comparator, 12945 s | 1.8 to 2.4 h | memory if two exports coincide; the scheduler must preserve per-configuration verdicts and the exact (file, stamp) set |
| O2 | Parallel per-module leanchecker (`make lean-replay JOBS=2` or `3`, already implemented, not yet qualified) | REPB-Q | per-module leanchecker, 2180 s | 18 to 24 min | memory, to be measured as proportional sets; the default stays sequential until qualified |
| O3 | Run the five standalone whole-library kernel runs (793 s together) alongside the paranoid `lake check` (948 s, six kernels in turn) | 8 | whole-library kernels, 1741 s | about 13 min | memory; each kernel run keeps its own verdict line; the two families stay distinct obligations |
| O4 | Split `Axioms.lean` into a few files run in parallel; the audit reads their concatenated output | new | 495 s | about 5 min | the audit must still see every one of the 4070 theorems exactly once (its existing check) |
| O5 | Verify stamp directories in parallel | new | 555 s | about 6 min | none beyond ordering of output; the summary line is unchanged |

With O1 to O5 together, the run on this machine would take about 2 to 2.7 h instead of 5.2 h (CONJECTURED; the sum of
the estimates above, with no allowance for contention). The CPUs
are idle 69 % of the time, so the gain comes from using them, not from checking less.

Two larger reductions would change the form of the evidence, not just its schedule. They are listed for a later owner
decision, not proposed:

- **The per-configuration work of `lake comparator`** outside its kernels (its build and, probably, its paranoid Lean
  kernel run under `lake`, together about a third of the samples of the stage, their split unknown) is repeated for each
  configuration. Whether any of it can be shared is a question about the comparator's sandbox and trust argument. It
  needs a reading of the comparator's source and a finer measurement first.
- **Content-addressed reuse** (REP-C item 9, research only): the 36 configurations re-check overlapping closures, about
  22 times the library. A kernel verdict reused by declaration hash could remove much of that, if the overlap is large, but a reused verdict is
  a different claim from a re-check, and the owner's decision 9 keeps this at research stage.

## 4. What this run does not show

- Variance: one run. The CONE run took 6 h 1 min with other processes on the machine; this one 5 h 12 min without.
- The CI runners have their own CPU and memory figures; no timing here transfers to them without a measurement there.
- The comparator's per-kernel times and the fixed cost per leanchecker process are not measured (section 1).
- Proportional memory per process was not measured; it decides how far O1 to O3 can go.

## 5. Revision of 2026-12-05, after the session-wide closeout audit

Appended; sections 1 to 4 above are left as pushed in f99c857. The closeout audit's reviewer of this document
recomputed every figure in sections 1 to 3 from the run's files and confirmed them, except the points below
(`review/2026-12-05-session22-closeout-answers.md`, findings R5-1, R5-2, R5-5 and R5-11).

- **Earlier comparisons, and variance (corrects the opening paragraph and section 4).** The CONE replay was not the
  only earlier comparison. The repository holds other complete replays, three of them faster (the machine and
  container of each are as their records describe them; they were not compared here):

  | Replay record | Modules | Per-module leanchecker, sum | Whole run |
  |---|---:|---:|---:|
  | `docs/replay/2026-11-30-session20-SPLX-verify-all.txt` | 323 | 1421.7 s | 3 h 47 min |
  | `docs/replay/2026-11-30-session20-CHEB-SPLIT-verify-all.txt` | 342 | 1625.0 s | 4 h 4 min |
  | `docs/replay/2026-12-01-session20-c4e4576-verify-all.txt` | 342 | 1633.1 s | 4 h 13 min |
  | `docs/replay/2026-12-03-session21-CONE-verify-all.txt` (machine shared) | 351 | (not recomputed here) | 6 h 1 min |
  | this run (eb0fb79) | 357 | 2180 s | 5 h 12 min |

  Against the c4e4576 run, 4 % more modules took 28 % more time per module (4.8 s against 6.1 s a module; the
  module `OscInt.Basic` 2.9 s against 3.8 s), and the whole run took 59 min longer. The work grew little. The
  speed of the machine, or of the container it ran in, varied by about a quarter, for reasons not measured. So the
  5.2 h of this run is one sample from an observed spread of about 3.8 h to 6.0 h. The statement "where the six hours
  go" is about this run's shares, not about a typical duration; the shares of the earlier runs were not computed
  here. The savings of options O1 to O5 were estimated from this run's stage times. On a
  faster run they shrink in proportion, so "about 2 to 2.7 h instead of 5.2 h" reads as "roughly half of the wall time
  of the same run", still CONJECTURED. Any qualification run of an option needs a sequential baseline run on the same
  machine, back to back, so that a gain is not confused with this spread.
- **CPU of `verify-toolchain` (section 1 table).** "About 16 % (two samples)" interpolates the CPU counters to the
  exact stage boundaries, which uses four samples. Every other row uses the samples inside the stage, and by that
  method `verify-toolchain` reads 21.5 % (the two samples at 17:33:50 and 17:34:20). Both are rough for a 67 s stage.
  No conclusion depends on them.
- **The `lake` block of each comparator configuration (section 1, "Comparator").** "1.5 to 2 minutes" describes 26
  of the 35 such blocks that end at lean4lean. Seven last 2.5 to 3.5 minutes and two are shorter. Six of the 35
  follow leanchecker, not the export. The reading of what runs in that block stays PLAUSIBLE.
- **Option O1 (section 3).** The owner already approved a bounded, opt-in comparator scheduler for qualification at 1,
  2 and 3 workers (`docs/decisions/2026-12-01-session20-owner-decisions.md`, decision 8). The sequential default stays
  until qualification passes and the owner approves a default. What awaits a decision is therefore the default and the
  order of work, not the qualification itself.
