# Pre-registration: acceptance replay of batch USIM (session 23), written before the launch

Written by the lead on 2026-12-05, before `make verify-all` is started. The SHA-256 of `PREREG-HASHES.txt`, which lists
every file of this registration, is submitted to three RFC 3161 time-stamp authorities before the launch. Only the
digest leaves the machine. The tokens are verified against the repository's pinned roots (`stamps/roots/`). The replay
record cites this registration, and the registration directory is committed with the record after the run.

This registration follows the owner's decision of 2026-12-05, point 1
(`docs/decisions/2026-12-05-session23-owner-decisions-after-reconciliation.md`): it records the three
replay-obligation checks and their planted controls, with the actual configuration, manifest and subject binding.
The three checks are those named by the second addendum of the session-22 replay
(`docs/replay/2026-12-04-session22-SIM-verify-all-addendum-2.txt`, point 1).

## 1. Subject

- Commit `a790848b1bf91da38138a38b503ac81be632d295`, tree `435d65b22a44271575564d3eaffcf873acc7ac34`, branch `claude/affectionate-meitner-0vajk0`.
  - It is the commit that adds the stamp `stamps/20261205T194914Z-50738c83bbf4` (`make stamp` on `50738c8`, the post-proof answers of USER-SIM-1)
    to `50738c8`.
  - Its push gate (`make push-gate RUN=1`) ran from 2026-12-05T19:49:46Z to 20:09:39Z (log SHA-256 bdb5dd58…17c5); it was pushed at 20:09:47Z, exit 0. Its guard line reads
    `guard: ok: 365 file(s), 0 violations, 4101 theorem declaration(s)`.
- The runner refuses any other HEAD, any non-empty `git status --porcelain`, any registration file that differs from
  `PREREG-HASHES.txt`, any configuration variable of section 2 that is set, and a `lean` or `lake` that does not
  resolve to the registered directory. It records HEAD, the tree and the status again after the end.
- What binds the log to the subject. The log itself names no commit. The binding is:
  - `meta-before.json` and `meta-after.json` (HEAD, tree and a clean status, before and after);
  - check 3 below, which ties every comparator block and every stamp block of the log to git objects of the commit;
  - check 1, which ties the log's sets (modules, TYPE-OK lines, commitments, comparator pairs, stamp directories) to
    `expected.json`. `expected.json` is derived by `expect.py` from the git objects of the commit, not from the working
    tree.

## 2. Actual configuration (recorded by the runner in `meta-before.json` before make starts, and checked)

- Command: `make verify-all`, run by `run.py` as a new session under `setsid nohup`, with stdin from `/dev/null`.
  - No make arguments are given, so there is no `ONLY` and no `JOBS`.
  - `lean-replay` is sequential (`OSCINT_REPLAY_JOBS` unset).
- The variables that make, the Makefile or the tools read and that would change what runs must all be unset:
  `LAKE`, `ONLY`, `JOBS`, `OSCINT_REPLAY_JOBS`, `MAKEFLAGS`, `MFLAGS`, `MAKELEVEL`, `MAKEFILES` and `GNUMAKEFLAGS`.
  - Found by reading the Makefile and `grep` for `env::var` in `tools/src`. Besides `PATH`, the Rust tools read only
    `OSCINT_REPLAY_JOBS`.
- `lean` and `lake` resolve to `/root/lean/lean-4.35.0-linux/bin`. Their SHA-256 values are in `config.json`:
  - `lean` `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`;
  - `lake` `8ba83c98f76562d03b8dbc33f1057151ba6cbb121679dde76b2260ccc90495e1`.

  The session-22 runner put `~/.elan/bin` first on `PATH`, and that directory does not exist on this machine; this
  runner takes the directory as an argument instead.
- `Makefile` and `tools/replay_preflight.py` in the working tree equal the commit's. Their SHA-256 values are in
  `config.json`.
- The toolchain is `lean-toolchain` and `lake-manifest.json` of the commit: Lean 4.35.0 and Mathlib 56a00585. The
  runner records the versions of lean, lake, cargo, rustc, Python, bwrap, zstd, git and make, the machine (CPUs,
  memory, kernel) and the free disk.

## 3. The three replay-obligation checks

All three are run on the replay's output directory after the run. Each prints one OK or BAD line per obligation and
exits 0 only if every one is OK. The exit status of `make` alone is not accepted.

1. `check.py`: the pre-registered obligations. It is the session-22 check (SHA-256 `5c632ffc…ba85`) with these changes:
   - Each of the six whole-library kernels must have exactly one PASS line and no FAIL line. The old check only tested
     presence (session-22 closeout finding R1b-4).
   - Four obligations are added on the configuration and the registration actually in force at the launch:
     - the registration's file hashes, the hash of `PREREG-HASHES.txt`, and the runner's own hash;
     - the configuration variables are all unset;
     - `lean` and `lake` are the registered paths and SHA-256 values;
     - the Makefile and the replay preflight are the registered ones.

   On the subject it checks, each as an exact set, with nothing missing, extra or duplicated:
   - HEAD and tree, before and after; a clean tree; exit status 0; `build/skipped/` empty;
   - the nine stages PASS and `RESULT PASS`; no FAIL, `error:`, panic or traceback line;
   - the inventory: 363 modules and oleans, and zero for every orphan, missing, unsafe or error count;
   - guard: 0 violations, and its counts equal to the gate's (365 files, 4101 theorem declarations);
   - the axiom audit: every theorem clean, with exactly `propext`, `Classical.choice` and `Quot.sound` permitted;
   - one theorem count in guard, the audit and the export;
   - 137 `TYPE-OK` lines, equal to the `#assert_type_is` lines and to `proved_by` of `stamps/statements.json`;
   - Gamma-free: 2 controls rejected, and every other line OK;
   - 363 per-module `leanchecker` PASS lines, and "no stale build products" for 363;
   - the whole-library export accepted by the six kernels;
   - 137 commitment lines `commit: <statement> matches its stamp <stamp>`, equal to `statements.json`;
   - 37 comparator pairs, equal to the `challenge:` lines of `stamps/pins.txt` and to the `comparator*.json` files
     of the tree, with one "Your solution is okay!" per pair. Among them is `comparator-USIM.json` against
     `stamps/20261205T170834Z-299b747f7623`;
   - 66 stamp directories verified, `66 verified, 0 failed`;
   - `statements: ok … (137 statements)`;
   - the watcher: 0 foreign Lean processes in every sample, no abort, and exit 0 after make ends.
2. `supplement.py`: block-level obligations. It is the session-22 supplementary check (SHA-256 `e4357f9e…7623`); only
   two printed names changed, whose counts now come from `expected.json`.
   - Every comparator block runs and accepts each of the six kernels once, has one okay line and one export line
     matching its manifest, and con-leche and con-ron agree on a positive count.
   - The whole-library export: nanoda checks every exported declaration, con-leche equals con-ron, and the lake check
     reports six acceptances.
   - Every stamp block has its manifest line, three RFC 3161 OK lines and only the two OpenTimestamps lines besides.
   - The Gamma-free OK lines and controls equal `GammaFree.lean` at the commit, with no SKIPPED line.
   - No case-insensitive failure word appears beyond the known benign phrases.
   - The watcher sampled every 60 s with no gap from the launch to the end.
3. `binding.py`: binding to configuration, manifest and subject. It is the session-22 closeout binding check (SHA-256
   `054e3462…deea`), unchanged except its docstring.
   - Every comparator block is bound to its configuration's pin, to its stamped export (name and hash, against the
     `challenge-export` line of the pinned stamp's manifest), to its target theorems, and to positive kernel counts.
   - Every stamp block is bound to the commit and file count of its directory's own manifest, with three time-stamp
     times 0 to 15 minutes after the directory name and the two OpenTimestamps lines verbatim.
   - The `lean` stage is a bare `lake build` that completes before the audit, and the toolchain line is present.
   - Every per-module `leanchecker` time is positive.
   - Each recomputed commitment hash equals the `commitment` line of the stamp it matches.
   - tools-test: the Rust sources equal those of the reference commit `eb0fb79` (verified empty
     `git diff --stat eb0fb79 a790848b1bf91da38138a38b503ac81be632d295 -- tools/src tools/Cargo.toml tools/Cargo.lock tools/tests`). The test binaries
     and pass counts equal those of the session-22 replay log, `raw.log` SHA-256 `128df112…decd`.

## 4. Planted controls (`plants.py`)

`plants.py` builds altered copies of a replay output directory and runs the three checks on each. It has 51 plants and
one positive control (the unaltered copy).

| Family | Plants | Content |
|---|---|---|
| A | 20 | the session-22 calibration plants (dropped or duplicated module, comparator pair against a wrong stamp or missing, dropped TYPE-OK, other stamp in a commitment line, SKIPPED stage, INCOMPLETE result, FAIL line, extra permitted axiom, audit not all clean, missing kernel, stamp and statement counts, Gamma-free control accepted, orphan olean, foreign Lean process, wrong HEAD, non-zero exit, dirty tree) |
| B | 8 | the session-22 first audit's altered logs (one Gamma-free OK line, okay line moved between configurations, time-stamp FAILED, manifest mismatch, capitalised Error, kernel REJECTS, con-leche 0, 200 watcher samples deleted) |
| C | 12 | the session-22 closeout reviewer's altered logs (finding R1b-1: tools-test FAILED, lean4lean REJECTS and con-leche 0 in the target block, sectigo FAILED, a test binary missing, OpenTimestamps invalid, a stamp block with the wrong commit and a late time, the target export mismatched with a target missing and lean4lean 0, a partial build, leanchecker 0.0 s, commitment hashes missing, the target block replaced by the previous configuration's) |
| D | 11 | the configuration and subject obligations added here (registration files differ, other `PREREG-HASHES.txt`, unregistered runner, `OSCINT_REPLAY_JOBS` set, `ONLY` set, other lean binary, other lake path, other Makefile, other tree, other HEAD after, a duplicated kernel PASS line for R1b-4) |

A check catches a plant when it exits 1 with its "NOT ALL … OK" summary line. A traceback or any other exit is
recorded as a crash: it fails closed, but it does not count as a catch.

Calibration before this registration, on the session-22 replay of `eb0fb79`:
- The base is its `raw.log` (SHA-256 `128df112…decd`), `meta-after.json` and `watch.log`, with its `meta-before.json`.
  The section-2 fields were grafted onto that `meta-before.json`; they are labelled `_calibration_note` and come from a
  calibration copy of these scripts.
- `expect.py` at `eb0fb79` reproduces the session-22 `expected.json` byte for byte.
- The adapted `check.py` passes the base with 37 of 37 obligations. `supplement.py` passes it 6 of 6, and
  `binding.py` 6 of 6.
- On the 51 plants:
  - the positive control passes all three checks, and every plant is caught by at least one check;
  - check catches 31 plants, supplement 17 and binding 15;
  - binding crashes on A3 and A6, whose stamp path does not exist at the commit (fail-closed); check catches both;
  - output in `calibration-plants.out`.
- The runner was dry-run on a throwaway repository with a stand-in `verify-all`:
  - a dirty tree, a set `OSCINT_REPLAY_JOBS` and a changed registration file were each refused with exit 2;
  - a run from a relative output path wrote every file;
  - with a renamed `sleep` called `lean` running outside the run, the watcher logged one foreign Lean process in each
    sample;
  - output in `dry-run.txt`.

## 5. Acceptance rule (fixed now; nothing is dropped or weakened after the run)

USER-SIM-1 is called "machine-checked as stated" only if all four of these hold:

1. `check.py` prints `ALL OBLIGATIONS OK`, `supplement.py` prints `SUPPLEMENT ALL OK`, and `binding.py` prints
   `BINDING ALL OK`, each on the real output directory.
2. `plants.py`, run on the real output directory with `CFG = comparator-USIM.json` and
   `STAMPDIR = stamps/20261205T170834Z-299b747f7623`, prints `PLANTS ALL OK`. That is, the real log's unaltered copy
   passes all three checks, and each of the 51 plants built from the real log is caught by at least one check.
3. The catch pattern on the real log is reported in full, plant by plant. Any difference from the calibration pattern
   is reported as a finding. It does not change the verdict unless it makes condition 2 fail.
4. The three tokens on this registration verify, and their times precede the launch time in `meta-before.json`.

Any BAD line, crash of a check on the real log, or interrupted run is recorded as such, and the replay is repeated on a
clean head.

## 6. Isolation during the run

- No subagent runs.
- The lead runs no Lean, lake, leanchecker, make or cargo command. The lead writes nothing in the main checkout: no
  commit, no checkout, no file.
- Allowed: reading files, read-only git commands, and light Python in the scratch directory on records and logs.
- Background waits that end by themselves are restarted at once.

## 7. Evidence kept (raw, none edited)

- `raw.log`, `ts.log`, `samples.tsv`, `watch.log`, `watch.out`, `pids`, `meta-before.json` and `meta-after.json`.
- The outputs of the three checks and of `plants.py`.

A failure is kept the same way as a success.

## 8. What none of the checks covers (stated before the run)

- The start and end times come from the machine clock. The clock is compared with the time-stamp authorities at the
  registration.
- The recipe lines that make echoes are not compared with the Makefile line by line. The Makefile's hash is bound
  instead (section 2).
- The working tree is checked clean before and after, and the watcher looks only for foreign Lean processes. A change
  to tracked files during the run that was undone before the end would not be seen.
- Every verdict about the mathematics rests on the kernels named in the log. The checks verify that the log says what
  a complete run says; they do not re-run a kernel.
