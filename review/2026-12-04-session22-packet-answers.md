<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# The final session-22 research packet of 2026-12-04: intake, re-run, reconciliation (session 22)

Written by the lead, in the lead's words (rule 19, lessons 46). This record exists before any statement of this
session is frozen (rule 2). The packet holds no Lean proof. Nothing of the packet is committed: no file, no nested
archive, no brief, no quotation. Labels: VALIDATED means run in this session with the stated command; REDERIVED means
recomputed independently by the lead; NOT CHECKED means read only.

## 1. Provenance and intake

- Delivered by the owner on 2026-12-04 with the Session 22 instruction and a separate delivery receipt. One ZIP archive
  of 10 812 118 bytes; SHA-256 `5beed409b0a013f068c290462bb553299a1561a77ccb1b8f8b5079c366397d80`, equal to the receipt
  (VALIDATED, `sha256sum`). Hash equality establishes byte identity only.
- Members: 362 regular files, 11 792 692 uncompressed bytes, no absolute or `..` paths, no duplicate names, no
  symbolic links or special files (VALIDATED, Python `zipfile` inventory). The receipt's "compressed bytes 10812118" is
  the size of the ZIP file; the members' compressed sizes sum to 10 760 106. Not a defect; recorded so the two figures
  are not confused.
- Extraction with the packet's `reference/safe_extract.py`, read in full before running (hash-gated, bounded, refuses
  traversal, case/NFC aliases, non-regular and encrypted members, a file used as a parent; writes only into a new
  directory), into the session scratch directory, outside the repository: 362 files, 11 792 692 bytes.
- The packet's own checks, run from the clean extraction with `python3 -I -B` (Python 3.13.18 in this container;
  2026-12-04, finished by 13:20:23Z): `verify_manifest.py` PASS (361 files, manifest self-excluded); `recheck_fixtures.py`
  PASS (18 simulator, 3 external-candidate, 18 goal, 5 PCW records); `replay_v0_library.py` PASS 146 cases, and with
  `-O` PASS 146 cases; the full CLI replay `replay_v0.py` into a fresh output file: 146/146 normal and 146/146
  optimised, exit 0, 35.8 s wall (VALIDATED). This is a fresh run of the packet's pinned copy of the Python evaluator;
  it is not a run of the repository's checkout (the parity lane of this session does that).
- The nested private annex (SHA-256 `5883bef5…d593220` per the packet) was not opened; it stays out of the repository.

## 2. Remote state at intake (rule 17)

`git fetch` and the GitHub API at the start of session 22: `main` 406e3fa0ab7ceaa5683befc239da1b3a406abf0b, tree
2131ff04f9a8e17726c2a9cfd1c8fb49bdcaa9b9; the working branch `claude/beautiful-mayer-24iku4` at the same commit. Latest
release v0.8.0 (published 2026-12-02T05:16:49Z). `verify` run 47306163456 on 406e3fa: completed, success. `ci` run
47306163468 on 406e3fa: completed, failure (the packet's account: job `quick` 144949593890 failed in the release-pin
tests). The previous two `ci` runs on `main` (e879d66, 933461d) succeeded. Open pull requests: 30, 20, 7 (dependency
bot). The heads of the three work-in-progress branches named in the packet are unchanged
(`…-wip-resg` 81d4dba, `…-wip-lcomp` 29ec4b8, `…-wip-publish` a324422). The clone was shallow (555 commits) and was
unshallowed (695 commits) before any stamp or evidence check (rule 7). Ledger row G0-CI stays open.

Toolchain in this container: elan installer and `lean-4.35.0-linux.tar.zst` downloaded and checked against
`toolchain.sha256` (both equal); Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc; Mathlib binaries by
`lake exe cache get` (9 031 files). Rust 1.97.0. Git 2.43.0 (CI's runner had 2.56.1 per the packet).

## 3. Items and their relation to the decisions in force

1. **S0-A (first concrete instance).** The packet's route is sound in substance: HOP-E (`OscInt.API.hopEntry`, proved)
   instantiated on the chain gives the endpoints it states; the lead re-derived them with a literal transcription of
   the frozen recurrences (REDERIVED, exact arithmetic; `docs/replay/plants/2026-12-04-SIM/derive.out`). Two findings
   change the design: (a) a statement with the probability clause only does not depend on the sign of `t` or of `h`
   (`|u|²` is even in both), so the lead adds HOP-E's real- and imaginary-part clauses; (b) at `N = 2` the one-sided
   stencil `{+1}` satisfies every clause (its value is exactly `i/10`), so a statement at that precision does not
   discriminate a missing opposite hop; the `N = 8` instance does. The packet did not report (b). Also not reported
   there: proved instances of HOP-E on the same chain at `t = 1/8` and `t = 1` already exist in the CHEB sanity layer
   (`pm_eighth`, `pm_one`), so the batch is a registration of instances, not new mathematics. Batch SIM in
   `docs/statements.md` is the result.
2. **S0-B (general residual correspondence, RESG-v3).** No change: the draft stays private and unfrozen; no reserved
   protocol run. The packet's degree-one seed numbers (`3/5000`, `1/5000`, interval `[289/40000, 529/40000]`) are
   carried as development fixtures only.
3. **Development evaluators and adoption.** The packet's fresh corpus replay (above) is evidence about its pinned copy;
   cross-language parity on the repository's own checkout and packaging tests run in this session as a separate lane.
4. **Goal-dual, PCW repair, DTC, block transport, integer/Fourier.** Paper-level research, not frozen; carried in the
   ledger in dependency order. Not formalised in this session before S0-A.
5. **G0 and PINS-TXN.** The packet's two unapplied diagnostic patches are treated as proposals; a diagnosis lane reads
   the actual job logs of the failed run.
6. **Acceptance (R14) and activation.** Unchanged and blocked; nothing in this session touches them.
