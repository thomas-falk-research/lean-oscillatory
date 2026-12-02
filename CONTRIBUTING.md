<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Contributing

OscInt's value is its trust chain: a reader checks the kernel, three axioms, and a short frozen statement with
the definitions it unfolds to, in the pinned environment (toolchain, Mathlib revision, source files: the README's
section "What stays trusted" lists them), and nothing else. Every contribution keeps that chain intact. Read "Rules in force" at the top of `docs/lessons.md`
first; each rule there is binding.

## The local loop
```bash
lake exe cache get          # once: Mathlib binaries
make quick                  # build, guard, axiom audit, statement types, Gamma-free check (minutes)
make verify-all             # the full replay (three hours or more on 4 cores); CI runs it on main and weekly
make verify-all ONLY=guard  # one step of verify-all, with the same pass/skip rules
make inventory              # read-only: build products whose source is gone (also MODE=prebuilt, MODE=postbuild)
```
Use `nice -n 10 lake env lean -DautoImplicit=false <file>` to iterate on one file (`lake env lean` does not apply
the lakefile's `leanOptions`). Never run `leanchecker` on the root module `OscInt` (lessons 14).

Removing, renaming or moving a module leaves its build products behind under `.lake/build/` (which git ignores), and
the replay refuses a build directory that holds them (lessons 5). `make verify-all` therefore checks the inventory
before its first step (`tools/src/inventory.rs`, mode `prebuild`: an unbuilt tree passes, an orphaned product fails)
and prints the exact files with the `mv` commands that take them out of the build directory; it never moves or
deletes anything itself. Reconcile the products in the same operation as the removal, rename or move.
`verify_all` uses mode `prebuild` only; the strict check after the build remains the replay's own step "no stale
build products". The modes `prebuilt` and `postbuild` (missing outputs fail too) have no automatic caller yet: run
them by hand with `make inventory MODE=prebuilt` or `MODE=postbuild` until a declared prebuilt environment is wired
into the replay. A symbolic link is accepted at `.lake` and at `.lake/build` only (worktrees that share one build
directory); it is named in a note. When the check passes, `verify_all` prints one line `verify-all: INVENTORY PASS
…` before its first step: one more line containing "PASS" for whoever counts lines in a replay record.

## Hard rules (checked by `make guard` and the audit)
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `@[extern]`, `opaque`, `macro`,
  `elab`, `syntax`, `notation`, `run_cmd`, `run_tac`, `#eval`, `open Lean`, `Lean.`-qualified names, `attribute`,
  or `set_option` other than `set_option maxHeartbeats N in` in library files. Write `∞` for C^∞ (`ContDiff ℝ ⊤` is
  analytic here, lessons 12).
- Theorems use only `propext`, `Classical.choice`, `Quot.sound`.
- A stamped statement file (`OscInt/Statements/`) is never edited. A change is a new statement. The one exception
  (owner decision 2026-11-19, `docs/decisions/2026-11-19-attribution-blocks.md`): the fixed attribution block at the
  end of the file, which names the author and the licence. The tools compare the bytes before it with the stamp
  (`tools/src/sys.rs`, `ATTRIBUTION_BLOCKS`); a byte changed before, inside or after the block fails `make commit`.
  A new statement file carries an ordinary copyright header from the start, inside its frozen bytes.
- Records (review answers, replay records, session logs, pre-registrations, decision memos, release notes, result
  files) are never edited either, with the same single exception: `tools/attribution_blocks.py` appends the
  attribution block and verifies that nothing else changed. A new record is written with its attribution.
- No weakened statement or test to get green. A part that is false is reported with a counterexample.

## Adding a statement, end to end
The order matters: the statement is frozen and reviewed before any Lean proof of it exists, so "as stated" can be
claimed. (A proof on paper, and Lean proofs of special cases in a sanity layer, may be older; where they are, the
batch's paragraph in `docs/STATUS.md` says so. Wording of 2026-11-19, ratified by the owner that day:
`docs/decisions/2026-11-19-step5-waiver-six-batches.md`.)
1. **Mathematics.** Write the statement in `docs/statements.md`: hypotheses, conclusion, modelling choices, and
   what it omits relative to the source.
2. **Lean statement.** A `def XStatement : Prop` with a docstring starting `**<label>**` (the label and summary go
   into `stamps/statements.json`), a pin `theorem statement_pin_X : XStatement = XStatement := rfl`, sanity
   theorems on generic data (distinct coefficients, distinct sets for distinct roles, lessons 17) and a bite
   instance where a hypothesis fails and the definitions must say so. Each hypothesis is either a
   named `def` shared by the statement and its sanity theorems, with a bite instance proving its negation on data
   (lessons 11, 17), or tested by a sanity theorem that takes the statement constant as its only hypothesis and
   discharges it on generic data (lessons 33); in the second form at least one planted copy per statement is run and
   recorded, with the compiler output, under `docs/replay/plants/` before the stamp (owner decision 2026-11-09). `tools/target/release/scaffold <Name> <label>` (once it exists,
   ROADMAP §4) generates the skeleton; until then copy `OscInt/Statements/D4Limit.lean`.
3. **Challenge and comparator.** `Challenge/<File>.lean`: the final theorem with a `sorry` proof (never imported).
   A `comparator-<id>.json` naming that theorem. `make challenge-export`.
4. **Freeze.** Commit; `make commit` (both commitment producers must agree); `make stamp` (RFC 3161 ×3,
   OpenTimestamps ×2); add the pin lines to `stamps/pins.txt` (statement and `challenge:` lines); `make
   statements` regenerates `stamps/statements.json`; commit and push.
5. **Blind review.** Two fresh-context referees review the statement against `docs/statements.md` without seeing any
   proof. Prompts are not committed, and reports are not reproduced verbatim (owner privacy rule 2026-11-10, lessons
   46). The answers file under `review/` records each finding in the lead's words, with its severity and the evidence
   it cites. A
   BLOCKER or MAJOR means a new statement (back to 2), never an edit. A MAJOR whose finding is only against the prose
   of `docs/statements.md` (not the Lean text, not the sanity layer) is answered by a dated clarification there,
   recorded in the answers file with the referee's finding stated in the lead's words (owner decision 2026-11-09,
   `docs/decisions/2026-11-08-step5-memo.md`).
6. **Route and blueprint.** `docs/proof-<id>.md` (the mathematical route, each step with the Mathlib names it needs,
   each name `#check`ed at the pin, lessons 1); `Blueprint/<File>.lean` (one `def …Facts : Prop` per part); the lead's
   assembly `theorem x_of (h₁ : …Facts) … : XStatement` compiled before any part is proved. Check every interface
   numerically. A route referee reads route and blueprint; findings are folded into a "Revision after the route
   referee" section.
7. **Proofs.** One file per part under `OscInt/<Area>/`, by proof agents or people (briefs are not committed, step
   5). Integrate each part: `lake build <Module>`, guard, `#print axioms`, per-module `leanchecker`,
   commit.
8. **Final theorem.** `theorem OscInt.x : Statements.XStatement := x_of part₁ …` in a short final file; add it to
   `StatementTypes.lean` (`#assert_type_is`) and import it from `OscInt.lean`.
9. **Replay.** On a frozen, committed tree (lessons 16): `make verify-all`; record the output in `docs/replay/`.
10. **Post-proof review.** Two blind post-proof referees and an adversarial referee; answers in `review/`.
11. **Records.** The STATUS row (derived from the evidence, never typed as a claim), an entry in the session's log
    (`docs/progress/<date>-session<N>-log.md`), CHANGELOG,
    README status table, `docs/HANDOFF.md`. A user-facing theorem also gets an example and a docstring that cites
    the textbook statement it formalises.

## Changing a proof (no statement change)
Refactors are welcome: the statement types are fixed, so `make quick` (types and audit) and the replay are the
regression test. Keep each declaration under about 60 lines; helpers go in an `…Aux` namespace. Do not use `private theorem`: the
axiom audit (`Axioms.lean`) skips internal names such as private ones, so its count no longer matches the guard's
and `make quick` fails (found 2026-11-07; the strict count is the safety net, lessons 13).

## Commits and releases
Commit messages say what changed and what evidence was run. Releases follow `docs/policy.md`. Prepare a release
in a pull request: bump `lakefile.toml`, `CITATION.cff`, `.zenodo.json` and `codemeta.json` together, add the CHANGELOG section
`## vX.Y.Z`, and write `docs/release-notes/vX.Y.Z.md` with the SHA-256 rows of `stamps/statements.json` and
`tools/oscint_check.py`, a `## Statement changes` section that names every changed entry's label (also under
`### Statement changes` in the CHANGELOG section), and the same date in `CITATION.cff`, `codemeta.json` and the
CHANGELOG heading (`tools/release_preflight.sh X.Y.Z` checks all of this locally, against the previous release tag,
and prints the exact rows). From the next release on, the notes'
`## Publishing` section names, in the step that runs `tools/publish_release.sh`, what the owner's machine needs
(the notes up to v0.8.0 do not, and no tool checks that the section does): bash 3.2 or newer, `git`, `gh` logged
in and with a `gh attestation verify` that has the flags `--signer-workflow`, `--source-ref` and `--source-digest`,
one of `shasum`, `sha256sum` and `openssl`, and the standard tools the script's header lists.
`tools/publish_release.sh --requirements` checks this without the network, and every run checks it before doing
anything else. The script uses only POSIX options, so macOS as shipped plus `git` and `gh` should be enough,
without GNU coreutils and findutils (the dry runs of v0.7.0 and v0.8.0 stopped on macOS at `find -printf` and
`sha256sum --strict --quiet`, which it no longer uses). That is not established yet: its self-test runs under
simulated BSD tools (scripts that refuse GNU-only options), which is not macOS. Until the self-test has passed on a
Mac, the owner runs there, from the repository root (no network, no `gh` login; without `gh` it says so and still
runs every check), `bash tools/publish_release.sh --self-test > publish-self-test.txt 2>&1; echo "exit status $?"`
and sends the file and the exit status line; the file ends with a summary of the tools found and the line
`publish-release self-test: PASS` or `publish-release self-test: FAIL`, whatever stopped the run.
`tools/release_preflight.sh` still needs GNU coreutils and sed.

After it merges, the owner dispatches `release-candidate` on `main` with the version
(Actions → release-candidate → Run workflow): it re-runs preflight, the full replay and `ci.yml` on that commit,
builds the assets with `SHA256SUMS` and a Sigstore build-provenance attestation, and prints the command
`tools/publish_release.sh vX.Y.Z <commit> <run id>`, to run from a checkout of the release commit, first with
`--dry-run`: it checks the run, the assets, the release body and the attestations before anything is public, then
creates the tag and the release, as a draft until its assets are checked (CI never writes tags or releases; never
create them by hand). Publishing triggers `post-release`: the tag must be on `main` and have a
successful candidate run, the published assets must be exactly the attested ones, `examples/consumer-release` is
built against the tag and checks every proved statement, and a pull request records
`docs/release-notes/vX.Y.Z.commit` and moves the pins (merge it when `ci` and `verify` are green). The pins it moves
are the managed lines of `tools/release_pins.py`, the one definition that `make docs-check` and
`tools/check_release_pin.sh` use as well: a new installation instruction with a pin is added there as a managed line
in the same change, records keep their pins as history, and a pin of no class fails `make docs-check`. Zenodo then mints
the version DOI; record it in `CITATION.cff` and the README.

CI (`docs/decisions/2026-11-08-ci-release-review.md`): `ci.yml` (quick, tools, consumer) on every pull request and on
`main`; `verify.yml` (the replay, in parallel jobs, verdict in `verify / verdict`) on pull requests to `main` that
are not drafts, on `main`, weekly and from the release; open pull requests as drafts while work is in progress.
