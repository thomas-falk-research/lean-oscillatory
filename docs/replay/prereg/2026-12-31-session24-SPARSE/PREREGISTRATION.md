<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Acceptance replay registration for SPARSE and SPARSE-READ

Written on 2026-12-31, before the launch. The subject is commit
`64cccb7c800a6935561e9233038d9b4f9f340696`, tree
`c73441cd5a6e09ffa8088fc4fd099140a00f76c7`, on
`codex/oscint-sparse-certification`. The replay covers the whole Lean library.
The four new API entries address a conditional truncation and product estimate,
the rounded detector readings, the compatibility result for BOX and the independent
HOP-E check. The Python programs and their translations to Lean remain outside
the formal guarantee.

## Subject and calibration

The push gate's guard at this commit reports 376 files, 4162 theorem declarations
and zero violations. It passed at 10:21:19 UTC on 2026-12-31. Its complete
log with the preceding commit, dates and elapsed times has SHA-256
`c904151da06c58907d90cb833a980839fe76cdadf847469fb1353dfe04cc0d4a`.
The audit counted 4162 of 4162 clean and all 141 public theorem names appear.
The normalised lean-stage skeleton and the reference agree. From git objects, `expect.py` gives 374 modules, 141 type
assertions, 141 statement commitments, 39 comparator files and 69 stamp directories.
The type list equals the registry projection. The union of configuration targets
equals the API names in that list. The 39 configurations all build OscInt.

The accepted reference is the unmodified make output in
`docs/replay/2026-12-05-session23-USIM-verify-all.txt`, lines 121 through 3235,
commit `a790848b1bf91da38138a38b503ac81be632d295`. The file here is `reference.log`
(SHA-256 `127cec94f0c7daf06b8a107a67d570396930cdbd2abbef20f717820885fa8b59`).
The toolchain pins, Rust sources, tests, manifest and lock file agree. The new
Makefile moves an unexport, also unexports JOBS and adds an opt-in research
target. The nine verification stages and commands are unchanged. The same 14
Rust test binaries and 99 tests ran in the isolated probe. The build is warm.
The known Implicit4 linter lines are in the reference. Only the shape variations
described below and ordinary variations handled by version 2 (identifiers, counts,
times, digests and repeated blocks) are expected.

The method is `docs/replay/method/2026-12-06-replay-checks-v2/`. This is the first
SPARSE application of the method. The repository version and the historical
registrations stay unchanged. Differences in the registered copies follow.

* The reference, its calibration predecessor and this checkout install the same
  toolchain at three different paths. In `strict.py` the three literal roots in
  the installation acknowledgment replace the generic match under /root.
  `targets.py` requires the actual path and both pinned archive hashes.
* The slow-declaration notices in the earlier local kernel replay included private
  Mathlib declarations in addition to the names in the reference. S1 in `strict.py`
  recognises the timing line with a theorem name and positive integer duration.
  S3 already excludes these timings from the fixed kernel sequence.
  `targets.py` requires those declarations to be theorems in the actual library
  export, and requires each such timing to occur in the lean4lean run. This checks
  membership in the full export, not the exact reachability set of each comparator.
* The new FreeTSA tokens include fractional seconds. `binding.py` and `strict.py`
  parse whole seconds or one to six decimal places. The 900-second window is
  inclusive and evaluated with fractional precision. The launch second must be
  strictly later than all registration tokens. `time_controls.py` tests the exact
  parsing code, including 900 seconds plus one microsecond, and the 207 subject
  tokens. `targets.py` compares the log against each token's printed time.
* `targets.py` also checks the whole-library export digest, theorem membership,
  actual axiom list, declaration count against nanoda, exact comparator target
  lists and module, and saved raw checker exit and acceptance evidence. Six
  additional negative controls cover the registered root, a removed fractional
  part, a target substitution, a missing public theorem in the export index and
  two invalid timing records. These are supplementary checks of the actual build
  products and require the products to rerun. The four method checks work from
  the recorded evidence and git history.

A first rehearsal of the old calibration identified the third installation
path in the session-22 reference (S1 and S2). With that exact path included,
the registered four checks reproduced the 91-plant calibration report byte
for byte using the method's synthetic post-run metadata and the session-23
evidence. No check on the forthcoming run uses synthetic metadata.
The calibration report has SHA-256
`3b1a19ec2ff70a7ac9253afdf3f1a8d100975005bf0d9b9b4705065a01e8fec3`.

## Launch and decisions

All paths in the following commands are absolute except the checkout denoted by
the current directory. REG is the directory containing this note. OUT is the
empty run directory. PLANTS is a separate, fresh output path. REV and REF are the
subject and reference commits above. The host-specific `launch.sh` records the
actual checkout environment and the two watchers. Its hardcoded paths are for
this run only. `expect.py` and `config.json` bind the selected subject and tools.

```sh
python3 -I "$REG/expect.py" "$PWD" "$REV" > "$REG/expected.json"
python3 -IB "$REG/time_controls.py"
(cd "$REG" && LC_ALL=C sha256sum * > PREREG-HASHES.txt)
bash "$REG/tsa.sh" "$REG" "$PWD/stamps/roots"
python3 -IB "$REG/verify_reg.py" "$REG" "$PWD/stamps/roots" reference.log
bash "$REG/launch.sh"
```

Only the SHA-256 digest of the list is submitted in timestamp requests. Wait
until the verified token times precede launch. Run no other Lean process. Launch
detached inside a network-disabled namespace with a temporary /run and /tmp.
The source and registration are read-only there. Build products, package cache,
Cargo home and the output directory are writable. Lake's own sandbox stays on.
The second watcher, outside the namespace, samples foreign Lean processes and
free space on the host. Require successful exit and no foreign process in either
watcher. All nine make configuration variables are unset. Module replay is
sequential. Require a clean full clone, preflight and inventory success, no
skips, exit zero, a single RESULT PASS, matching tracked bytes and the following
checks on the real output.

```sh
python3 -IB "$REG/verify_reg.py" "$REG" "$PWD/stamps/roots" reference.log
python3 -IB "$REG/check.py" "$REG/expected.json" "$OUT" 376 4162 "$REG/config.json" "$REG"
python3 -IB "$REG/supplement.py" "$REG/expected.json" "$OUT" . "$REV"
python3 -IB "$REG/binding.py" "$OUT/raw.log" . "$REV" "$REG/reference.log" "$REF"
python3 -IB "$REG/strict.py" "$OUT" . "$REV" "$REG/reference.log" "$REG"
python3 -IB "$REG/targets.py" "$OUT"
python3 -IB "$REG/plants.py" "$OUT" "$PLANTS" "$REG" "$REG/expected.json" "$REG/config.json" . "$REV" 376 4162 comparator-SREAD.json stamps/20261231T082605Z-b743353cd9e2 "$REG/reference.log" "$REF" OscInt.Front.SparseSeriesFinal
```

Use the acceptance rule in METHOD section 3, plus the additional host watcher,
time controls and targets checks above. Require exits of zero and every applicable
ALL OK summary. The real output and the unaltered control must pass. Require all
91 alterations caught for the intended reasons, all 37 conditions covered, and
compare each catch with calibration. Differences are findings. The two known
binding crashes on deliberately malformed cases are never counted as catches.
A crash, BAD finding or interruption on the real run requires a retained record
and a fresh run on a clean head.

The chosen comparator, stamp and module exist and the stamp is pinned. Moving
the Sectigo time 08:26:58 by 721 seconds stays on the same date (E7).
The sequential run is expected to exceed the reference's five hours. Check the
duration conditions on the actual record. Require over 250 watcher lines (B8),
at least 3000 seconds (E16), sample four beyond 120 seconds (H10) and adjacent
different timestamps in the second half (H4). No substitutions if these fail.

The limitations in METHOD section 4 apply. These are checks of evidence produced
on one machine. Sampling can miss short processes. The original commit, raw logs,
independent review, hosted CI and clean reruns remain important. A draft workflow
with its main verification jobs skipped cannot support a hosted kernel replay claim.
