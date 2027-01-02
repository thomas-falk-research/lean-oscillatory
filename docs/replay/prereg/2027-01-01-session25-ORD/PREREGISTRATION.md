<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->


# ORD acceptance replay registration, second attempt

Written on 2027-01-01 before launch for commit
`7de80f906bb6618b544da1904031d7ee89883cf0`, tree
`ae9dce616d12dfb9b9a95f0a5a7450bc415391f7`, on
`codex/oscint-sparse-certification`. The four additions concern exact
order enumeration, transfer of a truncated signed sum, the signed pair
recurrence and a comparison with a lifted periodic detector. This run
checks the full Lean library. Separate consumer examples and Python
experiments are outside the library replay.

## Reason for a new run

The registration with list SHA-256
`33647f7e5a8125d68179e9e5f3df269948ddf785ef9e0036f5154822ddc20ec8`
preceded the 06:48:06 UTC run. That make invocation finished successfully
at 18:12:54 UTC on January 1. The four method checks passed. However the
additional targets check still demanded the previous library's 4,162
theorems. It raised ValueError at the cardinality check, invalidating that
attempt for acceptance. Preserve the earlier registration, run and error
unchanged. Raw log SHA-256 for the rejected attempt is
`11365aa005d11ae310c381271d7cb812dad14f97a8c2418fb086f110d2ba46d2`.

Here the corrected targets check requires exactly 4,229 distinct audited
names, the number fixed by the guard, gate, first registration and first
independent audit. A new control must reject a list truncated to 4,162.
The launch script uses a new directory for the second registration and
run. All other registration files apart from this note, the hash list
and tokens are unchanged from the first registration. Reuse the same
subject, pre-run gate, method calibration and expected inventory. Start
a complete fresh run with both watchers. No data from the first run can
stand in for a second-run requirement.

## Subject and calibration

The gate passed at 06:45:09 UTC on 2027-01-01. The complete local gate
log including the commit, tree, dates, disk sample and elapsed time has
SHA-256 `ea039f086397d2555c273324ab09186fd8b67a06155219050b33c56f4d930ec1`.
The guard reported 390 files, 4,229 theorem declarations and no violation.
All 4,229 were clean in the axiom audit, which included all 145 public
names. From the subject's git objects `expect.py` counted 388 modules,
145 type assertions, 145 commitments, 40 comparator files and 72 stamp
directories. The type assertions equal the statement registry projection.
The union of the comparator targets equals that set of public names.

Keep the same accepted reference as the SPARSE registration. It is the
unmodified make output in
`docs/replay/2026-12-05-session23-USIM-verify-all.txt`, lines 121 through 3235,
commit `a790848b1bf91da38138a38b503ac81be632d295`. Its copy `reference.log`
has SHA-256 `127cec94f0c7daf06b8a107a67d570396930cdbd2abbef20f717820885fa8b59`.
Relative to the accepted session 24 subject, the toolchain pins, Makefile
and Rust verification sources did not change. The expected build is warm.
The known Implicit4 warnings occur in the reference. Before launch, the
independent stamp verification matched every subject token time and all
72 block shapes matched reference forms.

Use the method in `docs/replay/method/2026-12-06-replay-checks-v2/`.
The previous session's registration describes the adaptations to the
three toolchain paths, timing lines and fractional seconds. Keep those
changes intact. The following updates also apply to the second attempt.

* `time_controls.py` expects 216 subject tokens across 72 stamps. It passed
  the 900-second boundary cases, strict launch comparison and invalid
  timestamp tests, using the actual registered parsers.
* `targets.py` now removes orderPeriod from the export index and substitutes
  orderPair for orderPeriod in the comparator target list as negative
  controls. The four inherited negative controls, toolchain pin checks,
  comparison with raw tokens, export digest, declaration count, module,
  theorem membership and raw checker validations are retained. The
  supplementary checks use the replay products. The four method checks
  can be run on the records and git objects alone.

The four checks on the method's calibration case reproduced the 91-plant
report byte for byte. This uses the historical synthetic post-run metadata
only for calibration. The report SHA-256 is
`3b1a19ec2ff70a7ac9253afdf3f1a8d100975005bf0d9b9b4705065a01e8fec3`.
The new run must supply its own complete metadata.

The first preparation archived regenerable Lake setup JSON files. The
same warm checkout is used here. To restore working space, independently
check all 40 challenge exports against their signed pins again and clear
those regenerable files. Require a fresh preflight and regeneration of
all 40. Keep both disk and process watchers active.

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
python3 -IB "$REG/check.py" "$REG/expected.json" "$OUT" 390 4229 "$REG/config.json" "$REG"
python3 -IB "$REG/supplement.py" "$REG/expected.json" "$OUT" . "$REV"
python3 -IB "$REG/binding.py" "$OUT/raw.log" . "$REV" "$REG/reference.log" "$REF"
python3 -IB "$REG/strict.py" "$OUT" . "$REV" "$REG/reference.log" "$REG"
python3 -IB "$REG/targets.py" "$OUT"
python3 -IB "$REG/plants.py" "$OUT" "$PLANTS" "$REG" "$REG/expected.json" "$REG/config.json" . "$REV" 390 4229 comparator-ORD.json stamps/20270101T030558Z-fea92d219d9c "$REG/reference.log" "$REF" OscInt.Front.SparseOrdersFinal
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
the Sectigo time 03:06:29 by 721 seconds stays on the same date (E7).
The sequential run is expected to exceed the reference's five hours. Check the
duration conditions on the actual record. Require over 250 watcher lines (B8),
at least 3000 seconds (E16), sample four beyond 120 seconds (H10) and adjacent
different timestamps in the second half (H4). No substitutions if these fail.

The limitations in METHOD section 4 apply. These are checks of evidence produced
on one machine. Sampling can miss short processes. The original commit, raw logs,
independent review, hosted CI and clean reruns remain important. A draft workflow
with its main verification jobs skipped cannot support a hosted kernel replay claim.
