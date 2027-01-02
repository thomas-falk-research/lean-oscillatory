<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Depending on OscInt: an integration guide

For a project that uses OscInt's theorems and wants to know, in CI, that it depends on exactly the reviewed
statements. See the [version policy](policy.md) and the [limits of the downstream check](../README.md#depending-on-oscint).

## 1. Pin a release
```toml
# lakefile.toml
[[require]]
name = "oscint"
git = "https://github.com/thomas-falk-research/lean-oscillatory"
rev = "v0.8.0"   # or the full commit hash from docs/release-notes/v0.8.0.commit (against a moved tag)
```
Use OscInt's `lean-toolchain` (`leanprover/lean4:v4.35.0`); Mathlib comes with OscInt at the revision it was checked
with. Then `lake update oscint && lake exe cache get && lake build`.

## 2. Use only the stable surface
`import OscInt.API`. Use the theorems listed as `proved_by` in `stamps/statements.json` (and their statement constants
`OscInt.Statements.*Statement`); everything else (`OscInt.D4.*`, `OscInt.StationaryPhase.*`, `…Aux`, `Blueprint`) may be
renamed in a patch release. `docs/which-theorem.md` says which theorem fits which phase.

## 3. Check in CI that you got the reviewed statements

Set `EXPECTED_SHA` from an independently trusted copy of the [release notes](release-notes/v0.8.0.md)
for the revision you selected. A digest computed from the downloaded registry itself cannot authenticate it.
The release has 129 statements. The 145-statement development tree uses a different pin.
The [ORD replay](replay/2027-01-01-session25-ORD-verify-all.txt) covers
`7de80f906bb6618b544da1904031d7ee89883cf0`, including `OscInt.API.orderPeriod`.
The registry SHA-256 is `16f8b47b477999cc0f413010d2a3cee280c53a305107b63adec63eb8a8ea0cb9`.

For the previous development checkpoint with 141 statements, see the following record.
The [SPARSE replay](replay/2026-12-31-session24-SPARSE-verify-all.txt) covers
`64cccb7c800a6935561e9233038d9b4f9f340696`, including `OscInt.API.sparseEntry`.
Its registry SHA-256 is `4597d2f4bdbde5fdf504008c0ec66523d335206819cf7aabca856e0394c941ff`.
For each unreleased revision, authenticate the source commit and digest independently.
Do not substitute the release digest.

```bash
lake build OscInt Blueprint     # the checker replays every OscInt and Blueprint module
python3 .lake/packages/oscint/tools/oscint_check.py \
  --statement OscInt.Statements.FoldOnStatement \
  --expect-sha256 "${EXPECTED_SHA:?Set EXPECTED_SHA to the independently trusted registry digest}"
```

The default includes kernel replay and recomputation of commitments. Skipping either with `--no-kernel`,
`--no-commitments` or `--fast` yields PARTIAL at best.
It fails if the statement list changed (drift), if a statement's commitment differs from the stamped one, or if the
kernel rejects a module. Against tampering keep your own copy of `oscint_check.py` whose SHA-256 is the one in the
release notes, and pin the commit hash, not the tag.

## 4. Upgrading
1. Read the target release's CHANGELOG section "Statement changes" (every release has one, possibly "none").
2. A patch release (0.y.Z): no statement, commitment or `proved_by` name changes; `stamps/statements.json` is byte-identical,
   so your `--expect-sha256` pin survives. Update `rev` only.
3. A minor release (0.Y.0 before 1.0.0): new statements, possibly changed ones (listed). Update `rev` and the
   `--expect-sha256` value from the new release notes after reading the list.
4. A Mathlib upgrade changes commitments of statements whose definitional closure changed; those statements are
   re-frozen under new names (`docs/policy.md`, "the re-freeze rule"). Your code keeps compiling against the old names
   until they are removed after one deprecation release.

## 5. When your phase does not fit
Open an issue with the template "My phase doesn't fit a statement" (`.github/ISSUE_TEMPLATE/`): the phase, the set,
what the classifier or your own analysis says about its critical points, and the bound you need.
