<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# The certificate contract, version 0.3, revision 1 (experimental; opt-in strict format)

Version 0.3 adds one certificate format, `oscint-certificate/0.3`, whose verdicts require a pinned statement list and,
for every kind that cites a theorem, a pinned acceptance manifest that lists the cited statement. It is the owner's
decision 4 of 2026-11-30 (`docs/decisions/2026-11-30-session20-owner-decisions.md`), reconciling the packet's
supplement `contracts/acceptance-0.3-decision.md` (session 20; external, recorded in
`review/2026-11-30-session20-packet-answers.md`) with the two checkers' source. Where this page and the packet differ,
this page governs; the differences are listed in section 9. Everything in version 0.2 revision 2
(`docs/contract/certificate-v0.2.md`, "0.2" below) holds unchanged for certificates of formats `oscint-certificate/0.1`
and `oscint-certificate/0.2`, including the gate of the kind `hop-entry`, the verdict format `oscint-verdict/0.2`
and its exact keys. Nothing here is retroactive.

Implementations: Python `oscint_cert` 0.5.0 and Rust `oscint-cert` 0.5.0 (development versions; not published). They
are written independently from this page and its fixture matrix (`docs/contract/certificate-v0.3-fixtures.tsv`);
neither calls, embeds or translates the other.

## 1. Formats and the verdict format (version negotiation)

A checker of version 0.3 accepts certificates of formats `oscint-certificate/0.1`, `/0.2` and `/0.3`. It chooses the
verdict format from the certificate alone:

- **0.3 verdict** (`"format": "oscint-verdict/0.3"`, the keys of section 4) if and only if the certificate's bytes
  are within the transport limit, parse with the strict parser of 0.2 (UTF-8 without byte-order mark, no duplicate
  key at any depth, nesting depth at most 32, Unicode scalar values only) into a JSON object, and that object has a
  member `format` whose value is exactly the string `"oscint-certificate/0.3"`.
- **0.2 verdict** (`"oscint-verdict/0.2"`, exactly the keys of 0.2) in every other case: bytes that do not parse, a
  top level that is not an object, a missing `format`, a `format` that is not a string, and every other string,
  including `"oscint-certificate/0.1"`, `"oscint-certificate/0.2"` and any unknown version such as
  `"oscint-certificate/0.4"`. An unknown format is REJECTED (rule 1 of 0.2), never read as another version.

There is no command-line option or API parameter that selects the verdict format for `check`. `make` writes format
0.2 unless the caller asks for 0.3 (command line `--contract 0.3`; API parameter `contract_version="0.3"` in Python,
an explicit version argument in Rust); any other requested version is a usage error (exit 3, or the language's
usage error), never a fallback. A certificate of format 0.3 has exactly the schema of the same kind in format 0.2,
with only the value of `format` changed.

## 2. Trust inputs and their errors (before any certificate is examined)

The checker takes up to four trust inputs: the statement list (required, as in 0.2), its expected SHA-256 (optional,
as in 0.2), an acceptance manifest (optional) and its expected SHA-256 (optional). Command line:
`check <file> --statements <list> [--expect-statements-sha256 <hex>] [--acceptance <manifest>
--expect-acceptance-sha256 <hex>]`. API: the statement list as `PinnedRegistry` (as in 0.2); the acceptance manifest
as a `PinnedAcceptance` built from its raw bytes, its expected SHA-256 and the `PinnedRegistry`, and passed to
`verify_bytes` (Python keyword `acceptance=None`; Rust `verify_bytes_with_acceptance` or an equivalent explicit
argument). The checks below run in this order, before the certificate is read; the first that fails is a
**transport error** (command line: exit code 3, a message on standard error, nothing on standard output; API: the
transport error of 0.2 or a subtype, never a verdict):

1. The statement list is read and usable, and equals its expected SHA-256 if one is given (0.2, unchanged).
2. **Option pair.** The manifest and its expected SHA-256 are given both or neither. One without the other is an
   error, whatever the certificate.
3. If the pair is given: the statement list must be pinned (an expected SHA-256 given and matched in step 1);
   otherwise an error.
4. The manifest's bytes are read with the bound 8 MiB + 1 (8388608 bytes allowed); a read failure or more than 8 MiB
   is an error.
5. The SHA-256 of the manifest's raw bytes equals the expected SHA-256 (compared without regard to letter case; an
   expected value that is not 64 hexadecimal characters is an error).
6. The manifest parses strictly and has exactly the schema of section 3. Any defect anywhere in it is an error, even
   in an entry that the certificate does not cite.
7. The manifest's `registry_sha256` equals the SHA-256 of the statement list given (a stale or foreign registry is an
   error).
8. Every entry of the manifest matches the statement list: its `label` is a label of the list, and its `name`,
   `commitment` and `proved_by` equal that row's, with `proved_by` a non-empty string. Any mismatch is an error.

These checks apply to certificates of every format: a legacy certificate checked with an invalid acceptance pair is a
transport error too. A valid pair does not change anything for a legacy certificate (section 6).

## 3. The acceptance manifest the checker reads

Format `oscint-acceptance/1`, exactly as produced by `tools/acceptance.py` (its module docstring, "Manifest"): a JSON
object with exactly the keys `format` (`"oscint-acceptance/1"`), `subject_commit` (40 lower-case hexadecimal
characters), `registry_sha256` (64 lower-case hexadecimal) and `entries`, a list of 1 to 4096 objects with exactly the
keys `label` (a non-empty string of at most 128 characters), `name`, `proved_by` (non-empty strings), `commitment`,
`record_sha256`, `log_sha256` (64 lower-case hexadecimal each), `replay_commit` (40 lower-case hexadecimal),
`record_path` (a path under `docs/replay/`) and `reviews`, a list of 1 to 32 objects with exactly `path` (a path under
`review/`), `sha256` (64 lower-case hexadecimal) and `stamp` (`stamps/<directory>`); labels unique; review paths
unique within an entry. Paths: ASCII, components of `[A-Za-z0-9._+-]` only, no empty, `.` or `..` component, no
leading `/`, no backslash. Parsing: the strict parser of section 1; the manifest holds no JSON numbers, booleans or
nulls (any is a defect). A later manifest format is a later revision of this page; a checker never reads one it does
not know.

The checker does not verify the manifest's evidence (git objects, replay records, reviews, stamps): that is the
producer's check (`tools/acceptance.py check`), and its result is what the pinned SHA-256 vouches for. A consumer
obtains the expected SHA-256 of the manifest, like that of the statement list, from a source it trusts, never from the
certificate, the manifest or the producer.

## 4. The 0.3 verdict

A JSON object with exactly the keys of the 0.2 verdict, `format` being `"oscint-verdict/0.3"`, and four more:

| Key | Content |
|---|---|
| `accepted` | `true`, `false` or `null` (below) |
| `acceptance_sha256` | the SHA-256 of the manifest's raw bytes if a valid pair was given, else `null` |
| `acceptance_pinned` | `true` if a valid pair was given, else `false` |
| `acceptance_subject` | the manifest's `subject_commit` if a valid pair was given, else `null` |

`accepted` is `null` if no pair was given, if the kind cites no theorem (`bessel-j`), or if rule 1 decided the
verdict. Otherwise (a valid pair, a theorem-bearing kind, rule 1 passed) it is `true` if the manifest has an entry
whose `label` is the certificate's statement label, and `false` if not. (Section 2, step 8 has already ensured that an
entry with that label carries the list's name, commitment and `proved_by`.) `accepted` never comes from the
certificate, its producer or any input other than the pinned manifest. `accepted: true` means only that the pinned
manifest lists the statement as accepted at its subject commit; it is not a proof replay by the checker and says
nothing about the build that produced the certificate.

## 5. Rules for format 0.3, in this order; the first that decides, decides

1. to 5. The rules of 0.2 (structure; supported range and budget; hypothesis; claim; proof association), unchanged,
   with the kind-specific sections of 0.2 (section 8 for `hop-entry`) except its gate paragraph, which is replaced by
   rule 8 below.
6. **Pinned registry.** If the statement list is not pinned: UNRESOLVED (all kinds).
7. **Acceptance** (theorem-bearing kinds: `lattice-population`, `lattice-envelope`, `vdc-hypothesis`, `hop-entry`): if
   `accepted` is not `true`: UNRESOLVED.
8. **Activation gate** (`hop-entry` only): if the kind is not activated in this checker build: UNRESOLVED, with a
   reason naming the gate. Activation is a constant in each checker's source, `false` in version 0.5.0; no command-line
   option, API parameter, environment variable, certificate or manifest can set it. Turning it on is a separate change
   of both checkers, made only on the owner's activation decision (owner decision 5) and recorded in this page.
9. Otherwise CERTIFIED.

A theorem-free kind (`bessel-j`) is therefore CERTIFIED under format 0.3 only with a pinned statement list, and needs
no manifest. Exit codes, reasons and the transport limits of 0.2 are unchanged.

## 6. Legacy certificates under a version 0.3 checker

For formats 0.1 and 0.2 the checker behaves exactly as version 0.2 revision 2: the same statuses, exit codes and
verdict keys (format `oscint-verdict/0.2`, no acceptance keys), the `hop-entry` gate as in 0.2 section 8, and no
requirement of a pinned list. A valid acceptance pair given with a legacy certificate is checked (section 2) and then
not used. No legacy certificate is ever CERTIFIED because of a manifest, and no legacy verdict ever carries `accepted`.

## 7. Controls required of an implementation

- Every row of `docs/contract/certificate-v0.3-fixtures.tsv` is a test in each implementation, with its expected exit
  code, status, verdict format and acceptance keys, both through the API and through the command line (the two must
  agree for every row).
- The differential corpus (`python/tests/differential.py`) gains every fixture row with its expected status; it fails
  on any disagreement with the expected status or between the implementations.
- Every legacy test and every legacy differential case passes unchanged.
- Mutation controls, each failing for its intended reason: a manifest with one byte changed (pin mismatch); a valid
  manifest with an extra key, a missing key, a duplicate key, a number, a lone surrogate, a bad path, a duplicate
  label, an entry whose commitment differs from the list (each a transport error); a manifest of another registry;
  activation left on in a test build (the `hop-entry` row must then fail, proving the gate test is live).
- The test fixtures (synthetic manifests for the real statement list) are marked synthetic in their file names and
  contents and are never presented as acceptance records.

## 8. What a 0.3 CERTIFIED verdict means, and no more

That the certificate's claim holds for the cited statement under the stated assumptions, as in 0.2; that the statement
list used is the one whose SHA-256 the consumer supplied; and, for a theorem-bearing kind, that the manifest whose
SHA-256 the consumer supplied lists the statement as accepted at its subject commit. It does not mean that the
checker's own build was verified, that the producer's build is the subject, or that the manifest's evidence was
re-examined; those are the producer's check and the consumer's choice of pins. Historical acceptance (the manifest),
verification of a later build (the producer's `check --candidate`), consumer pinning (the two expected hashes) and
owner activation (rule 8) stay separate.

## 9. Differences from the packet's supplement (`contracts/acceptance-0.3-decision.md`)

1. The supplement leaves open whether `accepted` is reported for verdicts decided before the acceptance rule ("true if
   identified"); here it is computed once rule 1 has passed and `null` before (section 4), so that both
   implementations decide it at the same point.
2. The supplement treats a manifest entry that disagrees with the registry as a missing row (`accepted=false`); here it
   is a transport error (section 2, step 8): a pinned manifest inconsistent with the pinned list is not a usable
   trust input.
3. The supplement asks for a pinned registry for positive verdicts of theorem-bearing kinds; here every 0.3 CERTIFIED
   needs it (rule 6), the theorem-free kind included.
4. Version negotiation is fixed by the certificate's `format` alone (section 1); there is no CLI selection for
   `check`.
5. The fixture matrix is this repository's (`certificate-v0.3-fixtures.tsv`), written from this page; the packet's
   `fixtures/acceptance-policy.tsv` is a proposal it supersedes.
