<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# The certificate contract, version 0.3, revision 1 (experimental; opt-in strict format)

Version 0.3 adds one certificate format, `oscint-certificate/0.3`, whose verdicts require a pinned statement list and,
for every kind that cites a theorem, a pinned acceptance manifest that lists the cited statement. It is the owner's
decision 4 of 2026-11-30 (`docs/decisions/2026-11-30-session20-owner-decisions.md`), reconciling the packet's
supplement `contracts/acceptance-0.3-decision.md` (session 20; recorded in
`review/2026-11-30-session20-packet-answers.md`) with the two checkers' source, and revised after an independent
review of the draft (`review/2026-11-30-contract-v03-review-answers.md`). Where this page and the packet differ, this
page governs (section 11). Everything in version 0.2 revision 2 (`docs/contract/certificate-v0.2.md`, "0.2" below)
holds unchanged for certificates of formats `oscint-certificate/0.1` and `oscint-certificate/0.2`, including the gate
of the kind `hop-entry`, the verdict format `oscint-verdict/0.2` and its exact keys, except where section 6 says
otherwise. Nothing here is retroactive.

Implementations: Python `oscint_cert` 0.5.0 and Rust `oscint-cert` 0.5.0 (development versions; not published). Each
is written independently from this page, its fixtures (`docs/contract/fixtures-v0.3/`) and its expected-status matrix
(`docs/contract/certificate-v0.3-fixtures.tsv`); neither calls, embeds or translates the other.

## 1. Formats and the verdict format (version negotiation)

A checker of version 0.3 accepts certificates of formats `oscint-certificate/0.1`, `/0.2` and `/0.3`. For certificates
within the transport limit (0.2 section 5; a longer one is a transport error), it chooses the verdict format from the
certificate alone:

- **0.3 verdict** (`"format": "oscint-verdict/0.3"`, the keys of section 4) if and only if the bytes **parse** to a JSON
  object that has a member named `format` (after unescaping the member name) whose value is a string equal, after
  unescaping, to `oscint-certificate/0.3`, compared code point by code point. To **parse** means: the bytes are a JSON
  text by RFC 8259, decoded as UTF-8 without byte-order mark, every string (names and values) a sequence of Unicode
  scalar values (no lone surrogate, also not through an escape), no duplicate member name in any object (after
  unescaping), nesting depth at most 32 (0.2 section 5), no `NaN` or `Infinity` literal. Numbers are accepted by the
  grammar whatever their magnitude or length (`1e400` and a 301-digit integer parse); a parser must not fail on them.
- **0.2 verdict** (`"oscint-verdict/0.2"`, exactly the keys of 0.2) in every other case within the transport limit:
  bytes that do not parse, a top level that is not an object, no `format` member, a `format` that is not a string
  (a number, `null`, an array, an object), and every other string, among them `oscint-certificate/0.1`, `/0.2`, an
  unknown version such as `/0.4`, upper case, or a trailing space. A certificate of an unknown format is REJECTED
  (rule 1 of 0.2), never read as another version.

The kind `hop-entry` accepts formats `oscint-certificate/0.2` and `/0.3`; a `hop-entry` certificate of format 0.1 is
REJECTED with a 0.2 verdict (amending the sentence "Certificates of this kind must have format
`oscint-certificate/0.2`" of 0.2 section 8). A certificate of format 0.3 has exactly the schema of the same kind in
format 0.2, with only the value of `format` changed.

`check` has no option that selects the verdict format. `make` writes format 0.2 unless the caller asks for 0.3: command
line `--contract 0.3` (`--contract 0.2` is also accepted); in Python, the keyword `contract_version="0.3"` (or
`"0.2"`, the default) of `make`; in Rust, a new function `make_with_contract(kind, inputs, registry, claim_bits,
contract)` taking `"0.2"` or `"0.3"`, the existing `make` keeping its signature and writing 0.2. Exactly the strings
`0.2` and `0.3` are accepted; any other value (`0.1`, `0.4`, `0.30`, ` 0.3`, `oscint-certificate/0.3`, the empty string)
is a usage error (command line: exit code 3, nothing on standard output; API: the language's usage error).

## 2. Trust inputs and their errors

The checker takes up to five trust inputs: the statement list (required), its expected SHA-256 (optional), an
acceptance manifest and its expected SHA-256 (optional, as a pair), and a required format (optional; the only value is
`0.3`). Command line: `check <file> --statements <list> [--expect-statements-sha256 <hex>] [--acceptance <manifest>
--expect-acceptance-sha256 <hex>] [--require-format 0.3]`. The checks run in this order; the first that fails is a
**transport error** (command line: exit code 3, a message on standard error, nothing on standard output; API: the error
named in brackets, never a verdict):

1. The statement list is read and usable, and equals its expected SHA-256 if one is given (0.2, unchanged; Python
   `RegistryError` or `RegistryTransportError`, Rust `TransportError::Statements`).
2. **Option pair.** The manifest and its expected SHA-256 are given both or neither. (Python `UsageError`; Rust
   `TransportError::Acceptance(AcceptanceError::OptionPair)`.)
3. If the pair is given, the statement list is pinned: an expected SHA-256 was given and matched in step 1. (Same
   errors as step 2; Rust `AcceptanceError::RegistryNotPinned`.)
4. The manifest's bytes are read with the bound 8 MiB + 1 (8388608 bytes allowed); a read failure or more than 8 MiB.
   (Python `AcceptanceError`, a subclass of `TransportError`; Rust `AcceptanceError::Read` or `::TooLarge`.)
5. The expected SHA-256 is exactly 64 hexadecimal characters (either case), and equals the SHA-256 of the manifest's
   raw bytes, compared without regard to letter case. (`AcceptanceError`; `::Digest`.)
6. The manifest parses (section 1's definition) and has exactly the schema of section 3; any defect anywhere in it is
   an error, also in an entry the certificate does not cite. (`AcceptanceError`; `::Schema`.)
7. The manifest's `registry_sha256` equals the SHA-256 of the statement list given. (`AcceptanceError`; `::Registry`.)
8. Every entry matches the statement list: its `label` is a label of the list, and its `name`, `commitment` and
   `proved_by` are equal to that row's (strings compared code point by code point, no normalisation), with the row's
   `proved_by` a non-empty string. (`AcceptanceError`; `::Entry`.)
9. **After the certificate is read** (within its transport limit): if an acceptance pair was given or `--require-format
   0.3` was given, and the verdict format chosen by section 1 is not 0.3, the outcome is a transport error, not a
   verdict (Python `AcceptanceError`; Rust `AcceptanceError::Format`). A consumer who supplies acceptance pins or
   requires 0.3 never receives a legacy verdict.

**API.** An acceptance manifest enters the API only as a `PinnedAcceptance`, built by one factory from the manifest's
raw bytes, a required expected SHA-256 and the `PinnedRegistry` it is checked against (Python
`PinnedAcceptance.from_bytes(raw: bytes, expected_sha256: str, registry: PinnedRegistry)`; Rust
`PinnedAcceptance::from_bytes(raw: &[u8], expected_sha256: &str, registry: &PinnedRegistry)`), which runs steps 3 to 8.
It is immutable, has no other public constructor (no constructor from entries, a digest or a pin flag; in Python not
picklable or copyable into a modified state, like `PinnedRegistry`), and records the SHA-256 of the registry it was
checked against. `expected_sha256` of `None` (Python) is a usage error: there is no unpinned acceptance. The entry points
that take it: Python `verify_bytes(raw, registry, *, acceptance=None, require_format=None)` and
`verify_file(path, registry, *, acceptance=None, require_format=None)`; Rust `verify_bytes_with(raw, registry,
&VerifyOptions)` and `verify_reader_with(reader, registry, &VerifyOptions)`, `VerifyOptions { acceptance:
Option<&PinnedAcceptance>, require_format_03: bool }`, the existing `verify_bytes` and `verify_reader` unchanged. Every
entry point refuses (usage error, no verdict) an acceptance whose recorded registry SHA-256 differs from the registry
argument's, or a registry argument that is not pinned when an acceptance is given. `require_format` takes only `"0.3"`
(Python) or a bool (Rust).

## 3. The acceptance manifest the checker reads

Format `oscint-acceptance/1`. Normative for checkers; the producer (`tools/acceptance.py`) writes manifests that meet
it and checks more. A JSON object with exactly the members `format`, `subject_commit`, `registry_sha256`, `entries`:

- `format`: the string `oscint-acceptance/1` (any other string, including `/0` and `/2`, is a defect);
- `subject_commit`: 40 characters `[0-9a-f]`; `registry_sha256`: 64 characters `[0-9a-f]`;
- `entries`: an array of 1 to 4096 objects, each with exactly the members `label`, `name`, `proved_by` (strings of 1
  to 1024 Unicode scalar values; `label` at most 128), `commitment`, `record_sha256`, `log_sha256` (64 characters
  `[0-9a-f]`), `replay_commit` (40 characters `[0-9a-f]`), `record_path` (a path under `docs/replay`) and `reviews`, an
  array of 1 to 32 objects with exactly `path` (a path under `review`), `sha256` (64 characters `[0-9a-f]`) and
  `stamp` (a stamp path);
- labels unique among entries; review paths unique within an entry; nothing but strings, arrays and objects (a
  number, `true`, `false` or `null` anywhere is a defect).

A **path under T** is at most 1024 characters, all ASCII; split at `/`, every component matches `[A-Za-z0-9._+-]+` and
is neither `.` nor `..`; the first components spell T (`docs`, `replay` for `docs/replay`; `review`), and at least one
component follows them. (So no leading `/`, empty component, backslash, space, NUL, line break or `:` can occur.) A
**stamp path** is a path under `stamps` with exactly two components, the second not `roots`, `pins.txt` or
`statements.json`. Upper-case hexadecimal is a defect in the manifest (the expected digest of section 2, step 5 may be
either case). A later manifest format is a later revision of this page.

The checker does not verify the manifest's evidence (git objects, replay records, reviews, stamps). That is the
producer's check (`tools/acceptance.py check`, and for a later build its equivalence mode
`check --require-equivalent`), and its result is what the pinned SHA-256 vouches for. A consumer obtains the expected
SHA-256 of the manifest, like that of the statement list, from a source it trusts, never from the certificate, the
manifest or the producer.

## 4. The 0.3 verdict

A JSON object with exactly the keys of the 0.2 verdict, `format` being `"oscint-verdict/0.3"`, and four more:

| Key | Content |
|---|---|
| `accepted` | `true`, `false` or `null` (below) |
| `acceptance_sha256` | the SHA-256 of the manifest's raw bytes in lower-case hexadecimal if a pair was given, else `null` |
| `acceptance_pinned` | `true` if a pair was given (it is then valid: section 2), else `false` |
| `acceptance_subject` | the manifest's `subject_commit` if a pair was given, else `null` |

`accepted` is `null` if no pair was given, if the kind is theorem-free (section 5), or if rule 1 decided the verdict.
Otherwise it is `true` if the manifest has an entry whose (label, name, commitment, `proved_by`) equals the cited
statement's (label, name, commitment from the certificate, which rule 1 matched to the list, and `proved_by` from the
list), and `false` if it has none. `false` means only "not listed in the pinned manifest"; it says nothing about why,
and is not a rejection of the statement. `accepted` never comes from the certificate, its producer or any input other
than the pinned manifest. An internal failure of the checker (0.2 section 4) gives UNRESOLVED with `accepted` `null`,
in the verdict format already chosen.

## 5. Rules for format 0.3, in this order; the first that decides, decides

A kind is **theorem-bearing** if its table in 0.1 revision 3 section 4 or 0.2 section 8 names a statement (today
`lattice-population`, `lattice-envelope`, `vdc-hypothesis`, `hop-entry`), and **theorem-free** if it names none (today
`bessel-j`). A kind added later is theorem-bearing unless its own section says otherwise.

1. to 5. The rules of 0.2 (structure; supported range and budget; hypothesis; claim; proof association), unchanged,
   with the kind-specific sections of 0.2 except the gate paragraph of section 8, which rule 8 replaces.
6. **Pinned registry.** If the statement list is not pinned: UNRESOLVED (every kind).
7. **Acceptance** (theorem-bearing kinds): if `accepted` is not `true`: UNRESOLVED.
8. **Activation gate** (`hop-entry`): if the kind is not activated in this checker build: UNRESOLVED, with a reason
   naming the gate. Activation: section 8.
9. Otherwise CERTIFIED.

A theorem-free kind is therefore CERTIFIED under format 0.3 only with a pinned statement list, and needs no manifest.
Exit codes, reasons and the transport limits of 0.2 are unchanged. The limits bound bytes, not time (0.2 section 5,
"Time"): a deadline belongs to the caller, outside the checker.

`make` checks the certificate it writes with rules 1 to 5 only (its self-check), for either format; it writes a
certificate when those rules would not give REJECTED, and prints nothing but the certificate on standard output. A
certificate written with `--contract 0.3` is CERTIFIED by `check` only with a pinned list and, for a theorem-bearing
kind, a pinned manifest that lists its statement (and, for `hop-entry`, an activated build).

## 6. Legacy certificates under a version 0.3 checker

For formats 0.1 and 0.2, with no acceptance pair and no `--require-format`, the checker behaves exactly as version 0.2
revision 2: the same statuses, exit codes and verdict keys (format `oscint-verdict/0.2`, no acceptance keys), the
`hop-entry` gate of 0.2 section 8 whatever the activation constant of section 8, and no requirement of a pinned list.
With an acceptance pair or `--require-format 0.3`, a legacy certificate (and any certificate that does not parse to
format 0.3) is a transport error (section 2, step 9). No legacy certificate is ever CERTIFIED because of a manifest, and
no legacy verdict ever carries `accepted`.

**Consumers.** A consumer that relies on acceptance supplies the acceptance pins (or at least `--require-format 0.3`):
then a certificate edited from format 0.3 to 0.2 gives no verdict instead of a legacy CERTIFIED. A consumer that reads
verdicts without those options must check `format` of the verdict (`oscint-verdict/0.3`) and `accepted` (`true`) itself
before treating a CERTIFIED as accepted.

## 7. Command-line grammar (both implementations)

Options are given in full (no abbreviations), as `--name value` or `--name=value`, each at most once; a repeated
option, an abbreviation, an unknown option (for example `check --contract 0.3`) or a missing value is a usage error
(exit code 3). An option given with an empty value counts as given (`--acceptance ""` names a file that cannot be
read: a transport error). `-` means standard input only for the certificate argument of `check`; `--acceptance -` and
`--statements -` name a file called `-`. Python 0.5.0 therefore turns off argparse abbreviations and refuses repeated
options; the 0.1 and 0.2 command lines never allowed either, so no documented behaviour changes.

## 8. Activation of `hop-entry`, and test builds

Activation is a constant in each checker's source, `false` in version 0.5.0. No command-line option, API parameter,
environment variable, build feature, `cfg`, build script, compile-time environment variable, import hook, certificate
or manifest can set it. Turning it on is a separate change of both checkers, made only on the owner's activation
decision (owner decision 5) and recorded in this page.

Rows of the matrix with `act` `on` run through a test-only internal path that the command line, the public API and any
input cannot reach (Python: a function of a private test module that passes the value explicitly to the internal
checking function; Rust: a `pub(crate)` function called only from the crate's own `#[cfg(test)]` modules); a verdict
from that path has `checker` ending in `+activation-test`. Those rows are API-only (`iface` `internal`); no activated
binary or package is ever built. Each implementation has a test that the shipped build, through its command line and
public API, answers UNRESOLVED (gate) on row N18's inputs, and a test that the activation constant is `false`.

## 9. Fixtures, the matrix, and controls

The fixtures are SYNTHETIC test inputs, written by `docs/contract/fixtures-v0.3/make_fixtures.py` (deterministic,
standard library, using neither checker) and committed with their SHA-256 (`SHA256SUMS`), except five large files that a
test derives by the rules in `DERIVED.txt`. Every test checks a fixture's SHA-256 before use. The statement list
`statements.json` is a copy of `stamps/statements.json` at the commit that adds the fixtures, so the fixtures do not
change when the repository's list does. The manifests are never acceptance records.

Matrix columns: `iface` (`both`: through the API and the command line, which must agree; `internal`: section 8);
`cert`, `list`, `acc` (fixture file names; `none`); `spin` (expected list digest: `absent`, `right`, `upper` (the right
digest in upper case), `wrong` (one hexadecimal digit changed)); `apin` (expected manifest digest: `none`, `right`,
`upper`, `wrong`, `len63`, `len65`, `nonhex` (64 times `g`), `empty`); `reqfmt` (`none` or `0.3`); `act`; then the
expected `exit`, `status` (`NONE`: no verdict), `vformat`, `accepted`, `apinned`, `subject`, `asha` (`set`: the value
of section 4; `null`; `absent`: key not in the verdict; `NONE`: no verdict). A pair is given exactly when `acc` is not
`none` and `apin` is not `none`; one of the two alone is the option-pair case.

Further required cases (not rows, because they are not checks of a certificate):
- API only: an acceptance built against `statements.json` (pinned) passed with a registry built from
  `statements-B.json` (pinned) is a usage error; passed with an unpinned registry of the same bytes, a usage error;
  `PinnedAcceptance.from_bytes` with `expected_sha256` `None` (Python) or with an unpinned registry, a usage error.
- `make`: each spelling of section 1 for `--contract` (accepted: `0.2`, `0.3`, and no option; refused with exit 3:
  `0.1`, `0.4`, `0.30`, ` 0.3`, `oscint-certificate/0.3`, the empty string, the option twice), and the same values
  through the API.
- Command line: `check --contract 0.3`, an abbreviated option, a repeated `--acceptance`: exit 3; `--acceptance=FILE`
  and `--acceptance FILE` give the same result as row N03.
- Mutation controls, each failing for its intended reason: one per defect class of section 3 (the `m-x-*` fixtures are
  rows); the activation constant set to `true` in a test-local copy, which must turn row N18 into CERTIFIED (showing the
  gate test is live); one deliberate defect of the implementation's own acceptance code, caught by the rows.

The differential corpus (`python/tests/differential.py`) runs every `both` row through both implementations' command
lines and fails on any disagreement with the expected values or between the two. Every legacy test and differential
case passes unchanged, with one authorised edit: the tests that use `oscint-certificate/0.3` as the example of an
unknown format (`python/tests/test_contract_v02.py`, `rust/oscint-cert/tests/contract_v02.rs`,
`rust/oscint-cert/src/tests/adversarial.rs`, `rust/oscint-cert/src/tests/audit.rs`) use `oscint-certificate/0.4`
instead.

## 10. What a 0.3 CERTIFIED verdict means, and no more

That the certificate's claim holds for the cited statement under the stated assumptions, as in 0.2; that the statement
list used is the one whose SHA-256 the consumer supplied; and, for a theorem-bearing kind, that the manifest whose
SHA-256 the consumer supplied lists the statement, with that exact tuple, as accepted at its subject commit. It does
not mean that the checker's own build, or the producer's build, is the subject, or that the manifest's evidence was
re-examined: those are the producer's checks (`check`, and `check --require-equivalent` for a later build) and the
consumer's choice of pins. Historical acceptance (the manifest), equivalence of a later build (the producer's
equivalence mode), consumer pinning (the two expected digests) and owner activation (section 8) stay separate.

## 11. Differences from the packet's supplement (`contracts/acceptance-0.3-decision.md`)

1. `accepted` is computed once rule 1 has passed and is `null` before (section 4); the supplement left "true if
   identified" open.
2. A manifest entry that disagrees with the registry is a transport error (section 2, step 8), not a missing row; the
   lookup compares the full tuple (section 4), not the label alone ("matching exact tuple").
3. Every 0.3 CERTIFIED needs a pinned list (rule 6), the theorem-free kind included.
4. The verdict format is fixed by the certificate's `format` alone; there is no `contract_version` in `check`'s CLI or
   API, and none in the verification result beyond the verdict's own `format`.
5. The supplement's legacy row (`not_supported`: an acceptance pair ignored for a 0.2 certificate) is replaced by
   section 2, step 9: with a pair, a legacy certificate gives no verdict (the downgrade found by the review of the
   draft).
6. The fixture matrix is this repository's; the packet's `fixtures/acceptance-policy.tsv` is a proposal it supersedes.
