// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The library interface (experimental; contract 0.2, revision 2, and
//! contract 0.3, revision 1). It is the whole public interface of the
//! crate: the command line uses nothing else.
//!
//! [`verify_bytes`] and [`verify_reader`] run exactly what
//! `oscint-cert check` runs and return the same verdict. Every verdict, and
//! CERTIFIED above all, is conditional on the statement list held by the
//! [`PinnedRegistry`] it was given (contract, section 1): the checker
//! cannot tell a genuine list from a home-made one. A caller that relies
//! on a verdict builds the registry with the expected SHA-256 of a list
//! from a source it trusts, or compares [`CheckResult::statements_sha256`]
//! with that value.
//!
//! Transport (contract 0.2, section 5): a certificate of more than
//! [`MAX_CERTIFICATE_BYTES`] bytes, a statement list of more than
//! [`MAX_STATEMENTS_BYTES`] bytes and a read that fails are a
//! [`TransportError`], never a verdict. Bytes in memory are measured before
//! anything is parsed or hashed; a reader is read for at most the limit
//! plus one byte, and then not further.
//!
//! What the types guarantee, and what they do not: a [`PinnedRegistry`],
//! a [`StatementList`] and a [`CheckResult`] can only be obtained from this
//! module's functions, which read them from bytes, so safe Rust code in
//! another crate cannot pair a verdict with a statement list, a pin or a
//! certificate hash that do not come from the bytes it names. Rust's
//! visibility rules are no protection against code in the same process
//! that uses `unsafe`, edits memory, or simply prints a verdict of its own
//! (see the README).
//!
//! Contract 0.3 (an opt-in strict format): a certificate of format
//! `oscint-certificate/0.3` gets a verdict of format `oscint-verdict/0.3`,
//! CERTIFIED only against a pinned statement list and, for a kind that
//! cites a theorem, a [`PinnedAcceptance`] that lists the cited statement
//! ([`verify_bytes_with`], [`VerifyOptions`]); `hop-entry` is not activated
//! in this version. Certificates of formats 0.1 and 0.2 get exactly the
//! verdicts of contract 0.2 revision 2, unless an acceptance or the
//! requirement of format 0.3 is given: then they are a [`TransportError`]
//! ([`AcceptanceError::Format`]), never a verdict.

use crate::accept::{
    read_acceptance, AcceptanceError, AcceptanceTable, MAX_ACCEPTANCE_BYTES as ACCEPTANCE_LIMIT,
};
use crate::check::{
    self, check_guarded_with, load_statements_typed, parses_to_format_03, Build, Rules, StatementList,
    StatementsError, Status, CERT_FORMAT, CERT_FORMAT_03, KINDS, MAX_CERTIFICATE_BYTES as CERT_LIMIT,
    MAX_STATEMENTS_BYTES as LIST_LIMIT, SHIPPED,
};
use serde_json::Value;
use std::io::Read;

/// Most bytes of a certificate (contract 0.2, section 5): 1 MiB = 1048576.
/// A longer certificate is a [`TransportError`], not a verdict.
pub const MAX_CERTIFICATE_BYTES: usize = CERT_LIMIT;

/// Most bytes of a statement list (contract 0.2, section 5): 8 MiB =
/// 8388608. A longer list is a [`TransportError`].
pub const MAX_STATEMENTS_BYTES: usize = LIST_LIMIT;

/// Most bytes of an acceptance manifest (contract 0.3, section 2, step 4):
/// 8 MiB = 8388608. A reader reads at most this many plus one; a longer
/// manifest is [`AcceptanceError::TooLarge`].
pub const MAX_ACCEPTANCE_BYTES: usize = ACCEPTANCE_LIMIT;

/// The kinds of section 4 of the contract, in the contract's order.
const KIND_NAMES: [&str; 5] = [
    KINDS[0].name,
    KINDS[1].name,
    KINDS[2].name,
    KINDS[3].name,
    KINDS[4].name,
];

/// The reason a `hop-entry` verdict gives where rules 1 to 5 would give
/// CERTIFIED (contract 0.2, section 8): the kind is gated, and this checker
/// never answers CERTIFIED for it.
pub const HOP_ENTRY_GATE: &str = check::HOP_ENTRY_GATE;

/// The certificate kinds this checker knows (contract, section 4):
/// `bessel-j`, `lattice-population`, `lattice-envelope`, `vdc-hypothesis`,
/// and `hop-entry` (contract 0.2, section 8: a draft, gated, never
/// CERTIFIED by this checker; see [`HOP_ENTRY_GATE`]).
///
/// Knowing a kind is not a verdict: a certificate of any kind is CERTIFIED
/// only relative to the statement list of the [`PinnedRegistry`] it is
/// checked against.
pub fn kinds() -> &'static [&'static str] {
    &KIND_NAMES
}

/// A failure that is not a verdict (contract 0.2, section 5): the
/// certificate or the statement list was not examined, or the statement
/// list cannot be used. The command line answers with exit code 3, a
/// message on standard error and nothing on standard output.
///
/// A certificate within the limit and read completely never gives a
/// `TransportError`: a certificate with bad content is a REJECTED verdict
/// (contract, section 5).
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum TransportError {
    /// The certificate is longer than [`MAX_CERTIFICATE_BYTES`]: no byte of
    /// it was parsed and no hash was computed, and a reader was not read
    /// beyond `limit + 1` bytes.
    CertificateTooLarge {
        /// The limit, [`MAX_CERTIFICATE_BYTES`].
        limit: usize,
    },
    /// The certificate could not be read (the I/O error's message).
    CertificateUnreadable(String),
    /// The statement list is too large, cannot be read, is unusable, or
    /// does not have the expected SHA-256.
    Statements(StatementsError),
    /// The acceptance manifest or the options that go with it (contract
    /// 0.3, section 2, steps 2 to 9, and the refusals of its paragraph
    /// "API"). Never a verdict.
    Acceptance(AcceptanceError),
}

impl TransportError {
    /// The statement-list error, when the failure is one.
    pub fn statements_error(&self) -> Option<&StatementsError> {
        match self {
            TransportError::Statements(e) => Some(e),
            _ => None,
        }
    }
}

impl std::fmt::Display for TransportError {
    /// The message the command line writes on standard error (without the
    /// program name).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TransportError::CertificateTooLarge { limit } => write!(
                f,
                "the certificate is longer than {limit} bytes; it was not read further and not checked"
            ),
            TransportError::CertificateUnreadable(m) => write!(f, "cannot read the certificate: {m}"),
            TransportError::Statements(e) => e.fmt(f),
            TransportError::Acceptance(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for TransportError {}

/// Why a bounded read did not give the bytes.
enum Bounded {
    TooLarge,
    Failed(std::io::Error),
}

/// Reads at most `limit + 1` bytes from `r` and stops as soon as it holds
/// them (contract 0.2, section 5): `limit + 1` bytes are an error, and the
/// source is not read further, so a source that never ends is safe.
fn read_bounded<R: Read>(r: R, limit: usize) -> Result<Vec<u8>, Bounded> {
    let mut bytes = Vec::new();
    let cap = u64::try_from(limit).unwrap_or(u64::MAX).saturating_add(1);
    r.take(cap).read_to_end(&mut bytes).map_err(Bounded::Failed)?;
    if bytes.len() > limit {
        return Err(Bounded::TooLarge);
    }
    Ok(bytes)
}

/// A statement list (format `oscint-statements 1`), read and validated
/// exactly as `oscint-cert check --statements` reads it, with its SHA-256
/// and whether it was pinned.
///
/// A registry can only be made from bytes ([`PinnedRegistry::from_bytes`],
/// [`PinnedRegistry::from_reader`]); its fields are private. Every verdict
/// obtained with it is conditional on this list: CERTIFIED means "certified
/// against the list with this SHA-256". Only a registry built with an
/// expected SHA-256 ([`PinnedRegistry::is_pinned`]) ties that list to a
/// value the caller obtained, and the registry cannot know where the caller
/// obtained it.
#[derive(Debug, Clone)]
pub struct PinnedRegistry {
    list: StatementList,
}

impl PinnedRegistry {
    /// Reads a statement list from its raw bytes. A list longer than
    /// [`MAX_STATEMENTS_BYTES`] is refused first, before it is hashed or
    /// parsed. The SHA-256 is computed once, over `raw` as given; with
    /// `expected_sha256` (64 hexadecimal digits, any letter case), the list
    /// must have that digest and is then marked as pinned, the digest being
    /// compared before the list is parsed. The list is then validated as
    /// the command line validates it: strict JSON (Unicode scalar values
    /// only, nesting at most 32), UTF-8, format `oscint-statements 1`, an
    /// array `statements`, each entry with a non-empty string `label`,
    /// `name` and `commitment`, no label twice.
    ///
    /// The registry does not make a list trustworthy: a verdict obtained
    /// with it is conditional on the list, pinned or not.
    pub fn from_bytes(raw: &[u8], expected_sha256: Option<&str>) -> Result<PinnedRegistry, TransportError> {
        load_statements_typed(raw, expected_sha256)
            .map(|list| PinnedRegistry { list })
            .map_err(TransportError::Statements)
    }

    /// Reads a statement list from `source` (a file, a pipe, standard
    /// input), at most [`MAX_STATEMENTS_BYTES`] + 1 bytes of it: a source
    /// that yields more is a [`TransportError`] and is not read further.
    /// Then as [`PinnedRegistry::from_bytes`].
    pub fn from_reader<R: Read>(
        source: R,
        expected_sha256: Option<&str>,
    ) -> Result<PinnedRegistry, TransportError> {
        let raw = read_bounded(source, MAX_STATEMENTS_BYTES).map_err(|e| {
            TransportError::Statements(match e {
                Bounded::TooLarge => StatementsError::TooLarge {
                    limit: MAX_STATEMENTS_BYTES,
                },
                Bounded::Failed(io) => StatementsError::Unreadable(io.to_string()),
            })
        })?;
        PinnedRegistry::from_bytes(&raw, expected_sha256)
    }

    /// SHA-256 of the bytes of the list, lower-case hexadecimal (a
    /// verdict's `statements_sha256`). Verdicts are conditional on the list
    /// with this digest.
    pub fn sha256(&self) -> &str {
        &self.list.sha256
    }

    /// The list was required to have a given SHA-256 and has it (a
    /// verdict's `statements_pinned`). An unpinned registry says nothing
    /// about where the list came from.
    pub fn is_pinned(&self) -> bool {
        self.list.pinned
    }

    /// The statement list as the checker reads it: a read-only view
    /// (nothing outside this crate can build or change a [`StatementList`],
    /// and no public function takes one). Verdicts are conditional on it.
    pub fn statement_list(&self) -> &StatementList {
        &self.list
    }
}

/// An acceptance manifest (format `oscint-acceptance/1`, contract 0.3,
/// section 3), checked against a pinned statement list (contract 0.3,
/// section 2, steps 3 to 8).
///
/// The only way to obtain one is [`PinnedAcceptance::from_bytes`], from the
/// manifest's raw bytes, its expected SHA-256 and the [`PinnedRegistry`] it
/// is checked against; its fields are private and it cannot be changed. It
/// records the SHA-256 of that registry, and every entry point refuses it
/// with another registry ([`AcceptanceError::RegistryMismatch`]) or with a
/// registry that is not pinned ([`AcceptanceError::RegistryNotPinned`]).
///
/// The checker does not examine the manifest's evidence (replay records,
/// reviews, stamps): that is the producer's check, and the expected
/// SHA-256, which the caller obtains from a source it trusts (never from a
/// certificate, the manifest or its producer), is what vouches for it.
#[derive(Debug, Clone)]
pub struct PinnedAcceptance {
    table: AcceptanceTable,
}

impl PinnedAcceptance {
    /// Checks the manifest's raw bytes against `registry`, in the order of
    /// contract 0.3, section 2: the registry is pinned (step 3,
    /// [`AcceptanceError::RegistryNotPinned`]); `raw` has at most
    /// [`MAX_ACCEPTANCE_BYTES`] bytes (step 4, [`AcceptanceError::TooLarge`]);
    /// `expected_sha256` is exactly 64 hexadecimal digits (either case) and
    /// is the SHA-256 of `raw` (step 5, [`AcceptanceError::Digest`]); the
    /// manifest parses and has exactly the schema of section 3, a defect
    /// anywhere being an error (step 6, [`AcceptanceError::Schema`]); its
    /// `registry_sha256` is the registry's SHA-256 (step 7,
    /// [`AcceptanceError::Registry`]); every entry matches its row of the
    /// list (step 8, [`AcceptanceError::Entry`]). Each error is
    /// [`TransportError::Acceptance`].
    pub fn from_bytes(
        raw: &[u8],
        expected_sha256: &str,
        registry: &PinnedRegistry,
    ) -> Result<PinnedAcceptance, TransportError> {
        read_acceptance(raw, expected_sha256, &registry.list)
            .map(|table| PinnedAcceptance { table })
            .map_err(TransportError::Acceptance)
    }

    /// SHA-256 of the manifest's raw bytes, lower-case hexadecimal (a 0.3
    /// verdict's `acceptance_sha256`).
    pub fn sha256(&self) -> &str {
        &self.table.sha256
    }

    /// The manifest's `subject_commit` (a 0.3 verdict's `acceptance_subject`).
    pub fn subject_commit(&self) -> &str {
        &self.table.subject_commit
    }

    /// SHA-256 of the statement list this acceptance was checked against.
    pub fn registry_sha256(&self) -> &str {
        &self.table.registry_sha256
    }
}

/// The options of [`verify_bytes_with`] and [`verify_reader_with`]
/// (contract 0.3, section 2). The default (no acceptance, format 0.3 not
/// required) is what [`verify_bytes`] and [`verify_reader`] use.
#[derive(Debug, Clone, Copy, Default)]
pub struct VerifyOptions<'a> {
    /// The pinned acceptance manifest (the command line's `--acceptance`
    /// and `--expect-acceptance-sha256`). With one, a certificate that does
    /// not parse to format 0.3 is [`AcceptanceError::Format`], not a
    /// verdict.
    pub acceptance: Option<&'a PinnedAcceptance>,
    /// Require format 0.3 (the command line's `--require-format 0.3`): a
    /// certificate that does not parse to format 0.3 is
    /// [`AcceptanceError::Format`], not a verdict.
    pub require_format_03: bool,
}

/// The verdict on one certificate: the status, the reasons, and the
/// verdict object identical to what `oscint-cert check` prints.
///
/// Obtained only from [`verify_bytes`] or [`verify_reader`]; its fields are
/// private. The verdict is conditional on the statement list of the
/// registry used ([`CheckResult::statements_sha256`],
/// [`CheckResult::statements_pinned`]); it is bound to the certificate by
/// [`CheckResult::certificate_sha256`] and does not repeat the certificate's
/// content.
#[derive(Debug, Clone)]
pub struct CheckResult {
    status: Status,
    reasons: Vec<String>,
    verdict: Value,
    certificate_sha256: String,
    statements_sha256: String,
    statements_pinned: bool,
}

impl CheckResult {
    /// CERTIFIED, REJECTED or UNRESOLVED (contract, section 5). CERTIFIED is
    /// relative to the statement list of the registry used.
    pub fn status(&self) -> Status {
        self.status
    }

    /// The verdict's `reasons`: empty for CERTIFIED; at most 64, each of at
    /// most 512 characters (contract 0.2, section 5). Their wording is the
    /// implementation's (contract, section 5).
    pub fn reasons(&self) -> &[String] {
        &self.reasons
    }

    /// The verdict object, key for key and value for value the one the
    /// command line prints (contract, section 5). It is conditional on the
    /// statement list named by its `statements_sha256`.
    pub fn verdict(&self) -> &Value {
        &self.verdict
    }

    /// The verdict as the command line writes it on standard output, without
    /// the final newline.
    pub fn verdict_text(&self) -> String {
        // serialising a `serde_json::Value` with string keys cannot fail
        serde_json::to_string_pretty(&self.verdict).unwrap_or_default()
    }

    /// SHA-256 (lower-case hexadecimal) of the bytes checked.
    pub fn certificate_sha256(&self) -> &str {
        &self.certificate_sha256
    }

    /// SHA-256 of the statement list the verdict is conditional on.
    pub fn statements_sha256(&self) -> &str {
        &self.statements_sha256
    }

    /// The statement list was pinned to an expected SHA-256. When `false`,
    /// the verdict says "against the list with this hash" and nothing about
    /// where that list came from.
    pub fn statements_pinned(&self) -> bool {
        self.statements_pinned
    }

    /// The exit code of `oscint-cert check` for this verdict: 0 CERTIFIED,
    /// 1 REJECTED, 2 UNRESOLVED.
    pub fn exit_code(&self) -> u8 {
        self.status.exit_code()
    }
}

/// Checks the certificate `raw` (its bytes, as `oscint-cert check` reads a
/// file) against the statement list of `registry`, by the same function as
/// the command line. The same as [`verify_bytes_with`] with the default
/// [`VerifyOptions`].
///
/// A certificate longer than [`MAX_CERTIFICATE_BYTES`] is
/// [`TransportError::CertificateTooLarge`], decided on its length before
/// any byte is parsed or hashed. Otherwise the result is a verdict, never
/// a panic: bad content of any kind (not UTF-8, not JSON, an empty input)
/// is REJECTED, and a computation the checker cannot complete is
/// UNRESOLVED, never CERTIFIED. A certificate of format 0.3 gets a verdict
/// of format 0.3 (contract 0.3), which without an acceptance is never
/// CERTIFIED for a kind that cites a theorem.
///
/// The verdict, CERTIFIED above all, is conditional on the statement list
/// of `registry`.
pub fn verify_bytes(raw: &[u8], registry: &PinnedRegistry) -> Result<CheckResult, TransportError> {
    verify_bytes_with(raw, registry, &VerifyOptions::default())
}

/// Reads a certificate from `source` (a file, a pipe, standard input) and
/// checks it as [`verify_bytes`] does. At most [`MAX_CERTIFICATE_BYTES`] + 1
/// bytes are read: a source that yields more is
/// [`TransportError::CertificateTooLarge`] and is not read further (a
/// source that never ends is safe); a read that fails is
/// [`TransportError::CertificateUnreadable`]. No verdict is returned for
/// bytes that were not read completely.
pub fn verify_reader<R: Read>(source: R, registry: &PinnedRegistry) -> Result<CheckResult, TransportError> {
    verify_reader_with(source, registry, &VerifyOptions::default())
}

/// Checks the certificate `raw` against the statement list of `registry`
/// with `options` (contract 0.3, sections 1, 2 and 5), as `oscint-cert
/// check` does with the same options.
///
/// In this order:
/// - with an acceptance, the registry must be pinned and be the one the
///   acceptance was checked against, else
///   [`AcceptanceError::RegistryNotPinned`] or
///   [`AcceptanceError::RegistryMismatch`] (the refusals of section 2,
///   "API"; no verdict);
/// - a certificate longer than [`MAX_CERTIFICATE_BYTES`] is
///   [`TransportError::CertificateTooLarge`];
/// - the verdict format is chosen from the certificate alone: 0.3 if and
///   only if its bytes parse to an object whose `format` is the string
///   `oscint-certificate/0.3`, else 0.2. With an acceptance or
///   `require_format_03`, a certificate that does not parse to format 0.3
///   is [`AcceptanceError::Format`] (step 9), never a verdict;
/// - format 0.3: rules 1 to 9 of contract 0.3, section 5; formats 0.1 and
///   0.2 (and every certificate that does not parse to format 0.3): exactly
///   contract 0.2 revision 2, the gate of `hop-entry` included.
pub fn verify_bytes_with(
    raw: &[u8],
    registry: &PinnedRegistry,
    options: &VerifyOptions<'_>,
) -> Result<CheckResult, TransportError> {
    verify_as(raw, registry, options, &SHIPPED)
}

/// Reads a certificate from `source` as [`verify_reader`] does (at most
/// [`MAX_CERTIFICATE_BYTES`] + 1 bytes) and checks it as
/// [`verify_bytes_with`] does. The refusals of an acceptance with a
/// registry come before the certificate is read.
pub fn verify_reader_with<R: Read>(
    source: R,
    registry: &PinnedRegistry,
    options: &VerifyOptions<'_>,
) -> Result<CheckResult, TransportError> {
    refuse_acceptance_misuse(registry, options)?;
    let raw = read_bounded(source, MAX_CERTIFICATE_BYTES).map_err(|e| match e {
        Bounded::TooLarge => TransportError::CertificateTooLarge {
            limit: MAX_CERTIFICATE_BYTES,
        },
        Bounded::Failed(io) => TransportError::CertificateUnreadable(io.to_string()),
    })?;
    verify_bytes_with(&raw, registry, options)
}

/// The refusals of contract 0.3, section 2, "API": an acceptance with a
/// registry that is not pinned, or with a registry other than the one it
/// was checked against.
fn refuse_acceptance_misuse(
    registry: &PinnedRegistry,
    options: &VerifyOptions<'_>,
) -> Result<(), TransportError> {
    if let Some(acceptance) = options.acceptance {
        if !registry.is_pinned() {
            return Err(TransportError::Acceptance(AcceptanceError::RegistryNotPinned));
        }
        if acceptance.registry_sha256() != registry.sha256() {
            return Err(TransportError::Acceptance(AcceptanceError::RegistryMismatch {
                acceptance: acceptance.registry_sha256().to_string(),
                registry: registry.sha256().to_string(),
            }));
        }
    }
    Ok(())
}

/// [`verify_bytes_with`] as the checker `build`: [`SHIPPED`] for every
/// public entry point; the activation test build only from
/// [`verify_bytes_activation_test`], which exists in the crate's own unit
/// tests alone.
fn verify_as(
    raw: &[u8],
    registry: &PinnedRegistry,
    options: &VerifyOptions<'_>,
    build: &Build,
) -> Result<CheckResult, TransportError> {
    refuse_acceptance_misuse(registry, options)?;
    if raw.len() > MAX_CERTIFICATE_BYTES {
        return Err(TransportError::CertificateTooLarge {
            limit: MAX_CERTIFICATE_BYTES,
        });
    }
    // contract 0.3, section 1: the certificate alone chooses the verdict format
    let format_03 = parses_to_format_03(raw);
    // section 2, step 9: with pins or the requirement, no legacy verdict
    if (options.acceptance.is_some() || options.require_format_03) && !format_03 {
        return Err(TransportError::Acceptance(AcceptanceError::Format));
    }
    let rules = if format_03 {
        Rules::V03 {
            acceptance: options.acceptance.map(|a| &a.table),
        }
    } else {
        Rules::V02
    };
    let (status, verdict) = check_guarded_with(raw, &registry.list, rules, build);
    let reasons = verdict["reasons"]
        .as_array()
        .map(|items| {
            items
                .iter()
                .filter_map(|r| r.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    let text = |key: &str| verdict[key].as_str().unwrap_or_default().to_string();
    Ok(CheckResult {
        status,
        reasons,
        certificate_sha256: text("certificate_sha256"),
        statements_sha256: text("statements_sha256"),
        statements_pinned: verdict["statements_pinned"].as_bool().unwrap_or(false),
        verdict,
    })
}

/// The test-only path of contract 0.3, section 8: [`verify_bytes_with`] in
/// a build where `hop-entry` is activated, with a verdict whose `checker`
/// ends in `+activation-test`. It exists only when the crate is compiled
/// for its own unit tests (`#[cfg(test)]`), is crate-private, and is called
/// only from the crate's `#[cfg(test)]` modules: the command line, the
/// public interface and every input reach [`SHIPPED`] alone.
#[cfg(test)]
pub(crate) fn verify_bytes_activation_test(
    raw: &[u8],
    registry: &PinnedRegistry,
    options: &VerifyOptions<'_>,
) -> Result<CheckResult, TransportError> {
    verify_as(raw, registry, options, &check::ACTIVATION_TEST)
}

/// Builds a certificate of format `oscint-certificate/0.2` for `kind` from
/// `inputs_json` (the JSON text of the inputs), as `oscint-cert make` does.
/// The claim is the checker's own enclosure, rounded outward to
/// `claim_bits` significant bits (8 to 240; the command line's default is
/// 96).
///
/// For `hop-entry` (contract 0.2, section 8) the claim is exactly the
/// checker's own four enclosures at the certificate's `digits`, and
/// `claim_bits` does not apply.
///
/// No certificate is made when the inputs are outside the tables of
/// section 4 or 8 (in either column), when the hypothesis fails (the
/// message names the point) or is undecided, or when the statement is not
/// in the list. The certificate is checked before it is returned: what this
/// returns is CERTIFIED by [`verify_bytes`] against the same registry, with
/// two exceptions, both UNRESOLVED: a statement without a proof in that
/// list, and every `hop-entry` certificate (the gate, [`HOP_ENTRY_GATE`]).
/// A certificate is not a verdict: whoever receives one checks it.
pub fn make(
    kind: &str,
    inputs_json: &str,
    registry: &PinnedRegistry,
    claim_bits: u64,
) -> Result<Value, String> {
    if !(8..=240).contains(&claim_bits) {
        return Err("claim_bits must be from 8 to 240".into());
    }
    check::make(kind, inputs_json, &registry.list, claim_bits)
}

/// [`make`], writing the certificate format of `contract`: exactly `"0.2"`
/// (format `oscint-certificate/0.2`, what [`make`] writes) or `"0.3"`
/// (format `oscint-certificate/0.3`, contract 0.3, section 1). Any other
/// value (`"0.1"`, `"0.4"`, `"0.30"`, `" 0.3"`, `"oscint-certificate/0.3"`,
/// `""`) is a usage error: `Err`, and no certificate.
///
/// A certificate of format 0.3 has exactly the schema of format 0.2 with
/// `format` changed, and is checked here by rules 1 to 5 only (contract
/// 0.3, section 5): it is written when [`make`] would write the same
/// certificate in format 0.2. [`verify_bytes_with`] certifies it only with a
/// pinned statement list and, for a kind that cites a theorem, a
/// [`PinnedAcceptance`] that lists the statement; for `hop-entry` also only
/// in a build where that kind is activated, which this version is not.
pub fn make_with_contract(
    kind: &str,
    inputs_json: &str,
    registry: &PinnedRegistry,
    claim_bits: u64,
    contract: &str,
) -> Result<Value, String> {
    let format = match contract {
        "0.2" => CERT_FORMAT,
        "0.3" => CERT_FORMAT_03,
        other => {
            return Err(format!(
                "the contract must be exactly \"0.2\" or \"0.3\", not {other:?}"
            ))
        }
    };
    if !(8..=240).contains(&claim_bits) {
        return Err("claim_bits must be from 8 to 240".into());
    }
    check::make_as(kind, inputs_json, &registry.list, claim_bits, format)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kinds_are_the_contracts() {
        assert_eq!(
            kinds(),
            [
                "bessel-j",
                "lattice-population",
                "lattice-envelope",
                "vdc-hypothesis",
                // contract 0.2, section 8 (added in 0.4.0)
                "hop-entry"
            ]
        );
        for (k, spec) in kinds().iter().zip(KINDS.iter()) {
            assert_eq!(*k, spec.name);
        }
    }
}
