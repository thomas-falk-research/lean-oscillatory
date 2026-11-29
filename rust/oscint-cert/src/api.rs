// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The library interface (experimental; contract 0.2, revision 1). It is
//! the whole public interface of the crate: the command line uses nothing
//! else.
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

use crate::check::{
    self, check_guarded, load_statements_typed, StatementList, StatementsError, Status, KINDS,
    MAX_CERTIFICATE_BYTES as CERT_LIMIT, MAX_STATEMENTS_BYTES as LIST_LIMIT,
};
use serde_json::Value;
use std::io::Read;

/// Most bytes of a certificate (contract 0.2, section 5): 1 MiB = 1048576.
/// A longer certificate is a [`TransportError`], not a verdict.
pub const MAX_CERTIFICATE_BYTES: usize = CERT_LIMIT;

/// Most bytes of a statement list (contract 0.2, section 5): 8 MiB =
/// 8388608. A longer list is a [`TransportError`].
pub const MAX_STATEMENTS_BYTES: usize = LIST_LIMIT;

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
/// the command line.
///
/// A certificate longer than [`MAX_CERTIFICATE_BYTES`] is
/// [`TransportError::CertificateTooLarge`], decided on its length before
/// any byte is parsed or hashed. Otherwise the result is a verdict, never
/// a panic: bad content of any kind (not UTF-8, not JSON, an empty input)
/// is REJECTED, and a computation the checker cannot complete is
/// UNRESOLVED, never CERTIFIED.
///
/// The verdict, CERTIFIED above all, is conditional on the statement list
/// of `registry`.
pub fn verify_bytes(raw: &[u8], registry: &PinnedRegistry) -> Result<CheckResult, TransportError> {
    if raw.len() > MAX_CERTIFICATE_BYTES {
        return Err(TransportError::CertificateTooLarge {
            limit: MAX_CERTIFICATE_BYTES,
        });
    }
    let (status, verdict) = check_guarded(raw, &registry.list);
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

/// Reads a certificate from `source` (a file, a pipe, standard input) and
/// checks it as [`verify_bytes`] does. At most [`MAX_CERTIFICATE_BYTES`] + 1
/// bytes are read: a source that yields more is
/// [`TransportError::CertificateTooLarge`] and is not read further (a
/// source that never ends is safe); a read that fails is
/// [`TransportError::CertificateUnreadable`]. No verdict is returned for
/// bytes that were not read completely.
pub fn verify_reader<R: Read>(source: R, registry: &PinnedRegistry) -> Result<CheckResult, TransportError> {
    let raw = read_bounded(source, MAX_CERTIFICATE_BYTES).map_err(|e| match e {
        Bounded::TooLarge => TransportError::CertificateTooLarge {
            limit: MAX_CERTIFICATE_BYTES,
        },
        Bounded::Failed(io) => TransportError::CertificateUnreadable(io.to_string()),
    })?;
    verify_bytes(&raw, registry)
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
