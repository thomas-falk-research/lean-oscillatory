// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! A small typed library interface over the checking path of the command
//! line (experimental, additive; contract 0.1, revision 3).
//!
//! [`verify_bytes`] runs exactly what `oscint-cert check` runs
//! ([`crate::check::check_guarded`]) and returns the same verdict. Every
//! verdict, and CERTIFIED above all, is conditional on the statement list
//! held by the [`PinnedRegistry`] it was given (contract, section 1): the
//! checker cannot tell a genuine list from a home-made one. A caller that
//! relies on a verdict builds the registry with the expected SHA-256 of a
//! list from a source it trusts, or compares
//! [`CheckResult::statements_sha256`] with that value.
//!
//! This module has no producer: certificates are made by
//! [`crate::check::make`] (the command line's `make`), which is not part of
//! this interface.

use crate::check::{check_guarded, load_statements_typed, StatementList, StatementsError, Status, KINDS};
use serde_json::Value;

/// The kinds of section 4 of the contract, in the contract's order.
const KIND_NAMES: [&str; 4] = [KINDS[0].name, KINDS[1].name, KINDS[2].name, KINDS[3].name];

/// The certificate kinds this checker knows (contract, section 4):
/// `bessel-j`, `lattice-population`, `lattice-envelope`, `vdc-hypothesis`.
///
/// Knowing a kind is not a verdict: a certificate of any kind is CERTIFIED
/// only relative to the statement list of the [`PinnedRegistry`] it is
/// checked against.
pub fn kinds() -> &'static [&'static str] {
    &KIND_NAMES
}

/// A failure that is not a verdict: the statement list cannot be used, or
/// does not have the expected SHA-256 (exit code 3 of the command line).
///
/// A certificate never gives a `TransportError`: a certificate with bad
/// content is a REJECTED verdict (contract, section 5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransportError {
    kind: StatementsError,
}

impl TransportError {
    /// What went wrong, typed.
    pub fn kind(&self) -> &StatementsError {
        &self.kind
    }
}

impl std::fmt::Display for TransportError {
    /// The message the command line writes on standard error (without the
    /// program name).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.kind.fmt(f)
    }
}

impl std::error::Error for TransportError {}

/// A statement list (format `oscint-statements 1`), read and validated
/// exactly as `oscint-cert check --statements` reads it, with its SHA-256
/// and whether it was pinned.
///
/// Every verdict obtained with this registry is conditional on this list:
/// CERTIFIED means "certified against the list with this SHA-256". Only a
/// registry built with an expected SHA-256 ([`PinnedRegistry::is_pinned`])
/// ties that list to a value the caller obtained from a source it trusts.
#[derive(Debug, Clone)]
pub struct PinnedRegistry {
    list: StatementList,
}

impl PinnedRegistry {
    /// Reads a statement list from its raw bytes. The SHA-256 is computed
    /// once, over `raw` as given; with `expected_sha256` (64 hexadecimal
    /// digits, any letter case), the list must have that digest and is then
    /// marked as pinned, the digest being compared before the list is read.
    /// The list is then validated as the command line validates it: strict
    /// JSON, UTF-8, format `oscint-statements 1`, an array `statements`,
    /// each entry with a non-empty string `label`, `name` and `commitment`,
    /// no label twice.
    ///
    /// The registry does not make a list trustworthy: a verdict obtained
    /// with it is conditional on the list, pinned or not.
    pub fn from_bytes(raw: &[u8], expected_sha256: Option<&str>) -> Result<PinnedRegistry, TransportError> {
        load_statements_typed(raw, expected_sha256)
            .map(|list| PinnedRegistry { list })
            .map_err(|kind| TransportError { kind })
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

    /// The statement list as the checker reads it. Verdicts are conditional
    /// on it.
    pub fn statement_list(&self) -> &StatementList {
        &self.list
    }
}

/// The verdict on one certificate: the status, the reasons, and the
/// verdict object identical to what `oscint-cert check` prints.
///
/// The verdict is conditional on the statement list of the registry used
/// ([`CheckResult::statements_sha256`], [`CheckResult::statements_pinned`]);
/// it is bound to the certificate by [`CheckResult::certificate_sha256`]
/// and does not repeat the certificate's content.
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

    /// The verdict's `reasons`: empty for CERTIFIED. Their wording is the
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
/// the command line. Never fails and never panics: bad content of any kind
/// (not UTF-8, not JSON, an empty input) is a REJECTED verdict, and a fault
/// inside the checker is UNRESOLVED, never CERTIFIED.
///
/// The verdict, CERTIFIED above all, is conditional on the statement list
/// of `registry`.
pub fn verify_bytes(raw: &[u8], registry: &PinnedRegistry) -> CheckResult {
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
    CheckResult {
        status,
        reasons,
        certificate_sha256: text("certificate_sha256"),
        statements_sha256: text("statements_sha256"),
        statements_pinned: verdict["statements_pinned"].as_bool().unwrap_or(false),
        verdict,
    }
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
                "vdc-hypothesis"
            ]
        );
        for (k, spec) in kinds().iter().zip(KINDS.iter()) {
            assert_eq!(*k, spec.name);
        }
    }
}
