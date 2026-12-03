// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! `oscint-cert`: an independent checker for OscInt certificates
//! (certificate contract 0.2, revision 2, and the opt-in strict format of
//! contract 0.3, revision 1), written from the contract alone.
//!
//! All arithmetic is exact: big integers, big rationals, and intervals with
//! dyadic rational end points rounded outward. There is no floating point
//! in the checking path and no `unsafe` code.
//!
//! The whole public interface is module [`api`] (re-exported here):
//! [`verify_bytes`] or [`verify_reader`] with a [`PinnedRegistry`], giving a
//! [`CheckResult`] or a [`TransportError`]; [`make`] for certificates;
//! [`kinds`]; and the read-only views [`StatementList`] and
//! [`StatementEntry`]. Every verdict is conditional on the statement list
//! the registry holds. Contract 0.3 adds [`PinnedAcceptance`],
//! [`VerifyOptions`], [`verify_bytes_with`], [`verify_reader_with`] and
//! [`make_with_contract`]. The checking machinery itself is private to the
//! crate: nothing outside it can hand the checker a statement list, a pin
//! or a hash that was not read from bytes. See the trust boundary in the
//! README for what this does and does not protect against.
//!
//! Module [`residual`] is separate from all of the above: a development-only exact calculator
//! (`docs/dev/residual-evaluator-spec.md`) that issues no verdict, registers no certificate kind and is not
//! reachable from the `oscint-cert` binary.

#![forbid(unsafe_code)]

mod accept;
pub mod api;
mod bessel;
mod check;
mod hop;
mod json;
mod num;
mod quant;
pub mod residual;
pub mod sha256;
mod trig;

pub use accept::AcceptanceError;
pub use api::{
    kinds, make, verify_bytes, verify_reader, CheckResult, PinnedRegistry, TransportError, HOP_ENTRY_GATE,
    MAX_CERTIFICATE_BYTES, MAX_STATEMENTS_BYTES,
};
pub use api::{
    make_with_contract, verify_bytes_with, verify_reader_with, PinnedAcceptance, VerifyOptions,
    MAX_ACCEPTANCE_BYTES,
};
pub use check::{StatementEntry, StatementList, StatementsError, Status};

#[cfg(test)]
mod tests;

/// Compile-fail tests of the trust boundary (`tests/trust_boundary.md`):
/// every way the crate's 0.2.1 interface allowed to pair a verdict with a
/// statement list, a pin or a hash not read from bytes no longer compiles.
#[cfg(doctest)]
#[doc = include_str!("../tests/trust_boundary.md")]
pub struct TrustBoundaryDoctests;

/// Compile-fail tests of contract 0.3 (`tests/trust_boundary_v03.md`): the
/// activation of `hop-entry` and the acceptance manifest cannot be reached
/// or forged from outside the crate.
#[cfg(doctest)]
#[doc = include_str!("../tests/trust_boundary_v03.md")]
pub struct TrustBoundaryV03Doctests;
