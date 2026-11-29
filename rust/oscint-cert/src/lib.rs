// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! `oscint-cert`: an independent checker for OscInt certificates
//! (certificate contract 0.1), written from the contract alone.
//!
//! All arithmetic is exact: big integers, big rationals, and intervals with
//! dyadic rational end points rounded outward. There is no floating point
//! in the checking path and no `unsafe` code.
//!
//! The typed interface is [`verify_bytes`] with a [`PinnedRegistry`]
//! (module [`api`]); every verdict is conditional on the statement list the
//! registry holds.

#![forbid(unsafe_code)]

pub mod api;
pub mod bessel;
pub mod check;
pub mod json;
pub mod num;
pub mod quant;
pub mod sha256;
pub mod trig;

pub use api::{kinds, verify_bytes, CheckResult, PinnedRegistry, TransportError};
pub use check::{StatementsError, Status};
