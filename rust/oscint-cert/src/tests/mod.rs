// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Tests that need the crate's private checking machinery. They were
//! integration tests (`tests/adversarial.rs`, `tests/audit.rs`) up to
//! 0.2.1; in 0.3.0 that machinery is private to the crate (the trust
//! boundary), so they are unit tests of the crate, unchanged in substance.
//! `contract_v02` holds the tests of the amendments of contract 0.2 that
//! need it; `contract_v03` holds those of contract 0.3 (the fixture matrix
//! through the API, with the test-only activation path). `hop_split` tests
//! the half-depth backend of `hop-entry`, which the verdict path does not
//! use; `hop_split_bench` is its benchmark (ignored tests); `hop_cone` tests the
//! target-cone recurrence of the ADOPT-R22 proposal (outside the envelope).

mod adversarial;
mod audit;
mod contract_v02;
mod contract_v03;
mod hop_cone;
mod hop_entry;
mod hop_split;
mod hop_split_bench;
