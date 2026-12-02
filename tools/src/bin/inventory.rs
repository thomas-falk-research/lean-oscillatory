// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
//! `inventory MODE ROOT`: the read-only check of the module inventory of the Lake project ROOT against its build
//! products, before expensive work (`tools/src/inventory.rs` says exactly what is covered). MODE is `prebuild`
//! (missing outputs allowed, orphaned outputs fail), `prebuilt` or `postbuild` (orphaned and missing outputs both
//! fail). It prints every offending path relative to ROOT, sorted bytewise within its category, and ends with one
//! line `INVENTORY PASS|FAIL mode=… <count>=…`. Nothing in ROOT is written, moved or deleted; the suggested
//! `mv` commands are printed, never run. Exit 0 PASS, 1 FAIL, 2 usage.

use oscint_tools::inventory::{preflight, Mode};
use std::path::Path;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = if a.len() == 3 { Mode::parse(&a[1]) } else { None };
    let Some(mode) = mode else {
        eprintln!("usage: inventory prebuild|prebuilt|postbuild ROOT");
        std::process::exit(2);
    };
    let rep = preflight(mode, Path::new(&a[2]));
    for l in rep.lines() {
        println!("{l}");
    }
    std::process::exit(if rep.pass() { 0 } else { 1 });
}
