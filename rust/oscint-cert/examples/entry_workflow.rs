// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Experimental example (packet ADOPT, milestone M0): from a supported input to kept evidence, with the Rust
//! library. From `rust/oscint-cert/`:
//!
//! ```text
//! cargo run --release --locked --example entry_workflow -- --statements ../../stamps/statements.json \
//!     --expect-statements-sha256 <SHA-256 from trusted release metadata> [--out <new directory>]
//! ```
//!
//! `--local-self-pin` instead of `--expect-statements-sha256` hashes the given file itself: byte identity with this
//! checkout, nothing about trust; every line of output says so. The steps and the outcome each must have (exit 0
//! only if every step ends as stated): (1) `lattice-envelope`, d = 1, t = 2, made by the untrusted producer and
//! CERTIFIED by `verify_bytes`; (2) `hop-entry`, Hermitian hopping 1/2 on Z, t = 1/2, site 0 to site 1: made, and
//! UNRESOLVED because the kind is gated (contract 0.2, section 8); (3) a non-Hermitian stencil: refused by the
//! producer; (4) a wrong pin: the statement list is refused, no verdict. With `--out`, the raw certificates of steps 1
//! and 2 are written to a new directory, where the independent Python checker can check the same bytes
//! (`python3 -m oscint_cert check <file> --statements ... --expect-statements-sha256 ...`). A CERTIFIED verdict is
//! conditional on the pinned list, the stated assumptions and the checker's correctness (not formally verified).

use oscint_cert::{make, sha256, verify_bytes, PinnedRegistry, Status};
use std::process::ExitCode;

const HERMITIAN: &str = r#"{"d": 1, "hops": [{"z": [1], "re": "1/2", "im": "0"}, {"z": [-1], "re": "1/2", "im": "0"}], "t": "1/2", "degree": 12, "source": [0], "target": [1], "domain": {"type": "infinite"}, "digits": 20}"#;
const NON_HERMITIAN: &str = r#"{"d": 1, "hops": [{"z": [1], "re": "1/2", "im": "1/3"}, {"z": [-1], "re": "1/2", "im": "1/3"}], "t": "1/2", "degree": 12, "source": [0], "target": [1], "domain": {"type": "infinite"}, "digits": 20}"#;

fn arg(args: &[String], name: &str) -> Option<String> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1).cloned())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(list_path) = arg(&args, "--statements") else {
        eprintln!("--statements <statements.json> is required");
        return ExitCode::from(2);
    };
    let self_pin = args.iter().any(|a| a == "--local-self-pin");
    let given = arg(&args, "--expect-statements-sha256");
    if self_pin == given.is_some() {
        eprintln!("give exactly one of --expect-statements-sha256 <hex> and --local-self-pin");
        return ExitCode::from(2);
    }
    let out = arg(&args, "--out");
    if let Some(o) = &out {
        if std::path::Path::new(o).exists() {
            eprintln!("--out {o} exists; give a new directory");
            return ExitCode::from(2);
        }
    }
    let raw = match std::fs::read(&list_path) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("cannot read {list_path}: {e}");
            return ExitCode::from(2);
        }
    };
    let (expected, note) = match given {
        Some(h) => (h, ""),
        None => (
            sha256::sha256_hex(&raw),
            " [LOCAL SELF-PIN: byte identity with this checkout only, not trust]",
        ),
    };
    let reg = match PinnedRegistry::from_bytes(&raw, Some(&expected)) {
        Ok(r) => r,
        Err(e) => {
            println!("FAIL the statement list is refused against the given pin: {e}");
            return ExitCode::from(1);
        }
    };
    println!(
        "statement list {}, pinned: {}{note}",
        reg.sha256(),
        reg.is_pinned()
    );
    let mut ok = true;
    let mut report = |step: &str, good: bool, text: String| {
        ok &= good;
        println!("{} step {step}: {text}{note}", if good { "OK  " } else { "FAIL" });
    };
    let mut kept: Vec<(&str, String)> = Vec::new();

    for (step, kind, inputs, want) in [
        (
            "1",
            "lattice-envelope",
            r#"{"d": 1, "t": "2"}"#,
            Status::Certified,
        ),
        ("2", "hop-entry", HERMITIAN, Status::Unresolved),
    ] {
        let cert = match make(kind, inputs, &reg, 96) {
            Ok(v) => {
                serde_json::to_string_pretty(&v).expect("a JSON value with string keys serialises") + "\n"
            }
            Err(e) => {
                report(
                    step,
                    false,
                    format!("{kind}: the producer made no certificate: {e}"),
                );
                continue;
            }
        };
        match verify_bytes(cert.as_bytes(), &reg) {
            Ok(r) => {
                let gated = want != Status::Unresolved || r.reasons().iter().any(|x| x.contains("gated"));
                report(
                    step,
                    r.status() == want && gated,
                    format!(
                        "{kind} {} (exit {}): certificate {}{}",
                        r.status().as_str(),
                        r.exit_code(),
                        r.certificate_sha256(),
                        if r.reasons().is_empty() {
                            String::new()
                        } else {
                            format!("; {}", r.reasons().join("; "))
                        }
                    ),
                );
                kept.push((kind, cert));
            }
            Err(e) => report(step, false, format!("{kind}: transport error, no verdict: {e}")),
        }
    }

    match make("hop-entry", NON_HERMITIAN, &reg, 96) {
        Ok(_) => report(
            "3",
            false,
            "a non-Hermitian stencil was accepted by the producer".into(),
        ),
        Err(e) => report(
            "3",
            true,
            format!("non-Hermitian stencil refused by the producer: {e}"),
        ),
    }

    let wrong = format!(
        "{}{}",
        if expected.starts_with('0') { "1" } else { "0" },
        &expected[1..]
    );
    match PinnedRegistry::from_bytes(&raw, Some(&wrong)) {
        Ok(_) => report("4", false, "a wrong pin was accepted".into()),
        Err(_) => report(
            "4",
            true,
            "a wrong pin is refused: no registry, no verdict".into(),
        ),
    }

    if let Some(o) = &out {
        if let Err(e) = std::fs::create_dir(o) {
            report("out", false, format!("cannot create {o}: {e}"));
        } else {
            let mut sums = String::new();
            for (kind, cert) in &kept {
                let name = format!("{kind}.certificate.json");
                let path = std::path::Path::new(o).join(&name);
                match std::fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&path)
                {
                    Ok(mut f) => {
                        use std::io::Write;
                        if let Err(e) = f.write_all(cert.as_bytes()) {
                            report("out", false, format!("cannot write {name}: {e}"));
                        }
                        sums.push_str(&format!("{}  {name}\n", sha256::sha256_hex(cert.as_bytes())));
                    }
                    Err(e) => report("out", false, format!("cannot create {name}: {e}")),
                }
            }
            match std::fs::write(std::path::Path::new(o).join("SHA256SUMS"), sums) {
                Ok(()) => println!(
                    "certificates written to {o} (raw bytes and SHA256SUMS; the pin is not taken from there)"
                ),
                Err(e) => report("out", false, format!("cannot write SHA256SUMS: {e}")),
            }
        }
    }

    println!(
        "RESULT {}",
        if ok {
            "every step as expected"
        } else {
            "some step NOT as expected"
        }
    );
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
