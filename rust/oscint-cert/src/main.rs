// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Command line of the checker (contract, section 5).
//!
//!   oscint-cert check <certificate.json|-> --statements <statements.json>
//!                     [--expect-statements-sha256 <hex>]
//!   oscint-cert make <kind> --inputs '<json>' --statements <statements.json> [--claim-bits N]
//!
//! `check`: exit code 0 CERTIFIED, 1 REJECTED, 2 UNRESOLVED, each with a
//! verdict on standard output. Exit code 3, with a message on standard
//! error and nothing on standard output: a wrong command line, an
//! unreadable file, an unusable statement list, a statement list whose
//! SHA-256 is not the expected one, or a transport error (contract 0.2,
//! section 5: a certificate of more than 1 MiB or a statement list of more
//! than 8 MiB; at most the limit plus one byte is read from any file, pipe
//! or standard input). A certificate with bad content is a REJECTED
//! verdict, not an error.
//!
//! `make`: exit code 0 and a certificate (format `oscint-certificate/0.2`)
//! on standard output; 3 and a message on standard error in every other
//! case.
//!
//! The binary uses the library's public interface only.

#![forbid(unsafe_code)]

use oscint_cert::{make, verify_reader, PinnedRegistry, HOP_ENTRY_GATE};
use std::io::Write;
use std::process::ExitCode;

const USAGE: &str = "usage:\n  oscint-cert check <certificate.json|-> --statements <statements.json> [--expect-statements-sha256 <hex>]\n  oscint-cert make <kind> --inputs '<json>' --statements <statements.json> [--claim-bits N]";

/// A wrong command line: the message and the usage on standard error, exit code 3.
fn usage_error(message: &str) -> ExitCode {
    eprintln!("oscint-cert: {message}\n{USAGE}");
    ExitCode::from(3)
}

/// An unreadable file, an unusable or unexpected statement list, a
/// certificate that cannot be made: the message on standard error, exit
/// code 3, nothing on standard output.
fn input_error(message: &str) -> ExitCode {
    eprintln!("oscint-cert: {message}");
    ExitCode::from(3)
}

/// Positional arguments, and options with their values.
type SplitArgs = (Vec<String>, Vec<(String, String)>);

/// Splits the arguments after the subcommand into positionals and options.
fn split_args(args: &[String], options: &[&str]) -> Result<SplitArgs, String> {
    let mut positional = Vec::new();
    let mut named = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if options.contains(&a.as_str()) {
            let value = args.get(i + 1).ok_or_else(|| format!("{a} needs a value"))?;
            if named.iter().any(|(k, _): &(String, String)| k == a) {
                return Err(format!("{a} given twice"));
            }
            named.push((a.clone(), value.clone()));
            i += 2;
        } else if a.starts_with("--") {
            return Err(format!("unknown option {a}"));
        } else {
            positional.push(a.clone());
            i += 1;
        }
    }
    Ok((positional, named))
}

fn option<'a>(named: &'a [(String, String)], key: &str) -> Option<&'a str> {
    named.iter().find(|(k, _)| k == key).map(|(_, v)| v.as_str())
}

/// Reads the statement list (at most 8 MiB + 1 bytes of the file); with
/// `expected`, it must have that SHA-256.
fn read_statements(path: &str, expected: Option<&str>) -> Result<PinnedRegistry, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    PinnedRegistry::from_reader(file, expected).map_err(|e| e.to_string())
}

fn print_json(value: &serde_json::Value) -> Result<(), String> {
    let text = serde_json::to_string_pretty(value).map_err(|e| e.to_string())?;
    let mut out = std::io::stdout().lock();
    writeln!(out, "{text}")
        .and_then(|()| out.flush())
        .map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    let args: Vec<String> = match std::env::args_os().skip(1).map(|a| a.into_string()).collect() {
        Ok(a) => a,
        Err(_) => return usage_error("arguments must be UTF-8"),
    };
    let Some(command) = args.first() else {
        return usage_error("no subcommand");
    };
    match command.as_str() {
        "check" => {
            let (positional, named) =
                match split_args(&args[1..], &["--statements", "--expect-statements-sha256"]) {
                    Ok(r) => r,
                    Err(e) => return usage_error(&e),
                };
            if positional.len() != 1 {
                return usage_error("check takes exactly one certificate path (or -)");
            }
            let Some(list) = option(&named, "--statements") else {
                return usage_error("--statements <statements.json> is required");
            };
            let stmts = match read_statements(list, option(&named, "--expect-statements-sha256")) {
                Ok(s) => s,
                Err(e) => return input_error(&e),
            };
            let path = positional[0].as_str();
            // at most 1 MiB + 1 bytes are read from the file or standard
            // input; more is a transport error and is not read further
            let result = if path == "-" {
                verify_reader(std::io::stdin().lock(), &stmts)
                    .map_err(|e| format!("standard input: {e}"))
            } else {
                match std::fs::File::open(path) {
                    Ok(file) => verify_reader(file, &stmts).map_err(|e| format!("{path}: {e}")),
                    Err(e) => return input_error(&format!("cannot read {path}: {e}")),
                }
            };
            let result = match result {
                Ok(r) => r,
                Err(e) => return input_error(&e),
            };
            let text = result.verdict_text();
            let mut out = std::io::stdout().lock();
            match writeln!(out, "{text}").and_then(|()| out.flush()) {
                Ok(()) => ExitCode::from(result.exit_code()),
                Err(e) => input_error(&format!("cannot write the verdict: {e}")),
            }
        }
        "make" => {
            let (positional, named) =
                match split_args(&args[1..], &["--statements", "--inputs", "--claim-bits"]) {
                    Ok(r) => r,
                    Err(e) => return usage_error(&e),
                };
            if positional.len() != 1 {
                return usage_error("make takes exactly one kind");
            }
            let Some(inputs) = option(&named, "--inputs") else {
                return usage_error("--inputs '<json>' is required");
            };
            let claim_bits = match option(&named, "--claim-bits") {
                None => 96,
                Some(s) => match s.parse::<u64>() {
                    Ok(b) if (8..=240).contains(&b) => b,
                    _ => return usage_error("--claim-bits must be an integer from 8 to 240"),
                },
            };
            let Some(list) = option(&named, "--statements") else {
                return usage_error("--statements <statements.json> is required");
            };
            let stmts = match read_statements(list, None) {
                Ok(s) => s,
                Err(e) => return input_error(&e),
            };
            let made = std::panic::catch_unwind(|| make(&positional[0], inputs, &stmts, claim_bits));
            match made {
                Ok(Ok(cert)) => match print_json(&cert) {
                    Ok(()) => {
                        if positional[0] == "hop-entry" {
                            eprintln!(
                                "oscint-cert: certificate written; check never answers CERTIFIED for hop-entry: UNRESOLVED by rule 5 while HOP-E has no proof in the list, and otherwise by the gate ({HOP_ENTRY_GATE})"
                            );
                        }
                        ExitCode::SUCCESS
                    }
                    Err(e) => input_error(&format!("cannot write the certificate: {e}")),
                },
                Ok(Err(e)) => input_error(&format!("no certificate made: {e}")),
                Err(_) => input_error("internal error while making the certificate"),
            }
        }
        "--help" | "-h" | "help" => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        other => usage_error(&format!("unknown subcommand {other:?}")),
    }
}
