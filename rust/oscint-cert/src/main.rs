// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Command line of the checker (contract, section 5; contract 0.3,
//! sections 1, 2 and 7).
//!
//!   oscint-cert check <certificate.json|-> --statements <statements.json>
//!                     [--expect-statements-sha256 <hex>]
//!                     [--acceptance <manifest.json> --expect-acceptance-sha256 <hex>]
//!                     [--require-format 0.3]
//!   oscint-cert make <kind> --inputs '<json>' --statements <statements.json> [--claim-bits N]
//!                    [--contract 0.2|0.3]
//!
//! Options are given in full, as `--name value` or `--name=value`, each at
//! most once (contract 0.3, section 7). `-` means standard input only for
//! the certificate of `check`; `--acceptance -` and `--statements -` name a
//! file called `-`.
//!
//! `check`: exit code 0 CERTIFIED, 1 REJECTED, 2 UNRESOLVED, each with a
//! verdict on standard output. Exit code 3, with a message on standard
//! error and nothing on standard output: a wrong command line, an
//! unreadable file, an unusable statement list, a statement list whose
//! SHA-256 is not the expected one, a transport error (contract 0.2,
//! section 5: a certificate of more than 1 MiB or a statement list of more
//! than 8 MiB; at most the limit plus one byte is read from any file, pipe
//! or standard input), and every failure of the trust inputs of contract
//! 0.3, section 2 (the acceptance manifest, its pin, and a certificate not
//! of format 0.3 when an acceptance or `--require-format 0.3` is given). A
//! certificate with bad content is a REJECTED verdict, not an error. The
//! trust inputs are checked before the certificate is read.
//!
//! `make`: exit code 0 and a certificate (format `oscint-certificate/0.2`,
//! or `/0.3` with `--contract 0.3`) on standard output; 3 and a message on
//! standard error in every other case.
//!
//! The binary uses the library's public interface only.

#![forbid(unsafe_code)]

use oscint_cert::{
    make_with_contract, verify_reader_with, AcceptanceError, PinnedAcceptance, PinnedRegistry,
    TransportError, VerifyOptions, HOP_ENTRY_GATE, MAX_ACCEPTANCE_BYTES,
};
use std::io::{Read, Write};
use std::process::ExitCode;

const USAGE: &str = "usage:\n  oscint-cert check <certificate.json|-> --statements <statements.json> [--expect-statements-sha256 <hex>]\n                    [--acceptance <manifest.json> --expect-acceptance-sha256 <hex>] [--require-format 0.3]\n  oscint-cert make <kind> --inputs '<json>' --statements <statements.json> [--claim-bits N] [--contract 0.2|0.3]";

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

/// Splits the arguments after the subcommand into positionals and options
/// (contract 0.3, section 7): an option is one of `options`, given in full
/// as `--name value` or `--name=value` (an empty value counts as given),
/// at most once. A repeated option, any other argument starting with `--`
/// (an unknown or abbreviated option) and an option without a value are
/// errors. Every other argument, `-` included, is a positional.
fn split_args(args: &[String], options: &[&str]) -> Result<SplitArgs, String> {
    let mut positional = Vec::new();
    let mut named: Vec<(String, String)> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        let (name, inline) = match a.split_once('=') {
            Some((name, value)) if a.starts_with("--") => (name, Some(value)),
            _ => (a.as_str(), None),
        };
        if options.contains(&name) {
            let value = match inline {
                Some(value) => value.to_string(),
                None => {
                    i += 1;
                    args.get(i)
                        .ok_or_else(|| format!("{name} needs a value"))?
                        .clone()
                }
            };
            if named.iter().any(|(k, _)| k == name) {
                return Err(format!("{name} given twice"));
            }
            named.push((name.to_string(), value));
        } else if a.starts_with("--") {
            return Err(format!("unknown option {name}"));
        } else {
            positional.push(a.clone());
        }
        i += 1;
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

/// Contract 0.3, section 2, steps 2 to 8: the acceptance manifest and its
/// expected SHA-256, both or neither; with them, the statement list must be
/// pinned; the manifest is read with the bound 8 MiB + 1 and checked
/// against the list. `None` when neither was given.
fn read_acceptance(
    path: Option<&str>,
    expected: Option<&str>,
    registry: &PinnedRegistry,
) -> Result<Option<PinnedAcceptance>, String> {
    let refuse = |e: AcceptanceError| TransportError::Acceptance(e).to_string();
    let (path, expected) = match (path, expected) {
        (None, None) => return Ok(None),
        (Some(path), Some(expected)) => (path, expected),
        // step 2
        _ => return Err(refuse(AcceptanceError::OptionPair)),
    };
    // step 3, before the manifest is read
    if !registry.is_pinned() {
        return Err(refuse(AcceptanceError::RegistryNotPinned));
    }
    // step 4: at most 8 MiB + 1 bytes are read; more is refused below
    let mut raw = Vec::new();
    let limit = u64::try_from(MAX_ACCEPTANCE_BYTES)
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    std::fs::File::open(path)
        .and_then(|file| file.take(limit).read_to_end(&mut raw))
        .map_err(|e| refuse(AcceptanceError::Read(format!("{path}: {e}"))))?;
    // steps 4 (the bound) to 8
    PinnedAcceptance::from_bytes(&raw, expected, registry)
        .map(Some)
        .map_err(|e| format!("{path}: {e}"))
}

fn print_json(value: &serde_json::Value) -> Result<(), String> {
    let text = serde_json::to_string_pretty(value).map_err(|e| e.to_string())?;
    let mut out = std::io::stdout().lock();
    writeln!(out, "{text}")
        .and_then(|()| out.flush())
        .map_err(|e| e.to_string())
}

fn check(args: &[String]) -> ExitCode {
    let options = [
        "--statements",
        "--expect-statements-sha256",
        "--acceptance",
        "--expect-acceptance-sha256",
        "--require-format",
    ];
    let (positional, named) = match split_args(args, &options) {
        Ok(r) => r,
        Err(e) => return usage_error(&e),
    };
    if positional.len() != 1 {
        return usage_error("check takes exactly one certificate path (or -)");
    }
    let Some(list) = option(&named, "--statements") else {
        return usage_error("--statements <statements.json> is required");
    };
    let require_format_03 = match option(&named, "--require-format") {
        None => false,
        Some("0.3") => true,
        Some(other) => return usage_error(&format!("--require-format takes only 0.3, not {other:?}")),
    };
    // contract 0.3, section 2: step 1, then steps 2 to 8, before the
    // certificate is read
    let stmts = match read_statements(list, option(&named, "--expect-statements-sha256")) {
        Ok(s) => s,
        Err(e) => return input_error(&e),
    };
    let acceptance = match read_acceptance(
        option(&named, "--acceptance"),
        option(&named, "--expect-acceptance-sha256"),
        &stmts,
    ) {
        Ok(a) => a,
        Err(e) => return input_error(&e),
    };
    let options = VerifyOptions {
        acceptance: acceptance.as_ref(),
        require_format_03,
    };
    let path = positional[0].as_str();
    // at most 1 MiB + 1 bytes are read from the file or standard input;
    // more is a transport error and is not read further; step 9 follows
    let result = if path == "-" {
        verify_reader_with(std::io::stdin().lock(), &stmts, &options)
            .map_err(|e| format!("standard input: {e}"))
    } else {
        match std::fs::File::open(path) {
            Ok(file) => verify_reader_with(file, &stmts, &options).map_err(|e| format!("{path}: {e}")),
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

fn make(args: &[String]) -> ExitCode {
    let options = ["--statements", "--inputs", "--claim-bits", "--contract"];
    let (positional, named) = match split_args(args, &options) {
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
    // contract 0.3, section 1: exactly 0.2 or 0.3; 0.2 without the option
    let contract = match option(&named, "--contract") {
        None | Some("0.2") => "0.2",
        Some("0.3") => "0.3",
        Some(other) => return usage_error(&format!("--contract takes 0.2 or 0.3, not {other:?}")),
    };
    let Some(list) = option(&named, "--statements") else {
        return usage_error("--statements <statements.json> is required");
    };
    let stmts = match read_statements(list, None) {
        Ok(s) => s,
        Err(e) => return input_error(&e),
    };
    let kind = positional[0].as_str();
    let made = std::panic::catch_unwind(|| make_with_contract(kind, inputs, &stmts, claim_bits, contract));
    match made {
        Ok(Ok(cert)) => match print_json(&cert) {
            Ok(()) => {
                if kind == "hop-entry" && contract == "0.2" {
                    eprintln!(
                        "oscint-cert: certificate written; check never answers CERTIFIED for hop-entry: UNRESOLVED by rule 5 while HOP-E has no proof in the list, and otherwise by the gate ({HOP_ENTRY_GATE})"
                    );
                } else if kind == "hop-entry" {
                    eprintln!(
                        "oscint-cert: certificate of format 0.3 written; check answers CERTIFIED for hop-entry only with a pinned statement list, a pinned acceptance manifest that lists HOP-E, and a checker build in which hop-entry is activated (contract 0.3, section 5, rules 6 to 8); in version 0.5.0 it is not activated"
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

fn main() -> ExitCode {
    let args: Vec<String> = match std::env::args_os().skip(1).map(|a| a.into_string()).collect() {
        Ok(a) => a,
        Err(_) => return usage_error("arguments must be UTF-8"),
    };
    let Some(command) = args.first() else {
        return usage_error("no subcommand");
    };
    match command.as_str() {
        "check" => check(&args[1..]),
        "make" => make(&args[1..]),
        "--help" | "-h" | "help" => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        other => usage_error(&format!("unknown subcommand {other:?}")),
    }
}
