// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! `dev_residual`: the command line of the residual evaluator, a development only backend
//! (`docs/dev/residual-evaluator-spec.md`, section 8). From `rust/oscint-cert/`:
//!
//! ```text
//! cargo run --quiet --locked --example dev_residual -- [PATH]
//! ```
//!
//! It issues no verdict and no certificate. Its exit codes mean only: 0 evaluated, 1 input error, 2 over a
//! resource cap, 3 transport or usage, 4 internal failure. They are unrelated to the exit codes of the
//! `oscint-cert` binary.

use oscint_cert::residual::{evaluate, read_input, ResidualError};
use std::ffi::OsString;
use std::io::Write;
use std::process::ExitCode;

const USAGE: &str = "\
usage: dev_residual [PATH]

Residual evaluator, specification version 0. This is a development only backend: an exact
calculator that issues no verdict and no certificate (docs/dev/residual-evaluator-spec.md).

Reads one input (format oscint-residual-input/0) from PATH, or from standard input when PATH
is absent or '-', and writes one line to standard output.

exit codes: 0 evaluated, 1 input error, 2 over a resource cap, 3 transport or usage,
            4 internal failure
options:    -h, --help   print this text
";

enum Source {
    Stdin,
    Path(OsString),
}

fn outcome(args: &[OsString]) -> Result<String, ResidualError> {
    let source = match args {
        [] => Source::Stdin,
        [one] => match one.to_str() {
            Some("-") => Source::Stdin,
            Some("-h" | "--help") => return Ok(USAGE.to_string()),
            _ if one.to_string_lossy().starts_with('-') => return Err(ResidualError::Usage),
            _ => Source::Path(one.clone()),
        },
        _ => return Err(ResidualError::Usage),
    };
    let bytes = match source {
        Source::Stdin => read_input(std::io::stdin().lock())?,
        Source::Path(path) => read_input(std::fs::File::open(path).map_err(|_| ResidualError::Transport)?)?,
    };
    evaluate(&bytes)
}

fn emit(text: &str) -> bool {
    let mut out = std::io::stdout().lock();
    out.write_all(text.as_bytes()).and_then(|()| out.flush()).is_ok()
}

fn main() -> ExitCode {
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    // A panic inside the evaluator is an internal failure (exit code 4), never an input class.
    let result = std::panic::catch_unwind(|| outcome(&args)).unwrap_or(Err(ResidualError::Internal));
    match result {
        Ok(line) => {
            if emit(&line) {
                ExitCode::SUCCESS
            } else {
                eprintln!("dev_residual: internal: standard output could not be written");
                ExitCode::from(ResidualError::Internal.exit_code())
            }
        }
        Err(error) => {
            if matches!(error, ResidualError::Usage) {
                eprint!("{USAGE}");
            }
            eprintln!("dev_residual: {error}");
            let written = error.error_line().map_or(true, |line| emit(&line));
            let code = if written {
                error.exit_code()
            } else {
                ResidualError::Internal.exit_code()
            };
            ExitCode::from(code)
        }
    }
}
