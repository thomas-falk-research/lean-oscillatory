// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
//! `commit DIR`, run from the Lake project root after `lake build`: runs `lake exe oscint-commit-env DIR` (the
//! environment-side producer: `DIR/statements.txt` and `DIR/<name>.env.txt`), exports the statements with
//! `leanexport` to `DIR/statements.ndjson`, computes the export-side text `DIR/<name>.export.txt`, checks the two
//! agree byte for byte, and writes `DIR/commitments.txt` (`<sha256>  <name>` lines).
//! Then enforces `stamps/pins.txt`: every pinned statement's commitment must equal the `commitment` line of its
//! pinned stamp manifest, and every file under `OscInt/Statements/` must have the hash that manifest records.
//! Exit 0 when all statements are pinned and match, 3 when there are no statements or some are not yet pinned
//! (step incomplete), 1 on any failure.

use oscint_tools::{canon, export::Export, sys};
use std::fs;
use std::io::BufReader;
use std::path::Path;
use std::process::Command;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 2 {
        eprintln!("usage: commit DIR");
        std::process::exit(2);
    }
    let child = std::thread::Builder::new().stack_size(1 << 30).spawn(move || run(&a[1])).unwrap();
    match child.join().unwrap() {
        Ok(true) => match enforce_pins(Path::new(".")) {
            Ok(0) => {}
            Ok(n) => {
                println!("commit: INCOMPLETE: {n} statement(s) not yet pinned to a stamp (stamps/pins.txt)");
                std::process::exit(3);
            }
            Err(e) => {
                println!("commit: FAIL: {e}");
                std::process::exit(1);
            }
        },
        Ok(false) => {
            println!("commit: SKIPPED: no statement constants under OscInt.Statements yet");
            std::process::exit(3);
        }
        Err(e) => {
            println!("commit: FAIL: {e}");
            std::process::exit(1);
        }
    }
}

fn run(dir: &str) -> Result<bool, String> {
    let dir = Path::new(dir);
    // Files of an earlier run must not be read as this run's (session 19 audit: the removal's error was dropped with
    // `let _ =`); only an absent DIR is fine.
    sys::clear_dir(dir)?;
    let (ok, o, e) = sys::run(Command::new("lake").args(["exe", "oscint-commit-env"]).arg(dir))?;
    if !ok {
        return Err(format!("oscint-commit-env failed: {o}{e}"));
    }
    let stmts = fs::read_to_string(dir.join("statements.txt")).map_err(|e| format!("statements.txt: {e}"))?;
    let stmts: Vec<&str> = stmts.lines().filter(|l| !l.is_empty()).collect();
    if stmts.is_empty() {
        return Ok(false);
    }
    let export = dir.join("statements.ndjson");
    let mut args = vec!["env", "leanexport", "OscInt", "--"];
    args.extend(stmts.iter().copied());
    let res = Command::new("lake").args(&args).output().map_err(|e| e.to_string())?;
    if !res.status.success() || !res.stderr.is_empty() {
        return Err(format!("leanexport: {}", String::from_utf8_lossy(&res.stderr)));
    }
    fs::write(&export, &res.stdout).map_err(|e| e.to_string())?;
    let f = fs::File::open(&export).map_err(|e| format!("{}: {e}", export.display()))?;
    let ex = Export::read(BufReader::new(f))?;
    let mut table = String::new();
    for s in stmts {
        let txt = canon::commitment(&ex, s)?;
        let ep = dir.join(format!("{s}.export.txt"));
        fs::write(&ep, &txt).map_err(|e| e.to_string())?;
        let envp = dir.join(format!("{s}.env.txt"));
        let env = fs::read(&envp).map_err(|e| format!("{}: {e}", envp.display()))?;
        if env != txt.as_bytes() {
            let first = env
                .split(|&c| c == b'\n')
                .zip(txt.as_bytes().split(|&c| c == b'\n'))
                .position(|(x, y)| x != y);
            return Err(format!("{s}: environment and export commitments differ (first differing line {first:?})"));
        }
        let h = sys::sha256_file(&ep)?;
        println!("{h}  {s}");
        table.push_str(&format!("{h}  {s}\n"));
    }
    fs::write(dir.join("commitments.txt"), table).map_err(|e| e.to_string())?;
    Ok(true)
}

/// Returns the number of computed statements without a pin; fails on any mismatch with a pinned stamp.
/// Fails closed (session 19 audit): an absent `stamps/pins.txt` means nothing is pinned yet, but one that cannot be
/// read is an error; a malformed line of `commitments.txt` is an error, not skipped; a stamp manifest that cannot be
/// read is an error; and `OscInt/Statements/` is listed with every entry error and every non-UTF-8 name an error
/// (the earlier version dropped entry errors with `.flatten()` and matched names lossily).
fn enforce_pins(root: &Path) -> Result<usize, String> {
    let computed = fs::read_to_string(root.join("build/commit/commitments.txt")).map_err(|e| e.to_string())?;
    let pins = sys::read_if_present(&root.join("stamps/pins.txt"))?.unwrap_or_default();
    let pin_of = |name: &str| {
        pins.lines()
            .filter(|l| !l.starts_with('#'))
            .filter_map(|l| l.split_once(' ').filter(|(n, _)| *n == name).map(|(_, d)| d.trim().to_string()))
            .last()
    };
    let mut unpinned = 0;
    let mut manifests: Vec<(String, String)> = Vec::new();
    for line in computed.lines() {
        let Some((hash, name)) = line.split_once("  ") else {
            return Err(format!("build/commit/commitments.txt: malformed line `{line}`"));
        };
        let Some(dir) = pin_of(name) else {
            println!("commit: {name} is not pinned to a stamp yet");
            unpinned += 1;
            continue;
        };
        let m = fs::read_to_string(root.join(&dir).join("manifest.txt")).map_err(|e| format!("{dir}: {e}"))?;
        let want = format!("commitment {hash}  {name}");
        if !m.lines().any(|l| l == want) {
            return Err(format!("{name}: commitment {hash} differs from the one stamped in {dir}"));
        }
        println!("commit: {name} matches its stamp {dir}");
        if !manifests.iter().any(|(d, _)| *d == dir) {
            manifests.push((dir, m));
        }
    }
    for p in sys::list_dir(&root.join("OscInt/Statements"))? {
        let rel = format!("OscInt/Statements/{}", sys::utf8_name(&p)?);
        // the frozen content: the file without one trailing attribution block (`sys::ATTRIBUTION_BLOCKS`)
        let h = sys::frozen_sha256_file(&p)?;
        let stamped = manifests.iter().any(|(_, m)| m.lines().any(|l| l == format!("{h}  {rel}")));
        if !stamped && unpinned == 0 {
            return Err(format!("{rel} (sha256 of its frozen content {h}) is not the file recorded in its pinned stamp"));
        }
    }
    Ok(unpinned)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn scratch(tag: &str) -> std::path::PathBuf {
        let d = std::env::temp_dir().join(format!("oscint-commit-test-{tag}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("build/commit")).unwrap();
        fs::create_dir_all(d.join("OscInt/Statements")).unwrap();
        d
    }
    const H: &str = "1111111111111111111111111111111111111111111111111111111111111111";
    /// A pinned stamp `stamps/S` recording the commitment of `N` and `files` as (sha256, path) lines.
    fn pinned(d: &Path, files: &[(String, String)]) {
        fs::write(d.join("build/commit/commitments.txt"), format!("{H}  N\n")).unwrap();
        fs::create_dir_all(d.join("stamps/S")).unwrap();
        let mut m = format!("commitment {H}  N\n");
        for (h, p) in files {
            m.push_str(&format!("{h}  {p}\n"));
        }
        fs::write(d.join("stamps/S/manifest.txt"), m).unwrap();
        fs::write(d.join("stamps/pins.txt"), "N stamps/S\n").unwrap();
    }
    // Session 19 audit: a DIR that cannot be cleared stops the run before anything is produced or read (the earlier
    // version dropped the removal error with `let _ =` and went on to run `lake`).
    #[test]
    fn uncleared_dir_is_an_error() {
        let d = scratch("clear");
        let f = d.join("not-a-dir");
        fs::write(&f, "a file where DIR is expected").unwrap();
        let e = run(f.to_str().unwrap()).unwrap_err();
        assert!(e.contains("cannot clear"), "{e}");
        let _ = fs::remove_dir_all(&d);
    }
    // An absent pins.txt means nothing is pinned yet (INCOMPLETE); one that cannot be read is an error (the earlier
    // version read it with `unwrap_or_default()`, so an unreadable file also gave INCOMPLETE).
    #[test]
    fn unreadable_pins_file_is_an_error() {
        let d = scratch("pins");
        fs::write(d.join("build/commit/commitments.txt"), format!("{H}  N\n")).unwrap();
        assert_eq!(enforce_pins(&d).unwrap(), 1); // control: absent
        fs::create_dir_all(d.join("stamps/pins.txt")).unwrap(); // a directory where the file is expected
        let e = enforce_pins(&d).map(|n| format!("Ok({n})")).unwrap_err();
        assert!(e.contains("pins.txt"), "{e}");
        let _ = fs::remove_dir_all(&d);
    }
    // A malformed commitments line is an error, not skipped (skipping it left nothing to enforce: PASS).
    #[test]
    fn malformed_commitment_line_is_an_error() {
        let d = scratch("malformed");
        fs::write(d.join("build/commit/commitments.txt"), "garbage\n").unwrap();
        let e = enforce_pins(&d).map(|n| format!("Ok({n})")).unwrap_err();
        assert!(e.contains("malformed"), "{e}");
        let _ = fs::remove_dir_all(&d);
    }
    // The statement directory is required; a file name that is not UTF-8 is an error, never matched lossily (the
    // earlier version hashed `bad\xff.lean` and accepted it as the stamped `bad\u{FFFD}.lean`).
    #[cfg(unix)]
    #[test]
    fn statement_listing_fails_closed() {
        use std::os::unix::ffi::OsStrExt;
        let d = scratch("listing");
        let h = sys::sha256_bytes(b"def X : Prop := True\n").unwrap();
        pinned(&d, &[(h.clone(), "OscInt/Statements/bad\u{FFFD}.lean".into())]);
        let lossy = d.join("OscInt/Statements/bad\u{FFFD}.lean");
        fs::write(&lossy, "def X : Prop := True\n").unwrap();
        assert_eq!(enforce_pins(&d).unwrap(), 0); // control: the stamped UTF-8 name passes
        fs::rename(&lossy, d.join("OscInt/Statements").join(std::ffi::OsStr::from_bytes(b"bad\xff.lean"))).unwrap();
        let e = enforce_pins(&d).map(|n| format!("Ok({n})")).unwrap_err();
        assert!(e.contains("not UTF-8"), "{e}");
        // a missing statement directory is an error, as before
        fs::remove_dir_all(d.join("OscInt/Statements")).unwrap();
        assert!(enforce_pins(&d).is_err());
        let _ = fs::remove_dir_all(&d);
    }
}
