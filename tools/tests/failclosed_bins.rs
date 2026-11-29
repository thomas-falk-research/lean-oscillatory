// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Negative controls on the built binaries (session 19: review finding E-5 and the tooling audit). Each runs a binary
//! as a child process in a temporary directory and checks its exit status and message. Tests here may run as root,
//! where file permissions do not bind, so every planted failure works as root: a directory where a file is expected,
//! a file where a directory is expected, a dangling symlink, bytes that are not UTF-8, and fake `lake` and `git`
//! programs (exit 1 and 128, no output) first on the child's PATH, so that no Lean toolchain or repository is
//! touched.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("oscint-bins-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn text(o: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr))
}

/// A library tree the guard accepts: `OscInt/A.lean` with one theorem and an empty `Blueprint/`.
fn library(d: &Path) {
    fs::create_dir_all(d.join("OscInt")).unwrap();
    fs::create_dir_all(d.join("Blueprint")).unwrap();
    fs::write(d.join("OscInt/A.lean"), "theorem a : True := trivial\n").unwrap();
}

fn guard(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_guard")).args(args).output().unwrap()
}

// E-5: an unreadable configuration file and an unreadable source file are violations, and the guard exits 1.
#[test]
fn guard_unreadable_config_or_source_exits_1() {
    let d = scratch("guard");
    library(&d);
    let root = d.to_str().unwrap();
    let o = guard(&[root]);
    assert_eq!(o.status.code(), Some(0), "control: {}", text(&o));
    // a configuration that cannot be read: a directory named like one
    fs::create_dir_all(d.join("comparator-X.json")).unwrap();
    let o = guard(&[root]);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(text(&o).contains("comparator-X.json: unreadable"), "{}", text(&o));
    fs::remove_dir_all(d.join("comparator-X.json")).unwrap();
    // a source that cannot be read: not UTF-8
    fs::write(d.join("OscInt/B.lean"), b"theorem b : True := trivial -- \xff\n").unwrap();
    let o = guard(&[root]);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(text(&o).contains("OscInt/B.lean: unreadable"), "{}", text(&o));
    let _ = fs::remove_dir_all(&d);
}

// Session 19 audit: `guard --count` printed a count (exit 0) when a source could not be read, and `audit` compared
// the Lean-side count with it; both now refuse. The unreadable source is a dangling `.lean` symlink.
#[cfg(unix)]
#[test]
fn count_and_audit_refuse_an_unreadable_source() {
    let d = scratch("count");
    library(&d);
    let root = d.to_str().unwrap();
    let audit_out = d.join("axioms.out");
    fs::write(&audit_out, "AUDIT OscInt.a none\nAUDIT-TOTAL 1 1\n").unwrap();
    let names = d.join("audited.txt");
    let audit = || {
        Command::new(env!("CARGO_BIN_EXE_audit")).arg(&audit_out).arg(root).arg(&names).output().unwrap()
    };
    let o = guard(&["--count", root]);
    assert_eq!((o.status.code(), String::from_utf8_lossy(&o.stdout).trim().to_string()), (Some(0), "1".into()), "control");
    let o = audit();
    assert_eq!(o.status.code(), Some(0), "control: {}", text(&o));
    std::os::unix::fs::symlink(d.join("nowhere.lean"), d.join("OscInt/B.lean")).unwrap();
    let o = guard(&["--count", root]);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(String::from_utf8_lossy(&o.stdout).trim().is_empty(), "a count was printed: {}", text(&o));
    let o = audit();
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(text(&o).contains("OscInt/B.lean"), "{}", text(&o));
    // an audit output that cannot be read is named as such (it failed before, as "no AUDIT-TOTAL line")
    fs::remove_file(d.join("OscInt/B.lean")).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_audit")).arg(&d).arg(root).arg(&names).output().unwrap();
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(text(&o).contains(&format!("FAIL: {}", d.display())), "{}", text(&o));
    let _ = fs::remove_dir_all(&d);
}

/// A PATH whose first directory holds a fake `lake` (exit 1) and a fake `git` (exit 128), both silent; the rest of
/// the system PATH stays for `sha256sum`.
#[cfg(unix)]
fn fake_path(d: &Path) -> String {
    use std::os::unix::fs::PermissionsExt;
    let bin = d.join("fakebin");
    fs::create_dir_all(&bin).unwrap();
    for (name, code) in [("lake", 1), ("git", 128)] {
        let p = bin.join(name);
        fs::write(&p, format!("#!/bin/sh\nexit {code}\n")).unwrap();
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
    }
    format!("{}:{}", bin.display(), std::env::var("PATH").unwrap_or_default())
}

#[cfg(unix)]
fn replay(d: &Path, root: &Path, out: &Path) -> Output {
    fs::write(d.join("names.txt"), "OscInt.a\n").unwrap();
    Command::new(env!("CARGO_BIN_EXE_replay"))
        .arg(root)
        .arg(d.join("names.txt"))
        .arg(out)
        .current_dir(d)
        .env("PATH", fake_path(d))
        .output()
        .unwrap()
}

// E-5: a removal of OUTDIR/raw that fails for a reason other than absence returns 1 before anything runs. Planted as
// a file named `raw` (removing it as a directory fails with "not a directory", also as root).
#[cfg(unix)]
#[test]
fn replay_failed_raw_removal_returns_1() {
    let d = scratch("replay-raw");
    let root = d.join("root");
    library(&root);
    let out = d.join("out");
    fs::create_dir_all(&out).unwrap();
    fs::write(out.join("raw"), "a file where the raw/ directory is").unwrap();
    let o = replay(&d, &root, &out);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(text(&o).contains("cannot clear"), "{}", text(&o));
    assert!(!out.join("summary.txt").exists(), "the replay went on after the failed removal");
    assert!(out.join("raw").is_file(), "raw was changed");
    let _ = fs::remove_dir_all(&d);
}

// E-5: an inventory error (here: no Blueprint/ directory) ends in a FAIL step and RESULT FAIL, with exit 1, and no
// module is replayed from a partial inventory.
#[cfg(unix)]
#[test]
fn replay_inventory_error_ends_in_fail() {
    let d = scratch("replay-inv");
    let root = d.join("root");
    fs::create_dir_all(root.join("OscInt")).unwrap();
    fs::write(root.join("OscInt/A.lean"), "").unwrap();
    let out = d.join("out");
    let o = replay(&d, &root, &out);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let s = fs::read_to_string(out.join("summary.txt")).unwrap();
    assert!(s.lines().any(|l| l.starts_with("FAIL  no stale build products") && l.contains("module inventory failed")), "{s}");
    assert!(!s.lines().any(|l| l.contains("  leanchecker OscInt.")), "a module was replayed: {s}");
    assert!(s.ends_with("RESULT FAIL\n"), "{s}");
    let _ = fs::remove_dir_all(&d);
}

// Session 19 audit: with `git` failing, the header said `commit ` (empty) without the DIRTY mark, a record that read
// as citable; and with `lake env` failing, binaries were hashed relative to the current directory.
#[cfg(unix)]
#[test]
fn replay_header_records_failed_git_and_lake() {
    let d = scratch("replay-git");
    let root = d.join("root");
    library(&root);
    let out = d.join("out");
    let o = replay(&d, &root, &out);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let s = fs::read_to_string(out.join("summary.txt")).unwrap();
    let first = s.lines().next().unwrap_or("");
    assert!(first.starts_with("commit UNAVAILABLE") && first.contains("not citable"), "{s}");
    assert!(s.lines().any(|l| l == "source tree UNAVAILABLE"), "{s}");
    assert!(s.lines().any(|l| l.starts_with("sha256 UNAVAILABLE (`lake env printenv LEAN_SYSROOT` failed) lean")), "{s}");
    let _ = fs::remove_dir_all(&d);
}
