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

/// A checkout the inventory preflight accepts unbuilt: the three root modules and one module per library.
fn checkout(d: &Path) {
    for f in ["OscInt.lean", "Blueprint.lean", "Challenge.lean", "OscInt/A.lean", "Blueprint/B.lean", "Challenge/X.lean"] {
        fs::create_dir_all(d.join(f).parent().unwrap()).unwrap();
        fs::write(d.join(f), "").unwrap();
    }
}

fn product(d: &Path, rel: &str) {
    let p = d.join(".lake/build").join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, "").unwrap();
}

// Owner decision 7 of 2026-12-01: the `inventory` binary's modes, exit statuses and last line.
#[test]
fn inventory_binary_modes_and_exit_statuses() {
    let d = scratch("inventory");
    checkout(&d);
    let root = d.to_str().unwrap();
    let run = |args: &[&str]| Command::new(env!("CARGO_BIN_EXE_inventory")).args(args).output().unwrap();
    for bad in [&[][..], &["prebuild"], &["build", root], &["prebuild", root, "extra"], &["", root], &["prebuild", ""]] {
        let o = run(bad);
        assert_eq!(o.status.code(), Some(2), "{bad:?}: {}", text(&o));
        assert!(text(&o).contains("usage: inventory prebuild|prebuilt|postbuild ROOT"));
    }
    // unbuilt: accepted before a build, incomplete otherwise
    for (mode, code) in [("prebuild", 0), ("prebuilt", 1), ("postbuild", 1)] {
        let o = run(&[mode, root]);
        assert_eq!(o.status.code(), Some(code), "{mode}: {}", text(&o));
        let out = String::from_utf8(o.stdout).unwrap();
        let last = out.lines().last().unwrap();
        let verdict = if code == 0 { "PASS" } else { "FAIL" };
        assert!(last.starts_with(&format!("INVENTORY {verdict} mode={mode} modules=2 oleans=0 orphan-olean=0 missing-olean=2 ")), "{out}");
    }
    // built and consistent: accepted in every mode
    for rel in ["lib/lean/OscInt.olean", "lib/lean/Blueprint.olean", "lib/lean/OscInt/A.olean", "lib/lean/Blueprint/B.olean", "ir/OscInt/A.c"] {
        product(&d, rel);
    }
    for mode in ["prebuild", "prebuilt", "postbuild"] {
        assert_eq!(run(&[mode, root]).status.code(), Some(0), "{mode}");
    }
    // an orphaned output: refused in every mode, with its path, and left where it is
    product(&d, "lib/lean/OscInt/Gone.olean");
    product(&d, "ir/OscInt/Gone.c");
    for mode in ["prebuild", "prebuilt", "postbuild"] {
        let o = run(&[mode, root]);
        assert_eq!(o.status.code(), Some(1), "{mode}");
        let out = String::from_utf8(o.stdout).unwrap();
        assert!(out.contains("\norphan-olean .lake/build/lib/lean/OscInt/Gone.olean\norphan-companion .lake/build/ir/OscInt/Gone.c\n"), "{out}");
        assert!(out.lines().last().unwrap().contains(" orphan-olean=1 missing-olean=0 orphan-companion=1 "), "{out}");
    }
    assert!(d.join(".lake/build/lib/lean/OscInt/Gone.olean").is_file() && d.join(".lake/build/ir/OscInt/Gone.c").is_file());
    // a report that cannot be written is a FAIL with exit status 1, on a tree that passes too (not a panic, 101)
    #[cfg(target_os = "linux")]
    if Path::new("/dev/full").exists() {
        fs::remove_file(d.join(".lake/build/lib/lean/OscInt/Gone.olean")).unwrap();
        fs::remove_file(d.join(".lake/build/ir/OscInt/Gone.c")).unwrap();
        assert_eq!(run(&["prebuild", root]).status.code(), Some(0));
        let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
        let o = Command::new(env!("CARGO_BIN_EXE_inventory")).args(["prebuild", root]).stdout(full).output().unwrap();
        assert_eq!(o.status.code(), Some(1), "{}", text(&o));
        assert!(text(&o).contains("inventory: FAIL: the report could not be written"), "{}", text(&o));
    }
    let _ = fs::remove_dir_all(&d);
}

/// Fake system tools for `verify_all`: every tool it looks for, `git` answering "not shallow", and a `make` that
/// records each call in `made.txt` and exits 0.
#[cfg(unix)]
fn fake_tools(d: &Path) -> String {
    use std::os::unix::fs::PermissionsExt;
    let bin = d.join("fakebin");
    fs::create_dir_all(&bin).unwrap();
    let made = d.join("made.txt");
    for (name, body) in [
        ("lake", "exit 1".to_string()),
        ("cargo", "exit 1".to_string()),
        ("zstd", "exit 1".to_string()),
        ("bwrap", "exit 1".to_string()),
        ("tar", "exit 1".to_string()),
        ("git", "echo false".to_string()),
        ("make", format!("echo \"$*\" >> '{}'", made.display())),
    ] {
        fs::write(bin.join(name), format!("#!/bin/sh\n{body}\n")).unwrap();
        fs::set_permissions(bin.join(name), fs::Permissions::from_mode(0o755)).unwrap();
    }
    format!("{}:{}", bin.display(), std::env::var("PATH").unwrap_or_default())
}

// The 4495da7 failure, before any step: with the build products of two removed modules in the tree, `verify_all`
// names them and runs nothing (no `make` call), for a full run and for a partial one; without them it runs its steps.
#[cfg(unix)]
#[test]
fn verify_all_stops_on_an_orphaned_build_product_before_any_step() {
    let d = scratch("verify-all-inventory");
    let root = d.join("root");
    checkout(&root);
    let path = fake_tools(&d);
    let run = |args: &[&str]| Command::new(env!("CARGO_BIN_EXE_verify_all")).args(args).current_dir(&root).env("PATH", &path).output().unwrap();
    // control: an unbuilt checkout passes the preflight and every step is handed to make
    let o = run(&[]);
    let out = text(&o);
    assert_eq!(o.status.code(), Some(0), "{out}");
    assert!(out.contains("verify-all: INVENTORY PASS mode=prebuild modules=2 oleans=0 ") && out.ends_with("RESULT PASS\n"), "{out}");
    assert_eq!(fs::read_to_string(d.join("made.txt")).unwrap().lines().count(), 9);
    fs::remove_file(d.join("made.txt")).unwrap();
    let o = run(&["--only", "guard"]);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    assert_eq!(fs::read_to_string(d.join("made.txt")).unwrap(), "--no-print-directory guard\n");
    fs::remove_file(d.join("made.txt")).unwrap();
    // the two modules of 4495da7: built once, sources gone
    for m in ["OscInt/Statements/FiniteRangeCone", "OscInt/Front/FiniteRangeConeSanity"] {
        for s in [".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"] {
            product(&root, &format!("lib/lean/{m}{s}"));
        }
        for s in [".c", ".c.hash", ".setup.json"] {
            product(&root, &format!("ir/{m}{s}"));
        }
    }
    for args in [&[][..], &["--only", "guard"], &["--only", "lean-replay"]] {
        let o = run(args);
        let out = text(&o);
        assert_eq!(o.status.code(), Some(1), "{out}");
        assert!(out.contains("orphan-olean .lake/build/lib/lean/OscInt/Front/FiniteRangeConeSanity.olean\norphan-olean .lake/build/lib/lean/OscInt/Statements/FiniteRangeCone.olean\n"), "{out}");
        assert!(out.contains("INVENTORY FAIL mode=prebuild modules=2 oleans=2 orphan-olean=2 missing-olean=2 orphan-companion=14 "), "{out}");
        assert!(out.contains("verify-all: FAIL: the build inventory is not clean (16 orphaned build product(s), 0 unsafe path(s), 0 error(s);"), "{out}");
        assert!(out.ends_with("RESULT FAIL (preflight: 1 problem(s); nothing was run)\n"), "{out}");
        assert!(!d.join("made.txt").exists(), "a step was run: {out}");
    }
    let _ = fs::remove_dir_all(&d);
}
