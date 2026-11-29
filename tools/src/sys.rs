// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! Process helpers. SHA-256 is computed by coreutils `sha256sum`, not reimplemented here.

use std::path::Path;
use std::process::Command;

pub fn sha256_file(p: &Path) -> Result<String, String> {
    let out = Command::new("sha256sum")
        .arg("--")
        .arg(p)
        .output()
        .map_err(|e| format!("sha256sum: {e}"))?;
    if !out.status.success() {
        return Err(format!("sha256sum failed on {}", p.display()));
    }
    let s = String::from_utf8_lossy(&out.stdout);
    let h = s.split_whitespace().next().unwrap_or("");
    if h.len() != 64 || !h.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err(format!("unexpected sha256sum output: {s}"));
    }
    Ok(h.to_string())
}

/// SHA-256 of in-memory bytes, piped to `sha256sum` on stdin (no temporary file).
pub fn sha256_bytes(b: &[u8]) -> Result<String, String> {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = Command::new("sha256sum")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("sha256sum: {e}"))?;
    // sha256sum writes nothing before EOF on stdin, so writing all input first cannot deadlock.
    child.stdin.take().ok_or("sha256sum: no stdin")?.write_all(b).map_err(|e| format!("sha256sum: {e}"))?;
    let out = child.wait_with_output().map_err(|e| format!("sha256sum: {e}"))?;
    if !out.status.success() {
        return Err("sha256sum failed on stdin".into());
    }
    let s = String::from_utf8_lossy(&out.stdout);
    let h = s.split_whitespace().next().unwrap_or("");
    if h.len() != 64 || !h.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err(format!("unexpected sha256sum output: {s}"));
    }
    Ok(h.to_string())
}

/// The entries of `dir` as paths, sorted. Fails closed (session 19, E-1 of the tooling audit): a directory that cannot
/// be listed and an entry that cannot be read are errors, never a shorter list (the earlier call sites dropped entry
/// errors with `.flatten()` / `filter_map(Result::ok)` or turned a listing error into an empty list).
pub fn list_dir(dir: &Path) -> Result<Vec<std::path::PathBuf>, String> {
    let rd = std::fs::read_dir(dir).map_err(|e| format!("{}: cannot be listed: {e}", dir.display()))?;
    collect_entries(dir, rd.map(|r| r.map(|e| e.path())))
}

/// `list_dir` for a directory whose absence the caller's documented behaviour allows: `Ok(None)` only when the path
/// itself does not exist (NotFound of `symlink_metadata`, so a dangling symlink is not "absent"); any other error,
/// including a path that exists but cannot be listed, fails.
pub fn list_dir_if_present(dir: &Path) -> Result<Option<Vec<std::path::PathBuf>>, String> {
    match std::fs::symlink_metadata(dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", dir.display())),
        Ok(_) => list_dir(dir).map(Some),
    }
}

fn collect_entries(
    dir: &Path,
    entries: impl Iterator<Item = std::io::Result<std::path::PathBuf>>,
) -> Result<Vec<std::path::PathBuf>, String> {
    let mut v = Vec::new();
    for e in entries {
        v.push(e.map_err(|e| format!("{}: unreadable directory entry: {e}", dir.display()))?);
    }
    v.sort();
    Ok(v)
}

/// The file name of `p` as UTF-8; a name that is not UTF-8 is an error, never a lossy (renamed) string.
pub fn utf8_name(p: &Path) -> Result<&str, String> {
    p.file_name()
        .ok_or_else(|| format!("{}: no file name", p.display()))?
        .to_str()
        .ok_or_else(|| format!("{}: file name is not UTF-8", p.display()))
}

/// Reads a file whose absence the caller's documented behaviour allows: `Ok(None)` only on NotFound; any other error
/// (a directory, unreadable, not UTF-8) fails.
pub fn read_if_present(p: &Path) -> Result<Option<String>, String> {
    match std::fs::read_to_string(p) {
        Ok(s) => Ok(Some(s)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", p.display())),
    }
}

/// Removes the directory `dir` and everything in it; an absent directory is fine, any other failure is an error
/// (an earlier run's files must not survive into this run's outputs).
pub fn clear_dir(dir: &Path) -> Result<(), String> {
    match std::fs::remove_dir_all(dir) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("cannot clear {}: {e}", dir.display())),
    }
}

/// Runs a command, returning (success, stdout, stderr).
pub fn run(cmd: &mut Command) -> Result<(bool, String, String), String> {
    let out = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    Ok((
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sha256_bytes_matches_known_digests() {
        assert_eq!(sha256_bytes(b"").unwrap(), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(sha256_bytes(b"abc").unwrap(), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    }

    fn scratch(tag: &str) -> std::path::PathBuf {
        let d = std::env::temp_dir().join(format!("oscint-sys-test-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    // Session 19 (tooling audit): an entry error is an error, not a dropped entry. Injected, because a real
    // `readdir` entry error cannot be planted on an ordinary filesystem (and file permissions do not bind root).
    #[test]
    fn entry_errors_are_errors() {
        let d = Path::new("/x");
        let ok = vec![Ok(d.join("b")), Ok(d.join("a"))];
        assert_eq!(collect_entries(d, ok.into_iter()).unwrap(), vec![d.join("a"), d.join("b")]);
        let bad = vec![Ok(d.join("a")), Err(std::io::Error::other("planted entry error")), Ok(d.join("b"))];
        let e = collect_entries(d, bad.into_iter()).unwrap_err();
        assert!(e.contains("unreadable directory entry") && e.contains("planted entry error"), "{e}");
    }

    #[test]
    fn listing_fails_closed() {
        let d = scratch("list");
        std::fs::write(d.join("f"), "").unwrap();
        std::fs::create_dir(d.join("sub")).unwrap();
        assert_eq!(list_dir(&d).unwrap(), vec![d.join("f"), d.join("sub")]);
        // a path that is a file, not a directory; a missing directory
        assert!(list_dir(&d.join("f")).unwrap_err().contains("cannot be listed"));
        assert!(list_dir(&d.join("nowhere")).is_err());
        // optional: absent is None; a file where the directory is expected, or a dangling symlink, is an error
        assert_eq!(list_dir_if_present(&d.join("nowhere")).unwrap(), None);
        assert!(list_dir_if_present(&d.join("f")).is_err());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(d.join("nowhere"), d.join("dangling")).unwrap();
            assert!(list_dir_if_present(&d.join("dangling")).is_err());
            use std::os::unix::ffi::OsStrExt;
            let p = d.join(std::ffi::OsStr::from_bytes(b"bad\xff.lean"));
            assert!(utf8_name(&p).unwrap_err().contains("not UTF-8"));
        }
        assert_eq!(utf8_name(&d.join("ok.lean")).unwrap(), "ok.lean");
        // read_if_present: absent is None, a directory is an error
        assert_eq!(read_if_present(&d.join("nowhere")).unwrap(), None);
        assert!(read_if_present(&d.join("sub")).is_err());
        assert_eq!(read_if_present(&d.join("f")).unwrap().as_deref(), Some(""));
        // clear_dir: absent is fine; a file where the directory is expected is an error
        clear_dir(&d.join("nowhere")).unwrap();
        assert!(clear_dir(&d.join("f")).unwrap_err().contains("cannot clear"));
        clear_dir(&d.join("sub")).unwrap();
        assert!(!d.join("sub").exists());
        let _ = std::fs::remove_dir_all(&d);
    }
}

/// The attribution block that may follow the frozen bytes of a file under `OscInt/Statements/` (owner decision
/// 2026-11-19, `docs/decisions/2026-11-19-attribution-blocks.md`). A statement file is its frozen bytes, or its
/// frozen bytes followed by exactly one of these blocks and nothing after it. The same two constants are in
/// `tools/oscint_check.py`; `tools/test_oscint_check.sh` and the unit test below keep them from drifting apart.
// REUSE-IgnoreStart
pub const ATTRIBUTION_BLOCKS: [&str; 2] = [
    "\n/- Attribution, appended after the freeze; not part of the frozen text (stamps/pins.txt).\nSPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>\nSPDX-License-Identifier: Apache-2.0 -/\n",
    "\n/- Attribution, appended after the freeze; not part of the frozen text (stamps/pins.txt).\nSPDX-FileCopyrightText: 2025 Joris Roos\nSPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>\nSPDX-License-Identifier: Apache-2.0\nStatement forms and constants follow roos-j/lean-oscillatory; modified 2026 by Thomas Falk III. -/\n",
];
// REUSE-IgnoreEnd

/// The bytes of `b` without one trailing attribution block, if it ends with one.
pub fn strip_attribution(b: &[u8]) -> &[u8] {
    for blk in ATTRIBUTION_BLOCKS {
        if b.ends_with(blk.as_bytes()) {
            return &b[..b.len() - blk.len()];
        }
    }
    b
}

/// SHA-256 of the frozen content of a statement file: its bytes without one trailing attribution block. A file
/// with anything after the block, or with a block that differs in one byte, is hashed whole and so matches no pin.
pub fn frozen_sha256_file(p: &Path) -> Result<String, String> {
    let b = std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
    sha256_bytes(strip_attribution(&b))
}

#[cfg(test)]
mod attribution_tests {
    use super::*;
    #[test]
    fn strip() {
        let frozen = b"def X : Prop := True\n";
        for blk in ATTRIBUTION_BLOCKS {
            let mut f = frozen.to_vec();
            f.extend_from_slice(blk.as_bytes());
            assert_eq!(strip_attribution(&f), frozen);
            // one block only: a second copy leaves the first in place
            let mut two = f.clone();
            two.extend_from_slice(blk.as_bytes());
            assert_eq!(strip_attribution(&two), &f[..]);
            // anything after the block, or a changed byte in it: nothing is stripped
            let mut after = f.clone();
            after.extend_from_slice(b"axiom bad : False\n");
            assert_eq!(strip_attribution(&after), &after[..]);
            let mut changed = f.clone();
            let n = changed.len();
            changed[n - 10] ^= 1;
            assert_eq!(strip_attribution(&changed), &changed[..]);
            // the block is one closed Lean comment: it starts with a newline and "/-", ends with "-/" and a newline,
            // and has no other comment delimiter inside
            assert!(blk.starts_with("\n/- ") && blk.ends_with(" -/\n"));
            let inner = &blk[3..blk.len() - 3];
            assert!(!inner.contains("-/") && !inner.contains("/-"));
        }
        assert_eq!(strip_attribution(frozen), frozen);
    }

    /// The downstream checker carries its own copy of the two constants; they must be the same bytes.
    #[test]
    fn python_copy_agrees() {
        let py = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/oscint_check.py")).unwrap();
        let body = py.split("ATTRIBUTION_BLOCKS = (").nth(1).unwrap().split("\n)\n").next().unwrap();
        let mut blocks = vec![String::new()];
        for l in body.lines().map(str::trim).filter(|l| l.starts_with("b\"")) {
            let ends_block = l.ends_with("\",");
            let lit = l.trim_end_matches(',');
            blocks.last_mut().unwrap().push_str(&lit[2..lit.len() - 1].replace("\\n", "\n"));
            if ends_block {
                blocks.push(String::new());
            }
        }
        blocks.pop();
        assert_eq!(blocks, ATTRIBUTION_BLOCKS.to_vec());
    }
}
