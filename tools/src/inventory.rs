// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! The module inventory and its relation to the build products, in one place (owner decision 7 of 2026-12-01,
//! `docs/decisions/2026-12-01-session20-owner-decisions.md`).
//!
//! Part 1, shared with the replay (`tools/src/bin/replay.rs`, step "no stale build products"): `modules`, `oleans`,
//! `relation`, `stale_and_unbuilt`. A module is a `.lean` file under `ROOT/OscInt/` or `ROOT/Blueprint/`, named by
//! its path without the extension, components joined by `.`; its core product is the `.olean` of the same relative
//! path under `ROOT/.lake/build/lib/lean/`. *Stale* (orphaned): an `.olean` with no source. *Unbuilt* (missing): a
//! source with no `.olean`. The root modules `OscInt.lean` and `Blueprint.lean` are not in this inventory: they only
//! import, and the replay checks each submodule on its own (lessons 14 and 30).
//!
//! Part 2, `preflight`: the same relation, evaluated early and read-only, in three modes.
//!   * `prebuild`  (before a build): a missing output is allowed, including build directories that do not exist at
//!     all (a clean checkout); an orphaned output fails.
//!   * `prebuilt`  (a declared prebuilt acceptance environment): orphaned and missing outputs both fail.
//!   * `postbuild` (after the build): orphaned and missing outputs both fail (the relation of the replay's step).
//! It never writes, moves or deletes anything: it lists directories and reads file types (`lstat`) only. Its own scan
//! follows no symbolic link, with one exception: a link at exactly `.lake` or at exactly `.lake/build` (worktrees
//! share one Lake build directory that way, and the replay accepts it) is resolved once, named in a `note` line with
//! its target, and the target is scanned with the same link-free rules. A dangling link there reads as "no build
//! directory" in `prebuild` and is an error in the other two modes. The shared walk of part 1, which computes the
//! core relation, follows what the replay follows; it runs only after the link-free scan has found no link and no
//! error.
//!
//! Who runs which mode: `verify_all` runs `prebuild` before its first step. The strict check after the build remains
//! the replay's own step "no stale build products". `prebuilt` and `postbuild` have no automatic caller yet: they are
//! run by hand (`make inventory MODE=prebuilt`, `MODE=postbuild`) until a declared prebuilt environment is wired.
//!
//! What the preflight covers, by category (each counted separately; none can hide another):
//!   * `orphan-olean`, `missing-olean`: the core relation above, computed by the shared functions of part 1.
//!   * `orphan-companion`: every other regular file in the product subtrees `OscInt/`, `Blueprint/`, `Challenge/`
//!     of `.lake/build/lib/lean` and of `.lake/build/ir`, and every top-level file there whose name starts with one
//!     of these three library names followed by `.`. Such a file belongs to the module named by its directories and
//!     the part of its file name before the first `.`; it is an orphan when that module has no source (for a
//!     top-level file: when the root source `OscInt.lean`, `Blueprint.lean` or `Challenge.lean` is gone). The rule
//!     does not depend on the suffix, so it needs no list of the suffixes Lean and Lake emit. The `.olean` files of
//!     the `Challenge` library and the root-level `.olean` files are in this category, not in the core relation.
//!     A stray file that no build wrote (an editor backup, `.DS_Store`) is judged by the same rule: with no `.` or
//!     nothing before the first `.` it names no module that has a source, so it is reported as an orphan.
//!   * `missing-root`: `OscInt.olean` or `Blueprint.olean` absent at the top of `.lake/build/lib/lean` (the default
//!     targets of `lakefile.toml`); fails in `prebuilt` and `postbuild` only. `Challenge` is not a default target
//!     and is never required.
//!   * `unsafe`: a symbolic link (dangling or not, to a file or a directory) anywhere but at `.lake` and
//!     `.lake/build`, anything that is neither a directory nor a regular file, a directory named like a source or an
//!     `.olean`, a file name that is not UTF-8 or holds a control character, a source whose stem contains `.` and a
//!     source or product directory whose name contains `.` (two paths could name one module: `Sub.Deep/D` and
//!     `Sub/Deep/D`).
//!   * `error`: a directory or entry that cannot be read, a missing source directory or root source, a duplicate
//!     module, an empty source inventory, a disagreement between the two enumerations.
//! With any `unsafe` or `error` entry the core relation is not evaluated and the verdict is FAIL.
//!
//! Not covered, and said so in the output: missing companions (an `.olean` without its `.ilean`, `.trace`, `.c`…),
//! the contents and freshness of any product (Lake's traces decide that), and top-level entries of the two product
//! directories that belong to none of the three libraries (they are listed by name).
//!
//! `OBSERVED_SUFFIXES` is what a build of this repository was seen to emit on 2026-12-02 with Lean v4.35.0 (a file
//! listing of an existing build directory; Lean was not run for this change). Other suffixes (for example the module
//! system's `.olean.server` and `.olean.private`, or object files `.c.o.export`) were not observed here; a file with
//! such a suffix gets the same orphan rule and is counted in a note, never silently skipped and never a failure by
//! itself.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// The libraries whose modules the replay checks one by one.
pub const LIBS: [&str; 2] = ["OscInt", "Blueprint"];
/// Every `lean_lib` of `lakefile.toml`; `Challenge` is built on demand and never replayed per module.
pub const ALL_LIBS: [&str; 3] = ["OscInt", "Blueprint", "Challenge"];
pub const LIB_DIR: &str = ".lake/build/lib/lean";
pub const IR_DIR: &str = ".lake/build/ir";
pub const OBSERVED_SUFFIXES: [&str; 8] =
    [".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace", ".c", ".c.hash", ".setup.json"];

// ------------------------------------------------------------------ part 1: shared with the replay

fn dotted(rel: &Path, shown: &Path) -> Result<String, String> {
    let mut parts = Vec::new();
    for c in rel.components() {
        parts.push(c.as_os_str().to_str().ok_or_else(|| format!("{}: file name is not UTF-8", shown.display()))?.to_string());
    }
    Ok(parts.join("."))
}

/// The module inventory of the `OscInt` and `Blueprint` libraries with each module's source file, sorted per
/// directory. Fails closed: a missing library directory, a directory or entry that cannot be read, a file name that
/// is not UTF-8 and an empty inventory are errors, never a shorter list (session 18, REP-A: the earlier version
/// returned silently on a `read_dir` error and dropped unreadable entries through `.flatten()`). An entry whose type
/// cannot be determined (other than a dangling symlink, which holds nothing) is an error too, not "not a directory"
/// (session 19 audit: `is_dir()` hid the error).
pub fn sources(root: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    fn walk(dir: &Path, root: &Path, out: &mut Vec<(String, PathBuf)>) -> Result<(), String> {
        let rd = fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let mut v: Vec<PathBuf> = Vec::new();
        for e in rd {
            v.push(e.map_err(|e| format!("{}: {e}", dir.display()))?.path());
        }
        v.sort();
        for p in v {
            if is_dir(&p)? {
                walk(&p, root, out)?;
            } else if p.extension().is_some_and(|e| e == "lean") {
                let rel = p.strip_prefix(root).map_err(|e| format!("{}: {e}", p.display()))?.with_extension("");
                out.push((dotted(&rel, &p)?, p));
            }
        }
        Ok(())
    }
    // The root module `OscInt` only imports; checking it re-checks every submodule in one process, which exceeded
    // 13 GB at 21 modules (OOM-killed, lessons 14). Each submodule is checked on its own instead.
    let mut out = Vec::new();
    for lib in LIBS {
        walk(&root.join(lib), root, &mut out)?;
    }
    if out.is_empty() {
        return Err("no module found under OscInt/ and Blueprint/".into());
    }
    let mut seen = std::collections::HashSet::new();
    if let Some((d, _)) = out.iter().find(|(m, _)| !seen.insert(m.as_str())) {
        return Err(format!("module {d} found twice"));
    }
    Ok(out)
}

/// The module names of `sources`, in its order.
pub fn modules(root: &Path) -> Result<Vec<String>, String> {
    Ok(sources(root)?.into_iter().map(|(m, _)| m).collect())
}

/// `Path::is_dir` (symlinks followed) with its error reported: false for a dangling symlink, an error for any other
/// failure to determine the type (a symlink loop, an I/O error).
pub fn is_dir(p: &Path) -> Result<bool, String> {
    match fs::metadata(p) {
        Ok(m) => Ok(m.is_dir()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("{}: cannot be inspected: {e}", p.display())),
    }
}

/// Every `.olean` under `dir`, recursively; errors as in `sources`.
pub fn oleans(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let rd = fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for e in rd {
        let p = e.map_err(|e| format!("{}: {e}", dir.display()))?.path();
        if is_dir(&p)? {
            oleans(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "olean") {
            out.push(p);
        }
    }
    Ok(())
}

/// The module an `.olean` under `lib` (`.lake/build/lib/lean`) is the product of.
pub fn olean_module(lib: &Path, olean: &Path) -> Result<String, String> {
    let rel = olean.strip_prefix(lib).map_err(|e| format!("{}: {e}", olean.display()))?.with_extension("");
    dotted(&rel, olean)
}

/// The one definition of the relation between the source inventory `mods` and the modules `built` that have an
/// `.olean`: (stale, unbuilt) = (built without a source, in the order of `built`; sources not built, in the order of
/// `mods`).
pub fn relation(mods: &[String], built: &[String]) -> (Vec<String>, Vec<String>) {
    let have: std::collections::HashSet<&str> = built.iter().map(String::as_str).collect();
    let stale = built.iter().filter(|m| !mods.contains(m)).cloned().collect();
    let unbuilt = mods.iter().filter(|m| !have.contains(m.as_str())).cloned().collect();
    (stale, unbuilt)
}

/// Modules with an `.olean` but no source (stale: leanchecker would check them) and modules with a source but no
/// `.olean` (not built). `lib` is `.lake/build/lib/lean`.
pub fn stale_and_unbuilt(lib: &Path, mods: &[String]) -> Result<(Vec<String>, Vec<String>), String> {
    let mut found = Vec::new();
    for l in LIBS {
        oleans(&lib.join(l), &mut found)?;
    }
    let mut built = Vec::new();
    for o in &found {
        built.push(olean_module(lib, o)?);
    }
    Ok(relation(mods, &built))
}

// ------------------------------------------------------------------ part 2: the read-only preflight

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Prebuild,
    Prebuilt,
    Postbuild,
}

impl Mode {
    pub fn parse(s: &str) -> Option<Mode> {
        match s {
            "prebuild" => Some(Mode::Prebuild),
            "prebuilt" => Some(Mode::Prebuilt),
            "postbuild" => Some(Mode::Postbuild),
            _ => None,
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Mode::Prebuild => "prebuild",
            Mode::Prebuilt => "prebuilt",
            Mode::Postbuild => "postbuild",
        }
    }
    pub fn describe(self) -> &'static str {
        match self {
            Mode::Prebuild => "before a build: missing outputs are allowed, orphaned outputs fail",
            Mode::Prebuilt => "a declared prebuilt environment: orphaned and missing outputs both fail",
            Mode::Postbuild => "after the build: orphaned and missing outputs both fail",
        }
    }
    /// Whether a missing output fails.
    pub fn complete(self) -> bool {
        self != Mode::Prebuild
    }
}

/// What `preflight` found. Every list holds paths relative to ROOT with `/` separators, sorted bytewise.
#[derive(Debug)]
pub struct Report {
    pub mode: Mode,
    /// Source modules under `OscInt/` and `Blueprint/` (0 when the core relation was not evaluated).
    pub modules: usize,
    /// `.olean` files under the `OscInt/` and `Blueprint/` subtrees of `LIB_DIR`.
    pub oleans: usize,
    pub core_evaluated: bool,
    pub orphan_olean: Vec<String>,
    /// The source files that have no `.olean`.
    pub missing_olean: Vec<String>,
    pub orphan_companion: Vec<String>,
    pub missing_root: Vec<String>,
    /// "path: reason".
    pub unsafe_paths: Vec<String>,
    pub errors: Vec<String>,
    /// Suffixes outside `OBSERVED_SUFFIXES` with the number of covered product files that carry them.
    pub unobserved_suffixes: BTreeMap<String, usize>,
    /// Top-level entries of the product directories that belong to none of the three libraries.
    pub not_covered: Vec<String>,
    /// What was accepted and should be seen: a symbolic link at `.lake` or `.lake/build`.
    pub notes: Vec<String>,
}

impl Report {
    pub fn pass(&self) -> bool {
        self.core_evaluated
            && self.errors.is_empty()
            && self.unsafe_paths.is_empty()
            && self.orphan_olean.is_empty()
            && self.orphan_companion.is_empty()
            && (!self.mode.complete() || (self.missing_olean.is_empty() && self.missing_root.is_empty()))
    }

    /// The last line of the output: verdict, mode and every count, as `key=value` words. It does not contain the
    /// text "RESULT PASS", which is the last line of `verify_all` and of the replay summary.
    pub fn verdict_line(&self) -> String {
        format!(
            "INVENTORY {} mode={} modules={} oleans={} orphan-olean={} missing-olean={} orphan-companion={} missing-root={} unsafe={} error={} core={}",
            if self.pass() { "PASS" } else { "FAIL" },
            self.mode.name(),
            self.modules,
            self.oleans,
            self.orphan_olean.len(),
            self.missing_olean.len(),
            self.orphan_companion.len(),
            self.missing_root.len(),
            self.unsafe_paths.len(),
            self.errors.len(),
            if self.core_evaluated { "evaluated" } else { "not-evaluated" },
        )
    }

    /// The orphaned files, sorted bytewise: what a reconciliation moves out of the build directory.
    pub fn orphans(&self) -> Vec<String> {
        let mut v: Vec<String> = self.orphan_olean.iter().chain(&self.orphan_companion).cloned().collect();
        v.sort();
        v
    }

    /// The whole report, one line per finding, the verdict line last.
    pub fn lines(&self) -> Vec<String> {
        let mut out = vec![format!("inventory: mode {} ({})", self.mode.name(), self.mode.describe())];
        if self.core_evaluated {
            out.push(format!(
                "inventory: {} source module(s) under OscInt/ and Blueprint/; {} .olean file(s) under {LIB_DIR}/{{OscInt,Blueprint}}/",
                self.modules, self.oleans
            ));
        } else {
            out.push("inventory: the core relation (sources against .olean files) was NOT evaluated: unsafe paths or errors come first".into());
        }
        out.extend(self.unsafe_paths.iter().map(|p| format!("unsafe {p}")));
        out.extend(self.errors.iter().map(|p| format!("error {p}")));
        out.extend(self.orphan_olean.iter().map(|p| format!("orphan-olean {p}")));
        out.extend(self.orphan_companion.iter().map(|p| format!("orphan-companion {p}")));
        if self.mode.complete() {
            out.extend(self.missing_olean.iter().map(|p| format!("missing-olean {p}")));
            out.extend(self.missing_root.iter().map(|p| format!("missing-root {p}")));
        } else if self.core_evaluated && (!self.missing_olean.is_empty() || !self.missing_root.is_empty()) {
            out.push(format!(
                "inventory: {} source(s) without an .olean and {} root .olean(s) not built yet: allowed in mode prebuild, not listed",
                self.missing_olean.len(),
                self.missing_root.len()
            ));
        }
        out.extend(self.notes.iter().map(|n| format!("inventory: note: {n}")));
        if !self.unobserved_suffixes.is_empty() {
            let s: Vec<String> = self.unobserved_suffixes.iter().map(|(k, n)| format!("{k:?} x{n}")).collect();
            out.push(format!(
                "inventory: note: product files with a suffix outside the observed set (same orphan rule applied; not a failure): {}",
                s.join(", ")
            ));
        }
        if !self.not_covered.is_empty() {
            out.push(format!("inventory: note: not covered (no library of this project): {}", self.not_covered.join(", ")));
        }
        let orphans = self.orphans();
        if !orphans.is_empty() {
            out.push(format!(
                "inventory: nothing was changed. To reconcile, move exactly these {} file(s) out of the build directory (kept, not deleted); from ROOT, with the variable DEST set to a new, empty directory outside the checkout (unset or empty, the commands stop):",
                orphans.len()
            ));
            let mut by_dir: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
            for p in &orphans {
                let (d, _) = p.rsplit_once('/').unwrap_or((".", p));
                by_dir.entry(d).or_default().push(p);
            }
            for (d, files) in by_dir {
                let q: Vec<String> = files.iter().map(|f| quote(f)).collect();
                out.push(format!("  mkdir -p \"{DEST}\"/{} && mv -n -- {} \"{DEST}\"/{}/", quote(d), q.join(" "), quote(d)));
            }
        }
        out.push(self.verdict_line());
        out
    }
}

/// How the printed commands name the destination: unset or empty, the shell stops instead of moving files to `/`.
const DEST: &str = "${DEST:?set DEST to a new, empty directory outside the checkout}";
const BUILD: &str = ".lake/build";

/// `s` as one word of POSIX shell text.
fn quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', "'\\''"))
}

enum Kind {
    Absent,
    Dir,
    File,
    Symlink,
    Other,
}

fn kind(p: &Path) -> Result<Kind, String> {
    match fs::symlink_metadata(p) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Kind::Absent),
        Err(e) => Err(format!("cannot be inspected: {e}")),
        Ok(m) if m.file_type().is_symlink() => Ok(Kind::Symlink),
        Ok(m) if m.is_dir() => Ok(Kind::Dir),
        Ok(m) if m.is_file() => Ok(Kind::File),
        Ok(_) => Ok(Kind::Other),
    }
}

struct Scan<'a> {
    root: &'a Path,
    /// Where `.lake/build` really is, once `resolve_build` has found it (through a link at `.lake` or `.lake/build`
    /// or not); `None`: there is no build directory.
    build: Option<PathBuf>,
    unsafe_paths: Vec<String>,
    errors: Vec<String>,
    notes: Vec<String>,
}

impl Scan<'_> {
    /// The directory at `p`, reported as `logical`: `p` itself, the target of a symbolic link at `p` (resolved once,
    /// with a note), or `None` when there is none (absent; a dangling link before a build; or a recorded error).
    fn link_or_dir(&mut self, p: PathBuf, logical: &str, mode: Mode) -> Option<PathBuf> {
        match kind(&p) {
            Ok(Kind::Dir) => Some(p),
            Ok(Kind::Absent) => None,
            Ok(Kind::Symlink) => match fs::canonicalize(&p) {
                Ok(t) if t.is_dir() => {
                    self.notes.push(format!("{logical} is a symbolic link to the directory {t:?} (accepted at .lake and .lake/build only; the target is scanned with the same link-free rules)"));
                    Some(t)
                }
                Ok(t) => {
                    self.errors.push(format!("{logical}: symbolic link to {t:?}, which is not a directory"));
                    None
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound && !mode.complete() => {
                    self.notes.push(format!("{logical} is a dangling symbolic link: read as no build directory (mode prebuild)"));
                    None
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    self.errors.push(format!("{logical}: dangling symbolic link (no build directory behind it)"));
                    None
                }
                Err(e) => {
                    self.errors.push(format!("{logical}: symbolic link that cannot be resolved: {e}"));
                    None
                }
            },
            Ok(_) => {
                self.errors.push(format!("{logical}: not a directory"));
                None
            }
            Err(e) => {
                self.errors.push(format!("{logical}: {e}"));
                None
            }
        }
    }

    /// Finds `.lake/build` once, for every later product path.
    fn resolve_build(&mut self, mode: Mode) {
        self.build = self.link_or_dir(self.root.join(".lake"), ".lake", mode).and_then(|lake| self.link_or_dir(lake.join("build"), BUILD, mode));
    }

    /// The filesystem path of `rel` (relative to ROOT, `/`-separated): under the resolved build directory for a
    /// product path, under ROOT otherwise.
    fn phys(&self, rel: &str) -> PathBuf {
        match (rel.strip_prefix(BUILD), &self.build) {
            (Some(rest), Some(b)) if rest.is_empty() || rest.starts_with('/') => b.join(rest.trim_start_matches('/')),
            _ => self.root.join(rel),
        }
    }

    /// Whether the directory `rel` (relative to ROOT, `/`-separated) exists, with every component a real directory:
    /// from ROOT down for a source path, from the resolved build directory down for a product path. A symbolic link
    /// or another non-directory on the way is recorded and reads as "not there".
    fn dir(&mut self, rel: &str) -> bool {
        let product = rel == BUILD || rel.starts_with(".lake/build/");
        if product && self.build.is_none() {
            return false;
        }
        let mut at = String::new();
        for c in rel.split('/') {
            if !at.is_empty() {
                at.push('/');
            }
            at.push_str(c);
            if product && at.len() <= BUILD.len() {
                continue;
            }
            match kind(&self.phys(&at)) {
                Ok(Kind::Dir) => {}
                Ok(Kind::Absent) => return false,
                Ok(Kind::Symlink) => {
                    self.unsafe_paths.push(format!("{at}: symbolic link (not followed; the scan would leave ROOT)"));
                    return false;
                }
                Ok(_) => {
                    self.errors.push(format!("{at}: not a directory"));
                    return false;
                }
                Err(e) => {
                    self.errors.push(format!("{at}: {e}"));
                    return false;
                }
            }
        }
        true
    }

    /// The entries of the real directory `rel` as (name, kind), sorted by name; names that cannot be reported on
    /// one line are recorded as unsafe and left out, symbolic links and special files likewise (when `strict`).
    fn list(&mut self, rel: &str, strict: bool) -> Vec<(String, bool)> {
        let dir = self.phys(rel);
        let rd = match fs::read_dir(&dir) {
            Ok(rd) => rd,
            Err(e) => {
                self.errors.push(format!("{rel}: cannot be listed: {e}"));
                return Vec::new();
            }
        };
        let mut out = Vec::new();
        for e in rd {
            let name = match e {
                Ok(e) => e.file_name(),
                Err(e) => {
                    self.errors.push(format!("{rel}: unreadable directory entry: {e}"));
                    continue;
                }
            };
            let Some(name) = name.to_str().filter(|n| !n.chars().any(char::is_control)) else {
                self.unsafe_paths.push(format!("{rel}/{:?}: file name is not UTF-8 or holds a control character", name));
                continue;
            };
            let at = format!("{rel}/{name}");
            match kind(&dir.join(name)) {
                Ok(Kind::Dir) => out.push((name.to_string(), true)),
                Ok(Kind::File) => out.push((name.to_string(), false)),
                Ok(Kind::Symlink) if strict => self.unsafe_paths.push(format!("{at}: symbolic link (not followed)")),
                Ok(Kind::Other) if strict => self.unsafe_paths.push(format!("{at}: neither a directory nor a regular file")),
                Ok(Kind::Absent) => self.errors.push(format!("{at}: vanished during the scan")),
                Ok(_) => out.push((name.to_string(), false)),
                Err(e) => self.errors.push(format!("{at}: {e}")),
            }
        }
        out.sort();
        out
    }

    /// Every regular file under the real directory `rel`, recursively, as a path relative to ROOT. A directory whose
    /// name ends with `dir_suffix` (the name of a file the scan looks for) is recorded as unsafe and not entered; a
    /// directory with any other `.` in its name is recorded as unsafe and still listed, so that what it holds is
    /// reported too.
    fn files(&mut self, rel: &str, dir_suffix: &str, out: &mut Vec<String>) {
        for (name, is_dir) in self.list(rel, true) {
            let at = format!("{rel}/{name}");
            if !is_dir {
                out.push(at);
            } else if name.ends_with(dir_suffix) {
                self.unsafe_paths.push(format!("{at}: a directory where a regular {dir_suffix} file is expected"));
            } else {
                if name.contains('.') {
                    self.unsafe_paths.push(format!("{at}: a directory whose name contains '.' (two paths could name one module)"));
                }
                self.files(&at, dir_suffix, out);
            }
        }
    }
}

/// `path` relative to `root` with `/` separators (both come from the shared walk, which was given `root`).
fn relative(root: &Path, path: &Path) -> Result<String, String> {
    let rel = path.strip_prefix(root).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut parts = Vec::new();
    for c in rel.components() {
        parts.push(c.as_os_str().to_str().ok_or_else(|| format!("{}: file name is not UTF-8", path.display()))?);
    }
    Ok(parts.join("/"))
}

/// The read-only inventory check of ROOT in `mode` (module documentation: what is covered and what is not).
pub fn preflight(mode: Mode, root: &Path) -> Report {
    let mut scan = Scan { root, build: None, unsafe_paths: Vec::new(), errors: Vec::new(), notes: Vec::new() };
    let mut rep = Report {
        mode,
        modules: 0,
        oleans: 0,
        core_evaluated: false,
        orphan_olean: Vec::new(),
        missing_olean: Vec::new(),
        orphan_companion: Vec::new(),
        missing_root: Vec::new(),
        unsafe_paths: Vec::new(),
        errors: Vec::new(),
        unobserved_suffixes: BTreeMap::new(),
        not_covered: Vec::new(),
        notes: Vec::new(),
    };

    // 1. Sources, without following any link: the modules of the three libraries and the three root modules.
    let mut source_modules: BTreeSet<String> = BTreeSet::new();
    let mut strict_core_sources = 0usize;
    for lib in ALL_LIBS {
        let recorded = scan.errors.len() + scan.unsafe_paths.len();
        if !scan.dir(lib) {
            // absent (nothing recorded by `dir`): an error for a replayed library, no sources for `Challenge`
            if LIBS.contains(&lib) && scan.errors.len() + scan.unsafe_paths.len() == recorded {
                scan.errors.push(format!("{lib}: the source directory is missing"));
            }
            continue;
        }
        let mut files = Vec::new();
        scan.files(lib, ".lean", &mut files);
        for f in files {
            let Some(stem) = f.strip_suffix(".lean") else { continue };
            let name = stem.rsplit('/').next().unwrap_or(stem);
            if name.contains('.') || name.is_empty() {
                scan.unsafe_paths.push(format!("{f}: a source whose stem is empty or contains '.' (its module name would be ambiguous)"));
                continue;
            }
            if !source_modules.insert(stem.replace('/', ".")) {
                scan.errors.push(format!("{f}: duplicate module {}", stem.replace('/', ".")));
            }
            if LIBS.contains(&lib) {
                strict_core_sources += 1;
            }
        }
    }
    let mut root_sources: BTreeSet<&str> = BTreeSet::new();
    for lib in ALL_LIBS {
        let f = format!("{lib}.lean");
        match kind(&root.join(&f)) {
            Ok(Kind::File) => {
                root_sources.insert(lib);
            }
            Ok(Kind::Absent) => scan.errors.push(format!("{f}: the root module of library {lib} (lakefile.toml) is missing")),
            Ok(Kind::Symlink) => scan.unsafe_paths.push(format!("{f}: symbolic link (not followed)")),
            Ok(_) => scan.unsafe_paths.push(format!("{f}: not a regular file")),
            Err(e) => scan.errors.push(format!("{f}: {e}")),
        }
    }

    // 2. Products, without following any link. A file belongs to the module named by its directories and the part
    //    of its name before the first '.'; the core `.olean` files are only counted here (step 3 relates them).
    scan.resolve_build(mode);
    let mut strict_core_oleans = 0usize;
    let mut root_oleans: BTreeSet<&str> = BTreeSet::new();
    for base in [LIB_DIR, IR_DIR] {
        if !scan.dir(base) {
            continue;
        }
        for (name, is_dir) in scan.list(base, false) {
            let at = format!("{base}/{name}");
            let lib = ALL_LIBS.into_iter().find(|l| name == *l || name.strip_prefix(l).is_some_and(|r| r.starts_with('.')));
            let Some(lib) = lib else {
                rep.not_covered.push(at);
                continue;
            };
            // The entry carries a library's name: from here on everything must be a real directory or regular file.
            match kind(&scan.phys(&at)) {
                Ok(Kind::Dir) | Ok(Kind::File) => {}
                Ok(Kind::Symlink) => {
                    scan.unsafe_paths.push(format!("{at}: symbolic link (not followed)"));
                    continue;
                }
                Ok(_) => {
                    scan.unsafe_paths.push(format!("{at}: neither a directory nor a regular file"));
                    continue;
                }
                Err(e) => {
                    scan.errors.push(format!("{at}: {e}"));
                    continue;
                }
            }
            if name == lib {
                if !is_dir {
                    scan.unsafe_paths.push(format!("{at}: a regular file where the product directory of library {lib} is expected"));
                    continue;
                }
                let mut files = Vec::new();
                scan.files(&at, ".olean", &mut files);
                for f in files {
                    let rel = &f[base.len() + 1..];
                    let (dir, file) = rel.rsplit_once('/').unwrap_or(("", rel));
                    let (stem, suffix) = file.split_at(file.find('.').unwrap_or(file.len()));
                    if !OBSERVED_SUFFIXES.contains(&suffix) {
                        *rep.unobserved_suffixes.entry(suffix.to_string()).or_default() += 1;
                    }
                    if base == LIB_DIR && LIBS.contains(&lib) && suffix == ".olean" {
                        strict_core_oleans += 1;
                    } else if !source_modules.contains(&format!("{dir}/{stem}").replace('/', ".")) {
                        rep.orphan_companion.push(f);
                    }
                }
            } else if is_dir {
                scan.unsafe_paths.push(format!("{at}: a directory where a product file of the root module {lib} is expected"));
            } else {
                let suffix = &name[lib.len()..];
                if !OBSERVED_SUFFIXES.contains(&suffix) {
                    *rep.unobserved_suffixes.entry(suffix.to_string()).or_default() += 1;
                }
                if base == LIB_DIR && suffix == ".olean" {
                    root_oleans.insert(lib);
                }
                if !root_sources.contains(lib) {
                    rep.orphan_companion.push(at);
                }
            }
        }
    }
    for lib in LIBS {
        if root_sources.contains(lib) && !root_oleans.contains(lib) {
            rep.missing_root.push(format!("{LIB_DIR}/{lib}.olean"));
        }
    }

    // 3. The core relation, by the functions the replay uses, only on a tree with no link and no error in it.
    if scan.errors.is_empty() && scan.unsafe_paths.is_empty() {
        if let Err(e) = core(root, &mut scan, &mut rep, strict_core_sources, strict_core_oleans) {
            scan.errors.push(e);
        }
    }
    rep.core_evaluated = scan.errors.is_empty() && scan.unsafe_paths.is_empty();
    rep.unsafe_paths = scan.unsafe_paths;
    rep.errors = scan.errors;
    rep.notes = scan.notes;
    for v in [&mut rep.orphan_olean, &mut rep.missing_olean, &mut rep.orphan_companion, &mut rep.missing_root, &mut rep.unsafe_paths, &mut rep.errors, &mut rep.not_covered] {
        v.sort();
        v.dedup();
    }
    rep
}

/// The files of the modules `names` (an output of `relation`), from the enumeration `table` of (module, file), in
/// the order of `table`. A name with no file in the table is an error, never a shorter list.
fn files_of(names: &[String], table: &[(String, String)]) -> Result<Vec<String>, String> {
    if let Some(n) = names.iter().find(|n| !table.iter().any(|(m, _)| m == *n)) {
        return Err(format!("module {n} of the relation has no file in the enumeration"));
    }
    Ok(table.iter().filter(|(m, _)| names.contains(m)).map(|(_, f)| f.clone()).collect())
}

fn core(root: &Path, scan: &mut Scan, rep: &mut Report, strict_sources: usize, strict_oleans: usize) -> Result<(), String> {
    let srcs = sources(root)?;
    let lib = root.join(LIB_DIR);
    let mut found = Vec::new();
    for l in LIBS {
        // An absent product directory holds no `.olean`: every module of the library is then missing, which the mode
        // judges. (`stale_and_unbuilt`, after the build, reports the absent directory as an error instead.)
        if scan.dir(&format!("{LIB_DIR}/{l}")) {
            oleans(&lib.join(l), &mut found)?;
        }
    }
    let mods: Vec<String> = srcs.iter().map(|(m, _)| m.clone()).collect();
    let mut built = Vec::new();
    for o in &found {
        built.push(olean_module(&lib, o)?);
    }
    if mods.len() != strict_sources || found.len() != strict_oleans {
        return Err(format!(
            "the two enumerations disagree: {} sources and {} .olean files by the replay's walk, {strict_sources} and {strict_oleans} by the link-free walk",
            mods.len(),
            found.len()
        ));
    }
    let (stale, unbuilt) = relation(&mods, &built);
    let mut olean_files = Vec::new();
    for (m, o) in built.iter().zip(&found) {
        olean_files.push((m.clone(), relative(root, o)?));
    }
    let mut source_files = Vec::new();
    for (m, p) in &srcs {
        source_files.push((m.clone(), relative(root, p)?));
    }
    rep.orphan_olean = files_of(&stale, &olean_files)?;
    rep.missing_olean = files_of(&unbuilt, &source_files)?;
    rep.modules = mods.len();
    rep.oleans = found.len();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    const LIB_SUFFIXES: [&str; 5] = [".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"];
    const IR_SUFFIXES: [&str; 3] = [".c", ".c.hash", ".setup.json"];
    const CONE: [&str; 2] = ["OscInt/Statements/FiniteRangeCone", "OscInt/Front/FiniteRangeConeSanity"];

    fn touch(p: &Path) {
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, "").unwrap();
    }
    /// A scratch checkout: the three root modules and five modules, two of them nested; nothing built.
    fn checkout(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("oscint-inventory-test-{tag}-{}", std::process::id()));
        if fs::symlink_metadata(&d).is_ok() {
            let _ = Command::new("chmod").args(["-R", "u+rwx"]).arg(&d).status();
            fs::remove_dir_all(&d).unwrap();
        }
        for f in ["OscInt.lean", "Blueprint.lean", "Challenge.lean", "OscInt/A.lean", "OscInt/Sub/C.lean", "OscInt/Sub/Deep/D.lean", "OscInt/notes.txt", "Blueprint/B.lean", "Challenge/X.lean"] {
            touch(&d.join(f));
        }
        d
    }
    /// The eight product files a build of this repository was seen to write for the module at `m` (`OscInt/A`).
    fn build(root: &Path, m: &str) {
        for s in LIB_SUFFIXES {
            touch(&root.join(LIB_DIR).join(format!("{m}{s}")));
        }
        for s in IR_SUFFIXES {
            touch(&root.join(IR_DIR).join(format!("{m}{s}")));
        }
    }
    fn unbuild(root: &Path, m: &str) {
        for s in LIB_SUFFIXES {
            fs::remove_file(root.join(LIB_DIR).join(format!("{m}{s}"))).unwrap();
        }
        for s in IR_SUFFIXES {
            fs::remove_file(root.join(IR_DIR).join(format!("{m}{s}"))).unwrap();
        }
    }
    const ALL: [&str; 9] = ["OscInt", "Blueprint", "Challenge", "OscInt/A", "OscInt/Sub/C", "OscInt/Sub/Deep/D", "Blueprint/B", "Challenge/X", "Challenge"];
    fn built(tag: &str) -> PathBuf {
        let d = checkout(tag);
        for m in ALL {
            build(&d, m);
        }
        d
    }
    fn all_modes(root: &Path) -> [Report; 3] {
        [Mode::Prebuild, Mode::Prebuilt, Mode::Postbuild].map(|m| preflight(m, root))
    }
    fn verdicts(root: &Path) -> [bool; 3] {
        all_modes(root).map(|r| r.pass())
    }
    fn done(d: PathBuf) {
        fs::remove_dir_all(d).unwrap();
    }
    /// Whether the tests run as uid 0, for which permissions do not deny access.
    fn is_root() -> bool {
        let s = fs::read_to_string("/proc/self/status").unwrap_or_default();
        s.lines().find_map(|l| l.strip_prefix("Uid:")).is_some_and(|l| l.split_whitespace().next() == Some("0"))
    }
    /// Every path under `root` with its type, size, permissions and modification time.
    fn snapshot(root: &Path) -> Vec<String> {
        fn walk(p: &Path, out: &mut Vec<String>) {
            let m = fs::symlink_metadata(p).unwrap();
            out.push(format!("{} {:?} {} {:?} {:?}", p.display(), m.file_type(), m.len(), m.permissions(), m.modified().unwrap()));
            if m.is_dir() {
                let mut v: Vec<PathBuf> = fs::read_dir(p).unwrap().map(|e| e.unwrap().path()).collect();
                v.sort();
                for c in v {
                    walk(&c, out);
                }
            }
        }
        let mut out = Vec::new();
        walk(root, &mut out);
        out
    }

    #[test]
    fn modes_parse_and_relation() {
        assert_eq!(Mode::parse("prebuild"), Some(Mode::Prebuild));
        assert_eq!(Mode::parse("prebuilt"), Some(Mode::Prebuilt));
        assert_eq!(Mode::parse("postbuild"), Some(Mode::Postbuild));
        for bad in ["", "Prebuild", "pre", "prebuild ", "post-build"] {
            assert_eq!(Mode::parse(bad), None, "{bad:?}");
        }
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        let (stale, unbuilt) = relation(&s(&["A", "B", "C"]), &s(&["Z", "B", "Y"]));
        assert_eq!((stale, unbuilt), (s(&["Z", "Y"]), s(&["A", "C"])));
        assert_eq!(quote("a b'c"), "'a b'\\''c'");
    }

    // A clean checkout that was never built is not rejected before a build; it is incomplete in the other modes.
    #[test]
    fn clean_unbuilt_checkout() {
        let d = checkout("clean");
        let missing = vec!["Blueprint/B.lean", "OscInt/A.lean", "OscInt/Sub/C.lean", "OscInt/Sub/Deep/D.lean"];
        let roots = vec![format!("{LIB_DIR}/Blueprint.olean"), format!("{LIB_DIR}/OscInt.olean")];
        // no .lake at all; .lake without build; an empty lib/lean; lib/lean with one library's directory only
        for extra in ["", ".lake", ".lake/build", LIB_DIR, ".lake/build/lib/lean/OscInt", IR_DIR] {
            fs::create_dir_all(d.join(extra)).unwrap();
            let [pre, prebuilt, post] = all_modes(&d);
            assert!(pre.pass(), "{extra}: {:?}", pre.lines());
            assert_eq!(pre.verdict_line(), "INVENTORY PASS mode=prebuild modules=4 oleans=0 orphan-olean=0 missing-olean=4 orphan-companion=0 missing-root=2 unsafe=0 error=0 core=evaluated");
            assert!(!pre.lines().iter().any(|l| l.starts_with("missing-")), "allowed, so not listed");
            for r in [prebuilt, post] {
                assert!(!r.pass(), "{extra}");
                assert_eq!(r.missing_olean, missing);
                assert_eq!(r.missing_root, roots);
                assert!(r.orphan_olean.is_empty() && r.orphan_companion.is_empty() && r.errors.is_empty() && r.unsafe_paths.is_empty());
                assert!(r.lines().contains(&"missing-olean OscInt/Sub/Deep/D.lean".to_string()));
                assert!(r.verdict_line().starts_with(&format!("INVENTORY FAIL mode={} modules=4 oleans=0 orphan-olean=0 missing-olean=4 ", r.mode.name())));
            }
        }
        done(d);
    }

    #[test]
    fn fully_built_tree_passes_in_every_mode() {
        let d = built("built");
        for r in all_modes(&d) {
            assert!(r.pass(), "{:?}", r.lines());
            assert_eq!((r.modules, r.oleans), (4, 4));
            assert!(r.unobserved_suffixes.is_empty() && r.not_covered.is_empty());
            assert_eq!(r.lines().len(), 3, "{:?}", r.lines());
        }
        // products of something that is no library of this project are named, not judged
        touch(&d.join(LIB_DIR).join("CommitEnv.olean"));
        fs::create_dir_all(d.join(IR_DIR).join("Other")).unwrap();
        // a companion with a suffix that was not observed: same orphan rule, a note, no failure
        touch(&d.join(LIB_DIR).join("OscInt/A.olean.server"));
        for r in all_modes(&d) {
            assert!(r.pass(), "{:?}", r.lines());
            assert_eq!(r.not_covered, vec![format!("{IR_DIR}/Other"), format!("{LIB_DIR}/CommitEnv.olean")]);
            assert_eq!(r.unobserved_suffixes.get(".olean.server"), Some(&1));
        }
        done(d);
    }

    // An incremental build: some modules not built yet (and the root modules after them).
    #[test]
    fn incremental_build_with_missing_outputs() {
        let d = built("incremental");
        unbuild(&d, "OscInt/Sub/Deep/D");
        unbuild(&d, "Blueprint/B");
        unbuild(&d, "OscInt");
        let [pre, prebuilt, post] = all_modes(&d);
        assert!(pre.pass(), "{:?}", pre.lines());
        for r in [prebuilt, post] {
            assert!(!r.pass());
            assert_eq!(r.missing_olean, vec!["Blueprint/B.lean", "OscInt/Sub/Deep/D.lean"]);
            assert_eq!(r.missing_root, vec![format!("{LIB_DIR}/OscInt.olean")]);
            assert!(r.orphans().is_empty());
        }
        // only the .olean is missing, its companions are there: still missing (the companions have a source)
        let e = built("incremental-olean");
        fs::remove_file(e.join(LIB_DIR).join("OscInt/A.olean")).unwrap();
        assert_eq!(verdicts(&e), [true, false, false]);
        assert_eq!(preflight(Mode::Postbuild, &e).missing_olean, vec!["OscInt/A.lean"]);
        done(d);
        done(e);
    }

    // The failure of 4495da7 (docs/replay/2026-12-01-session20-4495da7-verify-all-fail-closed.txt): two modules were
    // built, then their sources left the tree and their 16 build products stayed.
    #[test]
    fn removed_modules_of_4495da7_are_caught_in_every_mode() {
        let d = built("cone");
        for m in CONE {
            touch(&d.join(format!("{m}.lean")));
            build(&d, m);
        }
        assert_eq!(verdicts(&d), [true, true, true]);
        for m in CONE {
            fs::remove_file(d.join(format!("{m}.lean"))).unwrap();
        }
        let before = snapshot(&d);
        for r in all_modes(&d) {
            assert!(!r.pass());
            assert_eq!(r.orphan_olean, vec![format!("{LIB_DIR}/OscInt/Front/FiniteRangeConeSanity.olean"), format!("{LIB_DIR}/OscInt/Statements/FiniteRangeCone.olean")]);
            assert_eq!(r.orphan_companion.len(), 14);
            assert_eq!(r.orphans().len(), 16);
            assert!(r.missing_olean.is_empty() && r.missing_root.is_empty() && r.errors.is_empty() && r.unsafe_paths.is_empty());
            assert_eq!(
                r.verdict_line(),
                format!("INVENTORY FAIL mode={} modules=4 oleans=6 orphan-olean=2 missing-olean=0 orphan-companion=14 missing-root=0 unsafe=0 error=0 core=evaluated", r.mode.name())
            );
            // the shared relation says the same, in the replay's words
            let (stale, unbuilt) = stale_and_unbuilt(&d.join(LIB_DIR), &modules(&d).unwrap()).unwrap();
            let mut stale = stale;
            stale.sort();
            assert_eq!(stale, vec!["OscInt.Front.FiniteRangeConeSanity", "OscInt.Statements.FiniteRangeCone"]);
            assert!(unbuilt.is_empty());
            let lines = r.lines();
            let mut sorted = r.orphan_companion.clone();
            sorted.sort();
            assert_eq!(sorted, r.orphan_companion, "bytewise order");
            assert!(lines.contains(&format!("orphan-companion {IR_DIR}/OscInt/Statements/FiniteRangeCone.setup.json")));
            assert!(lines.iter().any(|l| l.contains("nothing was changed") && l.contains("16 file(s)")));
        }
        assert_eq!(before, snapshot(&d), "the preflight wrote nothing");
        // The printed suggestion, run as it stands with DEST set, reconciles the tree and keeps the files.
        let dest = d.with_extension("moved");
        let _ = fs::remove_dir_all(&dest);
        let script: Vec<String> = preflight(Mode::Prebuild, &d).lines().into_iter().filter(|l| l.starts_with("  mkdir -p ")).collect();
        assert_eq!(script.len(), 4, "one line per directory: {script:?}");
        // pasted without DEST (unset, or empty) the commands stop and move nothing
        for empty in [None, Some("")] {
            let mut c = Command::new("sh");
            c.arg("-euc").arg(script.join("\n")).env_remove("DEST").current_dir(&d).stderr(std::process::Stdio::null());
            if let Some(v) = empty {
                c.env("DEST", v);
            }
            assert!(!c.status().unwrap().success());
            assert_eq!(before, snapshot(&d), "nothing moved without DEST");
        }
        let st = Command::new("sh").arg("-euc").arg(script.join("\n")).env("DEST", &dest).current_dir(&d).status().unwrap();
        assert!(st.success());
        assert_eq!(verdicts(&d), [true, true, true]);
        assert!(dest.join(LIB_DIR).join("OscInt/Statements/FiniteRangeCone.olean").is_file());
        assert_eq!(snapshot(&dest).iter().filter(|l| l.contains("is_file: true")).count(), 16);
        done(dest);
        done(d);
    }

    // A renamed module and a module moved to another directory: the old products are orphans, the new source is
    // missing its output. Before a build only the orphans count, and they fail.
    #[test]
    fn renamed_and_moved_modules() {
        let d = built("renamed");
        fs::rename(d.join("OscInt/A.lean"), d.join("OscInt/A2.lean")).unwrap();
        fs::rename(d.join("OscInt/Sub/Deep/D.lean"), d.join("OscInt/Sub/D.lean")).unwrap();
        for r in all_modes(&d) {
            assert!(!r.pass());
            assert_eq!(r.orphan_olean, vec![format!("{LIB_DIR}/OscInt/A.olean"), format!("{LIB_DIR}/OscInt/Sub/Deep/D.olean")]);
            assert_eq!(r.orphan_companion.len(), 14);
            assert_eq!(r.missing_olean, vec!["OscInt/A2.lean", "OscInt/Sub/D.lean"]);
            let listed = r.lines().iter().filter(|l| l.starts_with("missing-olean ")).count();
            assert_eq!(listed, if r.mode.complete() { 2 } else { 0 });
        }
        done(d);
    }

    // Orphans outside the core relation are counted on their own and cannot hide in it, nor it in them.
    #[test]
    fn companion_and_root_orphans_are_separate_categories() {
        let d = built("companion");
        // a lone companion of a removed module, with a suffix nobody observed, and a quote and a space in its name
        touch(&d.join(IR_DIR).join("OscInt/Gone it's.c.o.export"));
        // a module of the Challenge library whose source is gone
        build(&d, "Challenge/Old");
        let r = preflight(Mode::Prebuild, &d);
        assert!(!r.pass() && r.orphan_olean.is_empty());
        assert_eq!(r.orphan_companion.len(), 9);
        assert!(r.orphan_companion.contains(&format!("{LIB_DIR}/Challenge/Old.olean")));
        assert!(r.lines().iter().any(|l| l.contains(r#"mv -n -- '.lake/build/ir/OscInt/Gone it'\''s.c.o.export' "${DEST:?set DEST to a new, empty directory outside the checkout}"/'.lake/build/ir/OscInt'/"#)), "{:?}", r.lines());
        assert_eq!(r.unobserved_suffixes.get(".c.o.export"), Some(&1));
        done(d);
        // a root module's source is gone: its root-level products are orphans, and the missing root is an error
        let e = built("root-orphan");
        fs::remove_file(e.join("Challenge.lean")).unwrap();
        let r = preflight(Mode::Prebuild, &e);
        assert!(!r.pass() && !r.core_evaluated);
        assert_eq!(r.orphan_companion.len(), 8);
        assert!(r.orphan_companion.contains(&format!("{LIB_DIR}/Challenge.olean")) && r.orphan_companion.contains(&format!("{IR_DIR}/Challenge.c")));
        assert!(r.errors[0].starts_with("Challenge.lean: the root module"));
        done(e);
    }

    // Filesystem errors fail closed in every mode. As uid 0 a directory without permissions is still readable, so the
    // permission case runs only for another user; the error path is always exercised by a file where a directory is
    // expected.
    #[test]
    fn inaccessible_paths_fail_closed() {
        for (tag, path, at) in [("src", "OscInt/Sub", "OscInt/Sub"), ("prod", ".lake/build/lib/lean/OscInt/Sub", ".lake/build/lib/lean/OscInt/Sub")] {
            let d = built(&format!("unreadable-{tag}"));
            if is_root() {
                eprintln!("inventory tests: uid 0, the chmod 000 case of {at} is not run (permissions do not deny root)");
            } else {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(d.join(path), fs::Permissions::from_mode(0o000)).unwrap();
                for r in all_modes(&d) {
                    assert!(!r.pass() && !r.core_evaluated);
                    assert!(r.errors.iter().any(|e| e.starts_with(&format!("{at}: cannot be listed"))), "{:?}", r.errors);
                }
                fs::set_permissions(d.join(path), fs::Permissions::from_mode(0o755)).unwrap();
            }
            done(d);
        }
        for (path, want) in [("Blueprint", "Blueprint: not a directory"), (".lake/build/lib/lean", ".lake/build/lib/lean: not a directory"), (".lake/build", ".lake/build: not a directory"), (".lake", ".lake: not a directory")] {
            let d = checkout("notdir");
            let _ = fs::remove_dir_all(d.join(path));
            touch(&d.join(path));
            for r in all_modes(&d) {
                assert!(!r.pass() && !r.core_evaluated, "{path}");
                assert!(r.errors.contains(&want.to_string()), "{path}: {:?}", r.errors);
                assert!(r.verdict_line().ends_with("core=not-evaluated"));
            }
            done(d);
        }
        // a missing source directory, and a ROOT that does not exist
        let d = checkout("nosrc");
        fs::remove_dir_all(d.join("Blueprint")).unwrap();
        assert!(preflight(Mode::Prebuild, &d).errors.contains(&"Blueprint: the source directory is missing".to_string()));
        let r = preflight(Mode::Prebuild, &d.join("nowhere"));
        assert!(!r.pass() && r.errors.len() == 5, "{:?}", r.errors);
        done(d);
    }

    // No symbolic link is followed or accepted: to a file, to a directory, dangling, in the sources, in the products,
    // on the way to them, or as a root module.
    #[test]
    fn symlinks_are_unsafe_everywhere() {
        use std::os::unix::fs::symlink;
        let cases: [(&str, &str, &str); 12] = [
            ("OscInt/L.lean", "A.lean", "OscInt/L.lean: symbolic link (not followed)"),
            ("OscInt/LinkDir", "Sub", "OscInt/LinkDir: symbolic link (not followed)"),
            ("OscInt/Sub/dangling", "nowhere", "OscInt/Sub/dangling: symbolic link (not followed)"),
            ("Challenge/L.lean", "X.lean", "Challenge/L.lean: symbolic link (not followed)"),
            (".lake/build/lib/lean/OscInt/L.olean", "A.olean", ".lake/build/lib/lean/OscInt/L.olean: symbolic link (not followed)"),
            (".lake/build/lib/lean/OscInt/LinkDir", "Sub", ".lake/build/lib/lean/OscInt/LinkDir: symbolic link (not followed)"),
            (".lake/build/lib/lean/Blueprint/dangling.olean", "nowhere", ".lake/build/lib/lean/Blueprint/dangling.olean: symbolic link (not followed)"),
            (".lake/build/ir/OscInt/Sub/L.c", "C.c", ".lake/build/ir/OscInt/Sub/L.c: symbolic link (not followed)"),
            (".lake/build/ir/Challenge/loop", "loop", ".lake/build/ir/Challenge/loop: symbolic link (not followed)"),
            (".lake/build/lib/lean/OscInt.olean.bak", "OscInt.olean", ".lake/build/lib/lean/OscInt.olean.bak: symbolic link (not followed)"),
            ("OscInt/loop", "loop", "OscInt/loop: symbolic link (not followed)"),
            (".lake/build/lib/lean/Blueprint/abs", "/", ".lake/build/lib/lean/Blueprint/abs: symbolic link (not followed)"),
        ];
        for (i, (link, target, want)) in cases.iter().enumerate() {
            let d = built(&format!("symlink-{i}"));
            symlink(target, d.join(link)).unwrap();
            for r in all_modes(&d) {
                assert!(!r.pass() && !r.core_evaluated, "{link}");
                assert_eq!(r.unsafe_paths, vec![want.to_string()], "{link}");
                assert!(r.lines().contains(&format!("unsafe {want}")));
            }
            done(d);
        }
        // a scanned directory, or a directory on the way to it, that is itself a link: the scan would leave ROOT
        for (i, dir) in ["OscInt", "Challenge", ".lake/build/lib", ".lake/build/lib/lean", ".lake/build/ir", ".lake/build/lib/lean/OscInt", ".lake/build/ir/Blueprint"].iter().enumerate() {
            let d = built(&format!("symlink-dir-{i}"));
            let elsewhere = d.with_extension(format!("elsewhere-{i}"));
            let _ = fs::remove_dir_all(&elsewhere);
            fs::rename(d.join(dir), &elsewhere).unwrap();
            symlink(&elsewhere, d.join(dir)).unwrap();
            for r in all_modes(&d) {
                assert!(!r.pass() && !r.core_evaluated, "{dir}");
                assert!(r.unsafe_paths.iter().any(|u| u.starts_with(&format!("{dir}: symbolic link (not followed"))), "{dir}: {:?}", r.unsafe_paths);
            }
            done(elsewhere);
            done(d);
        }
        // a root module that is a link
        let d = built("symlink-root");
        fs::remove_file(d.join("Blueprint.lean")).unwrap();
        symlink("OscInt.lean", d.join("Blueprint.lean")).unwrap();
        assert_eq!(preflight(Mode::Prebuild, &d).unsafe_paths, vec!["Blueprint.lean: symbolic link (not followed)"]);
        done(d);
    }

    #[test]
    fn names_that_cannot_be_reported_or_identified_fail_closed() {
        use std::os::unix::ffi::OsStrExt;
        let bad = std::ffi::OsStr::from_bytes(b"bad\xff.lean");
        let bad_olean = std::ffi::OsStr::from_bytes(b"bad\xff.olean");
        for (dir, name) in [("OscInt", bad), ("Challenge", bad), (".lake/build/lib/lean/OscInt/Sub", bad_olean), (".lake/build/ir/Blueprint", bad_olean), (".lake/build/lib/lean", bad_olean)] {
            let d = built("utf8");
            touch(&d.join(dir).join(name));
            for r in all_modes(&d) {
                assert!(!r.pass() && !r.core_evaluated);
                assert!(r.unsafe_paths.len() == 1 && r.unsafe_paths[0].starts_with(&format!("{dir}/")) && r.unsafe_paths[0].contains("not UTF-8"), "{:?}", r.unsafe_paths);
            }
            done(d);
        }
        // a control character would break the one-path-per-line report
        let d = built("newline");
        touch(&d.join(LIB_DIR).join("OscInt/x\ny.olean"));
        assert!(preflight(Mode::Prebuild, &d).unsafe_paths[0].contains("control character"));
        done(d);
        // two files that name one module: the shared inventory refuses the pair, the preflight the dotted stem
        let d = built("duplicate");
        touch(&d.join("OscInt/Sub.C.lean"));
        assert_eq!(modules(&d).unwrap_err(), "module OscInt.Sub.C found twice");
        for r in all_modes(&d) {
            assert!(!r.pass() && !r.core_evaluated);
            assert!(r.unsafe_paths[0].starts_with("OscInt/Sub.C.lean: a source whose stem"));
        }
        done(d);
        // an empty source inventory
        let d = checkout("empty");
        for f in ["OscInt/A.lean", "OscInt/Sub/C.lean", "OscInt/Sub/Deep/D.lean", "Blueprint/B.lean"] {
            fs::remove_file(d.join(f)).unwrap();
        }
        for r in all_modes(&d) {
            assert!(!r.pass() && !r.core_evaluated);
            assert_eq!(r.errors, vec!["no module found under OscInt/ and Blueprint/"]);
        }
        done(d);
    }

    // Worktrees share one Lake build directory through a symbolic link at `.lake` or at `.lake/build`, and the replay
    // accepts that: the link is resolved once and named in a note, and what is behind it is judged as before.
    #[test]
    fn a_link_at_lake_or_lake_build_is_resolved_once_and_scanned() {
        use std::os::unix::fs::symlink;
        for (i, link) in [".lake", ".lake/build"].iter().enumerate() {
            let d = built(&format!("shared-{i}"));
            let shared = d.with_extension(format!("shared-{i}"));
            let _ = fs::remove_dir_all(&shared);
            fs::rename(d.join(link), &shared).unwrap();
            symlink(&shared, d.join(link)).unwrap();
            let target = fs::canonicalize(&shared).unwrap();
            for r in all_modes(&d) {
                assert!(r.pass(), "{link}: {:?}", r.lines());
                assert_eq!((r.modules, r.oleans), (4, 4));
                assert_eq!(r.notes.len(), 1, "one note, once: {:?}", r.notes);
                assert!(r.notes[0].starts_with(&format!("{link} is a symbolic link to the directory {target:?} ")), "{:?}", r.notes);
                assert_eq!(r.lines().iter().filter(|l| l.contains("symbolic link")).count(), 1);
            }
            // an orphan behind the link still fails in every mode, with its path as seen from ROOT
            build(&d, "OscInt/Gone");
            let before = (snapshot(&d), snapshot(&shared));
            for r in all_modes(&d) {
                assert!(!r.pass());
                assert_eq!(r.orphan_olean, vec![format!("{LIB_DIR}/OscInt/Gone.olean")]);
                assert_eq!(r.orphan_companion.len(), 7);
            }
            assert_eq!(before, (snapshot(&d), snapshot(&shared)), "nothing written on either side of the link");
            unbuild(&d, "OscInt/Gone");
            // a link one level deeper, behind the accepted one, is still unsafe
            let lib = shared.join(if *link == ".lake" { "build/lib" } else { "lib" });
            let moved = d.with_extension(format!("shared-lib-{i}"));
            let _ = fs::remove_dir_all(&moved);
            fs::rename(&lib, &moved).unwrap();
            symlink(&moved, &lib).unwrap();
            for r in all_modes(&d) {
                assert!(!r.pass() && !r.core_evaluated);
                assert_eq!(r.unsafe_paths, vec![".lake/build/lib: symbolic link (not followed; the scan would leave ROOT)"]);
            }
            done(moved);
            done(shared);
            done(d);
        }
        // both at once: two notes
        let d = built("shared-both");
        let (lake, build_dir) = (d.with_extension("both-lake"), d.with_extension("both-build"));
        for x in [&lake, &build_dir] {
            let _ = fs::remove_dir_all(x);
        }
        fs::rename(d.join(".lake/build"), &build_dir).unwrap();
        fs::rename(d.join(".lake"), &lake).unwrap();
        symlink(&build_dir, lake.join("build")).unwrap();
        symlink(&lake, d.join(".lake")).unwrap();
        let r = preflight(Mode::Postbuild, &d);
        assert!(r.pass() && r.notes.len() == 2, "{:?}", r.lines());
        done(lake);
        done(build_dir);
        done(d);
        // a dangling link: no build directory before a build, an error where a complete build is declared
        for link in [".lake", ".lake/build"] {
            let d = checkout("shared-dangling");
            fs::create_dir_all(d.join(link).parent().unwrap()).unwrap();
            symlink(d.with_extension("nowhere"), d.join(link)).unwrap();
            let [pre, prebuilt, post] = all_modes(&d);
            assert!(pre.pass() && pre.missing_olean.len() == 4, "{:?}", pre.lines());
            assert_eq!(pre.notes, vec![format!("{link} is a dangling symbolic link: read as no build directory (mode prebuild)")]);
            for r in [prebuilt, post] {
                assert!(!r.pass() && !r.core_evaluated);
                assert_eq!(r.errors, vec![format!("{link}: dangling symbolic link (no build directory behind it)")]);
                assert!(!r.lines().iter().any(|l| l.contains("allowed in mode prebuild")));
            }
            done(d);
        }
        // a link to something that is not a directory, and a link that cannot be resolved (a loop)
        let d = checkout("shared-file");
        symlink("OscInt.lean", d.join(".lake")).unwrap();
        assert!(preflight(Mode::Prebuild, &d).errors[0].starts_with(".lake: symbolic link to "));
        fs::remove_file(d.join(".lake")).unwrap();
        symlink(".lake", d.join(".lake")).unwrap();
        let r = preflight(Mode::Prebuild, &d);
        assert!(!r.pass() && r.errors[0].starts_with(".lake: symbolic link that cannot be resolved"), "{:?}", r.errors);
        assert!(!r.lines().iter().any(|l| l.contains("allowed in mode prebuild")), "not evaluated, so nothing is called allowed");
        done(d);
    }

    // A directory whose name contains '.' would alias a module: the products of `Sub.Deep/D` read as those of
    // `Sub/Deep/D`. Unsafe in the sources and in the products; what the directory holds is still reported.
    #[test]
    fn dotted_directories_are_unsafe() {
        let d = built("dotted-product");
        unbuild(&d, "OscInt/Sub/Deep/D");
        build(&d, "OscInt/Sub.Deep/D");
        for r in all_modes(&d) {
            assert!(!r.pass() && !r.core_evaluated);
            assert_eq!(r.unsafe_paths, vec![format!("{IR_DIR}/OscInt/Sub.Deep: a directory whose name contains '.' (two paths could name one module)"), format!("{LIB_DIR}/OscInt/Sub.Deep: a directory whose name contains '.' (two paths could name one module)")]);
        }
        done(d);
        // in the sources, with a twin: the link-free scan names the directory and the duplicate module
        let d = built("dotted-source");
        touch(&d.join("OscInt/Sub.Deep/D.lean"));
        assert_eq!(modules(&d).unwrap_err(), "module OscInt.Sub.Deep.D found twice");
        for r in all_modes(&d) {
            assert!(!r.pass() && !r.core_evaluated);
            assert_eq!(r.unsafe_paths, vec!["OscInt/Sub.Deep: a directory whose name contains '.' (two paths could name one module)"]);
            assert_eq!(r.errors, vec!["OscInt/Sub.Deep/D.lean: duplicate module OscInt.Sub.Deep.D"]);
        }
        done(d);
        let d = built("dotted-challenge");
        touch(&d.join("Challenge/v1.2/Y.lean"));
        assert!(preflight(Mode::Prebuild, &d).unsafe_paths[0].starts_with("Challenge/v1.2: a directory whose name contains '.'"));
        done(d);
    }

    // Single causes, each alone in an otherwise complete tree, so that no other category carries the verdict.
    #[test]
    fn each_category_decides_alone() {
        // a lone orphaned .olean, with no companion
        let d = built("lone-orphan");
        touch(&d.join(LIB_DIR).join("OscInt/Gone.olean"));
        for r in all_modes(&d) {
            assert!(!r.pass());
            assert_eq!((r.orphan_olean.len(), r.orphan_companion.len(), r.missing_olean.len(), r.missing_root.len(), r.unsafe_paths.len(), r.errors.len()), (1, 0, 0, 0, 0, 0));
        }
        done(d);
        // a lone missing root .olean
        let d = built("lone-root");
        fs::remove_file(d.join(LIB_DIR).join("Blueprint.olean")).unwrap();
        let [pre, prebuilt, post] = all_modes(&d);
        assert!(pre.pass());
        for r in [prebuilt, post] {
            assert!(!r.pass());
            assert_eq!(r.missing_root, vec![format!("{LIB_DIR}/Blueprint.olean")]);
            assert_eq!((r.orphan_olean.len(), r.orphan_companion.len(), r.missing_olean.len(), r.unsafe_paths.len(), r.errors.len()), (0, 0, 0, 0, 0));
        }
        // a root .olean under ir/ is not the root .olean
        touch(&d.join(IR_DIR).join("Blueprint.olean"));
        assert_eq!(preflight(Mode::Postbuild, &d).missing_root, vec![format!("{LIB_DIR}/Blueprint.olean")]);
        done(d);
        // an .olean the replay's walk counts and the link-free walk does not: the enumerations disagree
        let d = built("disagree");
        touch(&d.join(LIB_DIR).join("OscInt/A.b.olean"));
        for r in all_modes(&d) {
            assert!(!r.pass() && !r.core_evaluated);
            assert_eq!(r.errors, vec!["the two enumerations disagree: 4 sources and 5 .olean files by the replay's walk, 4 and 4 by the link-free walk"]);
            assert!(r.orphan_olean.is_empty() && r.orphan_companion.is_empty(), "the error alone carries the verdict");
        }
        done(d);
        // a directory that cannot be listed, whoever runs the test: `list` on a path that is a regular file
        let d = checkout("unlistable");
        let mut scan = Scan { root: &d, build: None, unsafe_paths: Vec::new(), errors: Vec::new(), notes: Vec::new() };
        assert!(scan.list("OscInt/A.lean", true).is_empty());
        assert!(scan.errors.len() == 1 && scan.errors[0].starts_with("OscInt/A.lean: cannot be listed: "), "{:?}", scan.errors);
        done(d);
        // a module of the relation with no file in the enumeration is an error, not a shorter list
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        let table = vec![("A".to_string(), "a".to_string()), ("B".to_string(), "b".to_string()), ("C".to_string(), "c".to_string())];
        assert_eq!(files_of(&s(&["C", "A"]), &table), Ok(s(&["a", "c"])));
        assert_eq!(files_of(&s(&["A", "Z"]), &table), Err("module Z of the relation has no file in the enumeration".to_string()));
        // a stray file that no build wrote is reported, by the same rule
        let d = built("stray");
        touch(&d.join(LIB_DIR).join("OscInt/.DS_Store"));
        assert_eq!(preflight(Mode::Prebuild, &d).orphan_companion, vec![format!("{LIB_DIR}/OscInt/.DS_Store")]);
        done(d);
    }

    // A FIFO or a directory that carries the name of a source or of an `.olean` is not a product or a source.
    #[test]
    fn non_regular_files_fail_closed() {
        for (path, want) in [
            (".lake/build/lib/lean/OscInt/F.olean", "neither a directory nor a regular file"),
            (".lake/build/lib/lean/OscInt/A.olean", "neither a directory nor a regular file"),
            ("OscInt/F.lean", "neither a directory nor a regular file"),
            (".lake/build/ir/OscInt.c", "neither a directory nor a regular file"),
        ] {
            let d = built("fifo");
            let _ = fs::remove_file(d.join(path));
            assert!(Command::new("mkfifo").arg(d.join(path)).status().unwrap().success());
            for r in all_modes(&d) {
                assert!(!r.pass() && !r.core_evaluated);
                assert_eq!(r.unsafe_paths, vec![format!("{path}: {want}")]);
            }
            done(d);
        }
        for (path, want) in [
            (".lake/build/lib/lean/OscInt/X.olean", "a directory where a regular .olean file is expected"),
            (".lake/build/ir/Blueprint/X.olean", "a directory where a regular .olean file is expected"),
            ("OscInt/Sub/X.lean", "a directory where a regular .lean file is expected"),
            (".lake/build/lib/lean/Blueprint.olean", "a directory where a product file of the root module Blueprint is expected"),
        ] {
            let d = built("dir-named");
            let _ = fs::remove_file(d.join(path));
            fs::create_dir_all(d.join(path).join("inner")).unwrap();
            for r in all_modes(&d) {
                assert!(!r.pass() && !r.core_evaluated);
                assert_eq!(r.unsafe_paths, vec![format!("{path}: {want}")]);
            }
            done(d);
        }
        // a root module that is a directory; a product directory that is a regular file
        let d = built("root-dir");
        fs::remove_file(d.join("OscInt.lean")).unwrap();
        fs::create_dir(d.join("OscInt.lean")).unwrap();
        assert_eq!(preflight(Mode::Postbuild, &d).unsafe_paths, vec!["OscInt.lean: not a regular file"]);
        done(d);
        let d = built("lib-file");
        fs::remove_dir_all(d.join(IR_DIR).join("Challenge")).unwrap();
        touch(&d.join(IR_DIR).join("Challenge"));
        assert!(preflight(Mode::Prebuild, &d).unsafe_paths[0].contains("a regular file where the product directory of library Challenge is expected"));
        done(d);
    }

    // The preflight is read-only: type, size, permissions and modification time of every path are what they were,
    // on a passing tree and on trees that fail in each way.
    #[test]
    fn preflight_writes_nothing() {
        let clean = checkout("ro-clean");
        let good = built("ro-built");
        let orphan = built("ro-orphan");
        build(&orphan, "OscInt/Gone");
        fs::remove_file(orphan.join("Blueprint/B.lean")).unwrap();
        let unsafe_tree = built("ro-unsafe");
        std::os::unix::fs::symlink("A.lean", unsafe_tree.join("OscInt/L.lean")).unwrap();
        for d in [clean, good, orphan, unsafe_tree] {
            let before = snapshot(&d);
            for r in all_modes(&d) {
                let _ = r.lines();
            }
            assert_eq!(before, snapshot(&d));
            done(d);
        }
    }
}
