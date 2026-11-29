// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
//! `replay ROOT NAMES OUTDIR`: kernel replay of the built library. Run from the Lake project ROOT after
//! `lake build` and the axiom audit (NAMES = the audited theorem names). Steps, each recorded in
//! `OUTDIR/summary.txt` with its verdict line and duration:
//!   1. `leanchecker <Module>` for every module of the `OscInt` library;
//!   2. `leanexport OscInt -- <names>`; stderr must be empty, every name must be a theorem in the export, and
//!      the export may declare no axiom outside {propext, Classical.choice, Quot.sound};
//!   3. from that export: `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `nanoda_bin`
//!      (permitted-axiom list, hard error on others), `con-leche --verified`, `con-ron --verified`, and
//!      `lake check --from-export --paranoid` (sandboxed; the only route by which this toolchain's `lean4lean`
//!      reads an export).
//! A step passes only if it exits 0, prints its acceptance line, and prints no `PANIC`/`error`/`problem`
//! (a bundled checker has been seen to report a problem and exit 0). One phrase is exempt where it stands and
//! nowhere else: nanoda's success line "... with no typechecker errors". Until 2026-11-19 the presence of that
//! phrase anywhere in a step's output switched the scan off for the whole output (found by an external review of
//! batch PA). The acceptance line of con-leche and con-ron is matched with the checker's prefix, since "not
//! accepted" contains "accepted" (external review of batch KL). The raw output of every step is kept under
//! `OUTDIR/raw/`. Exit 1 on any failure.
//!
//! Step 1 runs up to `OSCINT_REPLAY_JOBS` `leanchecker` processes at a time (an integer from 1 to 16; unset means 1,
//! the sequential loop; any other value, including an empty one, exits 2 before anything runs; `make lean-replay
//! JOBS=N` sets it for that run, over a value inherited from the environment). With more than one, the workers only
//! run `lake`; the coordinator, after every worker has joined, writes the raw logs and the step lines in inventory
//! order with the same predicate and format as the sequential loop, and a result that is missing, duplicated or
//! foreign, or a worker that panicked or could not start, is a FAIL. Steps 2 and 3 stay sequential, after the pool.

use oscint_tools::export::{Export, Kind};
use oscint_tools::sys::{run, sha256_file};
use std::fs;
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

const PERMITTED: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// The module inventory of the `OscInt` and `Blueprint` libraries, sorted per directory. Fails closed: a missing
/// library directory, a directory or entry that cannot be read, a file name that is not UTF-8 and an empty inventory
/// are errors, never a shorter list (session 18, REP-A: the earlier version returned silently on a `read_dir` error and
/// dropped unreadable entries through `.flatten()`). An entry whose type cannot be determined (other than a dangling
/// symlink, which holds nothing) is an error too, not "not a directory" (session 19 audit: `is_dir()` hid the error).
fn modules(root: &Path) -> Result<Vec<String>, String> {
    fn walk(dir: &Path, root: &Path, out: &mut Vec<String>) -> Result<(), String> {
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
                let mut parts = Vec::new();
                for c in rel.components() {
                    parts.push(c.as_os_str().to_str().ok_or_else(|| format!("{}: file name is not UTF-8", p.display()))?.to_string());
                }
                out.push(parts.join("."));
            }
        }
        Ok(())
    }
    // The root module `OscInt` only imports; checking it re-checks every submodule in one process, which exceeded
    // 13 GB at 21 modules (OOM-killed, lessons 14). Each submodule is checked on its own instead.
    let mut out = Vec::new();
    walk(&root.join("OscInt"), root, &mut out)?;
    walk(&root.join("Blueprint"), root, &mut out)?;
    if out.is_empty() {
        return Err("no module found under OscInt/ and Blueprint/".into());
    }
    let mut seen = std::collections::HashSet::new();
    if let Some(d) = out.iter().find(|m| !seen.insert(m.as_str())) {
        return Err(format!("module {d} found twice"));
    }
    Ok(out)
}

/// `Path::is_dir` (symlinks followed) with its error reported: false for a dangling symlink, an error for any other
/// failure to determine the type (a symlink loop, an I/O error).
fn is_dir(p: &Path) -> Result<bool, String> {
    match fs::metadata(p) {
        Ok(m) => Ok(m.is_dir()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("{}: cannot be inspected: {e}", p.display())),
    }
}

/// Every `.olean` under `dir`, recursively; errors as in `modules`.
fn oleans(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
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

/// Modules with an `.olean` but no source (stale: leanchecker would check them) and modules with a source but no
/// `.olean` (not built). `lib` is `.lake/build/lib/lean`.
fn stale_and_unbuilt(lib: &Path, mods: &[String]) -> Result<(Vec<String>, Vec<String>), String> {
    let mut found = Vec::new();
    oleans(&lib.join("OscInt"), &mut found)?;
    oleans(&lib.join("Blueprint"), &mut found)?;
    let mut built = std::collections::HashSet::new();
    let mut stale = Vec::new();
    for o in found {
        let rel = o.strip_prefix(lib).map_err(|e| format!("{}: {e}", o.display()))?.with_extension("");
        let mut parts = Vec::new();
        for c in rel.components() {
            parts.push(c.as_os_str().to_str().ok_or_else(|| format!("{}: file name is not UTF-8", o.display()))?.to_string());
        }
        let m = parts.join(".");
        if !mods.contains(&m) {
            stale.push(m.clone());
        }
        built.insert(m);
    }
    let unbuilt = mods.iter().filter(|m| !built.contains(*m)).cloned().collect();
    Ok((stale, unbuilt))
}

pub const EXEMPT: &str = "no typechecker errors";

pub fn verdict(ok: bool, out: &str, accept: &str) -> Result<String, String> {
    let low = out.to_lowercase().replace(EXEMPT, "");
    for bad in ["panic", "error", "problem", "uncaught exception"] {
        if low.contains(bad) {
            return Err(format!("output mentions `{bad}`"));
        }
    }
    if !ok {
        return Err("non-zero exit".into());
    }
    out.lines().find(|l| l.contains(accept)).map(|l| l.trim().to_string()).ok_or_else(|| format!("no line containing `{accept}`"))
}

pub fn check_export(ex: &Export, names: &[String]) -> Result<String, String> {
    for n in names {
        let i = ex.by_name.get(n).ok_or_else(|| format!("{n} missing from export"))?;
        if !matches!(ex.decls[*i].kind, Kind::Thm) {
            return Err(format!("{n} is not a theorem in the export"));
        }
    }
    let axioms: Vec<String> =
        ex.decls.iter().filter(|d| matches!(d.kind, Kind::Axiom { .. })).map(|d| ex.name_str(d.name)).collect();
    if let Some(a) = axioms.iter().find(|a| !PERMITTED.contains(&a.as_str())) {
        return Err(format!("export declares non-permitted axiom {a}"));
    }
    Ok(format!("{} declarations, {} target theorem(s), axioms [{}]", ex.decls.len(), names.len(), axioms.join(", ")))
}

struct Log {
    lines: Vec<String>,
    failed: bool,
}

impl Log {
    fn step(&mut self, name: &str, f: impl FnOnce() -> Result<String, String>) {
        let t = Instant::now();
        let r = f();
        self.record(name, t.elapsed().as_secs_f64(), r);
    }
    fn record(&mut self, name: &str, secs: f64, r: Result<String, String>) {
        let line = match r {
            Ok(v) => format!("PASS  {name}  ({secs:.1}s)  {v}"),
            Err(e) => {
                self.failed = true;
                format!("FAIL  {name}  ({secs:.1}s)  {e}")
            }
        };
        println!("{line}");
        self.lines.push(line);
    }
}

fn lake(args: &[&str]) -> Result<(bool, String), String> {
    let (ok, o, e) = run(Command::new("lake").args(args))?;
    Ok((ok, format!("{o}{e}")))
}

/// Keeps a step's raw output (stdout then stderr) as `OUTDIR/raw/<step>.txt`.
fn keep(outdir: &Path, step: &str, ok: bool, text: &str) -> Result<(), String> {
    let name: String = step.chars().map(|c| if c.is_ascii_alphanumeric() || c == '.' || c == '-' { c } else { '_' }).collect();
    fs::write(outdir.join("raw").join(format!("{name}.txt")), format!("{text}\n[exit status success: {ok}]\n")).map_err(|e| e.to_string())
}

/// The verdict of step 1 on module `m` from its `lake env leanchecker m` result, after keeping its raw log. The
/// sequential loop and the coordinator of the pool both call it, so the predicate and the messages are one code.
fn module_result(out: &Path, m: &str, run: Result<(bool, String), String>) -> Result<String, String> {
    let (ok, o) = run?;
    keep(out, &format!("leanchecker {m}"), ok, &o)?;
    if !ok {
        return Err(format!("non-zero exit: {}", o.trim()));
    }
    verdict(ok, &format!("{o}\nexit 0"), "exit 0").map(|_| "accepted (exit 0, no error output)".into())
}

pub const MAX_JOBS: usize = 16;

/// The number of `leanchecker` processes of step 1 from the value of `OSCINT_REPLAY_JOBS`: 1 when unset; otherwise
/// decimal digits only, from 1 to `MAX_JOBS`. Anything else is an error, never clamped.
fn jobs(v: Option<&std::ffi::OsStr>) -> Result<usize, String> {
    let Some(v) = v else { return Ok(1) };
    let s = v.to_str().ok_or("OSCINT_REPLAY_JOBS is not UTF-8")?;
    match s.parse::<usize>() {
        Ok(n) if s.bytes().all(|b| b.is_ascii_digit()) && (1..=MAX_JOBS).contains(&n) => Ok(n),
        _ => Err(format!("OSCINT_REPLAY_JOBS={s:?}: must be an integer from 1 to {MAX_JOBS}")),
    }
}

type Run = Result<(bool, String), String>;
/// What one worker returns: (inventory index, module name, `lake` result, seconds).
type Done = (usize, String, Run, f64);

/// Runs `check` once per module on `jobs` scoped threads that take the next index from a shared counter; returns what
/// each worker returned, or why it has nothing (it panicked or could not start), after every worker has joined. The
/// workers only start child processes (of this process, in its process group), so a small explicit stack suffices.
fn pool(mods: &[String], jobs: usize, check: &(dyn Fn(&str) -> Run + Sync)) -> Vec<Result<Vec<Done>, String>> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut done = Vec::new();
        loop {
            let i = next.fetch_add(1, Ordering::SeqCst);
            let Some(m) = mods.get(i) else { return done };
            let t = Instant::now();
            let r = check(m);
            done.push((i, m.clone(), r, t.elapsed().as_secs_f64()));
        }
    };
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..jobs.min(mods.len()))
            .map(|_| std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, work))
            .collect();
        hs.into_iter()
            .map(|h| match h {
                Err(e) => Err(format!("a worker could not start: {e}")),
                Ok(h) => h.join().map_err(|p| {
                    let msg = p.downcast_ref::<&str>().map(|s| s.to_string()).or_else(|| p.downcast_ref::<String>().cloned());
                    format!("a worker panicked: {}", msg.unwrap_or_else(|| "(no message)".into()))
                }),
            })
            .collect()
    })
}

/// One slot per inventory index from the workers' returns, and every reason the pool as a whole failed: a worker
/// error, an index outside the inventory, a name that is not the inventory's at that index, a second result.
fn gather(mods: &[String], joined: Vec<Result<Vec<Done>, String>>) -> (Vec<Option<(Run, f64)>>, Vec<String>) {
    let mut slots: Vec<Option<(Run, f64)>> = (0..mods.len()).map(|_| None).collect();
    let mut errors = Vec::new();
    for w in joined {
        match w {
            Err(e) => errors.push(e),
            Ok(done) => {
                for (i, m, r, secs) in done {
                    match (mods.get(i), slots.get_mut(i)) {
                        (Some(want), Some(slot)) if *want == m => {
                            if slot.is_some() {
                                errors.push(format!("second result for module {m}"));
                            } else {
                                *slot = Some((r, secs));
                            }
                        }
                        _ => errors.push(format!("result for module {m} at index {i}, not in the inventory there")),
                    }
                }
            }
        }
    }
    (slots, errors)
}

/// Step 1 with `jobs` workers: the pool, then, after it has joined, the raw logs and step lines in inventory order.
fn replay_parallel(log: &mut Log, out: &Path, mods: &[String], jobs: usize, check: &(dyn Fn(&str) -> Run + Sync)) {
    let (slots, errors) = gather(mods, pool(mods, jobs, check));
    for (m, slot) in mods.iter().zip(slots) {
        let name = format!("leanchecker {m}");
        match slot {
            Some((r, secs)) => {
                let t = Instant::now();
                let v = module_result(out, m, r);
                log.record(&name, secs + t.elapsed().as_secs_f64(), v);
            }
            None => log.record(&name, 0.0, Err("no result from the worker pool".into())),
        }
    }
    if !errors.is_empty() {
        log.record("leanchecker worker pool", 0.0, Err(errors.join("; ")));
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 4 {
        eprintln!("usage: replay ROOT NAMES OUTDIR");
        std::process::exit(2);
    }
    let jobs = match jobs(std::env::var_os("OSCINT_REPLAY_JOBS").as_deref()) {
        Ok(n) => n,
        Err(e) => {
            eprintln!("replay: {e}");
            std::process::exit(2);
        }
    };
    let child = std::thread::Builder::new().stack_size(1 << 30).spawn(move || go(&a[1], &a[2], &a[3], jobs)).unwrap();
    std::process::exit(child.join().unwrap());
}

fn go(root: &str, names_path: &str, outdir: &str, jobs: usize) -> i32 {
    let root = Path::new(root);
    let out = Path::new(outdir);
    // Raw logs of an earlier run must not mix with this run's (REP-A): a removal that fails for any reason other
    // than an absent directory stops the replay.
    if let Err(e) = fs::remove_dir_all(out.join("raw")) {
        if e.kind() != std::io::ErrorKind::NotFound {
            eprintln!("replay: cannot clear {}: {e}", out.join("raw").display());
            return 1;
        }
    }
    fs::create_dir_all(out.join("raw")).expect("outdir");
    let (names, names_err): (Vec<String>, Option<String>) = match fs::read_to_string(names_path) {
        Ok(t) => (t.lines().filter(|l| !l.is_empty()).map(String::from).collect(), None),
        Err(e) => (Vec::new(), Some(e.to_string())),
    };
    let mut log = Log { lines: Vec::new(), failed: false };
    // The record's header (session 19 audit): the exit status of `lake` and `git` was ignored, so a failed `git`
    // gave an empty commit and an empty `status --porcelain`, i.e. a record that read as clean. A failed command is
    // now recorded as UNAVAILABLE and the record as not citable; a failed `lake env` leaves the binaries unhashed
    // instead of hashing `bin/<name>` relative to the current directory.
    let out_of = |cmd: &mut Command| match run(cmd) {
        Ok((true, o, _)) => Some(o.trim().to_string()),
        _ => None,
    };
    let sysroot = out_of(Command::new("lake").args(["env", "printenv", "LEAN_SYSROOT"])).filter(|s| !s.is_empty());
    let commit = out_of(Command::new("git").args(["rev-parse", "HEAD"]));
    let status = out_of(Command::new("git").args(["status", "--porcelain"]));
    let tree = out_of(Command::new("git").args(["rev-parse", "HEAD^{tree}"]));
    let note = match (&commit, &status, &tree) {
        (Some(_), Some(s), Some(_)) if s.is_empty() => "",
        (Some(_), Some(_), Some(_)) => " (working tree DIRTY: record not citable)",
        _ => " (git failed, commit or working tree state UNKNOWN: record not citable)",
    };
    let unavailable = || "UNAVAILABLE".to_string();
    let mut head = vec![
        format!("commit {}{note}", commit.clone().unwrap_or_else(unavailable)),
        format!("source tree {}", tree.clone().unwrap_or_else(unavailable)),
    ];
    for b in ["lean", "lake", "leanchecker", "leanchecker-paranoid", "leanexport", "nanoda_bin", "con-leche", "con-ron", "lean4lean"] {
        let h = match &sysroot {
            Some(r) => sha256_file(&Path::new(r).join("bin").join(b)).unwrap_or_else(|e| format!("UNAVAILABLE ({e})")),
            None => "UNAVAILABLE (`lake env printenv LEAN_SYSROOT` failed)".to_string(),
        };
        head.push(format!("sha256 {h} {b}"));
    }
    if names.is_empty() {
        let why = names_err.map(|e| format!("cannot be read: {e}")).unwrap_or_else(|| "is empty".into());
        log.step("audited names", || Err(format!("{names_path} {why}")));
    }
    // One inventory, taken once, for the stale-build check and the per-module replay (REP-A).
    let inventory = modules(root);
    log.step("no stale build products", || {
        let mods = inventory.as_ref().map_err(|e| format!("module inventory failed: {e}"))?;
        let (stale, unbuilt) = stale_and_unbuilt(&root.join(".lake/build/lib/lean"), mods)?;
        if !stale.is_empty() {
            return Err(format!("oleans without sources (leanchecker would check them): {}", stale.join(", ")));
        }
        if !unbuilt.is_empty() {
            return Err(format!("sources without oleans (not built): {}", unbuilt.join(", ")));
        }
        Ok(format!("{} module(s)", mods.len()))
    });
    let mods = inventory.as_deref().unwrap_or_default();
    if jobs == 1 {
        for m in mods {
            log.step(&format!("leanchecker {m}"), || module_result(out, m, lake(&["env", "leanchecker", m.as_str()])));
        }
    } else {
        println!("replay: step 1 with up to {jobs} leanchecker processes at a time (OSCINT_REPLAY_JOBS)");
        replay_parallel(&mut log, out, mods, jobs, &|m| lake(&["env", "leanchecker", m]));
    }
    let export = out.join("export.ndjson");
    log.step("leanexport", || {
        let mut args = vec!["env", "leanexport", "OscInt", "--"];
        args.extend(names.iter().map(String::as_str));
        let res = Command::new("lake").args(&args).output().map_err(|e| e.to_string())?;
        fs::write(&export, &res.stdout).map_err(|e| e.to_string())?;
        keep(out, "leanexport stderr", res.status.success(), &String::from_utf8_lossy(&res.stderr))?;
        if !res.status.success() || !res.stderr.is_empty() {
            return Err(format!("exit {:?}, stderr: {}", res.status.code(), String::from_utf8_lossy(&res.stderr)));
        }
        let ex = Export::read(BufReader::new(fs::File::open(&export).map_err(|e| e.to_string())?))?;
        let s = check_export(&ex, &names)?;
        Ok(format!("{s}; sha256 {}", sha256_file(&export)?))
    });
    let e = export.to_string_lossy().into_owned();
    log.step("leanchecker --from-export", || {
        let (ok, o) = lake(&["env", "leanchecker", "--from-export", &e])?;
        keep(out, "leanchecker --from-export", ok, &o)?;
        verdict(ok, &o, "accepts the solution")
    });
    log.step("leanchecker-paranoid --from-export", || {
        let (ok, o) = lake(&["env", "leanchecker-paranoid", "--from-export", &e])?;
        keep(out, "leanchecker-paranoid --from-export", ok, &o)?;
        verdict(ok, &o, "accepts the solution")
    });
    log.step("nanoda", || {
        let cfg = out.join("nanoda.json");
        let abs = fs::canonicalize(&export).map_err(|x| x.to_string())?;
        let body = format!(
            "{{\"export_file_path\": \"{}\", \"use_stdin\": false, \"permitted_axioms\": [\"propext\", \"Classical.choice\", \"Quot.sound\"], \"unpermitted_axiom_hard_error\": true, \"nat_extension\": true, \"string_extension\": true, \"print_success_message\": true}}",
            abs.display()
        );
        fs::write(&cfg, body).map_err(|x| x.to_string())?;
        let (ok, o) = lake(&["env", "nanoda_bin", &cfg.to_string_lossy()])?;
        keep(out, "nanoda", ok, &o)?;
        // nanoda reports pretty-printer errors (no declarations requested for printing) separately from
        // type-checking errors; only the latter are verdicts.
        let low = o.to_lowercase();
        if low.contains("panic") || !ok {
            return Err(format!("nanoda failed: {}", o.trim()));
        }
        o.lines()
            .find(|l| l.contains("with no typechecker errors"))
            .map(|l| l.split(',').next().unwrap_or(l).trim().to_string())
            .ok_or_else(|| format!("no success line: {}", o.trim()))
    });
    log.step("con-leche --verified", || {
        let (ok, o) = lake(&["env", "con-leche", "--verified", &e])?;
        keep(out, "con-leche --verified", ok, &o)?;
        verdict(ok, &o, "con-leche: accepted")
    });
    log.step("con-ron --verified", || {
        let (ok, o) = lake(&["env", "con-ron", "--verified", &e])?;
        keep(out, "con-ron --verified", ok, &o)?;
        verdict(ok, &o, "con-ron: accepted")
    });
    log.step("lake check --from-export --paranoid", || {
        let (ok, o) = lake(&["check", "--from-export", &e, "--paranoid"])?;
        keep(out, "lake check --from-export --paranoid", ok, &o)?;
        let v = verdict(ok, &o, "lean4lean kernel accepts the solution")?;
        let n = o.matches("accepts the solution").count();
        Ok(format!("{v}; {n} kernels accepted"))
    });
    let mut text = head.join("\n") + "\n";
    text += &log.lines.join("\n");
    text += &format!("\nRESULT {}\n", if log.failed { "FAIL" } else { "PASS" });
    fs::write(out.join("summary.txt"), &text).expect("summary");
    if log.failed { 1 } else { 0 }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;
    #[test]
    fn verdicts() {
        assert!(verdict(true, "Lean default kernel accepts the solution\n", "accepts the solution").is_ok());
        assert!(verdict(true, "lean4lean found a problem in X\n", "accepts").is_err());
        assert!(verdict(true, "PANIC at foo\naccepts the solution", "accepts").is_err());
        assert!(verdict(false, "accepts the solution", "accepts").is_err());
        assert!(verdict(true, "nothing", "accepts").is_err());
        // The success phrase of one checker must not switch the scan off for the rest of the output
        // (external review of batch PA, 2026-11-19: this input passed before the fix).
        assert!(verdict(true, "PANIC\nno typechecker errors\naccepted", "accepted").is_err());
        assert!(verdict(true, "lean4lean found a problem in X\nChecked 5 declarations with no typechecker errors\nlean4lean kernel accepts the solution", "accepts the solution").is_err());
        assert!(verdict(true, "Checked 5 declarations with no typechecker errors\nlean4lean kernel accepts the solution", "accepts the solution").is_ok());
        // The acceptance line is matched by the checker's own prefix: "not accepted" contains "accepted"
        // (external review of batch KL, 2026-11-19).
        assert!(verdict(true, "con-leche: not accepted 5 declarations", "con-leche: accepted").is_err());
        assert!(verdict(true, "con-leche: accepted 5 declarations (--verified)", "con-leche: accepted").is_ok());
    }
    fn scratch(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("oscint-replay-test-{tag}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }
    fn touch(p: &Path) {
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, "").unwrap();
    }
    // REP-A (session 18): the inventory fails closed instead of returning a shorter list.
    #[test]
    fn inventory_fails_closed() {
        let d = scratch("inv");
        // a missing library directory (the earlier version returned an empty list for it)
        touch(&d.join("OscInt/A.lean"));
        assert!(modules(&d).unwrap_err().contains("Blueprint"));
        // a complete tree: deterministic order, per directory sorted
        touch(&d.join("Blueprint/B.lean"));
        touch(&d.join("OscInt/Sub/C.lean"));
        touch(&d.join("OscInt/notes.txt"));
        assert_eq!(modules(&d).unwrap(), vec!["OscInt.A", "OscInt.Sub.C", "Blueprint.B"]);
        // an I/O error inside the walk: a library path that is a file, not a directory
        let e = scratch("inv-file");
        touch(&e.join("OscInt/A.lean"));
        fs::write(e.join("Blueprint"), "not a directory").unwrap();
        assert!(modules(&e).is_err());
        // no module at all
        let f = scratch("inv-empty");
        fs::create_dir_all(f.join("OscInt")).unwrap();
        fs::create_dir_all(f.join("Blueprint")).unwrap();
        assert!(modules(&f).unwrap_err().contains("no module"));
        // a file name that is not UTF-8 is an error, not a lossy (renamed) module
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            let g = scratch("inv-utf8");
            touch(&g.join("Blueprint/B.lean"));
            touch(&g.join("OscInt").join(std::ffi::OsStr::from_bytes(b"bad\xff.lean")));
            assert!(modules(&g).unwrap_err().contains("UTF-8"));
            let _ = fs::remove_dir_all(&g);
            // session 19 audit: an entry whose type cannot be determined (a symlink loop) is an error, in the
            // inventory and in the build-product listing; a dangling symlink without the extension is not
            let h = scratch("inv-loop");
            touch(&h.join("OscInt/A.lean"));
            touch(&h.join("Blueprint/B.lean"));
            std::os::unix::fs::symlink("nowhere", h.join("OscInt/dangling")).unwrap();
            assert_eq!(modules(&h).unwrap(), vec!["OscInt.A", "Blueprint.B"]);
            std::os::unix::fs::symlink("loop", h.join("OscInt/loop")).unwrap();
            assert!(modules(&h).unwrap_err().contains("cannot be inspected"));
            touch(&h.join("lib/OscInt/A.olean"));
            std::os::unix::fs::symlink("loop", h.join("lib/OscInt/loop")).unwrap();
            let mut found = Vec::new();
            assert!(oleans(&h.join("lib/OscInt"), &mut found).unwrap_err().contains("cannot be inspected"));
            let _ = fs::remove_dir_all(&h);
        }
        for x in [d, e, f] {
            let _ = fs::remove_dir_all(x);
        }
    }
    #[test]
    fn stale_and_unbuilt_products() {
        let d = scratch("olean");
        let lib = d.join("lib");
        touch(&lib.join("OscInt/A.olean"));
        touch(&lib.join("OscInt/Old.olean"));
        touch(&lib.join("Blueprint/B.olean"));
        let mods = vec!["OscInt.A".to_string(), "OscInt.New".to_string(), "Blueprint.B".to_string()];
        let (stale, unbuilt) = stale_and_unbuilt(&lib, &mods).unwrap();
        assert_eq!(stale, vec!["OscInt.Old"]);
        assert_eq!(unbuilt, vec!["OscInt.New"]);
        // a missing build directory is an error (the earlier version found no olean and reported no stale module)
        assert!(stale_and_unbuilt(&d.join("nowhere"), &mods).is_err());
        let _ = fs::remove_dir_all(d);
    }
    #[test]
    fn export_axiom_check() {
        let toy = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"bad\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"t\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n{\"thm\":{\"all\":[2],\"levelParams\":[],\"name\":2,\"type\":0,\"value\":0}}\n";
        let ex = Export::read(Cursor::new(toy)).unwrap();
        assert!(check_export(&ex, &["t".into()]).unwrap_err().contains("non-permitted axiom bad"));
        assert!(check_export(&ex, &["u".into()]).is_err());
    }
    // REP-B (session 19): the worker count is 1 when unset and otherwise an integer from 1 to 16, never clamped.
    #[test]
    fn worker_count() {
        use std::ffi::OsStr;
        assert_eq!(jobs(None), Ok(1));
        for (v, n) in [("1", 1), ("2", 2), ("4", 4), ("16", 16), ("04", 4)] {
            assert_eq!(jobs(Some(OsStr::new(v))), Ok(n), "{v}");
        }
        for v in ["", "0", "00", "-1", "17", "100", "+4", " 4", "4 ", "4.0", "1e1", "four", "18446744073709551617"] {
            assert!(jobs(Some(OsStr::new(v))).unwrap_err().contains("from 1 to 16"), "{v:?}");
        }
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            assert!(jobs(Some(OsStr::from_bytes(b"4\xff"))).unwrap_err().contains("UTF-8"));
        }
    }
    fn inventory(n: usize) -> Vec<String> {
        (0..n).map(|i| format!("OscInt.M{i:02}")).collect()
    }
    // Every module is checked exactly once and every slot is filled with its own module's result, for any worker
    // count; later modules finish first (the earlier the module, the longer its check).
    #[test]
    fn pool_checks_each_module_once() {
        let mods = inventory(12);
        for w in [1, 2, 4, 16] {
            let calls = std::sync::Mutex::new(Vec::new());
            let check = |m: &str| -> Run {
                calls.lock().unwrap().push(m.to_string());
                let i: u64 = m[8..].parse().unwrap();
                std::thread::sleep(std::time::Duration::from_millis(2 * (12 - i)));
                Ok((i % 3 != 0, format!("out {m}")))
            };
            let (slots, errors) = gather(&mods, pool(&mods, w, &check));
            assert!(errors.is_empty(), "{errors:?}");
            let mut c = calls.into_inner().unwrap();
            c.sort();
            assert_eq!(c, mods, "w={w}");
            for (i, s) in slots.into_iter().enumerate() {
                let (r, _) = s.unwrap_or_else(|| panic!("w={w}: no result for {i}"));
                assert_eq!(r, Ok((i % 3 != 0, format!("out {}", mods[i]))));
            }
        }
    }
    // A worker panic, a missing, duplicated, misplaced or out-of-range result, and an error from `lake` (a spawn
    // failure) each end in a FAIL; the coordinator records one line per module in inventory order.
    #[test]
    fn pool_failures_are_failures() {
        let out = scratch("pool");
        fs::create_dir_all(out.join("raw")).unwrap();
        let mods = inventory(6);
        let ok = |m: &str| -> Run { Ok((true, format!("{m} checked"))) };
        let run = |w: usize, check: &(dyn Fn(&str) -> Run + Sync)| {
            let mut log = Log { lines: Vec::new(), failed: false };
            replay_parallel(&mut log, &out, &mods, w, check);
            log
        };
        for w in [2, 4] {
            let log = run(w, &ok);
            assert!(!log.failed, "control: {:?}", log.lines);
            let names: Vec<String> = log.lines.iter().map(|l| l.split("  ").nth(1).unwrap().to_string()).collect();
            assert_eq!(names, mods.iter().map(|m| format!("leanchecker {m}")).collect::<Vec<_>>());
            // a worker panics on one module: that module has no result, and the pool line names the panic
            let log = run(w, &|m: &str| if m == "OscInt.M03" { panic!("planted panic") } else { ok(m) });
            assert!(log.failed);
            assert!(log.lines[3].starts_with("FAIL  leanchecker OscInt.M03") && log.lines[3].contains("no result"), "{:?}", log.lines);
            assert!(log.lines[6].starts_with("FAIL  leanchecker worker pool") && log.lines[6].contains("planted panic"));
            // a spawn failure of `lake` for one module
            let log = run(w, &|m: &str| if m == "OscInt.M04" { Err("\"lake\": planted spawn failure".into()) } else { ok(m) });
            assert!(log.failed && log.lines[4].starts_with("FAIL  leanchecker OscInt.M04") && log.lines[4].ends_with("planted spawn failure"));
            assert_eq!(log.lines.iter().filter(|l| l.starts_with("FAIL")).count(), 1, "{:?}", log.lines);
        }
        // a worker that panics before it takes any module: every module has a result, and the run still fails
        let joined = vec![Err("a worker panicked: early".to_string()), Ok(mods.iter().enumerate().map(|(i, m)| (i, m.clone(), ok(m), 0.0)).collect())];
        let (slots, errors) = gather(&mods, joined);
        assert!(slots.iter().all(Option::is_some) && errors == vec!["a worker panicked: early".to_string()]);
        // missing, duplicate, misplaced and out-of-range results
        let done = |idx: &[usize]| -> Vec<Done> { idx.iter().map(|&i| (i, mods[i].clone(), ok(&mods[i]), 0.0)).collect() };
        let (slots, errors) = gather(&mods, vec![Ok(done(&[0, 1, 2])), Ok(done(&[4, 5]))]);
        assert!(slots[3].is_none() && errors.is_empty());
        let (_, errors) = gather(&mods, vec![Ok(done(&[0, 1, 2, 3])), Ok(done(&[3, 4, 5]))]);
        assert_eq!(errors, vec!["second result for module OscInt.M03".to_string()]);
        let (slots, errors) = gather(&mods, vec![Ok(vec![(2, mods[1].clone(), ok(&mods[1]), 0.0)])]);
        assert!(slots[2].is_none() && errors[0].contains("not in the inventory"));
        let (_, errors) = gather(&mods, vec![Ok(vec![(6, "OscInt.X".into(), Ok((true, String::new())), 0.0)])]);
        assert!(errors[0].contains("OscInt.X at index 6"));
        let _ = fs::remove_dir_all(out);
    }
}
