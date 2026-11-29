// SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
//
// SPDX-License-Identifier: Apache-2.0

//! REP-B (session 19): the bounded worker pool of `replay` step 1 (`OSCINT_REPLAY_JOBS`), run as a child process on a
//! fake library with a fake `lake` first on its PATH (no Lean toolchain is touched). The fake `lake` appends one
//! `start`/`end` line per module check to a trace file, with its ancestors and process group read from /proc, and
//! answers the export and the six kernels so that a clean workload ends in RESULT PASS. The first module sleeps, so
//! with more than one worker the later modules finish first.

#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const MODULES: &[&str] =
    &["OscInt.A", "OscInt.B", "OscInt.C", "OscInt.Sub.D", "OscInt.Sub.E", "Blueprint.F", "Blueprint.G", "Blueprint.H"];

const FAKE_LAKE: &str = r#"#!/bin/sh
# fake lake for tools/tests/replay_pool.rs; FAKE_DIR holds the trace, the per-module modes and the export
anc() {
  mod=$1
  s=$(cat /proc/$$/stat); s=${s##*") "}; set -- $s; pg=$3
  p=$$; chain=""
  while [ "$p" -gt 1 ]; do
    chain="$chain $p"
    s=$(cat /proc/$p/stat) || break; s=${s##*") "}; set -- $s; p=$2
  done
  echo "anc $mod pgrp $pg chain$chain" >> "$FAKE_DIR/trace"
}
case "$1 $2" in
"env printenv") exit 1 ;;
"env leanexport") echo "export" >> "$FAKE_DIR/trace"; cat "$FAKE_DIR/export.ndjson"; exit 0 ;;
"env nanoda_bin") echo "Checked 1 declarations with no typechecker errors"; exit 0 ;;
"env con-leche") echo "con-leche: accepted 1 declarations (--verified)"; exit 0 ;;
"env con-ron") echo "con-ron: accepted 1 declarations (--verified)"; exit 0 ;;
"check --from-export") echo "lean4lean kernel accepts the solution"; exit 0 ;;
"env leanchecker-paranoid") echo "Lean default kernel accepts the solution"; exit 0 ;;
"env leanchecker") ;;
*) echo "fake lake: unexpected $*"; exit 1 ;;
esac
if [ "$3" = --from-export ]; then echo "Lean default kernel accepts the solution"; exit 0; fi
m=$3
echo "start $m" >> "$FAKE_DIR/trace"
anc "$m"
mode=ok
[ -f "$FAKE_DIR/mode.$m" ] && mode=$(cat "$FAKE_DIR/mode.$m")
if [ "$m" = OscInt.A ]; then
  sleep 0.6
  echo "rawcount $(ls "$FAKE_DIR/out/raw" | wc -l)" >> "$FAKE_DIR/trace"
fi
echo "end $m" >> "$FAKE_DIR/trace"
echo "checked $m"
echo "note on stderr for $m" >&2
case "$mode" in
ok) exit 0 ;;
nonzero) echo "fake failure in $m"; exit 3 ;;
signal) kill -KILL $$ ;;
badtext) echo "PANIC: fake diagnostic in $m"; exit 0 ;;
ioerr) mkdir -p "$FAKE_DIR/out/raw/leanchecker_$m.txt"; exit 0 ;;
esac
exit 1
"#;

/// A library of `MODULES` with its `.olean`s, a fake `lake` and `git` (exit 128), names.txt and a one-theorem export.
fn workspace(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("oscint-pool-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    for m in MODULES {
        let rel = m.replace('.', "/");
        for p in [d.join("root").join(format!("{rel}.lean")), d.join("root/.lake/build/lib/lean").join(format!("{rel}.olean"))] {
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, "").unwrap();
        }
    }
    let bin = d.join("fakebin");
    fs::create_dir_all(&bin).unwrap();
    for (name, body) in [("lake", FAKE_LAKE.to_string()), ("git", "#!/bin/sh\nexit 128\n".to_string())] {
        fs::write(bin.join(name), body).unwrap();
        fs::set_permissions(bin.join(name), fs::Permissions::from_mode(0o755)).unwrap();
    }
    fs::write(d.join("names.txt"), "t\n").unwrap();
    fs::write(
        d.join("export.ndjson"),
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"t\"}}\n{\"ie\":0,\"sort\":0}\n{\"thm\":{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":0,\"value\":0}}\n",
    )
    .unwrap();
    d
}

struct Run {
    code: Option<i32>,
    stderr: String,
    pid: u32,
    summary: Option<String>,
    raw: Vec<(String, Vec<u8>)>,
    trace: Vec<String>,
}

/// One replay on the workspace with `OSCINT_REPLAY_JOBS` = `jobs` (unset for None), from a fresh OUTDIR and trace;
/// `with_lake` false gives a PATH of only the fake `git` (a spawn failure of `lake`, whatever the system PATH holds).
fn replay(d: &Path, jobs: Option<&str>, with_lake: bool) -> Run {
    let out = d.join("out");
    let _ = fs::remove_dir_all(&out);
    let _ = fs::remove_file(d.join("trace"));
    let path = if with_lake {
        format!("{}:{}", d.join("fakebin").display(), std::env::var("PATH").unwrap_or_default())
    } else {
        let nl = d.join("nolake");
        fs::create_dir_all(&nl).unwrap();
        fs::copy(d.join("fakebin/git"), nl.join("git")).unwrap();
        nl.display().to_string()
    };
    let mut c = Command::new(env!("CARGO_BIN_EXE_replay"));
    c.arg(d.join("root")).arg(d.join("names.txt")).arg(&out).current_dir(d);
    c.env("PATH", path).env("FAKE_DIR", d);
    c.env_remove("OSCINT_REPLAY_JOBS");
    if let Some(j) = jobs {
        c.env("OSCINT_REPLAY_JOBS", j);
    }
    let child = c.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let pid = child.id();
    let o = child.wait_with_output().unwrap();
    let mut raw = Vec::new();
    if let Ok(rd) = fs::read_dir(out.join("raw")) {
        for e in rd {
            let p = e.unwrap().path();
            let n = p.file_name().unwrap().to_string_lossy().into_owned();
            raw.push((n, fs::read(&p).unwrap_or_else(|_| b"<not a file>".to_vec())));
        }
    }
    raw.sort();
    Run {
        code: o.status.code(),
        stderr: String::from_utf8_lossy(&o.stderr).into_owned(),
        pid,
        summary: fs::read_to_string(out.join("summary.txt")).ok(),
        raw,
        trace: fs::read_to_string(d.join("trace")).unwrap_or_default().lines().map(String::from).collect(),
    }
}

/// The summary with each step's duration `(N.Ns)` replaced by `(T)`: the one field that measures time.
fn masked(s: &str) -> String {
    s.lines()
        .map(|l| match (l.starts_with("PASS  ") || l.starts_with("FAIL  "), l.find("s)  ")) {
            (true, Some(i)) => match l[..i].rfind("  (") {
                Some(j) => format!("{}  (T){}", &l[..j], &l[i + 1..]),
                None => l.to_string(),
            },
            _ => l.to_string(),
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn own_pgrp() -> String {
    let s = fs::read_to_string("/proc/self/stat").unwrap();
    s[s.rfind(") ").unwrap() + 2..].split_whitespace().nth(2).unwrap().to_string()
}

/// The checks every run with a working `lake` must satisfy: each module checked exactly once, by a descendant of the
/// replay process in its process group, at most `w` at a time, all of them before the export; with more than one
/// worker, the first module finished after a later one, and no raw log existed while the pool ran.
fn check_trace(r: &Run, w: usize) {
    let t = &r.trace;
    for m in MODULES {
        assert_eq!(t.iter().filter(|l| **l == format!("start {m}")).count(), 1, "w={w} {m}: {t:?}");
        assert_eq!(t.iter().filter(|l| **l == format!("end {m}")).count(), 1, "w={w} {m}: {t:?}");
        let anc = t.iter().find(|l| l.starts_with(&format!("anc {m} "))).unwrap();
        let f: Vec<&str> = anc.split_whitespace().collect();
        assert_eq!(f[3], own_pgrp(), "w={w}: {m} left the process group: {anc}");
        assert!(f[5..].contains(&r.pid.to_string().as_str()), "w={w}: {m} is not a descendant of replay {}: {anc}", r.pid);
    }
    assert_eq!(t.iter().filter(|l| l.starts_with("start ")).count(), MODULES.len(), "{t:?}");
    let (mut now, mut peak) = (0usize, 0usize);
    for l in t {
        if l.starts_with("start ") {
            now += 1;
            peak = peak.max(now);
        } else if l.starts_with("end ") {
            now -= 1;
        }
    }
    assert!(peak <= w, "w={w}: {peak} checks at once: {t:?}");
    let export = t.iter().position(|l| l == "export");
    if let Some(e) = export {
        assert!(t[e..].iter().all(|l| !l.starts_with("start ") && !l.starts_with("end ")), "export ran during the pool: {t:?}");
    }
    let pos = |s: &str| t.iter().position(|l| l == s).unwrap();
    if w > 1 {
        assert!(peak >= 2, "w={w}: never two checks at once: {t:?}");
        assert!(pos("end OscInt.B") < pos("end OscInt.A"), "w={w}: no out-of-order completion: {t:?}");
    }
    // OscInt.A is first in the inventory and the last to finish: no raw log may exist when it ends
    assert!(t.contains(&"rawcount 0".to_string()), "w={w}: a raw log was written while the pool ran: {t:?}");
}

#[test]
fn pool_is_identical_to_sequential() {
    let d = workspace("same");
    let r1 = replay(&d, None, true);
    assert_eq!(r1.code, Some(0), "control: {} {:?}", r1.stderr, r1.summary);
    let s1 = r1.summary.clone().unwrap();
    assert!(s1.ends_with("RESULT PASS\n"), "{s1}");
    assert_eq!(r1.raw.len(), MODULES.len() + 7, "{:?}", r1.raw.iter().map(|x| &x.0).collect::<Vec<_>>());
    check_trace(&r1, 1);
    let order: Vec<&str> = s1.lines().filter_map(|l| l.split("  ").nth(1)?.strip_prefix("leanchecker ")).filter(|m| !m.starts_with("--")).collect();
    assert_eq!(order, MODULES, "{s1}");
    for w in ["1", "2", "4", "16"] {
        let r = replay(&d, Some(w), true);
        assert_eq!(r.code, Some(0), "w={w}: {}", r.stderr);
        assert_eq!(masked(r.summary.as_deref().unwrap()), masked(&s1), "w={w}");
        assert_eq!(r.raw, r1.raw, "w={w}: raw logs differ");
        check_trace(&r, w.parse().unwrap());
    }
    let _ = fs::remove_dir_all(&d);
}

/// One module fails in the given way: w = 1 and w = 4 both end in RESULT FAIL with exit 1, with the same FAIL line
/// for that module, PASS for the others, and the same raw logs.
fn failing(tag: &str, module: &str, mode: &str, expect: &str) {
    let d = workspace(tag);
    fs::write(d.join(format!("mode.{module}")), mode).unwrap();
    let r1 = replay(&d, Some("1"), true);
    let r4 = replay(&d, Some("4"), true);
    for (r, w) in [(&r1, 1), (&r4, 4)] {
        assert_eq!(r.code, Some(1), "{mode} w={w}: {}", r.stderr);
        let s = r.summary.as_deref().unwrap();
        assert!(s.ends_with("RESULT FAIL\n"), "{mode} w={w}: {s}");
        let fails: Vec<&str> = s.lines().filter(|l| l.starts_with("FAIL")).collect();
        assert_eq!(fails.len(), 1, "{mode} w={w}: {s}");
        assert!(fails[0].starts_with(&format!("FAIL  leanchecker {module}  (")) && fails[0].contains(expect), "{mode} w={w}: {s}");
        if mode != "ioerr" {
            check_trace(r, w);
        }
    }
    assert_eq!(masked(r4.summary.as_deref().unwrap()), masked(r1.summary.as_deref().unwrap()), "{mode}");
    assert_eq!(r4.raw, r1.raw, "{mode}: raw logs differ");
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn nonzero_exit_fails() {
    failing("nonzero", "OscInt.Sub.D", "nonzero", "non-zero exit: checked OscInt.Sub.D");
}

#[test]
fn signal_fails() {
    failing("signal", "Blueprint.G", "signal", "non-zero exit: checked Blueprint.G");
}

#[test]
fn bad_diagnostic_fails() {
    failing("badtext", "OscInt.C", "badtext", "output mentions `panic`");
}

// the coordinator cannot write a module's raw log (the fake `lake` plants a directory at its path)
#[test]
fn log_io_error_fails() {
    failing("ioerr", "Blueprint.F", "ioerr", "Is a directory");
}

// a failure of the first module, which finishes last when the pool has more than one worker
#[test]
fn first_module_failure_fails() {
    failing("first", "OscInt.A", "nonzero", "non-zero exit: checked OscInt.A");
}

#[test]
fn spawn_failure_fails() {
    let d = workspace("spawn");
    let r1 = replay(&d, Some("1"), false);
    let r4 = replay(&d, Some("4"), false);
    for (r, w) in [(&r1, 1), (&r4, 4)] {
        assert_eq!(r.code, Some(1), "w={w}: {}", r.stderr);
        let s = r.summary.as_deref().unwrap();
        assert!(s.ends_with("RESULT FAIL\n"), "w={w}: {s}");
        for m in MODULES {
            assert!(s.lines().any(|l| l.starts_with(&format!("FAIL  leanchecker {m}  (")) && l.contains("No such file")), "w={w} {m}: {s}");
        }
        assert!(r.trace.is_empty());
    }
    assert_eq!(masked(r4.summary.as_deref().unwrap()), masked(r1.summary.as_deref().unwrap()));
    assert_eq!(r4.raw, r1.raw);
    let _ = fs::remove_dir_all(&d);
}

// An invalid OSCINT_REPLAY_JOBS exits 2 before anything runs: no module checked, nothing written to OUTDIR.
#[test]
fn invalid_jobs_fail_before_any_module() {
    let d = workspace("jobs");
    for v in ["0", "-1", "17", "4.5", "x", "", " 2"] {
        let r = replay(&d, Some(v), true);
        assert_eq!(r.code, Some(2), "{v:?}: {}", r.stderr);
        assert!(r.stderr.contains("OSCINT_REPLAY_JOBS") && r.stderr.contains("from 1 to 16"), "{v:?}: {}", r.stderr);
        assert!(r.trace.is_empty(), "{v:?}: {:?}", r.trace);
        assert!(!d.join("out").exists(), "{v:?}: OUTDIR was touched");
    }
    let _ = fs::remove_dir_all(&d);
}
