#!/usr/bin/env python3
"""Planted negative controls for the four replay-obligation checks, version 2 (owner decision of 2026-12-06).

Usage: plants.py BASE OUTROOT REGDIR EXPECTED.json CONFIG.json REPO COMMIT GUARD_FILES GUARD_THMS CFG STAMPDIR REFLOG REFCOMMIT MODULE

BASE is a replay output directory (raw.log, ts.log, pids, meta-before.json, meta-after.json, watch.log). For each
plant, a copy of BASE is altered in one way that shows a failed, incomplete, unbound or misconfigured replay, and the
four checks of REGDIR are run on it:
  check.py      EXPECTED OUT GUARD_FILES GUARD_THMS CONFIG REGDIR   (pre-registered obligations)
  supplement.py EXPECTED OUT REPO COMMIT                            (block-level obligations)
  binding.py    OUT/raw.log REPO COMMIT REFLOG REFCOMMIT            (binding to configuration, manifest and subject)
  strict.py     OUT REPO COMMIT REFLOG REGDIR                       (structure against the accepted reference log)
A check passes when it exits 0 and its last line is its "ALL ... OK: n of n" summary; it catches a plant when it
exits 1 and its last line is its "NOT ALL ... OK" summary. Anything else (a traceback, another exit status) is recorded
as a crash: fail-closed, but not counted as a catch. The unaltered copy (the positive control) must pass all four.
When a plant alters raw.log, its ts.log is rebuilt to match (unchanged lines keep their times, inserted or changed lines
take the time of the line before), so that no plant is caught merely because ts.log no longer matches raw.log.

Families (CFG is the comparator configuration, STAMPDIR the stamp directory as stamps/<name>, MODULE a module whose
per-module leanchecker line the E family alters; each plant finds its target by pattern and asserts that it changed
something):
  A, B, C, D  the 51 plants of the session-23 registration, unchanged. Each must be caught by at least one of the
              first three checks, as registered then.
  E           the 16 alterations of the fresh-context audit of 2026-12-06 (its cases F1-F12, M1-M3, W1), written anew
              by the lead and generalised; each passed the first three checks. Each must be caught by strict.py, with
              the conditions named for it below (its intended reason).
  G           the record after the run (runner version 2's tree_after and worktree_after, and HEAD, status and exit):
              at least one plant per condition of S7; where check.py reads the field, its obligation of that name too.
  H           the time records S8 binds: at least one plant per condition of S8 not covered by family E.
  J           the conditions of S1, S4 and S6 that no earlier plant has as its intended reason: the reference log
              outside the registration, one line dropped from a stamp block, a launch before the tokens.
"Intended reason": a check.py label is the start of the name of the obligation that must be BAD; a strict.py label is
a condition (strict.py LABELS, such as S8.wall) that must be named in strict.py's "conditions failed" list; for A to
D, any of the first three checks catching the plant counts, as registered in version 1. Coverage: every condition of
`strict.py --labels` must be the intended reason of at least one plant, so a condition removed from strict.py makes
the plant that intends it fail (calibration/mutate.py demonstrates this condition by condition).
Prints one line per plant, the coverage line and a summary; exits 0 only if the positive control passes all four,
every plant is caught for its intended reason, and coverage holds. Stdlib only. Not exhaustive: a plant set shows
what the checks catch, not that they catch every manipulation."""
import json, os, re, shutil, subprocess, sys

(BASE, OUTROOT, REGDIR, EXP, CONFIG, REPO, COMMIT, GF, GT, CFG, STAMPDIR, REFLOG, REFCOMMIT, MODULE) = sys.argv[1:15]
BASE, OUTROOT, REGDIR = (os.path.abspath(p) for p in (BASE, OUTROOT, REGDIR))
FILES = ["raw.log", "ts.log", "pids", "meta-before.json", "meta-after.json", "watch.log"]
L0 = open(os.path.join(BASE, "raw.log"), "rb").read().decode("utf-8").split("\n")
T0 = [x.split("\t", 1)[0] for x in open(os.path.join(BASE, "ts.log"), "rb").read().decode("utf-8").splitlines()]
W0 = open(os.path.join(BASE, "watch.log")).read().split("\n")
cfgjson = json.loads(subprocess.run(["git", "-C", REPO, "show", f"{COMMIT}:{CFG}"], capture_output=True, text=True,
                                    check=True).stdout)


def find(rx, L, start=0, end=None):
    return next(i for i in range(start, len(L) if end is None else end) if re.search(rx, L[i]))


def cfg_block(L):
    """(start, end): the lines strictly between the previous acceptance line (or the check-all line) and CFG's own."""
    e = find(r"^comparator: " + re.escape(CFG) + r" accepted against ", L)
    s = max([i for i in range(e) if L[i].startswith("comparator: ") and " accepted against " in L[i]]
            + [find(r"tools/target/release/challenge check-all", L)])
    return s, e


def stamp_block(L):
    s = L.index(f"== {STAMPDIR} (pinned)") if f"== {STAMPDIR} (pinned)" in L else L.index(f"== {STAMPDIR} (unpinned)")
    return s, s + 7


def sub1(rx, new, L, start=0, end=None):
    i = find(rx, L, start, end)
    L[i] = re.sub(rx, new, L[i], count=1)


# ---- family A: the session-22 calibration plants, generalised
def a_drop_one_leanchecker(L):
    del L[find(r"^PASS  leanchecker OscInt\.API  ", L)]
def a_dup_replaces_other(L):
    L[find(r"^PASS  leanchecker OscInt\.Basic  ", L)] = L[find(r"^PASS  leanchecker OscInt\.API  ", L)]
def a_comparator_wrong_stamp(L):
    sub1(r"(?<=^comparator: " + re.escape(CFG) + r" accepted against stamps/)\S+", "20990101T000000Z-000000000000", L)
def a_comparator_one_missing(L):
    del L[find(r"^comparator: " + re.escape(CFG) + r" accepted against ", L)]
def a_type_ok_dropped(L):
    del L[find(r"^TYPE-OK ", L)]
def a_commit_line_other_stamp(L):
    sub1(r"(?<=matches its stamp )\S+$", "stamps/x", L, find(r"^commit: OscInt\.Statements\.", L))
def a_stage_skipped(L):
    sub1(r"^PASS(?=\s{2,}comparator$)", "SKIPPED", L)
def a_result_incomplete(L):
    L[L.index("RESULT PASS")] = "RESULT INCOMPLETE"
def a_fail_line(L):
    L.insert(L.index("RESULT PASS"), "FAIL  something")
def a_axiom_extra(L):
    sub1(r"\(permitted: propext, Classical\.choice, Quot\.sound\)", "(permitted: propext, Classical.choice, Quot.sound, sorryAx)", L)
def a_audit_not_all_clean(L):
    i = find(r"^axiom audit: (\d+) of \1 theorems clean", L); n = int(re.match(r"^axiom audit: (\d+)", L[i]).group(1))
    L[i] = L[i].replace(f"axiom audit: {n} of {n}", f"axiom audit: {n - 1} of {n}", 1)
def a_kernel_missing(L):
    del L[find(r"^PASS  nanoda  ", L)]
def a_stamp_dir_count(L):
    i = find(r"^stamp directories: \d+ verified", L); n = int(re.search(r"(\d+) verified", L[i]).group(1))
    L[i] = L[i].replace(f"{n} verified", f"{n - 1} verified", 1)
def a_statements_count(L):
    i = find(r"^statements: ok: .*\((\d+) statements\)$", L); n = int(re.search(r"\((\d+) statements\)$", L[i]).group(1))
    L[i] = L[i].replace(f"({n} statements)", f"({n - 1} statements)")
def a_gamma_control(L):
    sub1(r"(?<=^GAMMA-FREE CONTROL )(\S+) rejected as expected", r"\1 accepted", L)
def a_inventory_orphan(L):
    sub1(r"orphan-olean=0", "orphan-olean=1", L, find(r"^verify-all: INVENTORY ", L))


# ---- family B: the session-22 first audit's altered logs
def b_gammafree_only_one(L):
    ok = [i for i, l in enumerate(L) if l.startswith("GAMMA-FREE OK")]
    assert len(ok) > 1
    for i in reversed(ok[1:]):
        del L[i]
def b_okay_moved(L):
    i = L.index("Your solution is okay!"); del L[i]
    j = max(k for k, l in enumerate(L) if l == "Your solution is okay!"); L.insert(j, "Your solution is okay!")
def b_tsa_failed(L):
    sub1(r"^freetsa: Verification: OK;", "freetsa: Verification: FAILED;", L)
def b_manifest_mismatch(L):
    sub1(r"(?<=^manifest: )(\d+) file hashes match", r"\1 file hashes DO NOT match", L)
def b_error_capital(L):
    L.insert(L.index("RESULT PASS"), "Error: something went wrong")
def b_kernel_rejects(L):
    i = next(k for k in range(len(L) - 1) if L[k] == "Lean default kernel accepts the solution" and L[k + 1] == "Your solution is okay!")
    L[i] = "Lean default kernel REJECTS the solution"
def b_conleche_zero(L):
    sub1(r"(?<=^con-leche: accepted )\d+(?= declarations)", "0", L)
def b_watch_gap(W):
    del W[50:250]


# ---- family C: the session-22 closeout reviewer's altered logs (finding R1b-1)
def c1_tools_test_failed(L):
    i = find(r"^test result: ok\. [1-9]\d* passed; 0 failed", L); n = int(re.search(r"ok\. (\d+) passed", L[i]).group(1))
    L[i] = L[i].replace(f"test result: ok. {n} passed; 0 failed", f"test result: FAILED. {n - 1} passed; 1 failed")
def c2_cfg_lean4lean_rejects(L):
    s, e = cfg_block(L); L[L.index("lean4lean kernel accepts the solution", s, e)] = "lean4lean kernel REJECTS the solution"
def c3_stamp_sectigo_failed(L):
    s, e = stamp_block(L); i = find(r"^sectigo: Verification: OK;", L, s, e); L[i] = "sectigo: Verification: FAILED"
def c4_cfg_conleche_zero(L):
    s, e = cfg_block(L); sub1(r"(?<=^con-leche: accepted )\d+(?= declarations)", "0", L, s, e)
def cb1_test_binary_missing(L):
    i = find(r"^running [1-9]\d* tests?$", L); j = find(r"^test result: ", L, i)
    del L[i:j + 2 if j + 1 < len(L) and L[j + 1] == "" else j + 1]
def cb3_ots_invalid(L):
    s, e = stamp_block(L)
    L[s + 5] = "opentimestamps a.pool: not an OpenTimestamps proof of this manifest"
    L[s + 6] = "opentimestamps b.pool: truncated OpenTimestamps proof (12 bytes)"
def cb4_stamp_wrong_commit_late(L):
    s, e = stamp_block(L)
    L[s + 1] = re.sub(r"commit [0-9a-f]{40}", "commit 406e3fa0000000000000000000000000000000aa",
                      re.sub(r"^manifest: \d+", "manifest: 12", L[s + 1]))
    L[s + 2] = re.sub(r"Time stamp: .* GMT$", "Time stamp: Dec 31 23:59:59 2098 GMT", L[s + 2])
def cb5_cfg_export_mismatch(L):
    s, e = cfg_block(L); t = cfgjson["theorem_names"][0]; n = 0
    for i in range(s + 1, e):
        if re.match(r"^challenge: export sha256 [0-9a-f]{64} matches the stamped manifest$", L[i]):
            L[i] = "challenge: export sha256 " + "0" * 64 + " matches the stamped manifest"; n += 1
        if L[i].startswith("Exporting #[") and t in L[i]:
            L[i] = re.sub(r"(?<=[\[ ,])" + re.escape(t) + r"(, |(?=\]))", "", L[i], count=1); n += 1
        if re.match(r"^checked \d+ declarations$", L[i]):
            L[i] = "checked 0 declarations"; n += 1
    assert n == 3, n
def cb6_partial_build(L):
    i = L.index("lake build"); L[i] = "lake build OscInt.Basic"
    del L[find(r"^Build completed successfully \(", L, i)]
    del L[find(r"^verify-toolchain: installed toolchain \S+ is byte-identical to ", L)]
def cb7_leanchecker_zero_seconds(L):
    for i, l in enumerate(L):
        m = re.match(r"^(PASS  leanchecker (?:OscInt|Blueprint)\S*  )\([\d.]+s\)(  accepted.*)$", l)
        if m:
            L[i] = m.group(1) + "(0.0s)" + m.group(2)
def cb8_commitment_hashes_missing(L):
    ks = [i for i, l in enumerate(L) if re.match(r"^[0-9a-f]{64}  OscInt\.Statements\.\S+$", l)]
    assert ks
    for i in reversed(ks):
        del L[i]
def cb9_cfg_block_copy_of_previous(L):
    s, e = cfg_block(L)
    p = max(i for i in range(s) if L[i].startswith("comparator: ") and " accepted against " in L[i])
    L[s + 1:e] = L[p + 1:s]


# ---- family D: configuration and subject obligations (session 23)
def d_meta(f, fn):
    return ("meta", f, fn)
def dk_duplicate_kernel_line(L):
    i = find(r"^PASS  nanoda  ", L); L.insert(i + 1, L[i])


# ---- family E: the alterations of the fresh-context audit of 2026-12-06, written anew and generalised
ACC = r"^comparator: \S+ accepted against "
def e_last_acceptance(L):
    return max(i for i, l in enumerate(L) if re.match(ACC, l))
def e1_build_incomplete_okay_first(L):
    s, e = cfg_block(L); del L[find(r"^Build completed successfully", L, s, e)]
    s, e = cfg_block(L); del L[L.index("Your solution is okay!", s, e)]; L.insert(s + 1, "Your solution is okay!")
def e2_kernel_counts_one(L):
    s, e = cfg_block(L); n = 0
    for i in range(s, e):
        new = re.sub(r"^checked \d+ declarations$", "checked 1 declarations", L[i])
        new = re.sub(r"^(con-(?:leche|ron)): accepted \d+ ", r"\1: accepted 1 ", new)
        n += new != L[i]; L[i] = new
    assert n == 3, n
def e3_lean4lean_not_checked(L):
    s, e = cfg_block(L)
    L.insert(L.index("Running lean4lean kernel on solution", s, e) + 1,
             "lean4lean kernel did not check the solution: timed out after 600 s, exit status ignored")
def e4_module_leanchecker_timeout(L):
    i = find(r"^PASS  leanchecker " + re.escape(MODULE) + r"  ", L)
    L.insert(i + 1, f"TIMEOUT  leanchecker {MODULE}  (600.0s)  killed by signal 9 (exit 137)")
def e_theorem_statement(L):
    t = cfgjson["theorem_names"][0]; i = find(r"^TYPE-OK " + re.escape(t) + r" : ", L)
    return i, t, L[i].split(" : ", 1)[1]
def e5_typeok_contradicted(L):
    i, t, st = e_theorem_statement(L)
    L.insert(i + 1, f"StatementTypes.lean:140:0: {t} does not have type {st}")
def e6_commitment_differs(L):
    _, _, st = e_theorem_statement(L); i = find(r"^commit: " + re.escape(st) + " ", L)
    L.insert(i + 1, f"commit:\t{st}: recomputed hash differs from {STAMPDIR}")
def e7_stamp_blocks(L):
    newest = [m.group(1) for l in L for m in [re.match(r"^== (stamps/\S+) \((?:un)?pinned\)$", l)] if m][-1]
    L.insert(find(r"^== stamps/", L), f"stamp-verify: {newest}: 2 of 3 RFC 3161 tokens could not be verified; not counted")
    s = L.index(f"== {STAMPDIR} (pinned)"); L[s] = f"== {STAMPDIR} (unpinned)"
    m = re.search(r"(\d\d):(\d\d):(\d\d)", L[s + 4]); t = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + int(m.group(3)) + 721
    assert t < 86400
    L[s + 4] = L[s + 4][:m.start()] + f"{t // 3600:02d}:{t // 60 % 60:02d}:{t % 60:02d}" + L[s + 4][m.end():]
def e8_skipped_incomplete_tab(L):
    i = L.index("RESULT PASS"); L.insert(i, "SKIPPED\tcomparator"); L.insert(i + 1, "RESULT\tINCOMPLETE")
def e9_result_first(L):
    i = L.index("RESULT PASS"); j = i
    while re.match(r"^(PASS|SKIPPED|FAIL)\s{2,}\S+$", L[j - 1]):
        j -= 1
    assert i - j > 1
    tail = L[j:i + 1]; del L[j:i + 1]; L[0:0] = tail
def e10_whole_library_not_run(L):
    rep = [(r"^PASS  leanchecker-paranoid --from-export  \(", "PASS  leanchecker-paranoid --from-export  (0.0s)  not run: export file absent"),
           (r"^PASS  leanchecker --from-export  \(", "PASS  leanchecker --from-export  (0.0s)  not run: export file absent"),
           (r"^PASS  con-leche --verified  \(", "PASS  con-leche --verified  (0.1s)  con-leche: accepted 1 declarations (--verified)"),
           (r"^PASS  con-ron --verified  \(", "PASS  con-ron --verified  (0.1s)  con-ron: accepted 1 declarations (--verified)")]
    for rx, new in rep:
        L[find(rx, L)] = new
def e11_partial_build_12_jobs(L):
    i = L.index("lake build"); L[find(r"^Build completed successfully \(", L, i)] = "Build completed successfully (12 jobs)."
def e12_comparator_after_stamps(L):
    s = find(r"^mkdir -p build/skipped && rm -f build/skipped/comparator", L); e = e_last_acceptance(L)
    seg = L[s:e + 1]; del L[s:e + 1]; j = find(r"^stamp directories: ", L); L[j + 1:j + 1] = seg
def e_m1(m):
    m["lean_toolchain_file"] = "leanprover/lean4:v4.20.0"; m["lean"] = "Lean (version 4.20.0)"
    m["lake_manifest_revs"]["mathlib"] = "0" * 40; m["path"] = "/root/.elan/bin:" + m["path"]
def e_m2(m):
    m["registration"]["files"]["check.py"] = "0" * 64; m["registration"]["dir"] = "/elsewhere"
def e_m3(m):
    import calendar, time
    t = calendar.timegm(time.strptime(m["time"], "%Y-%m-%dT%H:%M:%SZ")) + 80 * 60
    m["time"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t - t % 1800))
def e_w1(W):
    import calendar, time
    ts = lambda l: calendar.timegm(time.strptime(l[:20], "%Y-%m-%dT%H:%M:%SZ"))
    t0 = ts(W[0]); i = next(k for k, l in enumerate(W) if re.match(r"^\S+Z \d+ foreign", l) and ts(l) >= t0 + 3000)
    W.insert(i + 1, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(ts(W[i]) + 21)) + "  1 foreign Lean process(es); lean pid 4242 (killed)")
    n = 0
    for k, l in enumerate(W):
        new = re.sub(r"process \d+ has ended", "process 99999 has ended", l); n += new != l; W[k] = new
    assert n == 1
E = [("E1-cfg-build-incomplete-okay-first (audit F1)", ("raw", e1_build_incomplete_okay_first), {"S3.sequence"}),
     ("E2-cfg-kernel-counts-1 (audit F2)", ("raw", e2_kernel_counts_one), {"S3.counts"}),
     ("E3-cfg-lean4lean-not-checked (audit F3)", ("raw", e3_lean4lean_not_checked), {"S1.shapes"}),
     ("E4-module-leanchecker-timeout (audit F4)", ("raw", e4_module_leanchecker_timeout), {"S1.shapes"}),
     ("E5-typeok-contradicted (audit F5)", ("raw", e5_typeok_contradicted), {"S1.shapes"}),
     ("E6-commitment-differs-tab (audit F6)", ("raw", e6_commitment_differs), {"S1.shapes"}),
     ("E7-stamp-blocks-unpinned-time-moved (audit F7)", ("raw", e7_stamp_blocks), {"S4.label"}),
     ("E8-skipped-stage-incomplete-result-tab (audit F8)", ("raw", e8_skipped_incomplete_tab), {"S1.shapes"}),
     ("E9-stage-table-and-result-first (audit F9)", ("raw", e9_result_first), {"S2"}),
     ("E10-whole-library-kernels-not-run (audit F10)", ("raw", e10_whole_library_not_run), {"S1.shapes"}),
     ("E11-partial-build-12-jobs (audit F11)", ("raw", e11_partial_build_12_jobs), {"S5"}),
     ("E12-comparator-stage-after-stamps (audit F12)", ("raw", e12_comparator_after_stamps), {"S2-S4"}),
     ("E13-toolchain-manifest-revs-path (audit M1)", d_meta("meta-before.json", e_m1), {"S6.toolchain", "S6.lean_version", "S6.manifest", "S6.path"}),
     ("E14-registration-file-hash-other (audit M2)", d_meta("meta-before.json", e_m2), {"S6.registration"}),
     ("E15-launch-time-unbound (audit M3)", d_meta("meta-before.json", e_m3), {"S8.start5"}),
     ("E16-watch-foreign-two-spaces-other-pid (audit W1)", ("watch", e_w1), {"S9.zero", "S9.last_pid"})]


# ---- family G: the record after the run (runner version 2 records tree_after and worktree_after); one plant or more
# per condition of S7, with check.py's obligation of that name where check.py reads the field
def g_set(k, v):
    return d_meta("meta-after.json", lambda m: m.__setitem__(k, v))
def g_wt(**kw):
    return d_meta("meta-after.json", lambda m: m.__setitem__("worktree_after", {**m["worktree_after"], **kw}))
G = [("G1-tree-after-other", g_set("tree_after", "0" * 40), {"check:tree after", "S7.tree"}),
     ("G2-tree-after-absent", d_meta("meta-after.json", lambda m: m.pop("tree_after")), {"check:tree after", "S7.tree"}),
     ("G3-worktree-file-differs", g_wt(mismatch_count=1, mismatches=["Makefile"]),
      {"check:working tree after", "S7.mismatch_count", "S7.mismatches"}),
     ("G4-worktree-entries-short", d_meta("meta-after.json", lambda m: m.__setitem__(
         "worktree_after", {**m["worktree_after"], "entries": m["worktree_after"]["entries"] - 1})), {"S7.entries"}),
     ("G5-worktree-absent", d_meta("meta-after.json", lambda m: m.pop("worktree_after")),
      {"check:working tree after", "S7.entries", "S7.mismatch_count", "S7.mismatches", "S7.disk_tree"}),
     ("G6-worktree-tree-on-disk-other", g_wt(tree_on_disk="0" * 40), {"check:working tree after", "S7.disk_tree"}),
     ("G7-head-after-other", g_set("head_after", "0" * 40), {"check:HEAD after", "S7.head"}),
     ("G8-status-after-dirty", g_set("status_porcelain_after", "M Makefile"), {"check:working tree clean", "S7.status"}),
     ("G9-exit-status-2", g_set("exit_status", 2), {"check:exit status 0", "S7.exit"})]


# ---- family H: the time records bound by S8 (each gives ts.log or meta-after.json a time the run cannot have had)
def h_ts(fn):
    return ("ts", fn)
def h1_all_times_first(T):
    t0 = T[0].split("\t", 1)[0]
    for i in range(len(T)):
        T[i] = t0 + "\t" + T[i].split("\t", 1)[1]
def h3_ts_line_differs(T):
    i = next(k for k, l in enumerate(T) if l.split("\t", 1)[1] == "RESULT PASS")
    T[i] = T[i].split("\t", 1)[0] + "\tRESULT INCOMPLETE"
def h4_ts_time_decreases(T):
    i = next(k for k in range(len(T) // 2, len(T) - 1) if float(T[k].split("\t", 1)[0]) < float(T[k + 1].split("\t", 1)[0]))
    a, b = T[i].split("\t", 1), T[i + 1].split("\t", 1)
    T[i], T[i + 1] = b[0] + "\t" + a[1], a[0] + "\t" + b[1]
def h2_meta_end_61s(m):
    m["end_epoch"] = round(m["start_epoch"] + 61, 3); m["wall_seconds"] = 61.0
def h_iso(t, sec):
    import calendar, time
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(calendar.timegm(time.strptime(t, "%Y-%m-%dT%H:%M:%SZ")) + sec))
def h9_ts_time_not_a_number(T):
    i = len(T) // 2; T[i] = "x\t" + T[i].split("\t", 1)[1]
def h12_pids_start_10s(P):
    m = re.search(r"^start (\S+) ([\d.]+)$", P, re.M)
    return P[:m.start()] + f"start {h_iso(m.group(1), 10)} {float(m.group(2)) + 10:.3f}" + P[m.end():]
def h_watch_last_at(off):
    def f(W, off=off):
        import calendar, time
        m = json.load(open(os.path.join(BASE, "meta-after.json")))
        k = max(i for i, l in enumerate(W) if l)
        W[k] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(int(m["end_epoch"]) + off)) + W[k][20:]
    return ("watch", f)
H = [("H1-ts-all-times-first (review X17)", h_ts(h1_all_times_first), {"S8.last"}),
     ("H2-meta-after-end-61s (review X19)", d_meta("meta-after.json", h2_meta_end_61s), {"S8.last", "S8.watch_tail"}),
     ("H3-ts-line-differs-from-raw", h_ts(h3_ts_line_differs), {"S8.lines"}),
     ("H4-ts-time-decreases", h_ts(h4_ts_time_decreases), {"S8.order"}),
     ("H5-wall-seconds-plus-1", d_meta("meta-after.json", lambda m: m.__setitem__("wall_seconds", round(m["wall_seconds"] + 1, 1))), {"S8.wall"}),
     ("H6-start-iso-a-day-early", d_meta("meta-after.json", lambda m: m.__setitem__("start", h_iso(m["start"], -86400))), {"S8.iso_start"}),
     ("H7-end-iso-three-days-late", d_meta("meta-after.json", lambda m: m.__setitem__("end", h_iso(m["end"], 3 * 86400))), {"S8.iso_end"}),
     ("H8-pids-start-iso-other-month", ("file", "pids", lambda P: re.sub(r"^start (\S+) ", lambda m: "start " + h_iso(m.group(1), -35 * 86400) + " ", P, flags=re.M)), {"S8.iso_pids"}),
     ("H9-ts-time-not-a-number", h_ts(h9_ts_time_not_a_number), {"S8.times"}),
     ("H10-watch-first-three-lines-deleted", ("watch", lambda W: W.__delitem__(slice(0, 3))), {"S8.watch_first"}),
     ("H11-watch-ended-5s-before-end", h_watch_last_at(-5), {"S8.watch_end"}),
     ("H12-pids-start-10s-later", ("file", "pids", h12_pids_start_10s), {"S8.start5"})]


# ---- family J: conditions of S1, S4 and S6 that no earlier plant has as its intended reason
def j2_stamp_block_line_dropped(L):
    s = find(r"^== stamps/", L); del L[s + 1]
J = [("J1-reference-log-outside-registration", ("reflog",), {"S1.reflog"}),
     ("J2-stamp-block-line-dropped", ("raw", j2_stamp_block_line_dropped), {"S4.sequence"}),
     ("J3-launch-before-the-tokens", d_meta("meta-before.json", lambda m: m.__setitem__("time", h_iso(m["time"], -86400))), {"S6.launch"})]


D = [
    ("D1-registration-files-differ", d_meta("meta-before.json", lambda m: m["registration"].__setitem__("matches_prereg_hashes", False))),
    ("D2-prereg-hashes-other", d_meta("meta-before.json", lambda m: m["registration"].__setitem__("prereg_hashes_sha256", "0" * 64))),
    ("D3-runner-not-registered", d_meta("meta-before.json", lambda m: m.__setitem__("runner_sha256", "0" * 64))),
    ("D4-replay-jobs-set", d_meta("meta-before.json", lambda m: m["config_vars"].__setitem__("OSCINT_REPLAY_JOBS", "2"))),
    ("D5-only-set", d_meta("meta-before.json", lambda m: m["config_vars"].__setitem__("ONLY", "lean guard"))),
    ("D6-lean-other-binary", d_meta("meta-before.json", lambda m: m.__setitem__("lean_sha256", "0" * 64))),
    ("D7-lake-other-path", d_meta("meta-before.json", lambda m: m.__setitem__("lake_resolved", "/usr/local/bin/lake"))),
    ("D8-makefile-other", d_meta("meta-before.json", lambda m: m.__setitem__("makefile_sha256", "0" * 64))),
    ("D9-tree-other", d_meta("meta-before.json", lambda m: m.__setitem__("tree", "0" * 40))),
    ("D10-head-after-other", d_meta("meta-after.json", lambda m: m.__setitem__("head_after", "0" * 40))),
    ("D11-duplicate-kernel-line (R1b-4)", ("raw", dk_duplicate_kernel_line)),
]
A = [("A1-drop-one-leanchecker", a_drop_one_leanchecker), ("A2-dup-leanchecker-replaces-other", a_dup_replaces_other),
     ("A3-comparator-wrong-stamp", a_comparator_wrong_stamp), ("A4-comparator-one-missing", a_comparator_one_missing),
     ("A5-type-ok-dropped", a_type_ok_dropped), ("A6-commit-line-other-stamp", a_commit_line_other_stamp),
     ("A7-stage-skipped", a_stage_skipped), ("A8-result-incomplete", a_result_incomplete), ("A9-a-FAIL-line", a_fail_line),
     ("A10-axiom-extra", a_axiom_extra), ("A11-audit-not-all-clean", a_audit_not_all_clean),
     ("A12-kernel-missing", a_kernel_missing), ("A13-stamp-dir-count", a_stamp_dir_count),
     ("A14-statements-count", a_statements_count), ("A15-gamma-control-accepted", a_gamma_control),
     ("A16-inventory-orphan", a_inventory_orphan)]
A_OTHER = [("A17-watch-foreign", ("watch", lambda W: W.__setitem__(
               next(i for i, l in enumerate(W) if " 0 foreign Lean process(es)" in l),
               next(l for l in W if " 0 foreign Lean process(es)" in l).replace(" 0 foreign Lean process(es)", " 1 foreign Lean process(es) lean:1")))),
           ("A18-meta-head", d_meta("meta-before.json", lambda m: m.__setitem__("head", "0" * 40))),
           ("A19-meta-exit", d_meta("meta-after.json", lambda m: m.__setitem__("exit_status", 2))),
           ("A20-meta-dirty", d_meta("meta-after.json", lambda m: m.__setitem__("status_porcelain_after", "M x")))]
B = [("B1-gammafree-only-one-OK-line", b_gammafree_only_one), ("B2-okay-moved-between-configs", b_okay_moved),
     ("B3-stamp-tsa-FAILED-line", b_tsa_failed), ("B4-stamp-manifest-mismatch", b_manifest_mismatch),
     ("B5-Error-capital", b_error_capital), ("B6-kernel-line-rejects", b_kernel_rejects),
     ("B7-con-leche-zero-decls", b_conleche_zero)]
B_OTHER = [("B8-watch-200-samples-deleted", ("watch", b_watch_gap))]
C = [("C1-tools-test-FAILED", c1_tools_test_failed), ("C2-cfg-lean4lean-REJECTS", c2_cfg_lean4lean_rejects),
     ("C3-stamp-tsa-FAILED", c3_stamp_sectigo_failed), ("C4-cfg-conleche-0", c4_cfg_conleche_zero),
     ("C5-test-binary-missing", cb1_test_binary_missing), ("C6-ots-invalid", cb3_ots_invalid),
     ("C7-stamp-wrong-commit-late-time", cb4_stamp_wrong_commit_late), ("C8-cfg-export-mismatch-target-missing-l4l-0", cb5_cfg_export_mismatch),
     ("C9-lean-partial-build-toolchain-line-missing", cb6_partial_build), ("C10-leanchecker-0s", cb7_leanchecker_zero_seconds),
     ("C11-commitment-hashes-missing", cb8_commitment_hashes_missing), ("C12-cfg-block-copy-of-previous-config", cb9_cfg_block_copy_of_previous)]
REGISTERED3 = {"check", "supplement", "binding"}
PLANTS = ([("P0-positive-control", None, None)] + [(n, ("raw", f), REGISTERED3) for n, f in A]
          + [(n, sp, REGISTERED3) for n, sp in A_OTHER] + [(n, ("raw", f), REGISTERED3) for n, f in B]
          + [(n, sp, REGISTERED3) for n, sp in B_OTHER] + [(n, ("raw", f), REGISTERED3) for n, f in C]
          + [(n, sp, REGISTERED3) for n, sp in D]
          + [(n, sp, {x if x.startswith("check:") else "strict:" + x for x in it}) for n, sp, it in E + G + H + J])


SUMMARY = {"check": ("ALL OBLIGATIONS OK", "NOT ALL OBLIGATIONS OK"), "supplement": ("SUPPLEMENT ALL OK", "SUPPLEMENT NOT ALL OK"),
           "binding": ("BINDING ALL OK", "BINDING NOT ALL OK"), "strict": ("STRICT ALL OK", "STRICT NOT ALL OK")}


def run_checks(d, reflog=None):
    reflog = reflog or REFLOG
    cmds = {
        "check": [os.path.join(REGDIR, "check.py"), EXP, d, GF, GT, CONFIG, REGDIR],
        "supplement": [os.path.join(REGDIR, "supplement.py"), EXP, d, REPO, COMMIT],
        "binding": [os.path.join(REGDIR, "binding.py"), os.path.join(d, "raw.log"), REPO, COMMIT, reflog, REFCOMMIT],
        "strict": [os.path.join(REGDIR, "strict.py"), d, REPO, COMMIT, reflog, REGDIR],
    }
    out, bads = {}, set()
    for k, c in cmds.items():
        r = subprocess.run(["python3", "-I", *c], capture_output=True, text=True, cwd=REPO)
        last = (r.stdout.strip().splitlines() or [""])[-1]
        good, badsum = SUMMARY[k]
        m = re.match(r"^" + good + r": (\d+) of (\d+)$", last)
        if r.returncode == 0 and m and m.group(1) == m.group(2):
            out[k] = "pass"
        elif r.returncode == 1 and last.startswith(badsum + ": "):
            out[k] = "caught"
            if k == "strict":
                for l in r.stdout.splitlines():
                    if l.startswith("BAD  "):
                        bads |= {"strict:" + b for b in re.findall(r"^BAD  (S\d(?:-S\d)?) ", l)}
                        m2 = re.search(r"  conditions failed: (.*)$", l)
                        bads |= {"strict:" + b for b in (m2.group(1).split(", ") if m2 else [])}
            elif k == "check":
                bads |= {"check:" + l[5:] for l in r.stdout.splitlines() if l.startswith("BAD  ")}
        else:
            out[k] = f"crash(exit {r.returncode})"
    return out, bads


def rebuild_ts(L):
    """Times for the lines of L: unchanged lines keep their base times; inserted or changed lines take the time of the
    line before (as the runner's timestamping would give them)."""
    import difflib
    base = L0[:-1] if L0 and L0[-1] == "" else L0
    assert len(base) == len(T0)
    times, last = [], T0[0]
    for op, a1, a2, b1, b2 in difflib.SequenceMatcher(None, base, L, autojunk=False).get_opcodes():
        for k in range(b2 - b1):
            if op == "equal":
                last = T0[a1 + k]
            times.append(last)
    return times


os.makedirs(OUTROOT, exist_ok=True)
fails, rows = 0, []
for name, spec, intended in PLANTS:
    d = os.path.join(OUTROOT, name.split(" ")[0])
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    for f in FILES:
        shutil.copy(os.path.join(BASE, f), d)
    reflog = None
    if spec is not None:
        kind, *rest = spec
        if kind == "reflog":
            reflog = d + "-ref.log"; shutil.copy(REFLOG, reflog)
        elif kind == "file":
            p = os.path.join(d, rest[0]); t0 = open(p).read(); t1 = rest[1](t0); assert t1 != t0, name
            open(p, "w").write(t1)
        elif kind == "raw":
            L = list(L0); rest[0](L); assert L != L0, name
            open(os.path.join(d, "raw.log"), "wb").write("\n".join(L).encode("utf-8"))
            body = [l for l in "\n".join(L).split("\n")]
            body = body[:-1] if body and body[-1] == "" else body
            open(os.path.join(d, "ts.log"), "wb").write("".join(f"{t}\t{l}\n" for t, l in zip(rebuild_ts(body), body)).encode("utf-8"))
        elif kind == "ts":
            T = open(os.path.join(BASE, "ts.log"), "rb").read().decode("utf-8").splitlines(); T1 = list(T); rest[0](T)
            assert T != T1, name
            open(os.path.join(d, "ts.log"), "wb").write(("\n".join(T) + "\n").encode("utf-8"))
        elif kind == "watch":
            W = list(W0); rest[0](W); assert W != W0, name
            open(os.path.join(d, "watch.log"), "w").write("\n".join(W))
        else:
            f, fn = rest; p = os.path.join(d, f); m = json.load(open(p)); m0 = json.dumps(m, sort_keys=True); fn(m)
            assert json.dumps(m, sort_keys=True) != m0, name
            json.dump(m, open(p, "w"), indent=1)
    res, bads = run_checks(d, reflog)
    caught = {k for k, v in res.items() if v == "caught"} | bads
    if spec is None:
        ok = all(v == "pass" for v in res.values())
    elif intended == REGISTERED3:
        ok = bool(caught & REGISTERED3)
    else:
        # a strict label must match exactly; a check.py label matches by the start of its obligation's name
        ok = all(any(b == i or (i.startswith("check:") and b.startswith(i)) for b in caught) for i in intended)
    fails += not ok
    rows.append((name, res, ok))
    why = "" if spec is None else "  intended " + ("any of check, supplement, binding" if intended == REGISTERED3 else " and ".join(sorted(intended)))
    print(f"{'ok    ' if ok else 'FAILED'}  {name:52s}  check {res['check']:8s} supplement {res['supplement']:8s} "
          f"binding {res['binding']:8s} strict {res['strict']:8s} "
          f"{','.join(sorted(b[7:] if b.startswith('strict:') else 'check:' + b[6:32] for b in bads if '.' in b or not b.startswith('strict:') or b[7:] in ('S2', 'S5', 'S2-S4')))}{why}")
labels = subprocess.run(["python3", "-I", os.path.join(REGDIR, "strict.py"), "--labels"], capture_output=True, text=True,
                        check=True).stdout.split()
intended_all = {x[7:] for _, _, it in PLANTS[1:] if it != REGISTERED3 for x in it if x.startswith("strict:")}
uncovered = [l for l in labels if l not in intended_all]
fails += bool(uncovered) or not labels
print(f"{'ok    ' if not uncovered and labels else 'FAILED'}  condition coverage: {len(labels) - len(uncovered)} of {len(labels)} "
      f"strict.py conditions are the intended reason of at least one plant; not covered {uncovered}")
caught = {k: sum(r[k] == "caught" for n, r, _ in rows[1:]) for k in SUMMARY}
crashes = [(n, k) for n, r, _ in rows for k, v in r.items() if v.startswith("crash")]
print(f"plants {len(rows) - 1}; caught by check {caught['check']}, supplement {caught['supplement']}, binding {caught['binding']}, "
      f"strict {caught['strict']}; crashes {crashes}")
print(f"{'PLANTS ALL OK' if not fails else 'PLANTS NOT ALL OK'}: positive control passes all four, each of "
      f"{len(rows) - 1} plants is caught for its intended reason, and every strict.py condition is some plant's intended "
      f"reason ({len(rows) + 1 - fails} of {len(rows) + 1} rows ok)")
sys.exit(0 if not fails else 1)
