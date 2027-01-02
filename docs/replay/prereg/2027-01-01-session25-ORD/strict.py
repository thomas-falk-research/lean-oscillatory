#!/usr/bin/env python3
"""Strict structural check of a replay output directory, version 2 (owner decision of 2026-12-06: registered with the
three replay-obligation checks from the next replay on). Version 1 (docs/replay/prereg/2026-12-05-session23-USIM-posthoc/
strict.py) was written after the session-23 run and after the fresh-context audit of 2026-12-06, which built 16
altered copies of that run that pass the three registered checks. Version 2 differs as follows. S1 also requires the
reference log to be a regular file directly in REGDIR (whose files verify_reg.py binds to the time-stamped list). S7
also requires runner version 2's "tree_after" (redundant with HEAD by content addressing; a consistency check of the
record) and its "worktree_after" (the working-tree content after the run, hashed on disk without git's stat cache, and
the tree id that content gives) to match COMMIT; an absent field fails. S8 also binds ts.log's times, the ISO and epoch
times, the end and wall time of meta-after and the watcher's span to each other. The section test of S2-S4 is explicit
(SectionError), and any other exception is a crash, not a finding; on a section error the run reports 7 obligations.
Each obligation is a list of labelled conditions (LABELS), and a BAD line names the conditions that failed.
Like the other checks, it is not exhaustive protection against manipulated evidence: it compares the evidence with an
accepted reference run and with git objects, and an alteration that keeps every line's shape, every order, every
count and every binding it reads is not detected.

Usage: strict.py OUT REPO COMMIT REFLOG REGDIR
  OUT     replay output directory (raw.log, ts.log, meta-before.json, meta-after.json, watch.log, pids)
  REPO    git repository holding COMMIT
  REFLOG  an accepted earlier replay log (here the session-22 log of eb0fb79, SHA-256 128df112...decd)
  REGDIR  the registration directory (PREREG-HASHES.txt and the three .tsr tokens)

Idea: a complete run prints the same kinds of lines, in the same order, as the accepted reference run; only names,
counts, hashes and times differ. Each line is normalised (hashes, identifiers, configuration names, stamp paths,
export paths, paths under /root, numbers and month names replaced by placeholders), and:
  S1  every normalised line of OUT occurs in the reference; REFLOG is a regular file (not a link) directly in REGDIR;
  S2  the skeleton (the normalised log with the comparator section and the stamp section each replaced by one token,
      and consecutive repeats collapsed) equals the reference's skeleton, so stages, lines and their order match;
  S3  every comparator block, without lean4lean's informational timing lines ("[anonymous]:thmDecl X: lean4lean took
      N", present in some blocks of both runs; their exact form is held by S1), has exactly the normalised line
      sequence of the reference's blocks (which are then all equal), and its lean4lean, con-leche and con-ron counts exceed the length of its export list, with con-leche = con-ron;
  S4  every stamp block has exactly the reference's normalised sequence (with the label read apart), and is labelled pinned exactly when its
      directory is named in stamps/pins.txt at COMMIT;
  S5  the build of the lean stage reports at least as many jobs as the commit has OscInt and Blueprint modules, and
      the whole-library kernel lines each have the reference's normalised form (checked by S1 and S2);
  S6  meta-before: the toolchain file, the lean version and the manifest revisions equal those of COMMIT; PATH starts
      with the registered lean directory; every registration file hash recorded at the launch equals PREREG-HASHES.txt
      (not only the runner's own flag); the launch time is later than every token time;
  S7  meta-after: HEAD = COMMIT, the tree after the run = the tree of COMMIT, the working-tree content after the run
      (runner version 2's "worktree_after": every entry of the tree hashed on disk) = every entry of COMMIT's tree, the
      tree id of the content on disk = the tree of COMMIT, a clean status, exit 0;
  S8  ts.log has the same lines as raw.log, and the launch time (meta-before), the start (meta-after), the start in
      pids and the first time of ts.log agree within 5 s (all four come from the machine clock); ts.log's times never
      decrease, its last time is at most 120 s before meta-after's end and 1 s after it, wall_seconds = end - start,
      each ISO time (start and end of meta-after, start of pids) is its epoch time rounded down, and the watcher's
      timed lines span the run (first within 120 s of the start, last at or after the end's second and at most 300 s
      later); the middle of ts.log is bound only by its order and its two ends;
  S9  watch.log: every line but the last is a sample in the exact form (single spaces) with 0 foreign processes, and
      the last line names make's pid from `pids`.
Prints OK or BAD per check; exits 0 only if all are OK. Stdlib only, plus openssl for the token times."""
import json, os, re, subprocess, sys, calendar, math, time

# Every condition this script can fail, by label. An obligation fails when one of its conditions fails, and its BAD
# line ends with "conditions failed: " and the failed labels. `strict.py --labels` prints this list; plants.py requires
# each label to be the intended reason of at least one plant, so removing any condition fails the calibration.
LABELS = ["S1.shapes", "S1.reflog", "S2", "S2-S4", "S3.sequence", "S3.counts", "S4.sequence", "S4.label", "S5",
          "S6.toolchain", "S6.lean_version", "S6.manifest", "S6.path", "S6.registration", "S6.launch",
          "S7.head", "S7.tree", "S7.entries", "S7.mismatch_count", "S7.mismatches", "S7.disk_tree", "S7.status", "S7.exit",
          "S8.lines", "S8.times", "S8.start5", "S8.order", "S8.last", "S8.wall", "S8.iso_start", "S8.iso_end",
          "S8.iso_pids", "S8.watch_first", "S8.watch_end", "S8.watch_tail", "S9.zero", "S9.last_pid"]
if sys.argv[1:] == ["--labels"]:
    print("\n".join(LABELS)); sys.exit(0)
OUT, REPO, COMMIT, REFLOG, REGDIR = sys.argv[1:6]
git = lambda *a: subprocess.run(["git", "-C", REPO, *a], capture_output=True, text=True, check=True).stdout
res = []


def ob(name, conds, detail=""):
    """conds: a list of (label, bool); the obligation is OK when every condition holds."""
    assert all(l in LABELS for l, _ in conds)
    failed = [l for l, v in conds if not v]
    res.append(not failed)
    print(("OK   " if not failed else "BAD  ") + name + (("  " + detail) if detail else "")
          + (("  conditions failed: " + ", ".join(failed)) if failed else ""))


def iso_within(iso, epoch):
    """The ISO time (whole seconds) is the epoch time rounded down, as the runner writes it (epoch rounded to 3 places)."""
    try:
        return 0 <= epoch - calendar.timegm(time.strptime(iso, "%Y-%m-%dT%H:%M:%SZ")) < 1.001
    except (TypeError, ValueError):
        return False


def norm(l):
    # Wall time selects different slow declarations on different machines.
    # Require the exact timing syntax. targets.py checks the name, position and duration.
    if re.fullmatch(r"\[anonymous\]:thmDecl \S+: lean4lean took [1-9]\d*", l):
        return "[anonymous]:thmDecl <THM>: lean4lean took <N>"
    l = re.sub(r"Exporting #\[.*\] from \S+", "Exporting <LIST>", l)
    l = re.sub(r"\b[0-9a-f]{12,64}\b", "<H>", l)
    l = re.sub(r"(?:OscInt|Blueprint|Challenge)(?:\.[\w'.]+)*", "<ID>", l)
    l = re.sub(r"comparator(?:-[A-Za-z0-9]+)?\.json", "<CFG>", l)
    l = re.sub(r"\./build/challenge/\S+\.ndjson", "<EXP>", l)
    l = re.sub(r"stamps/\d{8}T\d{6}Z-<H>", "<STAMP>", l)
    # Three explicit installation roots (including the calibration reference). The subject's own path is checked again in targets.py.
    for root in ("/root/.elan/toolchains/leanprover--lean4---v4.35.0", "/root/lean/lean-4.35.0-linux", "/workspace/private/pr41-audit/local/lean-4.35.0-linux"):
        l = l.replace("installed toolchain " + root + " is byte-identical", "installed toolchain <PATH> is byte-identical")
    l = re.sub(r"\d+(?:\.\d+)?", "<N>", l)
    l = re.sub(r"(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec) +<N>", "<MON> <N>", l)
    return l


class SectionError(Exception):
    """The log does not have the comparator section followed by the stamp section (an explicit finding, not a crash)."""


def first(pred, L, what):
    for i, l in enumerate(L):
        if pred(i, l):
            return i
    raise SectionError(what)


def sections(L):
    """(comparator blocks, stamp blocks, skeleton) of a log. Raises SectionError when a section boundary is missing or
    out of order; any other exception is a defect of this script and is not caught."""
    s = first(lambda i, l: "tools/target/release/challenge check-all" in l, L, "no comparator section start")
    e = first(lambda i, l: i > s and l.startswith("PASS  ") is False and re.match(r"^stamp-verify|^mkdir -p build/skipped && rm -f build/skipped/stamp-verify", l) is not None,
              L, "no stamp-verify section after the comparator section")
    blocks, cur = [], []
    for i in range(s + 1, e):
        cur.append(L[i])
        if re.match(r"^comparator: \S+ accepted against \S+$", L[i]):
            blocks.append(cur); cur = []
    acc = [i for i in range(s + 1, e) if re.match(r"^comparator: \S+ accepted against \S+$", L[i])]
    if not acc:
        raise SectionError("no comparator acceptance between the comparator section start and stamp-verify")
    last = max(acc)
    hs = [i for i, l in enumerate(L) if re.match(r"^== stamps/\S+ \((?:pinned|unpinned)\)$", l)]
    se = first(lambda i, l: l.startswith("stamp directories:"), L, "no 'stamp directories:' line")
    if not hs or min(hs) < e or se < max(hs):
        raise SectionError("stamp blocks missing, before stamp-verify, or after the stamp summary")
    sblocks = [L[a:b] for a, b in zip(hs, hs[1:] + [se])]
    skel = []
    for i, l in enumerate(L):
        if s < i <= last:
            tok = "<COMPARATOR BLOCKS>"
        elif hs and hs[0] <= i < se:
            tok = "<STAMP BLOCKS>"
        else:
            tok = norm(l)
        if not skel or skel[-1] != tok:
            skel.append(tok)
    return blocks, sblocks, skel


L = open(os.path.join(OUT, "raw.log"), "rb").read().decode("utf-8", "replace").splitlines()
R = open(REFLOG, "rb").read().decode("utf-8", "replace").splitlines()
refshapes = set(map(norm, R))
unknown = [l for l in L if norm(l) not in refshapes]
refreg = (os.path.isfile(REFLOG) and not os.path.islink(REFLOG)
          and os.path.realpath(os.path.dirname(os.path.abspath(REFLOG))) == os.path.realpath(REGDIR))
ob("S1 every line has a shape the accepted reference log has; the reference log is a regular file directly in REGDIR",
   [("S1.shapes", not unknown), ("S1.reflog", refreg)], f"{len(unknown)} unknown: {[u[:90] for u in unknown[:3]]}; reference {REFLOG}")
try:
    rb, rs, rk = sections(R)
    b, sb, sk = sections(L)
    ob("S2 skeleton (stages, lines, order) equals the reference's", [("S2", sk == rk)],
       "" if sk == rk else f"first difference at {next((i for i, (x, y) in enumerate(zip(sk, rk)) if x != y), min(len(sk), len(rk)))}: "
       f"{sk[next((i for i, (x, y) in enumerate(zip(sk, rk)) if x != y), min(len(sk), len(rk)) - 1)][:80]!r}")
    TIMING = re.compile(r"^\[anonymous\]:thmDecl \S+: lean4lean took [\d.]+\S*$")
    shape = lambda x: tuple(norm(l) for l in x if not TIMING.match(l))
    tmpl = {shape(x) for x in rb}
    bad = []
    for x in b:
        name = re.match(r"^comparator: (\S+)", x[-1]).group(1)
        if shape(x) not in tmpl:
            bad.append((name, "sequence")); continue
        ex = next(l for l in x if l.startswith("Exporting #["))
        nexp = len(re.match(r"^Exporting #\[(.*)\] from ", ex).group(1).split(", "))
        l4l = [int(m.group(1)) for l in x for m in [re.match(r"^checked (\d+) declarations$", l)] if m]
        con = [int(m.group(1)) for l in x for m in [re.match(r"^con-(?:leche|ron): accepted (\d+) declarations", l)] if m]
        if not (len(l4l) == 1 and len(con) == 2 and con[0] == con[1] and min(l4l + con) > nexp):
            bad.append((name, f"counts l4l {l4l} con {con} export list {nexp}"))
    ob("S3 every comparator block has the reference's line sequence; kernel counts exceed the export list, con-leche = con-ron",
       [("S3.sequence", len(tmpl) == 1 and bool(b) and not [x for x in bad if x[1] == "sequence"]),
        ("S3.counts", not [x for x in bad if x[1] != "sequence"])], f"{len(b)} blocks; reference templates {len(tmpl)}; problems {bad[:3]}")
    sshape = lambda x: tuple(norm(re.sub(r"\((?:pinned|unpinned)\)$", "(LABEL)", l)) for l in x)
    stmpl = {sshape(x) for x in rs}
    pinned = set(re.findall(r"^\S+ (stamps/\S+)$", git("show", f"{COMMIT}:stamps/pins.txt"), re.M))
    sseq, slab = [], []
    for x in sb:
        m = re.match(r"^== (stamps/\S+) \((pinned|unpinned)\)$", x[0])
        if sshape(x) not in stmpl:
            sseq.append(m.group(1))
        if (m.group(2) == "pinned") != (m.group(1) in pinned):
            slab.append(m.group(1))
    ob("S4 every stamp block has the reference's line sequence and the right pinned label",
       [("S4.sequence", len(stmpl) == 1 and bool(sb) and not sseq), ("S4.label", not slab)],
       f"{len(sb)} blocks; reference templates {len(stmpl)}; problems {(sseq + slab)[:3]}")
except SectionError as e:
    ob("S2-S4 sections found", [("S2-S4", False)], str(e))
mods = [f for f in git("ls-tree", "-r", "--name-only", COMMIT).splitlines() if f.endswith(".lean") and f.split("/")[0] in ("OscInt", "Blueprint")]
i = L.index("lake build") if "lake build" in L else -1
jobs = [int(m.group(1)) for l in L[i:i + 400] for m in [re.match(r"^Build completed successfully \((\d+) jobs\)\.$", l)] if m][:1] if i >= 0 else []
ob("S5 the lean stage's build reports at least as many jobs as the commit has modules", [("S5", bool(jobs) and jobs[0] >= len(mods))], f"{jobs} vs {len(mods)} modules")
mb = json.load(open(os.path.join(OUT, "meta-before.json")))
ma = json.load(open(os.path.join(OUT, "meta-after.json")))
man = json.loads(git("show", f"{COMMIT}:lake-manifest.json"))
tc = git("show", f"{COMMIT}:lean-toolchain").strip()
ver = re.search(r"v(\d+\.\d+\.\d+)$", tc).group(1)
want_files = dict((n, h) for h, n in (l.split("  ", 1) for l in open(os.path.join(REGDIR, "PREREG-HASHES.txt")).read().splitlines()))
tok = []
for t in ["freetsa", "digicert", "sectigo"]:
    txt = subprocess.run(["openssl", "ts", "-reply", "-text", "-in", os.path.join(REGDIR, t + ".tsr")], capture_output=True, text=True).stdout
    m = re.search(r"^Time stamp: (\w+ +\d+ \d\d:\d\d:\d\d)(\.\d{1,6})?( \d+) GMT$", txt, re.M)
    # The launch time has whole seconds. It must be strictly later than the token, including fractions.
    if not m:
        tok.append(None)
    else:
        second = calendar.timegm(time.strptime(re.sub(" +", " ", m[1] + m[3]), "%b %d %H:%M:%S %Y"))
        tok.append(second + float(m[2] or 0))
launch = calendar.timegm(time.strptime(mb.get("time", "1970-01-01T00:00:00Z"), "%Y-%m-%dT%H:%M:%SZ"))
ob("S6 meta-before bound to the commit (toolchain, lean version, manifest revisions), the PATH, every registration hash, and a launch after the tokens",
   [("S6.toolchain", mb.get("lean_toolchain_file") == tc), ("S6.lean_version", f"version {ver}," in mb.get("lean", "")),
    ("S6.manifest", mb.get("lake_manifest_revs") == {p["name"]: p.get("rev") for p in man["packages"]}),
    ("S6.path", mb.get("path", "").startswith(mb.get("lean_bin", "\0") + ":")),
    ("S6.registration", mb.get("registration", {}).get("files") == {k: v for k, v in want_files.items()}),
    ("S6.launch", None not in tok and launch > max(tok))], f"launch {mb.get('time')} tokens {[time.strftime('%H:%M:%S', time.gmtime(x)) if x else None for x in tok]}")
wa = ma.get("worktree_after") if isinstance(ma.get("worktree_after"), dict) else {}
nent = len(git("ls-tree", "-r", "-z", COMMIT).split("\0")) - 1
ctree = git("rev-parse", COMMIT + "^{tree}").strip()
ob("S7 meta-after: HEAD = commit, tree after = the commit's tree, working-tree content after = every entry of the commit's tree (and its tree id computed on disk = the commit's tree), clean status, exit 0",
   [("S7.head", ma.get("head_after") == git("rev-parse", COMMIT).strip()), ("S7.tree", ma.get("tree_after") == ctree),
    ("S7.entries", wa.get("entries") == nent), ("S7.mismatch_count", wa.get("mismatch_count") == 0),
    ("S7.mismatches", wa.get("mismatches") == []), ("S7.disk_tree", wa.get("tree_on_disk") == ctree),
    ("S7.status", ma.get("status_porcelain_after") == ""), ("S7.exit", ma.get("exit_status") == 0)],
   f"tree_after {ma.get('tree_after')}; worktree {wa.get('entries')} entries of {nent}, {wa.get('mismatch_count')} mismatches")
T = open(os.path.join(OUT, "ts.log"), "rb").read().decode("utf-8", "replace").splitlines()
tl = [x.split("\t", 1) for x in T]
pst = re.search(r"^start (\S+) ([\d.]+)$", open(os.path.join(OUT, "pids")).read(), re.M)
Wt = [calendar.timegm(time.strptime(w[:20], "%Y-%m-%dT%H:%M:%SZ")) for w in open(os.path.join(OUT, "watch.log")).read().splitlines() if re.match(r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ ", w)]
try:
    tt = [float(x[0]) for x in tl]
except (ValueError, IndexError):
    tt = []
st, en = ma.get("start_epoch", 0), ma.get("end_epoch", 0)
pt = float(pst.group(2)) if pst else None
ob("S8 ts.log carries exactly the lines of raw.log with a time each; the launch time of meta-before, the start of meta-after, the start in pids and the first time of ts.log agree within 5 s; ts.log times never decrease and its last time is at most 120 s before meta-after's end and 1 s after it; wall_seconds = end - start; each ISO time of meta-after and pids is its epoch time rounded down; the watcher's timed lines span the run (first within 120 s of the start, last at or after the end's second and at most 300 s later)",
   [("S8.lines", [x[1] if len(x) == 2 else None for x in tl] == L),
    ("S8.times", bool(tt) and len(tt) == len(tl)),
    ("S8.start5", bool(tt) and pt is not None and max(tt[0], st, pt, launch) - min(tt[0], st, pt, launch) <= 5),
    ("S8.order", all(a <= b for a, b in zip(tt, tt[1:]))),
    ("S8.last", bool(tt) and en - 120 <= tt[-1] <= en + 1),
    ("S8.wall", abs(ma.get("wall_seconds", -1) - (en - st)) <= 0.1),
    ("S8.iso_start", iso_within(ma.get("start"), st)), ("S8.iso_end", iso_within(ma.get("end"), en)),
    ("S8.iso_pids", pst is not None and iso_within(pst.group(1), pt)),
    ("S8.watch_first", bool(Wt) and abs(Wt[0] - st) <= 120),
    ("S8.watch_end", bool(Wt) and math.floor(en) <= Wt[-1]),
    ("S8.watch_tail", bool(Wt) and Wt[-1] <= en + 300)],
   f"ts {len(tt)} lines; last ts {f"{tt[-1] - en:+.1f}" if tt else None} s from end; wall {ma.get('wall_seconds')}; watch {len(Wt)} timed lines")
W = open(os.path.join(OUT, "watch.log")).read().splitlines()
pid = re.search(r"^make (\d+)$", open(os.path.join(OUT, "pids")).read(), re.M).group(1)
samp = r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ 0 foreign Lean process\(es\); free \d+ bytes \(\d+\.\d\d GB\)$"
ob("S9 watch.log: every sample in the exact form with 0 foreign processes; the last line ends make's pid",
   [("S9.zero", bool(W) and all(re.match(samp, w) for w in W[:-1])),
    ("S9.last_pid", bool(W) and re.match(rf"^\d{{4}}-\d\d-\d\dT\d\d:\d\d:\d\dZ process {pid} has ended$", W[-1]) is not None)],
   f"{len(W)} lines")
print(f"{'STRICT ALL OK' if all(res) else 'STRICT NOT ALL OK'}: {sum(res)} of {len(res)}")
sys.exit(0 if all(res) else 1)
