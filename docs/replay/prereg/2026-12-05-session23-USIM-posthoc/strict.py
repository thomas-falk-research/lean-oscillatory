#!/usr/bin/env python3
"""Strict structural check of a replay output directory (session 23). WRITTEN AFTER THE RUN AND AFTER THE
fresh-context audit of 2026-12-06, which built 16 altered copies of the run that pass all three registered checks; it
is NOT pre-registered and does not replace them.

Usage: strict.py OUT REPO COMMIT REFLOG REGDIR
  OUT     replay output directory (raw.log, ts.log, meta-before.json, meta-after.json, watch.log, pids)
  REPO    git repository holding COMMIT
  REFLOG  an accepted earlier replay log (here the session-22 log of eb0fb79, SHA-256 128df112...decd)
  REGDIR  the registration directory (PREREG-HASHES.txt and the three .tsr tokens)

Idea: a complete run prints the same kinds of lines, in the same order, as the accepted reference run; only names,
counts, hashes and times differ. Each line is normalised (hashes, identifiers, configuration names, stamp paths,
export paths, paths under /root, numbers and month names replaced by placeholders), and:
  S1  every normalised line of OUT occurs in the reference;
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
  S7  meta-after: HEAD = COMMIT and a clean status (which, with the clean status, fixes the tree), exit 0;
  S8  ts.log has the same lines as raw.log, and the launch time (meta-before), the start (meta-after), the start in
      pids and the first time of ts.log agree within 5 s (all four come from the machine clock);
  S9  watch.log: every line has exactly one of the watcher's two forms (single spaces), every sample has 0 foreign
      processes, and the last line names make's pid from `pids`.
Prints OK or BAD per check; exits 0 only if all are OK. Stdlib only, plus openssl for the token times."""
import json, os, re, subprocess, sys, calendar, time

OUT, REPO, COMMIT, REFLOG, REGDIR = sys.argv[1:6]
git = lambda *a: subprocess.run(["git", "-C", REPO, *a], capture_output=True, text=True, check=True).stdout
res = []


def ob(name, ok, detail=""):
    res.append(bool(ok)); print(("OK   " if ok else "BAD  ") + name + (("  " + detail) if detail else ""))


def norm(l):
    l = re.sub(r"Exporting #\[.*\] from \S+", "Exporting <LIST>", l)
    l = re.sub(r"\b[0-9a-f]{12,64}\b", "<H>", l)
    l = re.sub(r"(?:OscInt|Blueprint|Challenge)(?:\.[\w'.]+)*", "<ID>", l)
    l = re.sub(r"comparator(?:-[A-Za-z0-9]+)?\.json", "<CFG>", l)
    l = re.sub(r"\./build/challenge/\S+\.ndjson", "<EXP>", l)
    l = re.sub(r"stamps/\d{8}T\d{6}Z-<H>", "<STAMP>", l)
    l = re.sub(r"/root/\S+", "<PATH>", l)
    l = re.sub(r"\d+(?:\.\d+)?", "<N>", l)
    l = re.sub(r"(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec) +<N>", "<MON> <N>", l)
    return l


def sections(L):
    """(comparator blocks, stamp blocks, skeleton) of a log."""
    s = next(i for i, l in enumerate(L) if "tools/target/release/challenge check-all" in l)
    e = next(i for i, l in enumerate(L) if i > s and l.startswith("PASS  ") is False and re.match(r"^stamp-verify|^mkdir -p build/skipped && rm -f build/skipped/stamp-verify", l))
    blocks, cur = [], []
    for i in range(s + 1, e):
        cur.append(L[i])
        if re.match(r"^comparator: \S+ accepted against \S+$", L[i]):
            blocks.append(cur); cur = []
    last = max(i for i in range(s + 1, e) if re.match(r"^comparator: \S+ accepted against \S+$", L[i]))
    hs = [i for i, l in enumerate(L) if re.match(r"^== stamps/\S+ \((?:pinned|unpinned)\)$", l)]
    se = next(i for i, l in enumerate(L) if l.startswith("stamp directories:"))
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
ob("S1 every line has a shape the accepted reference log has", not unknown, f"{len(unknown)} unknown: {[u[:90] for u in unknown[:3]]}")
try:
    rb, rs, rk = sections(R)
    b, sb, sk = sections(L)
    ob("S2 skeleton (stages, lines, order) equals the reference's", sk == rk,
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
       len(tmpl) == 1 and b and not bad, f"{len(b)} blocks; reference templates {len(tmpl)}; problems {bad[:3]}")
    sshape = lambda x: tuple(norm(re.sub(r"\((?:pinned|unpinned)\)$", "(LABEL)", l)) for l in x)
    stmpl = {sshape(x) for x in rs}
    pinned = set(re.findall(r"^\S+ (stamps/\S+)$", git("show", f"{COMMIT}:stamps/pins.txt"), re.M))
    sbad = []
    for x in sb:
        m = re.match(r"^== (stamps/\S+) \((pinned|unpinned)\)$", x[0])
        if sshape(x) not in stmpl or (m.group(2) == "pinned") != (m.group(1) in pinned):
            sbad.append(m.group(1))
    ob("S4 every stamp block has the reference's line sequence and the right pinned label", len(stmpl) == 1 and sb and not sbad,
       f"{len(sb)} blocks; reference templates {len(stmpl)}; problems {sbad[:3]}")
except (StopIteration, AttributeError, ValueError) as e:
    ob("S2-S4 sections found", False, repr(e)[:120])
mods = [f for f in git("ls-tree", "-r", "--name-only", COMMIT).splitlines() if f.endswith(".lean") and f.split("/")[0] in ("OscInt", "Blueprint")]
i = L.index("lake build") if "lake build" in L else -1
jobs = [int(m.group(1)) for l in L[i:i + 400] for m in [re.match(r"^Build completed successfully \((\d+) jobs\)\.$", l)] if m][:1] if i >= 0 else []
ob("S5 the lean stage's build reports at least as many jobs as the commit has modules", jobs and jobs[0] >= len(mods), f"{jobs} vs {len(mods)} modules")
mb = json.load(open(os.path.join(OUT, "meta-before.json")))
ma = json.load(open(os.path.join(OUT, "meta-after.json")))
man = json.loads(git("show", f"{COMMIT}:lake-manifest.json"))
tc = git("show", f"{COMMIT}:lean-toolchain").strip()
ver = re.search(r"v(\d+\.\d+\.\d+)$", tc).group(1)
want_files = dict((n, h) for h, n in (l.split("  ", 1) for l in open(os.path.join(REGDIR, "PREREG-HASHES.txt")).read().splitlines()))
tok = []
for t in ["freetsa", "digicert", "sectigo"]:
    txt = subprocess.run(["openssl", "ts", "-reply", "-text", "-in", os.path.join(REGDIR, t + ".tsr")], capture_output=True, text=True).stdout
    m = re.search(r"^Time stamp: (\w+ +\d+ [\d:]+ \d+) GMT", txt, re.M)
    tok.append(calendar.timegm(time.strptime(re.sub(" +", " ", m.group(1)), "%b %d %H:%M:%S %Y")) if m else None)
launch = calendar.timegm(time.strptime(mb.get("time", "1970-01-01T00:00:00Z"), "%Y-%m-%dT%H:%M:%SZ"))
ok6 = (mb.get("lean_toolchain_file") == tc and f"version {ver}," in mb.get("lean", "")
       and mb.get("lake_manifest_revs") == {p["name"]: p.get("rev") for p in man["packages"]}
       and mb.get("path", "").startswith(mb.get("lean_bin", "\0") + ":")
       and mb.get("registration", {}).get("files") == {k: v for k, v in want_files.items()}
       and None not in tok and launch > max(tok))
ob("S6 meta-before bound to the commit (toolchain, lean version, manifest revisions), the PATH, every registration hash, and a launch after the tokens",
   ok6, f"launch {mb.get('time')} tokens {[time.strftime('%H:%M:%S', time.gmtime(x)) if x else None for x in tok]}")
ob("S7 meta-after: HEAD = commit, clean status, exit 0 (HEAD and a clean status fix the tree)",
   ma.get("head_after") == git("rev-parse", COMMIT).strip() and ma.get("status_porcelain_after") == "" and ma.get("exit_status") == 0)
T = open(os.path.join(OUT, "ts.log"), "rb").read().decode("utf-8", "replace").splitlines()
tl = [x.split("\t", 1) for x in T]
pst = re.search(r"^start \S+ ([\d.]+)$", open(os.path.join(OUT, "pids")).read(), re.M)
ob("S8 ts.log carries exactly the lines of raw.log; the launch time of meta-before, the start of meta-after, the start in pids and the first time of ts.log agree within 5 s",
   [x[1] if len(x) == 2 else None for x in tl] == L and pst is not None
   and max(float(tl[0][0]), ma.get("start_epoch", 0), float(pst.group(1)), launch) - min(float(tl[0][0]), ma.get("start_epoch", 0), float(pst.group(1)), launch) <= 5)
W = open(os.path.join(OUT, "watch.log")).read().splitlines()
pid = re.search(r"^make (\d+)$", open(os.path.join(OUT, "pids")).read(), re.M).group(1)
samp = r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ 0 foreign Lean process\(es\); free \d+ bytes \(\d+\.\d\d GB\)$"
ob("S9 watch.log: every sample in the exact form with 0 foreign processes; the last line ends make's pid",
   W and all(re.match(samp, w) for w in W[:-1]) and re.match(rf"^\d{{4}}-\d\d-\d\dT\d\d:\d\d:\d\dZ process {pid} has ended$", W[-1]),
   f"{len(W)} lines")
print(f"{'STRICT ALL OK' if all(res) else 'STRICT NOT ALL OK'}: {sum(res)} of {len(res)}")
sys.exit(0 if all(res) else 1)
