#!/usr/bin/env python3
"""Lead's binding check, written after the session-22 closeout audit (SHA-256 054e3462…deea) and pre-registered for
the session-23 replay unchanged except for this docstring.
Usage: binding.py RAWLOG REPO COMMIT [REFLOG REFCOMMIT]. Ties each comparator block to its configuration, pin and stamped export, and each
stamp block to its directory's manifest at COMMIT. Prints OK/BAD lines; exit 0 only if all OK."""
import json, re, subprocess, sys, datetime
raw, repo, commit = sys.argv[1:4]
ref = sys.argv[4:6]
L = open(raw, "rb").read().decode("utf-8", "replace").splitlines()
git = lambda *a: subprocess.run(["git", "-C", repo, *a], capture_output=True, text=True, check=True).stdout
pins = {m.group(1): m.group(2) for m in re.finditer(r"^challenge:(\S+) (\S+)$", git("show", f"{commit}:stamps/pins.txt"), re.M)}
cfgs = sorted(p for p in git("ls-tree", "--name-only", commit).split() if re.fullmatch(r"comparator(-[A-Za-z0-9]+)?\.json", p))
res = []
def ob(name, ok, d=""):
    res.append(ok); print(("OK   " if ok else "BAD  ") + name + (("  " + d) if d else ""))
# comparator blocks
start = next(i for i, l in enumerate(L) if "tools/target/release/challenge check-all" in l)
blocks, cur = [], []
for l in L[start + 1:]:
    m = re.match(r"^comparator: (\S+) accepted against (\S+)$", l)
    if m: blocks.append((m.group(1), m.group(2), cur)); cur = []
    else: cur.append(l)
    if len(blocks) == len(cfgs): break
bad, exports = [], []
for f, d, b in blocks:
    stem = "challenge" if f == "comparator.json" else f[len("comparator-"):-len(".json")]
    man = git("show", f"{commit}:{d}/manifest.txt")
    want = dict((n, h) for h, n in re.findall(r"^challenge-export ([0-9a-f]{64})  (\S+)$", man, re.M))
    ex = [re.match(r"^challenge: export \./build/challenge/(\S+) sha256 ([0-9a-f]{64})$", l) for l in b]
    ex = [m for m in ex if m]
    mt = [re.match(r"^challenge: export sha256 ([0-9a-f]{64}) matches the stamped manifest$", l) for l in b]
    mt = [m.group(1) for m in mt if m]
    tn = json.loads(git("show", f"{commit}:{f}"))["theorem_names"]
    exl = [l for l in b if l.startswith("Exporting #[")]
    l4l = [int(x) for l in b for x in re.findall(r"^checked (\d+) declarations$", l)]
    cl = [int(x) for l in b for x in re.findall(r"^con-(?:leche|ron): accepted (\d+) declarations", l)]
    problems = []
    if pins.get(f) != d: problems.append("pin")
    if len(ex) != 1 or ex[0].group(1) != f"{stem}.ndjson": problems.append("export name")
    elif want.get(ex[0].group(1)) != ex[0].group(2) or mt != [ex[0].group(2)]: problems.append("export hash vs stamp manifest")
    else: exports.append(ex[0].group(2))
    if len(exl) != 1 or not all(re.search(r"[\[ ,]" + re.escape(t) + r"[,\]]", exl[0]) for t in tn): problems.append("targets not exported")
    if len(l4l) != 1 or l4l[0] <= 0: problems.append(f"lean4lean count {l4l}")
    if len(cl) != 2 or cl[0] != cl[1] or cl[0] <= 0 or (l4l and abs(cl[0] - l4l[0]) > 10): problems.append(f"con counts {cl} vs l4l {l4l}")
    if problems: bad.append((f, problems))
ob("comparator: one block per configuration, in pin order of the run, each bound to its pin, its stamped export (name and hash), its targets, positive kernel counts",
   sorted(f for f, _, _ in blocks) == cfgs and len(set(exports)) == len(cfgs) and not bad, f"{len(blocks)} blocks of {len(cfgs)} configs; problems {bad[:3]}")
# stamp blocks
sb, cur = {}, None
for l in L:
    m = re.match(r"^== (stamps/\S+) \((?:pinned|unpinned)\)$", l)
    if m: cur = m.group(1); sb[cur] = []; continue
    if l.startswith("stamp directories:"): cur = None
    if cur: sb[cur].append(l)
dirs = sorted({p.rsplit("/", 1)[0] for p in git("ls-tree", "-r", "--name-only", commit, "stamps").split() if p.endswith("/manifest.txt")})
bad = []
for d, b in sb.items():
    man = git("show", f"{commit}:{d}/manifest.txt")
    c = re.search(r"^commit ([0-9a-f]{40})$", man, re.M).group(1)
    n = len(re.findall(r"^[0-9a-f]{64}  \S", man, re.M))
    ts = datetime.datetime.strptime(d.split("/")[1][:16], "%Y%m%dT%H%M%SZ")
    p = []
    if b[0] != f"manifest: {n} file hashes match commit {c}, exactly its tracked files" or not d.endswith(c[:12]): p.append("manifest line")
    for i, t in enumerate(["freetsa", "digicert", "sectigo"]):
        m = re.match(rf"^{t}: Verification: OK; Time stamp: (\w+ +\d+ \d\d:\d\d:\d\d(?:\.\d{{1,6}})? \d+) GMT$", b[1 + i])
        if not m: p.append(t); continue
        g = datetime.datetime.strptime(re.sub(" +", " ", m.group(1)), "%b %d %H:%M:%S.%f %Y" if "." in m.group(1) else "%b %d %H:%M:%S %Y")
        if not (0 <= (g - ts).total_seconds() <= 900): p.append(f"{t} time {g}")
    if b[4:] != [f"opentimestamps {k}.pool: proof file commits to the manifest digest (attestation not checked here)" for k in "ab"]: p.append("ots lines")
    if p: bad.append((d, p))
ob("stamps: one block per tracked stamp directory, manifest commit and file count equal to the directory's manifest, three TSA times within 15 min after the directory name, the two OTS lines verbatim",
   sorted(sb) == dirs and not bad, f"{len(sb)} blocks of {len(dirs)}; problems {bad[:3]}")

# lean stage: the full build ran and completed; the toolchain line is present
i = L.index("rm -f build/lean.ok")
j = next(k for k in range(i, len(L)) if L[k].startswith("mkdir -p build && lake env lean Axioms.lean"))
ob("lean: `lake build` of the whole default target, completed, before the axiom audit; toolchain byte-identical line present",
   L[i + 1] == "lake build" and sum(l.startswith("Build completed successfully (") for l in L[i:j]) == 1
   and any(re.match(r"^verify-toolchain: installed toolchain \S+ is byte-identical to lean-\S+$", l) for l in L))
# per-module leanchecker: every time positive
t = [float(m.group(1)) for l in L for m in [re.match(r"^PASS  leanchecker \S+  \(([\d.]+)s\)  accepted", l)] if m]
ob("per-module leanchecker: every module time positive", bool(t) and min(t) > 0, f"{len(t)} lines (live and summary), min {min(t) if t else None}")
# commitments: each recomputed hash equals the 'commitment' line of the stamp it is said to match; names = statements.json
sj = json.loads(git("show", f"{commit}:stamps/statements.json"))
names = {e["name"] for e in sj["statements"]}
st = dict(re.findall(r"^commit: (OscInt\.Statements\.\S+) matches its stamp (\S+)$", "\n".join(L), re.M))
hs = re.findall(r"^([0-9a-f]{64})  (OscInt\.Statements\.\S+)$", "\n".join(L), re.M)
badc = []
for h, n in hs:
    d = st.get(n)
    if not d or f"commitment {h}  {n}" not in git("show", f"{commit}:{d}/manifest.txt").splitlines(): badc.append(n)
ob("commit: one recomputed hash per statement, each equal to the commitment line of the stamp it matches",
   len(hs) == len({n for _, n in hs}) == len(st) and {n for _, n in hs} == names and not badc, f"{len(hs)} hashes, {len(st)} stamp matches, problems {badc[:3]}")
# tools-test: same test binaries and counts as the reference replay, when the Rust sources did not change
if ref:
    seq = lambda X: re.findall(r"^running (\d+) tests?\n(?:.*\n)*?test result: ok\. (\d+) passed; 0 failed", "\n".join(X) + "\n", re.M)
    R = open(ref[0], "rb").read().decode("utf-8", "replace").splitlines()
    k = next(i for i, l in enumerate(R) if l.startswith("cd tools && cargo test")) if any(l.startswith("cd tools && cargo test") for l in R) else 0
    unchanged = git("diff", "--stat", ref[1], commit, "--", "tools/src", "tools/Cargo.toml", "tools/Cargo.lock", "tools/tests") == ""
    a = seq(L[:next(i for i, l in enumerate(L) if l == "tools/target/release/guard .")])
    b = seq(R[k:next(i for i in range(k, len(R)) if R[i] == "tools/target/release/guard .")])
    ob("tools-test: the Rust sources equal the reference commit's, and the test binaries and pass counts equal the reference replay's",
       unchanged and a == b and all(x == y for x, y in a), f"{len(a)} binaries, {sum(int(x) for x, _ in a)} tests; reference {len(b)}")
print(f"{'BINDING ALL OK' if all(res) else 'BINDING NOT ALL OK'}: {sum(res)} of {len(res)}")
sys.exit(0 if all(res) else 1)
