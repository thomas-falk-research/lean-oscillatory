#!/usr/bin/env python3
"""Supplementary obligation check, written after the session-22 SIM replay (SHA-256 e4357f9e…7623) and pre-registered
for the session-23 replay. Only change: the counts in two printed names come from EXPECTED.json, not literals. Usage: supplement.py EXPECTED.json RUNDIR REPO COMMIT
Prints one line per check, OK or BAD; exit 0 only if all are OK."""
import json, os, re, subprocess, sys

exp = json.load(open(sys.argv[1]))
out, repo, commit = sys.argv[2], sys.argv[3], sys.argv[4]
L = open(os.path.join(out, "raw.log"), "rb").read().decode("utf-8", "replace").splitlines()
W = open(os.path.join(out, "watch.log")).read().splitlines()
res = []


def ob(name, ok, detail=""):
    res.append(ok)
    print(f"{'OK ' if ok else 'BAD'}  {name}{('  ' + detail) if detail else ''}")


KERNELS6 = ["Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default"]

# 1. every comparator configuration: its block (from the line after the previous acceptance, or the stage start, to its
#    own acceptance line) contains each of the six "Running K kernel" and "K kernel accepts the solution" lines exactly
#    once, exactly one "Your solution is okay!", the challenge export matching the stamped manifest, and nothing else
#    of the form "<kernel> kernel <verb> the solution" with another verb.
start = next(i for i, l in enumerate(L) if "tools/target/release/challenge check-all" in l)
blocks, cur = [], []
for l in L[start + 1:]:
    m = re.match(r"^comparator: (\S+) accepted against (\S+)$", l)
    if m:
        blocks.append((m.group(1), cur)); cur = []
        if len(blocks) == len(exp["comparator_pairs"]):
            break
    else:
        cur.append(l)
bad = []
for f, b in blocks:
    for k in KERNELS6:
        if sum(l == f"Running {k} kernel on solution" for l in b) != 1 or sum(l == f"{k} kernel accepts the solution" for l in b) != 1:
            bad.append((f, k))
    if sum(l == "Your solution is okay!" for l in b) != 1:
        bad.append((f, "okay"))
    if sum(bool(re.match(r"^challenge: export sha256 [0-9a-f]{64} matches the stamped manifest$", l)) for l in b) != 1:
        bad.append((f, "challenge export"))
    other = [l for l in b if re.search(r"kernel \S+ the solution", l) and not l.endswith("kernel accepts the solution")]
    if other:
        bad.append((f, other[0]))
    decl = [int(x) for l in b for x in re.findall(r"^con-(?:leche|ron): accepted (\d+) declarations", l)]
    if len(decl) != 2 or min(decl) <= 0 or decl[0] != decl[1]:
        bad.append((f, f"con-leche/con-ron counts {decl}"))
ob(f"each of the {len(exp['comparator_pairs'])} comparator blocks: six kernels run and accept once each, one okay, export matches its manifest, "
   "con-leche and con-ron agree on a positive count", len(blocks) == len(exp["comparator_pairs"]) and not bad,
   f"{len(blocks)} blocks; problems {bad[:4]}")

# 2. whole-library export: five standalone kernels with positive counts that agree, and the paranoid lake check with
#    six acceptances
wl = {k: l for l in L for k in ["leanchecker --from-export", "leanchecker-paranoid --from-export", "nanoda",
                                 "con-leche --verified", "con-ron --verified", "lake check --from-export --paranoid"]
      if l.startswith(f"PASS  {k}  (")}
ex = int(re.search(r"PASS  leanexport  \([\d.]+s\)  (\d+) declarations", "\n".join(L)).group(1))
nan = re.search(r"Checked (\d+) declarations with no typechecker errors", wl.get("nanoda", ""))
cl = re.search(r"con-leche: accepted (\d+) declarations", wl.get("con-leche --verified", ""))
cr = re.search(r"con-ron: accepted (\d+) declarations", wl.get("con-ron --verified", ""))
ob("whole-library: nanoda checks every exported declaration; con-leche = con-ron > 0; lake check reports 6 acceptances",
   len(wl) == 6 and nan and int(nan.group(1)) == ex and cl and cr and int(cl.group(1)) == int(cr.group(1)) > 0
   and wl["lake check --from-export --paranoid"].endswith("6 kernels accepted"),
   f"export {ex}, nanoda {nan and nan.group(1)}, con-leche {cl and cl.group(1)}, con-ron {cr and cr.group(1)}")

# 3. every stamp directory: a manifest line that matches, three RFC 3161 "Verification: OK" lines, two OTS lines
sb, bad = {}, []
cur = None
for l in L:
    m = re.match(r"^== stamps/(\S+) \((pinned|unpinned)\)$", l)
    if m:
        cur = m.group(1); sb[cur] = []; continue
    if l.startswith("stamp directories:"):
        cur = None
    if cur:
        sb[cur].append(l)
for d, b in sb.items():
    if not (sum(bool(re.match(r"^manifest: \d+ file hashes match commit [0-9a-f]{40}, exactly its tracked files$", l)) for l in b) == 1
            and all(sum(l.startswith(f"{t}: Verification: OK; Time stamp: ") for l in b) == 1 for t in ["freetsa", "digicert", "sectigo"])
            and len(b) == 6):
        bad.append(d)
ob(f"each of the {len(exp['stamp_dirs'])} stamp blocks: manifest matches its commit, three RFC 3161 tokens OK, nothing else but the two OTS lines",
   sorted(sb) == sorted(exp["stamp_dirs"]) and not bad, f"{len(sb)} blocks; problems {bad[:3]}")

# 4. Gamma-free: the OK lines name exactly the #assert_gamma_free targets of GammaFree.lean at the commit
gf = subprocess.run(["git", "-C", repo, "show", f"{commit}:GammaFree.lean"], capture_output=True, text=True).stdout
want = sorted(re.findall(r"^#assert_gamma_free (\S+)\s*$", gf, re.M))
got = sorted(m.group(1) for l in L for m in [re.match(r"^GAMMA-FREE OK (\S+) \(\d+ constants", l)] if m)
ctl = sorted(re.findall(r"^#assert_gamma_free_expect_fail (\S+)\s*$", gf, re.M))
gotc = sorted(m.group(1) for l in L for m in [re.match(r"^GAMMA-FREE CONTROL (\S+) rejected as expected", l)] if m)
ob("Gamma-free OK lines = the #assert_gamma_free targets; controls = the expect_fail targets; nothing SKIPPED",
   got == want and gotc == ctl and not any("GAMMA-FREE SKIPPED" in l for l in L), f"{got} / {gotc}")

# 5. case-insensitive scan for failure words, after removing the known benign phrases
benign = [r"^GAMMA-FREE CONTROL \S+ rejected as expected", r"\b0 failed\b", r"with no typechecker errors", r"\bno error output\b", r"error=0", r"errors? = ?0"]
hits = []
for l in L:
    s = l
    for b in benign:
        s = re.sub(b, "", s, flags=re.I)
    if re.search(r"error|fail|reject|panic|traceback|mismatch|do not match|not okay|sorry|warning: .*declaration uses", s, re.I):
        hits.append(l[:120])
ob("no failure word anywhere (case-insensitive) beyond the known benign phrases", not hits, f"{len(hits)} lines: {hits[:3]}")

# 6. watcher: one sample a minute without gaps over the whole run
ts = [l[:20] for l in W if re.match(r"^\d{4}-\d\d-\d\dT[\d:]+Z \d+ foreign", l)]
import calendar, time
ep = [calendar.timegm(time.strptime(t, "%Y-%m-%dT%H:%M:%SZ")) for t in ts]
meta = json.load(open(os.path.join(out, "meta-after.json")))
gaps = [b - a for a, b in zip(ep, ep[1:]) if b - a > 75]
ob("watcher: samples every 60 s without a gap, from the launch to the end",
   bool(ep) and not gaps and ep[0] <= meta["start_epoch"] + 5 and ep[-1] >= meta["end_epoch"] - 75,
   f"{len(ep)} samples, gaps {gaps[:3]}")

print(f"{'SUPPLEMENT ALL OK' if all(res) else 'SUPPLEMENT NOT ALL OK'}: {sum(res)} of {len(res)}")
sys.exit(0 if all(res) else 1)
