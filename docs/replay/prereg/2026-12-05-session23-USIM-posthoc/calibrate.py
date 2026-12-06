#!/usr/bin/env python3
"""Calibration of strict.py (post-hoc). Usage: calibrate.py REALDIR CASEROOT... -- REPO COMMIT REFLOG REGDIR WORK
For each case directory under each CASEROOT: copy it to WORK, fill in pids and any missing file from REALDIR, rebuild
ts.log consistently with the case's raw.log (real times for unchanged lines, the previous line's time for inserted or
changed ones), run strict.py, and record which checks are BAD. A case whose raw.log, meta files and watch.log equal
the real ones is a positive control and must pass. Every case under a root named "forge" (the fresh-context auditor's
altered copies, which pass all three registered checks) must be caught. The other cases (the 51 registered plants,
each caught by the registered checks) are reported only."""
import difflib, os, re, shutil, subprocess, sys
i = sys.argv.index("--"); REAL, roots = sys.argv[1], sys.argv[2:i]; REPO, COMMIT, REFLOG, REGDIR, WORK = sys.argv[i + 1:i + 6]
HERE = os.path.dirname(os.path.abspath(__file__))
rl = open(os.path.join(REAL, "raw.log"), "rb").read().decode().splitlines()
tl = [x.split("\t", 1)[0] for x in open(os.path.join(REAL, "ts.log"), "rb").read().decode().splitlines()]
same = lambda d, f: open(os.path.join(d, f), "rb").read() == open(os.path.join(REAL, f), "rb").read()
rows, bad = [], 0
for root in roots:
    for name in sorted(os.listdir(root)):
        src = os.path.join(root, name)
        if not os.path.isdir(src):
            continue
        d = os.path.join(WORK, os.path.basename(root.rstrip("/")) + "__" + name)
        shutil.rmtree(d, ignore_errors=True); shutil.copytree(src, d)
        for f in ["raw.log", "meta-before.json", "meta-after.json", "watch.log", "pids"]:
            if not os.path.exists(os.path.join(d, f)):
                shutil.copy(os.path.join(REAL, f), d)
        nl = open(os.path.join(d, "raw.log"), "rb").read().decode("utf-8", "replace").splitlines()
        times, last = [], tl[0]
        sm = difflib.SequenceMatcher(None, rl, nl, autojunk=False)
        for op, a1, a2, b1, b2 in sm.get_opcodes():
            for k in range(b2 - b1):
                if op == "equal":
                    last = tl[a1 + k]
                times.append(last)
        open(os.path.join(d, "ts.log"), "wb").write("".join(f"{t}\t{l}\n" for t, l in zip(times, nl)).encode())
        positive = all(same(d, f) for f in ["raw.log", "meta-before.json", "meta-after.json", "watch.log"])
        r = subprocess.run(["python3", "-I", os.path.join(HERE, "strict.py"), d, REPO, COMMIT, REFLOG, REGDIR],
                           capture_output=True, text=True, cwd=REPO)
        last_line = (r.stdout.strip().splitlines() or [""])[-1]
        bads = [l[5:8].strip() for l in r.stdout.splitlines() if l.startswith("BAD")]
        must_catch = os.path.basename(root.rstrip("/")) == "forge"
        if positive:
            ok = r.returncode == 0 and last_line.startswith("STRICT ALL OK")
        elif must_catch:
            ok = r.returncode == 1 and last_line.startswith("STRICT NOT ALL OK")
        else:
            ok = r.returncode in (0, 1)  # plants: caught by the registered checks already; strict's result is reported
        bad += not ok
        print(f"{'ok    ' if ok else 'FAILED'}  {'positive ' if positive else 'altered  '}{name:55s} {'pass' if r.returncode == 0 else 'caught by ' + ','.join(bads) if r.returncode == 1 else 'crash ' + str(r.returncode)}")
print(f"{'CALIBRATION ALL OK' if not bad else 'CALIBRATION NOT ALL OK'}: {bad} failed")
sys.exit(1 if bad else 0)
