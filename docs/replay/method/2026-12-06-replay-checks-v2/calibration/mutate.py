#!/usr/bin/env python3
"""Mutation test of strict.py's conditions (method version 2, 2026-12-06).

Usage: mutate.py REGDIR PLANTS_OUT CALIBRATION_OUT REPO COMMIT REFLOG
For each condition label L of REGDIR/strict.py (`strict.py --labels`), writes a mutant of strict.py in which L's
condition is always true (the text `("L", ` becomes `("L", True or `), and runs it on every plant directory of
PLANTS_OUT (written by plants.py) whose intended reasons, read from CALIBRATION_OUT, include strict:L. The mutant must
no longer name L, so each of those plants loses its intended reason and the calibration would fail without the
condition. Prints one line per label; exits 0 only if every label is killed: it has at least one such plant and the
mutant drops L on each of them. Each mutant runs from its own copy of REGDIR in a temporary directory (REGDIR itself is
not changed), with the reference log copied into it; plant J1 (the reference log outside the registration) is run with
its own reference log copy, as plants.py runs it."""
import os, re, shutil, subprocess, sys, tempfile

REGDIR, PL, CAL, REPO, COMMIT, REFLOG = sys.argv[1:7]
labels = subprocess.run(["python3", "-I", os.path.join(REGDIR, "strict.py"), "--labels"], capture_output=True, text=True,
                        check=True).stdout.split()
src = open(os.path.join(REGDIR, "strict.py")).read()
intended = {}
for l in open(CAL).read().splitlines():
    m = re.match(r"^ok +(\S+) .*  intended (.*)$", l)
    if m:
        intended[m.group(1)] = set(m.group(2).split(" and "))
tmp = tempfile.mkdtemp(prefix="mutants-")
bad = 0
for lab in labels:
    key = f'("{lab}", '
    if src.count(key) != 1:
        print(f"FAILED  {lab}: condition not found once in strict.py ({src.count(key)})"); bad += 1; continue
    mdir = os.path.join(tmp, lab); os.makedirs(mdir)
    for f in os.listdir(REGDIR):
        if os.path.isfile(os.path.join(REGDIR, f)):
            shutil.copy(os.path.join(REGDIR, f), mdir)
    open(os.path.join(mdir, "strict.py"), "w").write(src.replace(key, key + "True or "))
    plants = sorted(p for p, it in intended.items() if "strict:" + lab in it)
    survived = []
    for p in plants:
        d = os.path.join(PL, p)
        ref = REFLOG
        if p.startswith("J1-"):
            ref = d + "-ref.log"
        else:
            shutil.copy(REFLOG, os.path.join(mdir, os.path.basename(REFLOG))); ref = os.path.join(mdir, os.path.basename(REFLOG))
        out = subprocess.run(["python3", "-I", os.path.join(mdir, "strict.py"), d, REPO, COMMIT, ref, mdir],
                             capture_output=True, text=True, cwd=REPO).stdout
        names = {b for l in out.splitlines() if l.startswith("BAD  ")
                 for m in [re.search(r"  conditions failed: (.*)$", l)] if m for b in m.group(1).split(", ")}
        if lab in names:
            survived.append(p)
    ok = bool(plants) and not survived
    bad += not ok
    print(f"{'killed ' if ok else 'FAILED '} {lab:20s} plants intending it {len(plants)}: {', '.join(p.split('-')[0] for p in plants)}"
          + (f"; still named on {survived}" if survived else ""))
shutil.rmtree(tmp)
print(f"{'MUTATION ALL KILLED' if not bad else 'MUTATION NOT ALL KILLED'}: {len(labels) - bad} of {len(labels)} conditions")
sys.exit(0 if not bad else 1)
