"""Supplementary release gate, read-only: did every comparator obligation of one workflow run actually run and pass?

Usage: python3 -I check_comparator_jobs.py <owner/repo> <run id> <subject sha> <workflow path> <out dir>

<subject sha> is the commit the run is about (the pull request's head, or the release commit); <workflow path> is the
file of the run (.github/workflows/verify.yml for a pull-request run, .github/workflows/release-candidate.yml for a
release-candidate run, whose comparator jobs are named "verify / comparator (...)").

PASS only if all of the following hold; anything missing, ambiguous or incomplete is FAIL:
- the run is completed with conclusion success, of <workflow path>, with head_sha <subject sha>; the jobs examined are
  those of the run's latest attempt, and each job reports that attempt;
- every comparator job checked out the same commit T (full SHA from the job's own `git log -1 --format=%H` line), and
  T is <subject sha> itself or a merge commit with <subject sha> among its parents (GitHub's merge-test commit); the
  report says which, and whether T's tree equals the subject's tree;
- the expected obligations are the `challenge:<config> <stamp>` lines of stamps/pins.txt in T's tree, read through
  the GitHub API; their configurations are exactly the files comparator*.json at the root of T's tree (identities,
  not counts), with no duplicate;
- there is exactly one comparator job per expected configuration and no other comparator job; each has conclusion
  success, its step "Stamped challenge export, ..." has conclusion success, its log shows CONFIG and STAMP equal to
  the expected pair, exactly one "Your solution is okay!", exactly one "comparator: <config> accepted against
  <stamp>" with the expected stamp, no emitted skip warning ("##[warning]comparator ... SKIPPED"; the echoed step
  script, which contains the same words, does not count), and the job's closing line "Cleaning up orphan processes"
  (the log is complete).
Every job log is saved in <out dir>, with a JSON summary.
"""
import base64
import json
import pathlib
import re
import subprocess
import sys

repo, run_id, subject, wf_path, out = sys.argv[1:6]
out = pathlib.Path(out)
out.mkdir(parents=True, exist_ok=True)
problems = []
STEP = "Stamped challenge export, then `lake comparator --paranoid` for this configuration"


def gh(path):
    r = subprocess.run(["gh", "api", path], capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"FAIL: gh api {path}: {r.stderr.strip()}")
    return r.stdout


def gj(path):
    return json.loads(gh(path))


run = gj(f"repos/{repo}/actions/runs/{run_id}")
attempt = run["run_attempt"]
print(f"run {run_id} attempt {attempt}: {run['name']} ({run['path']}) event={run['event']} head_sha={run['head_sha']} "
      f"status={run['status']} conclusion={run['conclusion']} created {run['created_at']} updated {run['updated_at']}")
if run["status"] != "completed" or run["conclusion"] != "success":
    problems.append(f"run is {run['status']}/{run['conclusion']}")
if run["path"] != wf_path:
    problems.append(f"run is of {run['path']}, not {wf_path}")
if run["head_sha"] != subject:
    problems.append(f"run head_sha {run['head_sha']} is not the subject {subject}")

jobs = []
page = 1
while True:
    j = gj(f"repos/{repo}/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100&page={page}")
    jobs += j["jobs"]
    if len(jobs) >= j["total_count"] or not j["jobs"]:
        break
    page += 1
rx = re.compile(r"^(?:verify / )?comparator \((.*)\)$")
comp = [(rx.match(j["name"]).group(1), j) for j in jobs if rx.match(j["name"])]
print(f"{len(jobs)} jobs in attempt {attempt}, {len(comp)} comparator jobs")

checked_out, results = {}, []
for name, j in comp:
    res = {"config": name, "job": j["id"], "conclusion": j["conclusion"], "run_attempt": j.get("run_attempt")}
    results.append(res)
    if j.get("run_attempt") != attempt:
        problems.append(f"{name}: job of attempt {j.get('run_attempt')}, not {attempt}")
    if j["conclusion"] != "success":
        problems.append(f"{name}: job conclusion {j['conclusion']}")
        continue
    steps = [s for s in j.get("steps", []) if s["name"] == STEP]
    res["step"] = steps[0]["conclusion"] if len(steps) == 1 else f"{len(steps)} matching steps"
    if res["step"] != "success":
        problems.append(f"{name}: comparator step {res['step']}")
    log = gh(f"repos/{repo}/actions/jobs/{j['id']}/logs")
    (out / f"{name}.log").write_text(log, encoding="utf-8")
    heads = re.findall(r"\[command\]/usr/bin/git log -1 --format=%H\n\S+ ([0-9a-f]{40})\n", log)
    res["checkout"] = heads[0] if len(heads) == 1 else None
    if len(heads) != 1:
        problems.append(f"{name}: {len(heads)} checkout SHA lines")
    else:
        checked_out[name] = heads[0]
    res["env"] = (re.findall(r"^\S+ +CONFIG: (\S+)$", log, re.M), re.findall(r"^\S+ +STAMP: (\S+)$", log, re.M))
    res["okay"] = len(re.findall(r"^\S+ Your solution is okay!$", log, re.M))
    res["accepted"] = re.findall(rf"^\S+ comparator: {re.escape(name)} accepted against (\S+)$", log, re.M)
    res["skip_warning"] = bool(re.search(r"##\[warning\]comparator \S+ SKIPPED", log))
    res["complete"] = log.rstrip("\n").split("\n")[-1].endswith("Cleaning up orphan processes")
    if res["skip_warning"]:
        problems.append(f"{name}: SKIPPED")
    if res["okay"] != 1:
        problems.append(f"{name}: {res['okay']} 'Your solution is okay!' lines")
    if not res["complete"]:
        problems.append(f"{name}: log incomplete (no closing line)")

trees = set(checked_out.values())
if len(trees) != 1:
    problems.append(f"comparator jobs checked out {len(trees)} different commits: {sorted(trees)}")
    tested = None
else:
    tested = trees.pop()
expected = {}
if tested:
    tc = gj(f"repos/{repo}/commits/{tested}")
    sc = gj(f"repos/{repo}/commits/{subject}")
    parents = [p["sha"] for p in tc["parents"]]
    if tested == subject:
        kind = "the subject itself"
    elif subject in parents and len(parents) == 2:
        kind = f"merge-test commit of the subject into {[p for p in parents if p != subject][0]}"
    else:
        kind = None
        problems.append(f"tested commit {tested} is neither the subject nor a merge commit of it (parents {parents})")
    same_tree = tc["commit"]["tree"]["sha"] == sc["commit"]["tree"]["sha"]
    print(f"tested commit {tested}: {kind}; tree {tc['commit']['tree']['sha']} "
          f"{'equals' if same_tree else 'DIFFERS FROM'} the subject's tree {sc['commit']['tree']['sha']}")
    pins = base64.b64decode(gj(f"repos/{repo}/contents/stamps/pins.txt?ref={tested}")["content"]).decode()
    pairs = [tuple(l[len("challenge:"):].split()) for l in pins.splitlines() if l.startswith("challenge:")]
    if any(len(p) != 2 for p in pairs):
        problems.append("a challenge pin line does not have exactly a config and a stamp")
    pairs = [p for p in pairs if len(p) == 2]
    expected = dict(pairs)
    if len(expected) != len(pairs):
        problems.append("duplicate configuration in stamps/pins.txt")
    root = gj(f"repos/{repo}/git/trees/{tc['commit']['tree']['sha']}")
    if root.get("truncated"):
        problems.append("root tree listing truncated")
    files = sorted(e["path"] for e in root["tree"] if e["type"] == "blob" and re.fullmatch(r"comparator(-[A-Za-z0-9]+)?\.json", e["path"]))
    if sorted(expected) != files:
        problems.append(f"pins and files differ: pins only {sorted(set(expected) - set(files))}, files only {sorted(set(files) - set(expected))}")
    print(f"expected obligations: {len(expected)} pinned configurations; {len(files)} comparator*.json files in the tested tree")

names = [n for n, _ in comp]
if sorted(names) != sorted(expected) or len(set(names)) != len(names):
    problems.append(f"job inventory: missing {sorted(set(expected) - set(names))}, extra {sorted(set(names) - set(expected))}, "
                    f"duplicates {sorted({n for n in names if names.count(n) > 1})}")
for r in results:
    want = expected.get(r["config"])
    if r.get("conclusion") != "success" or want is None:
        continue
    if r["env"] != ([r["config"]], [want]):
        problems.append(f"{r['config']}: CONFIG/STAMP in its log {r['env']}, expected ({r['config']}, {want})")
    if r["accepted"] != [want]:
        problems.append(f"{r['config']}: accepted against {r['accepted']}, expected [{want}]")
    print(f"  {r['config']}: job {r['job']} {r['conclusion']}, step {r.get('step')}, accepted against {r['accepted']}, "
          f"okay {r['okay']}, skip {r['skip_warning']}, complete {r['complete']}")
(out / "summary.json").write_text(json.dumps({"run": run_id, "attempt": attempt, "subject": subject, "tested": tested,
                                              "expected": expected, "jobs": results, "problems": problems}, indent=1))
print("RESULT", "PASS" if not problems and expected else "FAIL")
for p in problems:
    print("  problem:", p)
sys.exit(0 if not problems and expected else 1)
