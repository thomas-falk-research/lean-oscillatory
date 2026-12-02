#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Documentation consistency checks (ROADMAP "Standing: repository hygiene"), stdlib only, no network.

Checks, each with a negative control run by --self-test:
  paths    every backticked repository path in a Markdown file exists in the tree, or in the git history of HEAD (the
           review records removed under lessons 46 are read with `git show 58a86d0:<path>`), or is listed in
           tools/check_docs_allow.txt as planned or as a deliberate future output (lessons 36);
  tables   every Markdown table row has the header's cell count (GitHub splits cells at an unescaped `|`, even in
           code spans);
  status   docs/STATUS.md has one row per statement of stamps/statements.json, and the last cell of a row follows
           the evidence: it begins "machine-checked as stated" only if the statement has a proving theorem and the
           Replay cell does not say pending; it begins "proved in Lean" if the statement has a proving theorem and
           the Replay cell begins "pending"; it begins with neither if there is no proving theorem;
  pins     tools/release_pins.py, the one definition the post-release rewrite and tools/check_release_pin.sh
           also use: every managed pin line names the latest release recorded in docs/release-notes/<tag>.commit, and
           every other pin of a tracked file is a record's, a tool's or a third-party one (fail closed: an
           unclassified pin is a problem);
  privacy  no file under review/prompts/, and no file directly in review/ other than README.md and *-answers.md
           (owner privacy rule, lessons 46).

Usage: tools/check_docs.py [REPO]    exit 0 iff every check passes
       tools/check_docs.py --self-test   each negative control must be detected
"""
import json
import os
import re
import subprocess
import sys

PATH_TOKEN = re.compile(r"`([^`\n]+)`")
PATTERN = re.compile(r"[<>{}*?\[\]]|X\.Y\.Z|…|\.\.\.")


def _load_release_pins():
    """tools/release_pins.py, loaded by its path (python3 -I does not put the script's directory on sys.path)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "release_pins", os.path.join(os.path.dirname(os.path.abspath(__file__)), "release_pins.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


RELEASE_PINS = _load_release_pins()


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True, check=True).stdout


def tracked_files(repo):
    return [f for f in git(repo, "ls-files").split("\n") if f]


def path_candidates(line, tops):
    """Backticked tokens that name a repository path (first component a tracked top-level entry)."""
    out = []
    for m in PATH_TOKEN.finditer(line):
        s = m.group(1).strip()
        if " " in s or s.startswith(("http", "-", "$", "#", "@", "./.")):
            continue
        s = re.sub(r"(:\d+(-\d+)?(,\d+(-\d+)?)*|#.*)$", "", s).rstrip("/.,;")
        if s.startswith("./"):
            s = s[2:]
        if "/" not in s or PATTERN.search(s) or s.split("/")[0] not in tops:
            continue
        out.append(s)
    return out


def check_paths(repo, files, tracked, allow, in_history):
    tset = set(tracked)
    dirs = {f.rsplit("/", 1)[0] for f in tracked if "/" in f}
    dirs |= {d.rsplit("/", i)[0] for d in list(dirs) for i in range(1, d.count("/") + 1)}
    tops = {f.split("/")[0] for f in tracked}
    bad = []
    for f in files:
        fence = False
        for i, line in enumerate(open(os.path.join(repo, f), encoding="utf-8"), 1):
            if line.lstrip().startswith("```"):
                fence = not fence
                continue
            if fence:
                continue
            for s in path_candidates(line, tops):
                if s in tset or s in dirs or s in allow or in_history(s):
                    continue
                bad.append(f"{f}:{i}: `{s}` does not exist (not in the tree, not in history, not allowlisted)")
    return bad


def cells(row):
    return row.strip().replace("\\|", "").strip("|").count("|") + 1


def check_tables(repo, files):
    bad = []
    for f in files:
        lines = open(os.path.join(repo, f), encoding="utf-8").read().split("\n")
        i, fence = 0, False
        while i < len(lines):
            if lines[i].lstrip().startswith("```"):
                fence = not fence
            if (not fence and lines[i].lstrip().startswith("|") and i + 1 < len(lines)
                    and re.match(r"^\s*\|?\s*:?-{3,}", lines[i + 1])):
                n = cells(lines[i])
                j = i + 2
                while j < len(lines) and lines[j].lstrip().startswith("|"):
                    if cells(lines[j]) != n:
                        bad.append(f"{f}:{j + 1}: {cells(lines[j])} cells, header has {n} (escape `|` as `\\|`)")
                    j += 1
                i = j
                continue
            i += 1
    return bad


def status_rows(text):
    rows = {}
    for line in text.split("\n"):
        if line.startswith("| ") and not line.startswith(("| Statement", "|---")):
            c = [x.strip() for x in line.strip().strip("|").split("|")]
            rows[c[0].split()[0]] = c
    return rows


CHECKED, PROVED = "machine-checked as stated", "proved in Lean"


def status_cell_problems(key, r, proved_by):
    """The status vocabulary (docs/lessons.md, rule 20): the stronger words need the stronger evidence."""
    status, replay = r[-1], (r[-2] if len(r) >= 2 else "")
    pending = replay.lower().startswith("pending") or replay in ("", "—", "-")
    where = f"docs/STATUS.md: row {key}"
    if not proved_by:
        if status.startswith((CHECKED, PROVED, "machine-checked")):
            return [f"{where} says {status[:30]!r} but the statement has no proving theorem"]
        return []
    if status.startswith(CHECKED):
        return [f"{where} says {CHECKED!r} but its Replay cell says {replay[:20]!r}"] if pending else []
    if status.startswith(PROVED):
        return [] if pending else [f"{where} says {PROVED!r} but its Replay cell is not pending: {replay[:30]!r}"]
    return [f"{where} says {status[:30]!r}; with proving theorem {proved_by!r} it must begin {CHECKED!r} "
            f"(replay recorded) or {PROVED!r} (replay pending)"]


def check_status(statements, status_text):
    rows, bad = status_rows(status_text), []
    labels = set()
    for s in statements:
        lab = s["label"]
        key = "S1" if lab in ("S1.1", "S1.2", "S1.3") else lab
        labels.add(key)
        r = rows.get(key)
        if not r:
            bad.append(f"docs/STATUS.md: no row for {lab}")
            continue
        bad.extend(status_cell_problems(key, r, s.get("proved_by")))
    for extra in sorted(set(rows) - labels):
        bad.append(f"docs/STATUS.md: row {extra} has no statement in stamps/statements.json")
    return bad


def status_of(statements, status_text):
    """(N, P, K): pinned statements, those with a proving theorem, those whose STATUS row says CHECKED."""
    rows = status_rows(status_text)
    n = len(statements)
    p = sum(1 for s in statements if s.get("proved_by"))
    k = 0
    for s in statements:
        r = rows.get("S1" if s["label"] in ("S1.1", "S1.2", "S1.3") else s["label"])
        k += bool(r and s.get("proved_by") and r[-1].startswith(CHECKED))
    return n, p, k


PROVED_ROW = re.compile(r"^\| \*\*Proved\*\* \|(.*)\|\s*$", re.M)


def check_readme(statements, status_text, readme):
    """README's "Proved" row must agree with stamps/statements.json and docs/STATUS.md (finding C-2 of session 18):
    the number of pinned statements, how many are proved in Lean, and how many are machine-checked as stated (a
    replay record behind each, which the status check enforces row by row). "all" counts as the total."""
    m = PROVED_ROW.search(readme)
    if not m:
        return ["README.md: no `| **Proved** |` row"]
    cell, (n, p, k), bad = m.group(1), status_of(statements, status_text), []
    tot = re.search(r"(\d+) pinned statements", cell)
    if not tot:
        return ["README.md: the Proved row does not give the number of pinned statements"]
    if int(tot.group(1)) != n:
        bad.append(f"README.md: says {tot.group(1)} pinned statements; stamps/statements.json has {n}")
    all_p = "all proved in Lean" in cell
    all_k = "all proved in Lean and machine-checked as stated" in cell
    np_ = [int(x) for x in re.findall(r"(\d+) (?:of them )?proved in Lean", cell)]
    nk = [int(x) for x in re.findall(r"(\d+) (?:of them )?(?:proved in Lean and )?machine-checked as stated", cell)]
    if all_p and p != n:
        bad.append(f"README.md: says all proved in Lean; {p} of {n} have a proving theorem")
    if not all_p and not np_ and p:
        bad.append(f"README.md: does not say how many statements are proved in Lean ({p})")
    bad += [f"README.md: says {x} proved in Lean; {p} have a proving theorem" for x in np_ if x != p]
    if all_k and k != n:
        bad.append(f"README.md: says all machine-checked as stated; docs/STATUS.md has {k} of {n}")
    if not all_k and not nk and k:
        bad.append(f"README.md: does not say how many statements are machine-checked as stated ({k})")
    if not all_k and not nk and "machine-checked" in cell:
        # any other wording of the stronger claim (engineering review N-5): a count is required
        bad.append("README.md: the Proved row says machine-checked without a count of the statements it covers")
    bad += [f"README.md: says {x} machine-checked as stated; docs/STATUS.md has {k}" for x in nk if x != k]
    return bad


def check_pins(repo):
    return RELEASE_PINS.check(repo)


def check_privacy(tracked):
    bad = [f"{f}: prompts are not committed (lessons 46)" for f in tracked if f.startswith("review/prompts/")]
    for f in tracked:
        if f.startswith("review/") and f.count("/") == 1 and f != "review/README.md" and not f.endswith("-answers.md"):
            bad.append(f"{f}: only README.md and *-answers.md belong directly in review/ (lessons 46)")
    return bad


def in_history(repo, p):
    """Some commit reachable from HEAD touches p. --full-history: without it, git log prunes a side branch whose
    merge leaves the tree unchanged, so a file added and removed there is missed (seen in CI on 2026-11-10).
    Reachable from HEAD, not from any ref: until 2026-12-02 this searched `--all`, so a path that existed only on an
    unmerged local branch (a scratch worktree of the session) satisfied the check locally and failed in CI's clean
    checkout of the same commit (docs/lessons.md, entry 75; rule 29: evidence is relative to the subject)."""
    return bool(git(repo, "log", "HEAD", "--full-history", "--format=%H", "-1", "--", p).strip())


def run(repo):
    tracked = tracked_files(repo)
    md = [f for f in tracked if f.endswith(".md") and not f.startswith("review/calibration/")]
    allow_file = os.path.join(repo, "tools/check_docs_allow.txt")
    allow = set()
    if os.path.exists(allow_file):
        allow = {ln.split("#")[0].strip() for ln in open(allow_file, encoding="utf-8")} - {""}

    # The paths check accepts paths found in history. In a shallow clone (CI's default checkout is depth 1) a path that
    # exists only before the shallow boundary is reported missing, so say so up front.
    if git(repo, "rev-parse", "--is-shallow-repository").strip() == "true":
        print("docs-check: note: shallow clone; a cited path that exists only in history older than the clone is "
              "reported missing (git fetch --unshallow, or actions/checkout with fetch-depth: 0)")


    statements = json.load(open(os.path.join(repo, "stamps/statements.json")))["statements"]
    status_text = open(os.path.join(repo, "docs/STATUS.md"), encoding="utf-8").read()
    texts = {f: open(os.path.join(repo, f), encoding="utf-8").read() for f in md
             if f == "README.md" or (f.startswith("docs/") and not f.startswith("docs/release-notes/"))}
    results = {
        "paths": check_paths(repo, md, tracked, allow, lambda p: in_history(repo, p)),
        "tables": check_tables(repo, md),
        "status": check_status(statements, status_text),
        "pins": check_pins(repo),
        "readme": check_readme(statements, status_text, texts.get("README.md", "")),
        "privacy": check_privacy(tracked),
    }
    ok = True
    for name, bad in results.items():
        for b in bad:
            print(f"{name}: {b}")
        print(f"docs-check {name}: {'PASS' if not bad else 'FAIL'} ({len(bad)} problem(s))")
        ok = ok and not bad
    return ok


def self_test():
    """Each check must reject a crafted defect (lessons 18: a control on the exact path the check exists for)."""
    import tempfile
    results = []
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "docs"))
        with open(os.path.join(d, "docs/a.md"), "w") as fh:
            fh.write("See `docs/a.md` and `stamps/api.json`.\n| x | y |\n|---|---|\n| `a|b` | c |\n")
        tracked = ["docs/a.md", "stamps/statements.json"]
        bad = check_paths(d, ["docs/a.md"], tracked, set(), lambda p: False)
        results.append(("paths flags a never-existing path", len(bad) == 1 and "stamps/api.json" in bad[0]))
        results.append(("paths accepts a path found in history",
                        not check_paths(d, ["docs/a.md"], tracked, set(), lambda p: True)))
        results.append(("tables flags a code-span pipe", len(check_tables(d, ["docs/a.md"])) == 1))
    with tempfile.TemporaryDirectory() as d:
        # a file added and removed on a side branch merged with no net change: history simplification hides it
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                   GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
        sh = lambda *a: subprocess.run(["git", "-C", d, *a], env=env, check=True, capture_output=True)  # noqa: E731
        sh("init", "-q", "-b", "main")
        sh("commit", "-q", "--allow-empty", "-m", "a")
        sh("checkout", "-q", "-b", "side")
        open(os.path.join(d, "gone.md"), "w").write("x\n")
        sh("add", "gone.md")
        sh("commit", "-q", "-m", "add")
        sh("rm", "-q", "gone.md")
        sh("commit", "-q", "-m", "remove")
        sh("checkout", "-q", "main")
        sh("commit", "-q", "--allow-empty", "-m", "b")
        sh("merge", "-q", "--no-ff", "-m", "merge", "side")
        sh("branch", "-q", "-D", "side")
        results.append(("paths finds a file that lived only on a merged side branch", in_history(d, "gone.md")))
        # a file that exists only on an unrelated, unmerged local branch is not in the history of the commit under
        # check (the regression of 2026-12-02: `--all` accepted it)
        sh("checkout", "-q", "-b", "scratch")
        open(os.path.join(d, "elsewhere.md"), "w").write("x\n")
        sh("add", "elsewhere.md")
        sh("commit", "-q", "-m", "only here")
        sh("checkout", "-q", "main")
        results.append(("paths does not accept a file that exists only on an unmerged local branch",
                        not in_history(d, "elsewhere.md") and in_history(d, "gone.md")))
    st = [{"label": "S9", "proved_by": None}, {"label": "S8", "proved_by": "OscInt.x"}]
    status = "| S9 | x | r | machine-checked as stated |\n| S8 | x | r | stated |\n| S7 | x | r | stated |\n"
    results.append(("status flags proved/row mismatches and an orphan row", len(check_status(st, status)) == 3))
    one = [{"label": "S8", "proved_by": "OscInt.x"}]
    cases = [("| S8 | x | docs/replay/r.txt | machine-checked as stated (replay of abc) |", 0),
             ("| S8 | x | pending | proved in Lean; replay pending |", 0),
             ("| S8 | x | pending | machine-checked as stated |", 1),          # the stronger words without a replay
             ("| S8 | x | pending | machine-checked by build only |", 1),      # the old interim wording
             ("| S8 | x | docs/replay/r.txt | proved in Lean |", 1),           # a replay exists: say so
             ("| S8 | x | — | machine-checked as stated |", 1)]
    results.append(("status follows the replay evidence, both ways",
                    all(len(check_status(one, row + "\n")) == n for row, n in cases)))
    results.append(("status rejects 'proved in Lean' without a proving theorem",
                    len(check_status([{"label": "S8", "proved_by": None}],
                                     "| S8 | x | pending | proved in Lean |\n")) == 1))
    st3 = [{"label": "A", "proved_by": "x"}, {"label": "B", "proved_by": "y"}, {"label": "C", "proved_by": None}]
    stx = ("| A | x | docs/replay/r.txt | machine-checked as stated (replay of a) |\n"
           "| B | x | pending | proved in Lean; replay pending |\n| C | x | pending | stated |\n")
    row = lambda c: f"| **Proved** | {c} |\n"  # noqa: E731
    readme_cases = [
        (row("3 pinned statements; 2 proved in Lean, 1 of them machine-checked as stated"), 0),
        (row("3 pinned statements, all proved in Lean and machine-checked as stated"), 2),   # neither is true
        (row("4 pinned statements; 2 proved in Lean, 1 of them machine-checked as stated"), 1),   # stale total
        (row("3 pinned statements; 2 proved in Lean, 2 of them machine-checked as stated"), 1),   # replay overstated
        (row("3 pinned statements; 2 proved in Lean"), 1),                                         # replay unstated
        (row("3 pinned statements; 2 proved in Lean, 1 of them proved in Lean and machine-checked as stated"), 1),
        (row("3 pinned statements; 2 proved in Lean, and they are machine-checked"), 2),     # uncounted claim
        ("no row\n", 1)]
    results.append(("readme flags counts and words that disagree with the list and STATUS",
                    all(len(check_readme(st3, stx, t)) == want for t, want in readme_cases)))
    # the real definition, one stale managed line, then one unclassified pin (tools/test_release_pins.py has the rest)
    rp = RELEASE_PINS
    texts = {}
    for f, tpl in rp.MANAGED:
        texts[f] = texts.get(f, "") + tpl.replace("{tag}", "v1.2.3") + "\n"
    tracked = set(texts) | {"docs/release-notes/v1.2.3.md", "docs/release-notes/v1.2.3.commit"}
    stale = dict(texts, **{"docs/downstream.md": texts["docs/downstream.md"].replace("v1.2.3", "v1.2.2")})
    loose = dict(texts, **{"docs/new.md": rp.MANAGED[0][1].replace("{tag}", "v1.2.3") + "\n"})
    got = [rp.check_tree(texts, tracked), rp.check_tree(stale, tracked), rp.check_tree(loose, tracked | {"docs/new.md"})]
    results.append(("pins flags a stale managed pin and an unclassified pin",
                    got[0] == [] and got[1] and all(p.startswith("docs/downstream.md:") for p in got[1])
                    and any("stale managed pin" in p for p in got[1]) and len(got[2]) == 1 and "docs/new.md" in got[2][0] and "unclassified" in got[2][0]))
    results.append(("privacy flags a prompt and a verbatim report",
                    len(check_privacy(["review/prompts/p.md", "review/2026-01-01-X-pre-proof-A.md",
                                       "review/README.md", "review/2026-01-01-X-answers.md"])) == 2))
    for name, ok in results:
        print(f"docs-check self-test: {'PASS' if ok else 'FAIL'}: {name}")
    return all(ok for _, ok in results)


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        sys.exit(0 if self_test() else 1)
    repo = next((a for a in sys.argv[1:] if not a.startswith("-")), ".")
    sys.exit(0 if run(repo) else 1)
