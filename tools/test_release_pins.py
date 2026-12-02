#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Adversarial regression tests of tools/release_pins.py (owner decision of 2026-12-02,
docs/decisions/2026-12-02-release-pins-correction.md). Stdlib and git only, no network.

Every rewrite and check here is the real command line (`python3 -I tools/release_pins.py ...`) run on a disposable
git repository: small synthetic ones built from the real MANAGED definition, and a full copy of the tracked files of
the checkout the test runs in. One case calls the module function the command line calls, with a custom definition.
Whether a rewrite stayed inside its authorized scope is judged by an oracle written here, independently of the
module: against the committed state, only lines that are one of the managed templates may change, and only to the
template with the new tag; every other file must be byte for byte the committed one. The control for the oracle is
the rewrite post-release.yml ran until 2026-12-02, kept verbatim below: on the real tree it reproduces, byte for
byte, the corrupted session-20 log line of pull request 31.

The case_txn_* cases test the transaction of `record-release` and `rewrite`: a refusal writes nothing (HEAD, the
bytes of .git/index, every file of the working tree and of .git compared before and after), a failure at each step
boundary of the commit phase is rolled back, and a run killed with SIGKILL is recovered from its journal. They
set the module's test hook, the environment variable RELEASE_PINS_TEST_FAULT, only in the environment of the one
subprocess under test.

Usage: python3 -I tools/test_release_pins.py      exit 0 iff every case passes
"""
import hashlib
import importlib.util
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TOOL = os.path.join(HERE, "release_pins.py")
_spec = importlib.util.spec_from_file_location("release_pins", TOOL)
RP = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(RP)

ENV = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t",
           GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")

# The session-20 log row that the pins pull request of v0.8.0 rewrote (pull request 31, commit 0dc4d35), identified
# by the SHA-256 of the line's bytes: as written (main at ba6df4c, line 201) and as the old rewrite left it.
S20 = "docs/progress/2026-11-30-session20-log.md"
S20_LINE_SHA256 = "806392fbaaa63c91cf75018b482677cc7c9df6a520f13e3be51a1aa7a5939d77"
S20_CORRUPTED_SHA256 = "ca5cc47449a3736032e3579215d7353f4169e4e1fea9d84f4d3e53fcb3bdb037"

# The rewrite of post-release.yml until 2026-12-02 (0dc4d35, step "Record the release commit and move the pins"),
# verbatim: the control that the scope oracle detects the incident.
OLD_REWRITE = r'''mapfile -t pinned < <(git grep -lE 'rev = "v[0-9]+\.[0-9]+\.[0-9]+"' -- README.md 'docs/*.md' ':!docs/release-notes/*')
sed -i -E "/rev = \"v[0-9]+\.[0-9]+\.[0-9]+\"/ s/v[0-9]+\.[0-9]+\.[0-9]+/$TAG/g" \
  "${pinned[@]}" examples/consumer-release/lakefile.toml'''

HEX = "0123456789abcdef" * 2 + "01234567"   # 40 hex digits
RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], env=ENV, check=True, capture_output=True).stdout


def commit_all(repo, msg="fixture"):
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "--allow-empty", "-m", msg)


def make_repo(files):
    """files: path -> text (written as UTF-8) or bytes (written as they are)."""
    d = tempfile.mkdtemp(prefix="release-pins-")
    git(d, "init", "-q", "-b", "main")
    for p, text in files.items():
        os.makedirs(os.path.join(d, os.path.dirname(p)), exist_ok=True)
        with open(os.path.join(d, p), "wb") as fh:
            fh.write(text if isinstance(text, bytes) else text.encode("utf-8"))
    commit_all(d)
    return d


def copy_real_tree():
    """A disposable repository holding the tracked files of this checkout's working tree."""
    d = tempfile.mkdtemp(prefix="release-pins-real-")
    for p in subprocess.run(["git", "-C", ROOT, "ls-files", "-z"], check=True, capture_output=True,
                            text=True).stdout.split("\0"):
        src = os.path.join(ROOT, p)
        if not p or not os.path.isfile(src):
            continue
        os.makedirs(os.path.join(d, os.path.dirname(p)), exist_ok=True)
        shutil.copy2(src, os.path.join(d, p))
    git(d, "init", "-q", "-b", "main")
    commit_all(d)
    return d


def cli(*args):
    r = subprocess.run([sys.executable, "-I", TOOL, *args], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def status(repo):
    return git(repo, "status", "--porcelain=v1", "--untracked-files=all").decode()


def write(repo, path, text):
    os.makedirs(os.path.join(repo, os.path.dirname(path)), exist_ok=True)
    with open(os.path.join(repo, path), "w", encoding="utf-8", newline="") as fh:
        fh.write(text)


def read(repo, path):
    with open(os.path.join(repo, path), encoding="utf-8", newline="") as fh:
        return fh.read()


def oracle_regex(template):
    return re.compile(r"v[0-9]+\.[0-9]+\.[0-9]+".join(re.escape(p) for p in template.split("{tag}")))


def scope_violations(repo, tag, managed=RP.MANAGED):
    """Changes of the working tree against HEAD outside the authorized rewrite (independent of the module)."""
    bad = []
    mfiles = {f for f, _ in managed}
    for line in status(repo).splitlines():
        p = line[3:]
        if line[:2] == "??":
            bad.append(f"{p}: a new file")
            continue
        if p not in mfiles:
            bad.append(f"{p}: changed, and it holds no managed line")
            continue
        before = git(repo, "show", f"HEAD:{p}").decode("utf-8").split("\n")
        after = read(repo, p).split("\n")
        if len(before) != len(after):
            bad.append(f"{p}: line count changed")
            continue
        allowed = {}
        for f, t in managed:
            if f == p:
                allowed.update({i: t for i, x in enumerate(before) if oracle_regex(t).fullmatch(x)})
        for i, (x, y) in enumerate(zip(before, after)):
            if x == y:
                continue
            if i not in allowed:
                bad.append(f"{p}:{i + 1}: a line that is no managed line changed")
            elif y != allowed[i].replace("{tag}", tag):
                bad.append(f"{p}:{i + 1}: a managed line changed to something other than its template with {tag}")
    return bad


def synthetic(tag="v1.2.3", extra=None):
    """A minimal valid tree: every managed line at tag, with unrelated versions around it, the notes and commit
    record of tag, and a third-party pin."""
    files = {}
    for f, t in RP.MANAGED:
        files.setdefault(f, "intro: Lean v4.35.0, Mathlib v4.20.0, OscInt v0.1.0 (history)\n")
        files[f] += t.replace("{tag}", tag) + "\n"
    for f in list(files):
        files[f] += "outro: docs/release-notes/v0.1.0.md and v0.2.0 stay as they are\n"
    files[f"docs/release-notes/{tag}.md"] = f'# notes\nrev = "{tag}"\n'
    files[f"docs/release-notes/{tag}.commit"] = HEX + "\n"
    files["lakefile.toml"] = f'[[require]]\nname = "mathlib"\nrev = "{HEX}"\n'
    files.update(extra or {})
    return files


def add_release(repo, tag):
    write(repo, f"docs/release-notes/{tag}.md", f'# notes\nrev = "{tag}"\n')
    write(repo, f"docs/release-notes/{tag}.commit", HEX + "\n")
    commit_all(repo, f"notes {tag}")


def line_sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def s20_line(text):
    hits = [ln for ln in text.split("\n") if ln.startswith("| 01:31–01:45 | Release preparation v0.8.0")]
    return hits[0] if len(hits) == 1 else None


# ---------------------------------------------------------------------------------------------------------------
def case_definition():
    rc, out = cli("files")
    files = out.split()
    record("files lists the managed files, docs/downstream.md among them",
           rc == 0 and files == sorted({f for f, _ in RP.MANAGED}) and "docs/downstream.md" in files, out)
    record("the shipped definition is valid", RP.validate_definition() == [], RP.validate_definition())
    bad = RP.validate_definition((("docs/progress/x.md", 'rev = "{tag}"'), ("README.md", 'rev = "v1.0.0"')))
    record("a definition with a managed record or a template without a slot is rejected", len(bad) == 2, bad)


def case_synthetic_valid_rewrite_idempotent():
    d = make_repo(synthetic())
    rc0, out0 = cli("check", d)
    add_release(d, "v1.3.0")
    rc_stale, out_stale = cli("check", d)
    rc1, out1 = cli("rewrite", "v1.3.0", d)
    viol = scope_violations(d, "v1.3.0")
    changed = {ln[3:] for ln in status(d).splitlines()}
    rc2, out2 = cli("check", d)
    commit_all(d, "rewritten")
    rc3, out3 = cli("rewrite", "v1.3.0", d)
    record("a valid tree passes the check", rc0 == 0, out0)
    record("a newly recorded release makes every managed pin stale", rc_stale == 1
           and out_stale.count("stale managed pin") == len(RP.MANAGED), out_stale)
    record("rewrite changes managed lines only, inside their slots (scope oracle)",
           rc1 == 0 and not viol and changed == {f for f, _ in RP.MANAGED}, (out1, viol, changed))
    record("the rewritten tree passes the check", rc2 == 0, out2)
    record("a second rewrite changes nothing", rc3 == 0 and "nothing to change" in out3 and status(d) == "", out3)
    shutil.rmtree(d)


def case_records_untouched():
    records = {
        "docs/progress/2026-01-01-log.md": '| 01:00 | the install lines keep `rev = "v1.2.2"` until v1.2.3 exists '
                                           '(as for v1.2.2; Lean v4.35.0) |\n',
        "docs/decisions/2026-01-01-x.md": 'pinned `rev = "v1.0.0"` then `require "oscint" @ git "v1.1.0"`\n',
        "docs/prereg/2026-01-01-y.md": f"rev = '{HEX}'\n",
        "docs/replay/2026-01-01-z.txt": 'rev = "v0.9.0"\n',
        "review/2026-01-01-r-answers.md": 'rev = "v0.3.0" was the pin\n',
        "numerics/results-2026-01-01.txt": 'rev = "v0.2.0"\n',
    }
    d = make_repo(synthetic(extra=records))
    rc0, out0 = cli("check", d)
    add_release(d, "v1.3.0")
    rc1, out1 = cli("rewrite", "v1.3.0", d)
    viol = scope_violations(d, "v1.3.0")
    same = all(read(d, p) == t for p, t in records.items())
    rc2, out2 = cli("check", d)
    record("historical pins in progress, decision, prereg, replay, review and result records are classified",
           rc0 == 0, out0)
    record("the rewrite leaves every record byte for byte", rc1 == 0 and not viol and same and rc2 == 0,
           (out1, viol, out2))
    shutil.rmtree(d)


def case_stale_managed():
    for f, t in RP.MANAGED:
        files = synthetic()
        files[f] = files[f].replace(t.replace("{tag}", "v1.2.3"), t.replace("{tag}", "v1.2.2"))
        d = make_repo(files)
        rc, out = cli("check", d)
        record(f"a stale managed pin in {f} fails the check", rc == 1 and f"{f}:" in out and "stale" in out, out)
        shutil.rmtree(d)


def case_unclassified():
    variants = {
        "docs/consumer/install.md": 'rev = "v1.2.3"\n',
        "INSTALL.md": "    rev = 'v1.2.3'\n",
        "llms.txt": 'require "oscint" @ git "v1.2.3"\n',
        "docs/new.md": 'rev\t=  "refs/tags/v1.2.3"\n',
        "examples/other/lakefile.toml": f'rev = "{HEX}"\n',
        "docs/HANDOFF.md": 'next session: rev = "v1.2.3-rc1"\n',
    }
    for p, text in variants.items():
        d = make_repo(synthetic(extra={p: text}))
        rc, out = cli("check", d)
        record(f"an unclassified new pin location ({p}) fails the check", rc == 1 and "unclassified" in out
               and f"{p}:1:" in out, out)
        shutil.rmtree(d)
    files = synthetic()
    files["README.md"] += 'rev = "v1.2.3"\n'
    d = make_repo(files)
    rc, out = cli("check", d)
    record("a second pin in a managed file, outside its managed lines, fails the check",
           rc == 1 and "README.md:" in out and "outside its managed lines" in out, out)
    shutil.rmtree(d)
    d = make_repo(synthetic(extra={"docs/new.md": 'rev = "vX.Y.Z" and rev = "v…" and rev = "<hash>"\n'}))
    rc, out = cli("check", d)
    record("placeholders are not pins", rc == 0, out)
    shutil.rmtree(d)


def case_unrelated_versions():
    files = synthetic()
    keep = "Lean v4.35.0, OscInt v1.2.3 and v1.2.2, Mathlib v4.20.0, docs/release-notes/v1.2.3.md\n"
    files["README.md"] += keep
    d = make_repo(files)
    add_release(d, "v1.3.0")
    rc, out = cli("rewrite", "v1.3.0", d)
    viol = scope_violations(d, "v1.3.0")
    record("a non-managed line of a managed file with several versions, the current tag among them, is kept",
           rc == 0 and not viol and read(d, "README.md").endswith(keep), (out, viol))
    shutil.rmtree(d)
    custom = (("x.md", 'rev = "{tag}"   # tested with Lean v4.35.0 and docs/release-notes/{tag}.md, not v0.1.0'),)
    texts = {"x.md": "a\n" + custom[0][1].replace("{tag}", "v1.2.3") + "\nb\n"}
    new, changes = RP.rewrite_texts(texts, "v1.3.0", custom)
    want = "a\n" + 'rev = "v1.3.0"   # tested with Lean v4.35.0 and docs/release-notes/v1.3.0.md, not v0.1.0' + "\nb\n"
    record("inside a managed line only the {tag} slots change; other versions on the line stay",
           new == {"x.md": want} and len(changes) == 1, (new, changes))


def case_malformed():
    def refused(files, name, mutate=None, tag="v1.3.0", check_too=True):
        d = make_repo(files)
        if mutate:
            mutate(d)
            commit_all(d, "mutate")
        rc_c, out_c = cli("check", d)
        rc_r, out_r = cli("rewrite", tag, d)
        ok = rc_r != 0 and status(d) == "" and (not check_too or rc_c == 1)
        record(name, ok, (out_c, out_r))
        shutil.rmtree(d)

    def drop(p):
        return lambda d: os.remove(os.path.join(d, p))

    refused(synthetic(), "a missing managed file (docs/policy.md) fails; rewrite refuses and writes nothing",
            drop("docs/policy.md"))
    t0 = RP.MANAGED[0][1]
    f = synthetic()
    f["README.md"] = f["README.md"].replace(t0.replace("{tag}", "v1.2.3"), t0.replace("{tag}", "v1.2"))
    refused(f, "a malformed managed line (v1.2) fails; rewrite refuses")
    f = synthetic()
    f["README.md"] = f["README.md"].replace('docs/release-notes/v1.2.3.md)', 'docs/release-notes/v1.2.2.md)')
    refused(f, "a managed line whose slots disagree fails; rewrite refuses")
    tdown = [t for p, t in RP.MANAGED if p == "docs/downstream.md"][0]
    f = synthetic()
    f["docs/downstream.md"] += tdown.replace("{tag}", "v1.2.3") + "\n"
    refused(f, "a duplicated managed line (docs/downstream.md) fails; rewrite refuses")
    f = synthetic()
    f["README.md"] = f["README.md"].replace('"v1.2.3"   #', '"v1.2.3"  #')
    refused(f, "a reworded managed line (spacing) fails; rewrite refuses")
    for bad_tag in ("v1.2", "1.2.3", "v1.2.3-rc1", "v1.2.3 ", ""):
        refused(synthetic(), f"rewrite refuses the tag {bad_tag!r} and writes nothing", tag=bad_tag, check_too=False)
    for p, name in (("docs/release-notes/v1.2.3.md", "the release notes a managed line names"),
                    ("docs/release-notes/v1.2.3.commit", "every release commit record")):
        files = synthetic()
        files.pop(p)
        d = make_repo(files)
        rc, out = cli("check", d)
        record(f"missing {name} fails the check", rc == 1, out)
        shutil.rmtree(d)


def case_real_tree():
    d = copy_real_tree()
    try:
        rc0, out0 = cli("check", d)
        record("the real tree passes the check", rc0 == 0, out0)
        rec = read(d, S20)
        line = s20_line(rec)
        record("the real session-20 record holds its row as written (SHA-256 of the line)",
               line is not None and line_sha(line) == S20_LINE_SHA256, line and line_sha(line))
        add_release(d, "v9.9.9")
        rc1, out1 = cli("rewrite", "v9.9.9", d)
        viol = scope_violations(d, "v9.9.9")
        record("real tree: rewrite changes managed lines only, inside their slots (scope oracle)",
               rc1 == 0 and not viol, (out1, viol))
        record("real tree: the session-20 record is byte for byte unchanged by the rewrite", read(d, S20) == rec)
        rc2, out2 = cli("check", d)
        record("real tree: the rewritten tree passes the check", rc2 == 0, out2)
        commit_all(d, "rewritten")
        rc3, out3 = cli("rewrite", "v9.9.9", d)
        record("real tree: a second rewrite changes nothing", rc3 == 0 and status(d) == "", out3)
    finally:
        shutil.rmtree(d)
    # control: the old rewrite, on the same tree at the state of pull request 31 (pins v0.7.0, v0.8.0 recorded)
    d = copy_real_tree()
    try:
        rc, out = cli("rewrite", "v0.7.0", d)   # the managed lines as on main before the pins pull request
        if not os.path.exists(os.path.join(d, "docs/release-notes/v0.8.0.commit")):
            write(d, "docs/release-notes/v0.8.0.commit", HEX + "\n")   # what the pins job writes first
        commit_all(d, "state the v0.8.0 pins job starts from")
        r = subprocess.run(["bash", "-c", "set -euo pipefail\n" + OLD_REWRITE], cwd=d, env=dict(ENV, TAG="v0.8.0"),
                           capture_output=True, text=True)
        line = s20_line(read(d, S20))
        viol = scope_violations(d, "v0.8.0")
        record("control: the old rewrite reproduces the corrupted session-20 line of pull request 31 exactly",
               r.returncode == 0 and line is not None and line_sha(line) == S20_CORRUPTED_SHA256,
               (r.stderr, line and line_sha(line)))
        record("control: the scope oracle flags the old rewrite's change of the session-20 record",
               any(v.startswith(S20 + ":") for v in viol), viol)
        rc, out = cli("check", d)
        record("control: the check rejects the old rewrite's result (managed lines it missed stay stale)",
               rc == 1 and "stale managed pin" in out, out)
        git(d, "checkout", "-q", "--", ".")
        rc, out = cli("rewrite", "v0.8.0", d)
        line = s20_line(read(d, S20))
        record("the new rewrite on the same state keeps the session-20 line as written",
               rc == 0 and line is not None and line_sha(line) == S20_LINE_SHA256 and not scope_violations(d, "v0.8.0"),
               out)
    finally:
        shutil.rmtree(d)


def case_pin_forms():
    """Every form of pin Lake reads is seen in a new, unclassified file (the independent review of 2026-12-02 found
    these passing undetected), whatever the file's encoding or git attributes."""
    forms = {
        "lakefile.lean, from git ... @": 'require oscint from git "https://x/y" @ "v1.2.3"\n',
        "lakefile.lean, @ on the next line": 'require oscint from git\n  "https://x/y" @\n  "v1.2.3"\n',
        "@ git without a space": 'require "o" / "oscint" @ git"v1.2.3"\n',
        "TOML quoted key": '"rev" = "v1.2.3"\n',
        "TOML literal key and string": "'rev' = 'v1.2.3'\n",
        "TOML multi-line basic string": 'rev = """v1.2.3"""\n',
        "TOML multi-line literal string": "rev = " + "'" * 3 + "v1.2.3" + "'" * 3 + "\n",
        ":=": 'rev := "v1.2.3"\n',
        "a branch name": 'rev = "main"\n',
        "a short hash": 'rev = "ba6df4c"\n',
        "an upper-case hash": 'rev = "' + HEX.upper() + '"\n',
        "a no-break space": 'rev = "v1.2.3"\n',
        "a version without v": 'rev = "1.2.3"\n',
    }
    for name, text in forms.items():
        d = make_repo(synthetic(extra={"docs/install.md": text}))
        rc, out = cli("check", d)
        record(f"pin form seen: {name}", rc == 1 and "docs/install.md:" in out and "unclassified" in out, out)
        shutil.rmtree(d)
    for name, files in (
            ("a file that is not UTF-8", {"docs/latin.md": b"caf\xe9: rev = \"v1.2.3\"\n"}),
            ("a file with a NUL byte", {"docs/nul.md": b"\x00binary-looking\nrev = \"v1.2.3\"\n"}),
            ("a file git treats as binary (-diff)", {".gitattributes": "docs/opaque.md -diff\n",
                                                    "docs/opaque.md": 'rev = "v1.2.3"\n'})):
        d = make_repo(synthetic(extra=files))
        rc, out = cli("check", d)
        target = [p for p in files if p != ".gitattributes"][0]
        record(f"pins are seen in {name}", rc == 1 and f"{target}:" in out and "Traceback" not in out, out)
        shutil.rmtree(d)
    d = make_repo(synthetic(extra={"docs/two.md": 'rev = "v1.2.3" then rev = "v1.2.2"\n'}))
    rc, out = cli("check", d)
    record("two pins on one line are two problems", rc == 1 and out.count("docs/two.md:1:") == 2, out)
    shutil.rmtree(d)
    d = make_repo(synthetic(extra={"docs/new.md": 'rev = "vX.Y.Z", rev = "v…", rev = "<hash>", rev = "v%s", '
                                                  'rev = "$TAG", rev = "", rev = "v{tag}"\n',
                                   "tools/x.py": "user, host = s.split('@')[0], ', '\nprev = \"v1.2.2\"\n"}))
    rc, out = cli("check", d)
    record("placeholders, prev = ... and a quoted @ in code are not pins", rc == 0, out)
    shutil.rmtree(d)


def case_frozen_and_result_records():
    records = {
        "stamps/20260101T000000Z-abc/manifest.txt": 'rev = "v0.1.0"\n',
        "anchors/x.txt": 'rev = "v0.1.0"\n',
        "OscInt/Statements/X.lean": '-- rev = "v0.1.0"\n',
        "Challenge/X.lean": '-- rev = "v0.1.0"\n',
        "Challenge.lean": '-- rev = "v0.1.0"\n',
        "numerics/results-2026-01-01.txt": 'rev = "v0.1.0"\n',
        "python/tests/differential-2026-01-01.txt": 'rev = "v0.1.0"\n',
    }
    d = make_repo(synthetic(extra=records))
    rc0, out0 = cli("check", d)
    add_release(d, "v1.3.0")
    rc1, out1 = cli("rewrite", "v1.3.0", d)
    same = all(read(d, p) == t for p, t in records.items())
    record("pins in frozen evidence (stamps, anchors, statements, challenges) and result records are classified and "
           "left byte for byte", rc0 == 0 and rc1 == 0 and same and not scope_violations(d, "v1.3.0"), (out0, out1))
    shutil.rmtree(d)


def case_record_release():
    d = copy_real_tree()
    try:
        write(d, "docs/release-notes/v9.9.9.md", "# notes\n")
        commit_all(d, "notes v9.9.9 (as on main before publication)")
        rec = read(d, S20)
        rc, out = cli("record-release", "v9.9.9", HEX, d)
        staged = sorted(p for p in git(d, "diff", "--cached", "--name-only").decode().split("\n") if p)
        changed_managed = sorted({f for f, _ in RP.MANAGED})
        record("record-release on the real tree stages the commit record and the managed files only, and the "
               "session-20 record stays byte for byte",
               rc == 0 and staged == sorted(changed_managed + ["docs/release-notes/v9.9.9.commit"])
               and read(d, S20) == rec and read(d, "docs/release-notes/v9.9.9.commit") == HEX + "\n", (out, staged))
        rc2, out2 = cli("check", d)
        rc3, out3 = cli("record-release", "v9.9.9", HEX, d)
        staged3 = sorted(p for p in git(d, "diff", "--cached", "--name-only").decode().split("\n") if p)
        record("record-release a second time changes nothing more", rc2 == 0 and rc3 == 0 and staged3 == staged,
               (out2, out3))
    finally:
        shutil.rmtree(d)

    def refused(name, prepare, tag="v1.3.0", sha=HEX):
        d = make_repo(synthetic())
        write(d, "docs/release-notes/v1.3.0.md", "# notes\n")
        commit_all(d, "notes v1.3.0")
        prepare(d)
        rc, out = cli("record-release", tag, sha, d)
        record(f"record-release refuses {name}", rc == 1 and "refused" in out, out)
        shutil.rmtree(d)
        return out

    def other_commit(d):
        write(d, "docs/release-notes/v1.3.0.commit", "f" * 40 + "\n")
        commit_all(d, "a different record")
    out = refused("to rewrite an existing commit record that holds another commit", other_commit)
    record("record-release names the record it will not rewrite", "a record is never rewritten" in out, out)

    def readme_extra(d):
        with open(os.path.join(d, "README.md"), "a", encoding="utf-8") as fh:
            fh.write("an extra edit on a line that is no managed line\n")
    refused("an extra edit on a non-managed line of a managed file", readme_extra)
    refused("an unrelated edited file", lambda d: write(d, "docs/other.md", "edited\n"))
    refused("a tree with an unclassified pin", lambda d: write(d, "docs/install.md", 'rev = "v1.3.0"\n'))
    refused("a tag that is not vX.Y.Z", lambda d: None, tag="v1.3")
    refused("a tag with non-ASCII digits", lambda d: None, tag="v１.3.0")
    refused("a commit that is not 40 lower-case hex digits", lambda d: None, sha=HEX.upper())


def case_workflow_wiring():
    wf = open(os.path.join(ROOT, ".github/workflows/post-release.yml"), encoding="utf-8").read()
    job = wf.split("\n  pins-pr:\n", 1)[1] if "\n  pins-pr:\n" in wf else ""
    calls = job.count('python3 -I tools/release_pins.py record-release "$TAG" "$SHA"')
    record("post-release.yml's pins job moves pins only through record-release",
           calls == 1 and not re.search(r"\bsed\b|\bmapfile\b|release_pins\.py rewrite|>\s*\"?docs/release-notes", job),
           job[:400])
    d = make_repo(synthetic())   # never the checkout the test runs in: a regression here would rewrite it
    rc, out = cli("rewrite", "v１.2.4", d)
    record("rewrite refuses a tag with non-ASCII digits and writes nothing", rc == 1 and "not a release tag" in out
           and status(d) == "", out)
    shutil.rmtree(d)


# ---------------------------------------------------------------------------------------------------------------
# The transaction of record-release and rewrite (tools/release_pins.py, "Transaction"): a refusal writes nothing,
# a failure in the commit phase is rolled back, an interrupted run is recovered from its journal.
JOURNAL = ".git/release-pins-txn"


def cli_env(extra, *args):
    """cli with extra environment variables; a process killed by a signal has a negative return code."""
    r = subprocess.run([sys.executable, "-I", TOOL, *args], capture_output=True, text=True,
                       env=dict(os.environ, **extra))
    return r.returncode, r.stdout + r.stderr


def fault(spec):
    return {RP.FAULT_ENV: spec}


def file_sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def snapshot(repo):
    """The state a refusal or a rollback must leave alone: HEAD; the SHA-256 and the modification time of
    .git/index; type, mode, SHA-256 (a link: its target) and modification time of everything in the working tree,
    tracked or not; the files of .git/objects; and, for a refusal, every file of .git with its SHA-256."""
    tree, gitdir = {}, {}
    for base, dirs, files in os.walk(repo):
        rel = os.path.relpath(base, repo)
        if rel == ".git" or rel.startswith(".git" + os.sep):
            for f in dirs + files:
                full = os.path.join(base, f)
                if os.path.islink(full) or f in files:
                    gitdir[os.path.join(rel, f)] = os.readlink(full) if os.path.islink(full) else file_sha(full)
            continue
        for name in dirs + files:
            full = os.path.join(base, name)
            st = os.lstat(full)
            what = os.readlink(full) if os.path.islink(full) else file_sha(full) if os.path.isfile(full) else "dir"
            tree[os.path.relpath(full, repo)] = (oct(st.st_mode), what, None if what == "dir" else st.st_mtime_ns)
    tree.pop(".git", None)
    return {"head": git(repo, "rev-parse", "HEAD").decode().strip(),
            "index": (gitdir.get(os.path.join(".git", "index")),
                      os.stat(os.path.join(repo, ".git/index")).st_mtime_ns),
            "tree": tree, "git": gitdir,
            "objects": sorted(p for p in gitdir if p.startswith(os.path.join(".git", "objects") + os.sep))}


def unchanged(a, b, keys=("head", "index", "tree", "objects", "git")):
    return [k for k in keys if a[k] != b[k]]


RESTORED = ("head", "index", "tree")   # after a rollback: unreachable objects of `git add` may stay, and the lock


def txn_repo(extra=None, prepare=None):
    """A tree on which `record-release v1.3.0 HEX` succeeds: pins at v1.2.3, the notes of v1.3.0 committed. One
    managed file is executable, and one tracked file has a newer mtime than the index knows (a git command that
    refreshed the real index would rewrite it)."""
    d = make_repo(synthetic(extra=extra))
    write(d, "docs/release-notes/v1.3.0.md", "# notes\n")
    os.chmod(os.path.join(d, "docs/policy.md"), 0o755)
    commit_all(d, "notes v1.3.0")
    if prepare:
        prepare(d)
    stale = os.path.join(d, "docs/release-notes/v1.2.3.md")
    os.utime(stale, (os.stat(stale).st_atime + 100, os.stat(stale).st_mtime + 100))
    return d


def old_record_release(repo, tag, sha):
    """What record-release did before it was a transaction, written here independently of the module: the record,
    every managed line set to tag in place, `git add -A`. Returns the tree of the index."""
    write(repo, f"docs/release-notes/{tag}.commit", sha + "\n")
    for f, t in RP.MANAGED:
        lines = read(repo, f).split("\n")
        write(repo, f, "\n".join(t.replace("{tag}", tag) if oracle_regex(t).fullmatch(x) else x for x in lines))
    git(repo, "add", "-A")
    return git(repo, "write-tree").decode().strip()


def standin_git(body):
    """A directory holding a `git` to put first on PATH: it runs the shell lines of body ($REAL: the real git;
    $add: 1 if an argument is `add`), then the real git with the same arguments."""
    tmp = tempfile.mkdtemp(prefix="release-pins-git-")
    with open(os.path.join(tmp, "git"), "w", encoding="utf-8") as fh:
        fh.write(f'#!/bin/sh\nREAL="{shutil.which("git")}"\nadd=0\n'
                 f'for a in "$@"; do if [ "$a" = add ]; then add=1; fi; done\n{body}\nexec "$REAL" "$@"\n')
    os.chmod(os.path.join(tmp, "git"), 0o755)
    return tmp


def managed_bytes(repo):
    out = {}
    for f in sorted({f for f, _ in RP.MANAGED}):
        with open(os.path.join(repo, f), "rb") as fh:
            out[f] = fh.read()
    return out


def case_txn_refusals():
    def refused(name, prepare=None, tag="v1.3.0", sha=HEX, extra=None, expect="refused"):
        d = txn_repo(extra, prepare)
        before = snapshot(d)
        rc, out = cli("record-release", tag, sha, d)
        diff = unchanged(before, snapshot(d))
        record(f"refusal writes nothing (HEAD, index bytes, working tree, objects, .git): {name}",
               rc == 1 and "refused" in out and expect in out and "Traceback" not in out and not diff, (rc, out, diff))
        shutil.rmtree(d)

    def append(path, text):
        def f(d):
            with open(os.path.join(d, path), "a", encoding="utf-8") as fh:
                fh.write(text)
        return f

    def then(*steps):
        def f(d):
            for s in steps:
                s(d)
        return f

    def edit(path, old, new):
        return lambda d: write(d, path, read(d, path).replace(old, new))

    commit = commit_all
    stage = lambda d: git(d, "add", "-A")   # noqa: E731
    t0 = RP.MANAGED[0][1].replace("{tag}", "v1.2.3")
    refused("a tag that is not vX.Y.Z", tag="v1.3", expect="not a release tag")
    refused("a commit that is not a full lower-case hash", sha=HEX[:39], expect="not a full lower-case commit hash")
    refused("an existing record of another commit",
            then(lambda d: write(d, "docs/release-notes/v1.3.0.commit", "f" * 40 + "\n"), commit),
            expect="a record is never rewritten")
    refused("an existing, untracked record of another commit",
            lambda d: write(d, "docs/release-notes/v1.3.0.commit", "f" * 40 + "\n"),
            expect="a record is never rewritten")
    refused("the release notes a managed line names are missing",
            then(lambda d: os.remove(os.path.join(d, "docs/release-notes/v1.3.0.md")), commit),
            expect="docs/release-notes/v1.3.0.md, which is not a tracked file")
    refused("an unclassified pin in a committed file", extra={"docs/install.md": 'rev = "v1.2.3"\n'},
            expect="unclassified pin")
    refused("an out-of-scope staged change", then(edit("README.md", "intro:", "Intro:"), stage),
            expect="README.md:1: a change that is not a managed line set to v1.3.0")
    refused("an out-of-scope unstaged added line", append("README.md", "an extra line\n"),
            expect="README.md: its number of lines changed")
    refused("an out-of-scope staged deletion", lambda d: git(d, "rm", "-q", "lakefile.toml"),
            expect="lakefile.toml: changed, and it holds no managed line")
    refused("an out-of-scope unstaged modification", append("lakefile.toml", "# edited\n"),
            expect="lakefile.toml: changed, and it holds no managed line")
    refused("an untracked extra file", lambda d: write(d, "docs/other.md", "new\n"),
            expect="docs/other.md: changed, and it holds no managed line")
    refused("an untracked file with an unclassified pin", lambda d: write(d, "docs/install.md", 'rev = "v1.3.0"\n'),
            expect="unclassified pin")
    refused("a managed line is missing", then(edit("README.md", t0 + "\n", ""), commit),
            expect="no line is the managed")
    refused("a managed line is duplicated", then(append("README.md", t0 + "\n"), commit),
            expect="exactly one is required")
    refused("a managed line is malformed", then(edit("README.md", '"v1.2.3"', '"v1.2"'), commit),
            expect="malformed managed line")
    refused("a managed file is not tracked",
            then(lambda d: git(d, "rm", "-q", "--cached", "docs/policy.md"),
                 lambda d: git(d, "commit", "-q", "-m", "x")),
            expect="docs/policy.md: missing or not UTF-8")
    # the same for rewrite
    for name, prepare, tag in (("a bad tag", None, "v1.3"),
                               ("a duplicated managed line", then(append("README.md", t0 + "\n"), commit), "v1.3.0")):
        d = txn_repo(None, prepare)
        before = snapshot(d)
        rc, out = cli("rewrite", tag, d)
        diff = unchanged(before, snapshot(d))
        record(f"rewrite refusal writes nothing: {name}", rc == 1 and "refused" in out and not diff, (out, diff))
        shutil.rmtree(d)


def case_txn_success():
    d, ref = txn_repo(), txn_repo()
    try:
        want_tree = old_record_release(ref, "v1.3.0", HEX)
        want_files = managed_bytes(ref)
        old_files = managed_bytes(d)
        readers = {f: open(os.path.join(d, f), "rb") for f in old_files}   # opened before the run, read after it
        rc, out = cli("record-release", "v1.3.0", HEX, d)
        seen = {f: fh.read() for f, fh in readers.items()}
        for fh in readers.values():
            fh.close()
        record("a reader that opened a managed file before record-release still reads the whole old file (the file "
               "is replaced by rename, never written in place)", rc == 0 and seen == old_files
               and managed_bytes(d) != old_files, out)
        tree = git(d, "write-tree").decode().strip()
        record("record-release leaves in the index the tree the earlier in-place implementation left (computed "
               "independently)", rc == 0 and tree == want_tree, (out, tree, want_tree))
        mode = os.stat(os.path.join(d, "docs/policy.md")).st_mode & 0o777
        record("record-release writes the same bytes, keeps the mode of a replaced file, leaves no journal or "
               "temporary file, and nothing unstaged",
               managed_bytes(d) == want_files and mode == 0o755 and read(d, "docs/release-notes/v1.3.0.commit")
               == HEX + "\n" and not os.path.exists(os.path.join(d, JOURNAL))
               and {p: v[:2] for p, v in snapshot(d)["tree"].items()}
               == {p: v[:2] for p, v in snapshot(ref)["tree"].items()}
               and all(ln[1] == " " for ln in status(d).splitlines()), (oct(mode), status(d)))
        rc_c, out_c = cli("check", d)
        record("the tree after record-release passes the check", rc_c == 0, out_c)
        # idempotent: staged but not committed, then committed
        before = snapshot(d)
        rc2, out2 = cli("record-release", "v1.3.0", HEX, d)
        diff2 = unchanged(before, snapshot(d))
        commit_all(d, "pins")
        before = snapshot(d)
        rc3, out3 = cli("record-release", "v1.3.0", HEX, d)
        diff3 = unchanged(before, snapshot(d))
        record("record-release again (staged, then committed) succeeds and changes nothing, not even the index bytes",
               rc2 == 0 and rc3 == 0 and not diff2 and not diff3, (out2, diff2, out3, diff3))
    finally:
        shutil.rmtree(d)
        shutil.rmtree(ref)
    # a file changed in the second the index was written, its size unchanged, and a git that compares only size and
    # whole seconds (core.checkStat=minimal): git tells by the time of the index file, which the private copy keeps
    d, ref = txn_repo(), txn_repo()
    try:
        want_tree = old_record_release(ref, "v1.3.0", HEX)
        git(d, "config", "core.checkStat", "minimal")
        git(d, "config", "core.trustctime", "false")
        times = {f: os.stat(os.path.join(d, f)).st_mtime_ns for f in managed_bytes(d)}
        rc1, out1 = cli("rewrite", "v1.3.0", d)
        for f, t in times.items():
            os.utime(os.path.join(d, f), ns=(t, t))
        os.utime(os.path.join(d, ".git/index"), ns=(min(times.values()), min(times.values())))
        time.sleep(max(0.0, min(times.values()) // 10**9 + 2.05 - time.time()))
        rc2, out2 = cli("record-release", "v1.3.0", HEX, d)
        tree = git(d, "write-tree").decode().strip()
        record("record-release sees a same-size change made in the second the index was written (the candidate "
               "index keeps the time of the index file)", rc1 == 0 and rc2 == 0 and tree == want_tree, (out2, tree))
    finally:
        shutil.rmtree(d)
        shutil.rmtree(ref)
    # the change is in the working tree already but not staged (rewrite, then record-release): the index is staged
    d, ref = txn_repo(), txn_repo()
    try:
        want_tree = old_record_release(ref, "v1.3.0", HEX)
        rc1, out1 = cli("rewrite", "v1.3.0", d)
        rc2, out2 = cli("record-release", "v1.3.0", HEX, d)
        record("record-release after a plain rewrite stages the same tree",
               rc1 == 0 and rc2 == 0 and git(d, "write-tree").decode().strip() == want_tree, (out1, out2))
    finally:
        shutil.rmtree(d)
        shutil.rmtree(ref)


def case_txn_fault_injection():
    n = len({f for f, _ in RP.MANAGED})
    points = (["journal-unarmed", "journal-armed"] + [f"replaced-{k}" for k in range(1, n + 1)]
              + ["created", "git-add", "added", "verified"])
    for point in points:
        d = txn_repo()
        before = snapshot(d)
        rc, out = cli_env(fault(point + ":raise"), "record-release", "v1.3.0", HEX, d)
        diff = unchanged(before, snapshot(d), RESTORED)
        rc_c, out_c = cli("check", d)
        record(f"an exception at step boundary {point} of record-release is rolled back completely",
               rc == 1 and f"injected fault at {point}" in out and "rolled back" in out and not diff
               and not os.path.exists(os.path.join(d, JOURNAL)) and rc_c == 0, (rc, out, diff, out_c))
        shutil.rmtree(d)
    d = txn_repo()
    rc, out = cli_env(fault("replaced-9:raise"), "record-release", "v1.3.0", HEX, d)
    record(f"there are exactly {n} replacements (a fault at the next boundary never fires) and the hook is inert at "
           "other points", rc == 0 and "injected" not in out, out)
    shutil.rmtree(d)
    # a real failure of git in the commit phase (a stand-in git whose `add` on the real index fails)
    d = txn_repo()
    tmp = standin_git('if [ $add = 1 ] && [ -z "${GIT_INDEX_FILE:-}" ]; then echo boom >&2; exit 7; fi')
    before = snapshot(d)
    rc, out = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", "")}, "record-release", "v1.3.0", HEX, d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("a failing `git add -A` in the commit phase is rolled back completely",
           rc == 1 and "git add -A failed" in out and "boom" in out and "rolled back" in out and not diff
           and not os.path.exists(os.path.join(d, JOURNAL)), (rc, out, diff))
    shutil.rmtree(d)
    shutil.rmtree(tmp)
    # the real `git add -A` stages something other than the validated candidate (a stand-in git that stages nothing)
    d = txn_repo()
    tmp = standin_git('if [ $add = 1 ] && [ -z "${GIT_INDEX_FILE:-}" ]; then exit 0; fi')
    before = snapshot(d)
    rc, out = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", "")}, "record-release", "v1.3.0", HEX, d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("an index tree other than the validated one is rolled back completely",
           rc == 1 and "not the validated" in out and "rolled back" in out and not diff, (rc, out, diff))
    shutil.rmtree(d)
    shutil.rmtree(tmp)
    # ... and one that stages something else as well: the rollback of the run restores the index it left itself
    d = txn_repo()
    tmp = standin_git(f'if [ $add = 1 ] && [ -z "${{GIT_INDEX_FILE:-}}" ]; then "$REAL" "$@" || exit 1\n'
                      f'  "$REAL" -C "{d}" rm -q --cached lakefile.toml; exit 0; fi')
    before = snapshot(d)
    rc, out = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", "")}, "record-release", "v1.3.0", HEX, d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("an index that the run's own `git add` left with another tree is restored by the run's rollback",
           rc == 1 and "not the validated" in out and "index restored" in out and not diff, (rc, out, diff))
    shutil.rmtree(d)
    shutil.rmtree(tmp)
    # rewrite uses the same writer
    for point in ("journal-armed", "replaced-1", f"replaced-{n}", "verified"):
        d = txn_repo()
        before = snapshot(d)
        rc, out = cli_env(fault(point + ":raise"), "rewrite", "v1.3.0", d)
        diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
        record(f"an exception at step boundary {point} of rewrite is rolled back completely",
               rc == 1 and f"injected fault at {point}" in out and "rolled back" in out and not diff
               and not os.path.exists(os.path.join(d, JOURNAL)), (rc, out, diff))
        shutil.rmtree(d)
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli("rewrite", "v1.3.0", d)
    after = snapshot(d)
    record("rewrite does not touch the index or the object database and leaves no journal",
           rc == 0 and not unchanged(before, after, ("head", "index", "objects")) and before["tree"] != after["tree"]
           and not os.path.exists(os.path.join(d, JOURNAL)), out)
    shutil.rmtree(d)


def case_txn_interruption():
    files = sorted({f for f, _ in RP.MANAGED})
    ref = txn_repo()
    old_record_release(ref, "v1.3.0", HEX)
    new_bytes = managed_bytes(ref)
    shutil.rmtree(ref)

    def killed(point):
        d = txn_repo()
        before = snapshot(d)
        old_bytes = managed_bytes(d)
        rc, out = cli_env(fault(point + ":kill"), "record-release", "v1.3.0", HEX, d)
        return d, before, old_bytes, rc, out

    # SIGKILL after two of the replacements
    d, before, old_bytes, rc, out = killed("replaced-2")
    now = managed_bytes(d)
    kinds = ["new" if now[f] == new_bytes[f] else "old" if now[f] == old_bytes[f] else "OTHER" for f in files]
    record("SIGKILL after 2 replacements: every managed file holds its old or its new bytes, none is partial, and the "
           "journal is left", rc == -9 and kinds.count("new") == 2 and kinds.count("old") == len(files) - 2
           and os.path.isfile(os.path.join(d, JOURNAL, "ARMED")), (rc, out, kinds))
    mid = snapshot(d)
    for name, args in (("check", ("check", d)), ("record-release", ("record-release", "v1.3.0", HEX, d)),
                       ("rewrite", ("rewrite", "v1.3.0", d))):
        rc, out = cli(*args)
        record(f"with a leftover journal, {name} refuses, names recover and changes nothing",
               rc == 1 and "release_pins.py recover" in out and "PASS" not in out and not unchanged(mid, snapshot(d)),
               (rc, out))
    with open(os.path.join(d, JOURNAL, "backup", "0"), "rb") as fh:
        backup = fh.read()
    write(d, JOURNAL + "/backup/0", "damaged\n")
    mid = snapshot(d)
    rc, out = cli("recover", d)
    record("recover verifies the backups first: with a damaged one it fails, restores nothing and keeps the journal",
           rc == 1 and "kept" in out and unchanged(mid, snapshot(d)) in ([], ["git"])
           and os.path.isdir(os.path.join(d, JOURNAL)), (rc, out))
    with open(os.path.join(d, JOURNAL, "backup", "0"), "wb") as fh:
        fh.write(backup)
    rc, out = cli("recover", d)
    diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    record("recover after SIGKILL restores the exact state before the run (HEAD, index bytes, working tree, objects) "
           "and removes the journal", rc == 0 and "2 file(s) restored" in out and not diff
           and not os.path.exists(os.path.join(d, JOURNAL)), (rc, out, diff))
    after = snapshot(d)
    rc, out = cli("recover", d)
    record("a second recover is a no-op", rc == 0 and "nothing to recover" in out and not unchanged(after, snapshot(d)),
           (rc, out))
    rc, out = cli("record-release", "v1.3.0", HEX, d)
    rc_c, out_c = cli("check", d)
    record("after recover the same record-release succeeds", rc == 0 and rc_c == 0, (out, out_c))
    shutil.rmtree(d)

    # SIGKILL between the writing of a temporary file and its rename
    d, before, old_bytes, rc, out = killed("writing-3")
    temps = [p for p in snapshot(d)["tree"] if p.endswith(RP.NEW_SUFFIX)]
    now = managed_bytes(d)
    rc2, out2 = cli("recover", d)
    diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    record("SIGKILL while the third file is being written: the file itself is still the old one, complete; recover "
           "removes the temporary file and restores the exact state",
           rc == -9 and len(temps) == 1 and [f for f in files if now[f] != old_bytes[f]] == files[:2] and rc2 == 0
           and not diff, (rc, temps, out2, diff))
    shutil.rmtree(d)

    # SIGKILL after `git add -A`: the index is put back too
    d, before, old_bytes, rc, out = killed("added")
    changed = snapshot(d)["index"][0] != before["index"][0]
    rc2, out2 = cli("recover", d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("SIGKILL after `git add -A`: recover restores every file, removes the record and restores the index bytes",
           rc == -9 and changed and rc2 == 0 and "index restored" in out2 and "1 created file(s) removed" in out2
           and not diff, (rc, out2, diff))
    shutil.rmtree(d)

    # SIGKILL during recover itself, then recover again
    d, before, old_bytes, rc, out = killed(f"replaced-{len(files)}")
    rc2, out2 = cli_env(fault("restored-2:kill"), "recover", d)
    half = unchanged(before, snapshot(d), RESTORED)
    rc3, out3 = cli("recover", d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("recover killed half-way and run again restores the exact state",
           rc == -9 and rc2 == -9 and half == ["tree"] and rc3 == 0 and not diff, (rc2, half, rc3, out3, diff))
    shutil.rmtree(d)

    # SIGKILL before the journal is armed: nothing was changed
    d, before, old_bytes, rc, out = killed("journal-unarmed")
    present = os.path.isdir(os.path.join(d, JOURNAL)) and not os.path.exists(os.path.join(d, JOURNAL, "ARMED"))
    same = not unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    rc_c, out_c = cli("check", d)
    rc2, out2 = cli("recover", d)
    diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    record("SIGKILL before the journal is armed: nothing was changed, check refuses, recover says so and removes the "
           "journal", rc == -9 and present and same and rc_c == 1 and "recover" in out_c and rc2 == 0
           and "not armed" in out2 and "nothing had been changed" in out2 and not diff
           and not os.path.exists(os.path.join(d, JOURNAL)), (rc, out_c, out2, diff))
    shutil.rmtree(d)

    # signals a handler catches: rolled back by the process itself
    for action, signame, point in (("term", "SIGTERM", "replaced-2"), ("int", "SIGINT", "created"),
                                   ("hup", "SIGHUP", "added"), ("term", "SIGTERM", "journal-unarmed")):
        d = txn_repo()
        before = snapshot(d)
        rc, out = cli_env(fault(f"{point}:{action}"), "record-release", "v1.3.0", HEX, d)
        diff = unchanged(before, snapshot(d), RESTORED)
        record(f"{signame} in the commit phase (at {point}) is rolled back by the handler; exit 1",
               rc == 1 and signame in out and "rolled back" in out and "injected" not in out and not diff
               and not os.path.exists(os.path.join(d, JOURNAL)), (rc, out, diff))
        shutil.rmtree(d)
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli_env(fault("replaced-1:term"), "rewrite", "v1.3.0", d)
    diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    record("SIGTERM during rewrite is rolled back by the handler", rc == 1 and "rolled back" in out and not diff,
           (rc, out, diff))
    shutil.rmtree(d)

    # SIGKILL after the last step, before the commit point: the work is all there, and still nothing may run
    d, before, old_bytes, rc, out = killed("verified")
    mid = snapshot(d)
    done = managed_bytes(d) == new_bytes and mid["index"][0] != before["index"][0]
    rc1, out1 = cli("rewrite", "v1.3.0", d)
    rc2, out2 = cli("record-release", "v1.3.0", HEX, d)
    same = not unchanged(mid, snapshot(d))
    rc3, out3 = cli("recover", d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("SIGKILL before the commit point, every step done: rewrite and record-release (which would have nothing "
           "to write) still refuse; recover restores the exact state",
           rc == -9 and done and rc1 == 1 and "release_pins.py recover" in out1 and rc2 == 1
           and "release_pins.py recover" in out2 and same and rc3 == 0 and not diff, (out1, out2, out3, diff))
    shutil.rmtree(d)

    # another writer during the decision (a stand-in git that edits after the candidate `git add -A`): the run
    # stops before it changes anything and keeps the other writer's edit
    for name, action, expect in (
            ("a managed file", 'printf "concurrent edit\\n" >> README.md', "README.md changed while"),
            ("the index", '"$REAL" rm -q --cached lakefile.toml', "the index changed while")):
        d = txn_repo()
        tmp = standin_git(f'if [ $add = 1 ] && [ -n "${{GIT_INDEX_FILE:-}}" ]; then "$REAL" "$@"; rc=$?; cd "{d}"\n'
                          f'  unset GIT_INDEX_FILE GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES\n'
                          f'  {action}; exit $rc; fi')
        before = snapshot(d)
        rc, out = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", "")}, "record-release", "v1.3.0", HEX,
                          d)
        after = snapshot(d)
        if name == "a managed file":
            theirs = read(d, "README.md").endswith("concurrent edit\n") and after["index"] == before["index"]
        else:
            theirs = after["index"] != before["index"] and after["tree"] == before["tree"]
        record(f"another writer changes {name} during the decision: the run stops before any change of its own, "
               "and the other writer's change stays",
               rc == 1 and expect in out and "nothing had been changed" in out and theirs
               and not os.path.exists(os.path.join(d, JOURNAL))
               and not os.path.exists(os.path.join(d, "docs/release-notes/v1.3.0.commit")), (rc, out))
        shutil.rmtree(d)
        shutil.rmtree(tmp)

    # SIGTERM from outside while the real `git add -A` of the commit phase runs (a stand-in git that waits there)
    d = txn_repo()
    mark = os.path.join(d, ".git", "in-git-add")
    tmp = standin_git(f'if [ $add = 1 ] && [ -z "${{GIT_INDEX_FILE:-}}" ]; then : > "{mark}"; exec sleep 60; fi')
    before = snapshot(d)
    p = subprocess.Popen([sys.executable, "-I", TOOL, "record-release", "v1.3.0", HEX, d], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, env=dict(os.environ, PATH=tmp + os.pathsep
                                                                       + os.environ.get("PATH", "")))
    for _ in range(600):
        if os.path.exists(mark) or p.poll() is not None:
            break
        time.sleep(0.05)
    reached = os.path.exists(mark) and p.poll() is None
    p.send_signal(signal.SIGTERM)
    try:
        out = p.communicate(timeout=30)[0]
    except subprocess.TimeoutExpired:
        p.kill()
        out = "timeout: " + p.communicate()[0]
    diff = unchanged(before, snapshot(d), RESTORED)
    record("SIGTERM from outside during the real `git add -A` of the commit phase is rolled back by the handler",
           reached and p.returncode == 1 and "SIGTERM" in out and "rolled back" in out and not diff
           and not os.path.exists(os.path.join(d, JOURNAL)), (reached, p.returncode, out, diff))
    shutil.rmtree(d)
    shutil.rmtree(tmp)

    # a transaction in progress in another process (it holds the lock): no second one, and no recover under it
    if RP.fcntl is not None:
        d, before, old_bytes, rc, out = killed("replaced-2")
        fresh = txn_repo()
        before_fresh = snapshot(fresh)
        mid = snapshot(d)
        fds = []
        for repo in (d, fresh):
            fds.append(os.open(os.path.join(repo, ".git", RP.JOURNAL + ".lock"), os.O_RDWR | os.O_CREAT, 0o666))
            RP.fcntl.flock(fds[-1], RP.fcntl.LOCK_EX)
        rc1, out1 = cli("record-release", "v1.3.0", HEX, fresh)
        rc2, out2 = cli("recover", d)
        diff = unchanged(before_fresh, snapshot(fresh), RESTORED + ("objects",)) + unchanged(mid, snapshot(d))
        for fd in fds:
            os.close(fd)
        rc3, out3 = cli("recover", d)
        record("while another process holds the transaction lock, record-release refuses and recover does not touch "
               "the journal; both write nothing",
               rc1 == 1 and "another release-pins transaction is running" in out1 and rc2 == 1
               and "is running" in out2 and not diff and rc3 == 0
               and not unchanged(before, snapshot(d), RESTORED), (out1, out2, diff, out3))
        shutil.rmtree(d)
        shutil.rmtree(fresh)
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli("recover", d)
    record("recover without a journal writes nothing at all", rc == 0 and "nothing to recover" in out
           and not unchanged(before, snapshot(d)), (rc, out))
    shutil.rmtree(d)

def case_txn_symlinks():
    def refused(name, prepare, expect, args=("record-release", "v1.3.0", HEX)):
        d = txn_repo(None, prepare)
        before = snapshot(d)
        rc, out = cli(*args, d)
        diff = unchanged(before, snapshot(d))
        record(f"{args[0]} refuses {name} and writes nothing", rc == 1 and "refused" in out and expect in out
               and not diff, (rc, out, diff))
        shutil.rmtree(d)

    def link_file(d):
        os.rename(os.path.join(d, "README.md"), os.path.join(d, "docs/progress-readme.md"))
        os.symlink("docs/progress-readme.md", os.path.join(d, "README.md"))

    def link_parent(d):
        os.rename(os.path.join(d, "examples"), os.path.join(d, "examples-real"))
        os.symlink("examples-real", os.path.join(d, "examples"))

    def link_record(target):
        def f(d):
            write(d, "elsewhere.txt", HEX + "\n")
            os.symlink(target, os.path.join(d, "docs/release-notes/v1.3.0.commit"))
        return f

    def dangling(d):
        os.symlink("nowhere", os.path.join(d, "docs/release-notes/v1.3.0.commit"))

    refused("a managed file that is a symbolic link", link_file, "README.md: a symbolic link or not a regular file")
    refused("a managed file below a symbolic link", link_parent, "examples is a symbolic link or not a directory")
    refused("a record path that is a symbolic link to a file holding the commit", link_record("../../elsewhere.txt"),
            "docs/release-notes/v1.3.0.commit: a symbolic link or not a regular file")
    refused("a record path that is a dangling symbolic link", dangling,
            "docs/release-notes/v1.3.0.commit: a symbolic link or not a regular file")
    refused("a taken temporary name", lambda d: write(d, ".README.md" + RP.NEW_SUFFIX, "x\n"), "temporary name")
    refused("a managed file that is a symbolic link", link_file, "README.md: a symbolic link or not a regular file",
            args=("rewrite", "v1.3.0"))
    refused("a managed file below a symbolic link", link_parent, "examples is a symbolic link or not a directory",
            args=("rewrite", "v1.3.0"))


# ---------------------------------------------------------------------------------------------------------------
# recover and rollback are safe against what an independent review of the first transaction found: a git child
# that outlives a killed run, I/O errors read as "absent", a journal that is damaged or not this tool's, a
# repository that changed after the kill.
PATCHED = r'''
import importlib.util, os, sys
spec = importlib.util.spec_from_file_location("release_pins", sys.argv[1])
RP = importlib.util.module_from_spec(spec)
spec.loader.exec_module(RP)
exec(sys.argv[2])
sys.exit(RP.main(sys.argv[3:]))
'''


def patched_cli(patch, *args, env=None):
    """The command line with the module changed in-process first by the Python lines of patch (an I/O error at a
    chosen call, a signal at a chosen instant): what no environment can provoke."""
    r = subprocess.run([sys.executable, "-I", "-c", PATCHED, TOOL, patch, *args], capture_output=True, text=True,
                       env=dict(os.environ, **(env or {})))
    return r.returncode, r.stdout + r.stderr


def killed_at(point, extra=""):
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli_env(fault(point + ":kill" + extra), "record-release", "v1.3.0", HEX, d)
    return d, before, rc


def recover_refuses(name, d, expect, before=None):
    """recover exits 1 with the message, changes nothing at all and keeps the journal; with `before`, a second
    recover (after the caller undid the damage: pass a function) is not run here."""
    mid = snapshot(d)
    rc, out = cli("recover", d)
    diff = unchanged(mid, snapshot(d))
    record(f"recover refuses, changes nothing and keeps the journal: {name}",
           rc == 1 and expect in out and "Traceback" not in out and not diff
           and os.path.lexists(os.path.join(d, JOURNAL)), (rc, out, diff))


def recovers(name, d, before, keys=RESTORED):
    rc, out = cli("recover", d)
    diff = unchanged(before, snapshot(d), keys)
    record(name, rc == 0 and not diff and not os.path.lexists(os.path.join(d, JOURNAL))
           and not os.path.lexists(os.path.join(d, ".git/index.lock")), (rc, out, diff))


def rearm(d):
    with open(os.path.join(d, JOURNAL, "journal.json"), "rb") as fh:
        text = fh.read()
    write(d, JOURNAL + "/ARMED", hashlib.sha256(text).hexdigest() + "\n")


def edit_journal(d, change):
    path = os.path.join(d, JOURNAL, "journal.json")
    with open(path, encoding="utf-8") as fh:
        j = json.load(fh)
    j = change(j) or j
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(j, fh)
    rearm(d)


def case_txn_orphaned_git():
    """A killed run's own `git add -A` must not write the index after recover has restored it."""
    def slow_run(extra):
        d = txn_repo()
        git(d, "config", "filter.slow.clean", "sleep 3; cat")
        write(d, ".git/info/attributes", "docs/release-notes/v1.3.0.commit filter=slow\n")
        before = snapshot(d)
        p = subprocess.Popen([sys.executable, "-I", TOOL, "record-release", "v1.3.0", HEX, d],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=dict(os.environ, **extra))
        t0 = time.time()
        lock = os.path.join(d, ".git/index.lock")
        while p.poll() is None and time.time() - t0 < 60 and not (
                os.path.exists(os.path.join(d, JOURNAL, "child")) and os.path.exists(lock)):
            time.sleep(0.01)
        running = p.poll() is None and os.path.exists(os.path.join(d, ".git/index.lock"))
        time.sleep(0.3)
        p.kill()
        p.communicate()
        child = None
        try:
            with open(os.path.join(d, JOURNAL, "child"), encoding="utf-8") as fh:
                child = json.load(fh)["pid"]
        except (OSError, ValueError, KeyError):
            pass
        return d, before, running, child

    def ended(pid):
        return pid is not None and RP._proc_start(pid) is None

    # without the parent-death signal (as on a platform that has none): the git child goes on, holding index.lock
    d, before, running, child = slow_run(fault("pdeathsig:off"))
    mid = snapshot(d)
    rc1, out1 = cli("recover", d)
    held = unchanged(mid, snapshot(d), ("head", "index", "tree"))
    kept = os.path.isdir(os.path.join(d, JOURNAL))
    t0 = time.time()
    while not (ended(child) and not os.path.exists(os.path.join(d, ".git/index.lock"))) and time.time() - t0 < 60:
        time.sleep(0.05)
    staged = snapshot(d)["index"][0] != before["index"][0]
    rc2, out2 = cli("recover", d)
    diff = unchanged(before, snapshot(d), RESTORED)
    time.sleep(0.5)
    later = unchanged(before, snapshot(d), RESTORED)
    record("a killed run's `git add -A` that is still running: recover refuses (journal kept, nothing changed) "
           "until it has ended, then restores the index it wrote; the state stays restored",
           running and child and rc1 == 1 and ("still running" in out1 or "index.lock" in out1) and not held and kept
           and staged and rc2 == 0 and "index restored" in out2 and not diff and not later,
           (running, child, rc1, out1, held, staged, rc2, out2, diff, later))
    shutil.rmtree(d)
    if sys.platform.startswith("linux"):
        d, before, running, child = slow_run({})
        t0 = time.time()
        while not (ended(child) and not os.path.exists(os.path.join(d, ".git/index.lock"))) and time.time() - t0 < 2:
            time.sleep(0.01)
        quick = ended(child) and not os.path.exists(os.path.join(d, ".git/index.lock"))
        untouched = snapshot(d)["index"] == before["index"]
        rc2, out2 = cli("recover", d)
        diff = unchanged(before, snapshot(d), RESTORED)
        time.sleep(3.5)
        later = unchanged(before, snapshot(d), RESTORED)
        record("on Linux the git child of a killed run is ended by the kernel at once, its index.lock removed, and "
               "the index never written", running and quick and untouched and rc2 == 0 and not diff and not later,
               (running, child, quick, untouched, rc2, out2, diff, later))
        shutil.rmtree(d)

    # the same two conditions, made by hand
    d, before, rc = killed_at("added")
    write(d, ".git/index.lock", "another git\n")
    recover_refuses("another process's index.lock exists", d, "index.lock exists")
    os.remove(os.path.join(d, ".git/index.lock"))
    sleeper = subprocess.Popen(["sleep", "60"])
    write(d, JOURNAL + "/child", json.dumps({"pid": sleeper.pid, "start": RP._proc_start(sleeper.pid)}) + "\n")
    recover_refuses("the recorded git process is still running", d, "is still running")
    sleeper.kill()
    sleeper.wait()
    recovers("recover restores once the lock is gone and the recorded process has ended", d, before)
    shutil.rmtree(d)

    # a rollback killed while it holds the index lock, at both states of the lock: the next one knows its own lock
    for point in ("index-locked", "index-lock-full"):
        d, before, rc = killed_at("added")
        rc1, out1 = cli_env(fault(point + ":kill"), "recover", d)
        lock = os.path.exists(os.path.join(d, ".git/index.lock"))
        rc_c, out_c = cli("check", d)
        rc2, out2 = cli("recover", d)
        diff = unchanged(before, snapshot(d), RESTORED)
        record(f"recover killed while it holds index.lock ({point}) leaves a lock the next recover knows as its "
               "own, and that one restores the exact state",
               rc1 == -9 and lock and rc_c == 1 and rc2 == 0 and not diff
               and not os.path.exists(os.path.join(d, ".git/index.lock")), (rc1, lock, rc2, out2, diff))
        shutil.rmtree(d)


def case_txn_io_errors():
    """An I/O error is never read as 'not there'; ARMED appears whole or not at all."""
    eio = ("import errno\n_l, _s = os.lstat, os.stat\n"
           "def _bad(f):\n"
           "    def g(p, *a, **k):\n"
           "        if str(p).endswith(TARGET): raise OSError(errno.EIO, 'injected I/O error', str(p))\n"
           "        return f(p, *a, **k)\n"
           "    return g\n"
           "os.lstat, os.stat = _bad(_l), _bad(_s)\n")
    for point, target, what in (("replaced-2", "release-pins-txn/ARMED", "the marker ARMED"),
                                ("created", "v1.3.0.commit", "the created record"),
                                ("added", "README.md", "a managed file")):
        d, before, rc = killed_at(point)
        mid = snapshot(d)
        rc1, out1 = patched_cli(f"TARGET = {target!r}\n" + eio, "recover", d)
        diff = unchanged(mid, snapshot(d), ("head", "index", "tree"))
        kept = os.path.isfile(os.path.join(d, JOURNAL, "ARMED"))
        rc2, out2 = cli("recover", d)
        after = unchanged(before, snapshot(d), RESTORED)
        record(f"an I/O error on {what} during recover is an error: nothing restored or removed, the journal kept; "
               "the next recover restores", rc1 == 1 and "Traceback" not in out1 and not diff and kept and rc2 == 0
               and not after, (rc1, out1, diff, kept, rc2, out2, after))
        shutil.rmtree(d)
    # the same during the rollback of the run itself
    d = txn_repo()
    before = snapshot(d)
    rc1, out1 = patched_cli("TARGET = 'release-pins-txn/ARMED'\n" + eio.replace("if str(p)", "if FIRE and str(p)")
                            + "FIRE = []\n_f = RP._fault\n"
                              "def fault(point):\n"
                              "    if point == 'created': FIRE.append(1)\n"
                              "    return _f(point)\n"
                              "RP._fault = fault\n", "record-release", "v1.3.0", HEX, d,
                            env=fault("created:raise"))
    kept = os.path.isfile(os.path.join(d, JOURNAL, "ARMED"))
    rc2, out2 = cli("recover", d)
    after = unchanged(before, snapshot(d), RESTORED)
    record("an I/O error on ARMED during the rollback of the run itself keeps the journal (it is not read as "
           "'not armed'); recover restores", rc1 == 1 and "DID NOT FINISH" in out1 and kept and rc2 == 0 and not after,
           (rc1, out1, kept, rc2, out2, after))
    shutil.rmtree(d)

    # ARMED deleted after files were replaced: 'no ARMED' alone is not believed
    d, before, rc = killed_at("replaced-2")
    with open(os.path.join(d, JOURNAL, "ARMED"), "rb") as fh:
        armed = fh.read()
    os.remove(os.path.join(d, JOURNAL, "ARMED"))
    recover_refuses("ARMED is gone although files were replaced", d, "is not armed (no ARMED), but")
    with open(os.path.join(d, JOURNAL, "ARMED"), "wb") as fh:
        fh.write(armed)
    recovers("with ARMED back, recover restores", d, before)
    shutil.rmtree(d)
    d, before, rc = killed_at("replaced-2")
    os.remove(os.path.join(d, JOURNAL, "journal.json"))
    recover_refuses("journal.json is gone", d, "no journal.json but other parts")
    shutil.rmtree(d)

    # ARMED is written under another name and renamed: a kill between the two is 'not armed'
    d, before, rc = killed_at("armed-tmp")
    state = sorted(n for n in os.listdir(os.path.join(d, JOURNAL)) if n.startswith("ARMED"))
    same = not unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    rc_c, out_c = cli("check", d)
    rc2, out2 = cli("recover", d)
    diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    record("a kill between the writing of ARMED.tmp and its rename leaves a journal that is not armed: nothing was "
           "changed, check refuses, recover removes it", rc == -9 and state == ["ARMED.tmp"] and same and rc_c == 1
           and rc2 == 0 and "not armed" in out2 and not diff and not os.path.lexists(os.path.join(d, JOURNAL)),
           (rc, state, out2, diff))
    shutil.rmtree(d)
    d, before, rc = killed_at("armed-tmp")
    write(d, JOURNAL + "/ARMED.tmp", "")
    recovers("an empty ARMED.tmp is not armed either", d, before, ("head", "index", "tree", "objects"))
    shutil.rmtree(d)
    # a failing flock is not 'another transaction'
    d = txn_repo()
    before = snapshot(d)
    rc, out = patched_cli("import errno\n"
                          "def flock(fd, op): raise OSError(errno.ENOLCK, 'no locks available')\n"
                          "RP.fcntl.flock = flock\n", "record-release", "v1.3.0", HEX, d)
    diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    record("a flock that fails is reported as such, not as another transaction; nothing is written",
           rc == 1 and "refused" in out and "cannot take the transaction lock" in out and "another" not in out
           and not diff, (rc, out, diff))
    shutil.rmtree(d)


def case_txn_recover_validation():
    """recover acts only on a journal this tool wrote, and only on a repository an interrupted run left."""
    # a forged, self-consistent journal in a clean repository
    d = txn_repo()
    victim = d + "-victim.txt"
    with open(victim, "w", encoding="utf-8") as fh:
        fh.write("precious\n")
    write(d, "lakefile.toml", read(d, "lakefile.toml") + "# an uncommitted edit\n")
    os.makedirs(os.path.join(d, JOURNAL, "backup"))
    os.makedirs(os.path.join(d, JOURNAL, "new"))
    write(d, JOURNAL + "/backup/0", "OVERWRITTEN\n")
    write(d, JOURNAL + "/new/0", read(d, "lakefile.toml"))
    h = hashlib.sha256(b"OVERWRITTEN\n").hexdigest()
    h_new = hashlib.sha256(read(d, "lakefile.toml").encode()).hexdigest()
    for name, forged in (
            ("replaces a file that is no managed file",
             {"replace": [{"path": "lakefile.toml", "sha256": h, "mode": 0o644, "mtime_ns": 0, "new_sha256": h_new}],
              "create": []}),
            ("removes a file outside the repository",
             {"replace": [], "create": [{"path": "../" + os.path.basename(victim), "new_sha256": h}]}),
            ("removes a tracked file that is no commit record",
             {"replace": [], "create": [{"path": "docs/release-notes/v1.2.3.md", "new_sha256": h}]}),
            ("has an absolute path",
             {"replace": [], "create": [{"path": os.path.join(d, "docs/release-notes/v1.2.3.commit"),
                                         "new_sha256": h}]})):
        j = dict({"version": 2, "command": "record-release", "head": before_head(d),
                  "index": {"existed": True, "sha256": file_sha(os.path.join(d, ".git/index")), "mtime_ns": 0,
                            "tree": git(d, "rev-parse", "HEAD^{tree}").decode().strip()}}, **forged)
        write(d, JOURNAL + "/journal.json", json.dumps(j))
        rearm(d)
        recover_refuses(f"a forged journal that {name}", d, "not a journal this tool writes")
    record("the forged journals destroyed nothing", os.path.exists(victim)
           and read(d, "lakefile.toml").endswith("# an uncommitted edit\n")
           and os.path.exists(os.path.join(d, "docs/release-notes/v1.2.3.md")))
    shutil.rmtree(d)
    os.remove(victim)

    # a real journal, damaged or edited
    def damaged(name, change, expect, point="replaced-2"):
        d, before, rc = killed_at(point)
        change(d)
        recover_refuses(name, d, expect)
        left = [p for p in snapshot(d)["tree"] if p.endswith((RP.OLD_SUFFIX, RP.NEW_SUFFIX))]
        record(f"and leaves no temporary file: {name}", not left, left)
        shutil.rmtree(d)

    def types(j):
        j["replace"][0]["mode"] = "x"

    def other_path(j):
        j["replace"][0]["path"] = "lakefile.toml"

    def extra_key(j):
        j["replace"][0]["backup"] = "../../../README.md"

    def bool_mode(j):
        j["replace"][0]["mode"] = True

    def version(j):
        j["version"] = 1

    def twice(j):
        j["replace"].append(dict(j["replace"][0]))

    damaged("journal.json has a wrong type (mode is a string)", lambda d: edit_journal(d, types), "not a journal")
    damaged("journal.json has a wrong type (mode is a boolean)", lambda d: edit_journal(d, bool_mode),
            "not a journal")
    damaged("journal.json names a path that is no managed file", lambda d: edit_journal(d, other_path),
            "not a journal")
    damaged("journal.json has a key this tool does not write", lambda d: edit_journal(d, extra_key),
            "not a journal")
    damaged("journal.json has another version", lambda d: edit_journal(d, version), "not a journal")
    damaged("journal.json lists a file twice", lambda d: edit_journal(d, twice), "not a journal")
    damaged("journal.json is a JSON list", lambda d: edit_journal(d, lambda j: [1]), "not a journal")
    damaged("journal.json is cut short", lambda d: write(d, JOURNAL + "/journal.json", '{"version": 2, "comm'),
            "ARMED does not name journal.json")
    damaged("the copy of the new bytes does not have its recorded SHA-256",
            lambda d: write(d, JOURNAL + "/new/0", "something else\n"), "new/0 is missing or does not have")
    damaged("the journal holds a file this tool does not write",
            lambda d: write(d, JOURNAL + "/backup/9", "x"), "is not part of a journal")

    def link_backup(d):
        os.rename(os.path.join(d, JOURNAL, "backup"), os.path.join(d, ".git", "elsewhere"))
        os.symlink("../elsewhere", os.path.join(d, JOURNAL, "backup"))
    damaged("the backup directory is a symbolic link", link_backup, "is not part of a journal")

    def link_managed(d):
        os.rename(os.path.join(d, "docs"), os.path.join(d, "docs-real"))
        os.symlink("docs-real", os.path.join(d, "docs"))
    damaged("a managed file now lies below a symbolic link", link_managed, "docs is a symbolic link")
    for name, make in (("a symbolic link", lambda p: os.symlink("/nonexistent", p)),
                       ("a file", lambda p: open(p, "w").close())):
        d = txn_repo()
        make(os.path.join(d, JOURNAL))
        recover_refuses(f"the journal path is {name}", d, "is not a directory (a symbolic link or a file)")
        rc, out = cli("check", d)
        record(f"check refuses while the journal path is {name}", rc == 1 and "recover" in out, out)
        shutil.rmtree(d)

    # the repository changed after the kill
    def repo_changed(name, point, change, expect, undo=None):
        d, before, rc = killed_at(point)
        change(d)
        recover_refuses(name, d, expect)
        shutil.rmtree(d)

    repo_changed("a replaced file was edited after the kill", "replaced-2",
                 lambda d: write(d, "README.md", read(d, "README.md") + "my own edit\n"),
                 "README.md holds neither the bytes of before the transaction nor the bytes the transaction wrote")
    repo_changed("a replaced file was removed after the kill", "replaced-2",
                 lambda d: os.remove(os.path.join(d, "README.md")), "README.md holds neither")
    repo_changed("the record was edited after the kill", "created",
                 lambda d: write(d, "docs/release-notes/v1.3.0.commit", "f" * 40 + "\n# my own edit\n"),
                 "docs/release-notes/v1.3.0.commit does not hold the bytes the transaction wrote")
    repo_changed("HEAD moved after the kill (the applied state was committed)", "verified",
                 lambda d: git(d, "commit", "-q", "-m", "pins"), "when the transaction began")
    repo_changed("the index was changed after the kill", "added",
                 lambda d: git(d, "rm", "-q", "--cached", "lakefile.toml"),
                 "the index is neither the one of before the transaction nor the one the transaction staged")
    repo_changed("a file of another name sits at a temporary name", "replaced-2",
                 lambda d: write(d, ".README.md" + RP.OLD_SUFFIX, "not ours\n"), "is not a temporary file of this")
    # the user's edit of an untouched managed file is kept, and the index a later `git add` of the applied state made
    d, before, rc = killed_at("verified")
    git(d, "add", "-A")
    recovers("an index staged again by hand after the kill (the same tree) is accepted and restored", d, before)
    shutil.rmtree(d)


def before_head(d):
    return git(d, "rev-parse", "HEAD").decode().strip()


def case_txn_decision_extra():
    """What used to be found only after writing, or not at all, is refused in the decision phase."""
    def refused(name, prepare, expect, extra=None, keys=("head", "index", "tree", "objects", "git")):
        d = txn_repo(extra, prepare)
        before = snapshot(d)
        rc, out = cli("record-release", "v1.3.0", HEX, d)
        diff = unchanged(before, snapshot(d), keys)
        record(f"refused before any write: {name}", rc == 1 and "refused" in out and expect in out
               and "Traceback" not in out and not diff, (rc, out, diff))
        shutil.rmtree(d)

    def embedded(d):
        sub = os.path.join(d, "sub")
        os.mkdir(sub)
        git(sub, "init", "-q", "-b", "main")
        write(sub, "a", "a\n")
        commit_all(sub)

    refused("a managed file with the assume-unchanged bit",
            lambda d: git(d, "update-index", "--assume-unchanged", "README.md"), "README.md: its index entry has")
    refused("a managed file with the skip-worktree bit",
            lambda d: git(d, "update-index", "--skip-worktree", "docs/policy.md"), "docs/policy.md: its index entry")
    def sparse(d):
        # sparse patterns that leave examples/ out, the files still there (as git leaves files it finds changed)
        git(d, "config", "core.sparseCheckout", "true")
        git(d, "config", "core.sparseCheckoutCone", "false")
        write(d, ".git/info/sparse-checkout", "/*\n!/examples/\n")

    refused("managed files outside the sparse-checkout definition", sparse,
            "examples/consumer/lakefile.toml: outside the sparse-checkout definition")
    refused("a record path ignored through .git/info/exclude",
            lambda d: write(d, ".git/info/exclude", "*.commit\n"), "ignored by a gitignore rule")
    refused("a record path ignored through a committed .gitignore", None, "ignored by a gitignore rule",
            extra={".gitignore": "v1.3.0.commit\n"})
    refused("an index.lock (another git command, or a stale lock)", lambda d: write(d, ".git/index.lock", ""),
            "index.lock exists")
    refused("an embedded repository, which `git add -A` stages as a gitlink", embedded,
            "sub: an entry of mode 160000")
    refused("a mode-only change of an unrelated file", lambda d: os.chmod(os.path.join(d, "lakefile.toml"), 0o755),
            "lakefile.toml: its mode changed (100644 -> 100755)")
    refused("a mode change of a managed file", lambda d: os.chmod(os.path.join(d, "README.md"), 0o755),
            "README.md: its mode changed (100644 -> 100755)")
    refused("a staged symbolic link", lambda d: os.symlink("README.md", os.path.join(d, "link.md")),
            "link.md: an entry of mode 120000")
    # a git probe that fails is an error, not 'absent'
    for sub in ("cat-file", "ls-tree", "check-ignore"):
        d = txn_repo()
        tmp = standin_git(f'for a in "$@"; do if [ "$a" = {sub} ]; then echo boom >&2; exit 7; fi; done')
        own = tempfile.mkdtemp(prefix="release-pins-tmp-")
        before = snapshot(d)
        rc, out = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", ""), "TMPDIR": own}, "record-release",
                          "v1.3.0", HEX, d)
        diff = unchanged(before, snapshot(d))
        record(f"a failing `git {sub}` in the decision phase is an error (exit 1), not 'absent'; nothing is "
               "written and no temporary directory is left", rc == 1 and f"git {sub}" in out and "failed" in out
               and not diff and os.listdir(own) == [], (rc, out, diff, os.listdir(own)))
        for x in (d, tmp, own):
            shutil.rmtree(x)
    # a repository path with a colon (the alternates of the private object directory)
    base = tempfile.mkdtemp(prefix="release-pins-")
    d = os.path.join(base, 'a:b "c" #d')
    os.rename(txn_repo(), d)
    rc, out = cli("record-release", "v1.3.0", HEX, d)
    rc_c, out_c = cli("check", d)
    record("a repository path with a colon, a quote and a hash sign works", rc == 0 and rc_c == 0, (out, out_c))
    shutil.rmtree(base)


def case_txn_signals_and_output():
    # SIGQUIT is handled like the others
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli_env(fault("replaced-2:quit"), "record-release", "v1.3.0", HEX, d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("SIGQUIT in the commit phase is rolled back by the handler; exit 1",
           rc == 1 and "SIGQUIT" in out and "rolled back" in out and not diff
           and not os.path.lexists(os.path.join(d, JOURNAL)), (rc, out, diff))
    shutil.rmtree(d)
    # a signal in the instant after the journal directory is made
    d = txn_repo()
    before = snapshot(d)
    rc, out = patched_cli("import signal\n_mk = os.mkdir\n"
                          "def mkdir(p, *a, **k):\n"
                          "    _mk(p, *a, **k)\n"
                          "    if str(p).endswith('release-pins-txn'): os.kill(os.getpid(), signal.SIGTERM)\n"
                          "os.mkdir = mkdir\n", "record-release", "v1.3.0", HEX, d)
    diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    rc2, out2 = cli("record-release", "v1.3.0", HEX, d)
    record("a signal right after the journal directory is made leaves no journal; the next run works",
           rc == 1 and "SIGTERM" in out and not diff and rc2 == 0, (rc, out, diff, out2))
    shutil.rmtree(d)
    # a signal in the decision phase: nothing written, the private directory removed
    d = txn_repo()
    own = tempfile.mkdtemp(prefix="release-pins-tmp-")
    mark = own + ".mark"
    tmp = standin_git(f'if [ $add = 1 ] && [ -n "${{GIT_INDEX_FILE:-}}" ]; then : > "{mark}"; exec sleep 60; fi')
    before = snapshot(d)
    p = subprocess.Popen([sys.executable, "-I", TOOL, "record-release", "v1.3.0", HEX, d], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True,
                         env=dict(os.environ, TMPDIR=own, PATH=tmp + os.pathsep + os.environ.get("PATH", "")))
    for _ in range(600):
        if os.path.exists(mark) or p.poll() is not None:
            break
        time.sleep(0.05)
    reached = os.path.exists(mark) and p.poll() is None and len(os.listdir(own)) == 1
    p.send_signal(signal.SIGTERM)
    try:
        out = p.communicate(timeout=30)[0]
    except subprocess.TimeoutExpired:
        p.kill()
        out = "timeout: " + p.communicate()[0]
    diff = unchanged(before, snapshot(d))
    record("SIGTERM in the decision phase: exit 1, nothing written, the private directory removed",
           reached and p.returncode == 1 and "interrupted by SIGTERM before anything was written" in out
           and not diff and os.listdir(own) == [], (reached, p.returncode, out, diff, os.listdir(own)))
    for x in (d, tmp, own):
        shutil.rmtree(x)
    if os.path.exists(mark):
        os.remove(mark)
    # a signal after the commit point does not change the result
    d = txn_repo()
    rc, out = cli_env(fault("committed:term"), "record-release", "v1.3.0", HEX, d)
    rc_c, out_c = cli("check", d)
    record("a signal after the commit point is ignored: the run reports and exits 0",
           rc == 0 and "staged" in out and rc_c == 0 and not os.path.lexists(os.path.join(d, JOURNAL)), (rc, out))
    shutil.rmtree(d)

    # stdout closed by the reader: the exit code is the transaction's, the message goes to stderr
    for name, prepare, want_rc, want in (("a committed run", None, 0, "staged"),
                                         ("a refusal", lambda d: write(d, "x.txt", "x\n"), 1, "refused")):
        d = txn_repo(None, prepare)
        p = subprocess.Popen([sys.executable, "-I", TOOL, "record-release", "v1.3.0", HEX, d],
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        p.stdout.close()
        err = p.stderr.read()
        p.wait()
        p.stderr.close()
        staged = bool(git(d, "diff", "--cached", "--name-only"))
        record(f"with stdout closed, {name} exits {want_rc} and says so on stderr",
               p.returncode == want_rc and want in err and staged == (want_rc == 0), (p.returncode, err))
        shutil.rmtree(d)


def case_txn_remains():
    # release-pins-txn.done: named up front; removed by recover only with the marker
    for name, make, provable in (
            ("a file", lambda p: open(p, "w").close(), False),
            ("an empty directory", os.mkdir, False),
            ("a directory with the marker FINISHED",
             lambda p: (os.makedirs(os.path.join(p, "backup")), open(os.path.join(p, "backup", "0"), "w").close(),
                        open(os.path.join(p, "FINISHED"), "w").write("committed\n")), True)):
        d = txn_repo()
        done = os.path.join(d, ".git", RP.DONE)
        make(done)
        before = snapshot(d)
        results = [cli("check", d), cli("record-release", "v1.3.0", HEX, d), cli("rewrite", "v1.3.0", d)]
        same = not unchanged(before, snapshot(d))
        record(f"{RP.DONE} planted as {name}: check, record-release and rewrite refuse, name it and write nothing",
               all(rc == 1 and RP.DONE in out and "recover" in out for rc, out in results) and same, results)
        rc, out = cli("recover", d)
        if provable:
            rc2, out2 = cli("record-release", "v1.3.0", HEX, d)
            record(f"recover removes {RP.DONE} when it holds the marker FINISHED; the next run works",
                   rc == 0 and not os.path.lexists(done) and rc2 == 0, (rc, out, out2))
        else:
            record(f"recover does not remove {RP.DONE} planted as {name}: it says so and changes nothing",
                   rc == 1 and "not the remains of a finished transaction" in out
                   and not unchanged(before, snapshot(d)), (rc, out))
        shutil.rmtree(d)
    # the lock file is gone after a clean run, after a rollback and after a recover; a file of another owner at
    # the old temporary name of the index is not touched
    d = txn_repo()
    write(d, ".git/index.release-pins-txn.old", "not ours\n")
    lock = os.path.join(d, ".git", RP.LOCK)
    rc1, out1 = cli_env(fault("added:raise"), "record-release", "v1.3.0", HEX, d)
    gone1 = not os.path.lexists(lock)
    rc2, out2 = cli_env(fault("added:kill"), "record-release", "v1.3.0", HEX, d)
    rc3, out3 = cli("recover", d)
    gone3 = not os.path.lexists(lock)
    rc4, out4 = cli("record-release", "v1.3.0", HEX, d)
    record("the lock file is removed after a rollback, after a recover and after a clean run; a foreign "
           ".git/index.release-pins-txn.old is left alone",
           rc1 == 1 and gone1 and rc2 == -9 and rc3 == 0 and gone3 and rc4 == 0 and not os.path.lexists(lock)
           and read(d, ".git/index.release-pins-txn.old") == "not ours\n", (out1, out3, out4))
    shutil.rmtree(d)


def main():
    for case in (case_definition, case_synthetic_valid_rewrite_idempotent, case_records_untouched,
                 case_stale_managed, case_unclassified, case_unrelated_versions, case_malformed, case_real_tree,
                 case_pin_forms, case_frozen_and_result_records, case_record_release, case_workflow_wiring,
                 case_txn_refusals, case_txn_success, case_txn_fault_injection, case_txn_interruption,
                 case_txn_symlinks, case_txn_orphaned_git, case_txn_io_errors, case_txn_recover_validation,
                 case_txn_decision_extra, case_txn_signals_and_output, case_txn_remains):
        try:
            case()
        except Exception as e:  # a crash in a case is a failure of that case, never a skipped one
            record(f"{case.__name__} ran to the end", False, repr(e))
    for name, ok, detail in RESULTS:
        print(f"{'ok  ' if ok else 'FAIL'} {name}" + ("" if ok else f": {detail}"))
    bad = sum(not ok for _, ok, _ in RESULTS)
    print(f"test_release_pins: {'PASS' if not bad else 'FAIL'} ({len(RESULTS) - bad} of {len(RESULTS)} cases)")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
