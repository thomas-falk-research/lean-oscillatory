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
import random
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
    # A fixture commit can be followed immediately by a snapshot of every
    # file under .git. Finish any automatic maintenance before returning.
    return subprocess.run(["git", "-C", repo, "-c", "maintenance.autoDetach=false",
                           "-c", "gc.autoDetach=false", *args], env=ENV, check=True, capture_output=True).stdout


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
        first_ok = (rc == 0 and staged == sorted(changed_managed + ["docs/release-notes/v9.9.9.commit"])
                    and read(d, S20) == rec and read(d, "docs/release-notes/v9.9.9.commit") == HEX + "\n")
        record("record-release on the real tree stages the commit record and the managed files only, and the "
               "session-20 record stays byte for byte",
               first_ok, (out, staged, {"exit": rc}))
        rc2, out2 = cli("check", d)
        rc3, out3 = cli("record-release", "v9.9.9", HEX, d)
        staged3 = sorted(p for p in git(d, "diff", "--cached", "--name-only").decode().split("\n") if p)
        record("record-release a second time changes nothing more",
               first_ok and rc2 == 0 and rc3 == 0 and staged3 == staged,
               (out2, out3, {"prerequisite_ok": first_ok, "first_exit": rc, "check_exit": rc2,
                             "second_exit": rc3, "staged_before": staged, "staged_after": staged3}))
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


def pipe_capacity():
    """The bytes a pipe takes before a writer blocks, measured (64 KiB on Linux with pages of 4 KiB; more with larger
    pages)."""
    r, w = os.pipe()
    try:
        os.set_blocking(w, False)
        n = 0
        try:
            while True:
                n += os.write(w, b"\0" * 4096)
        except BlockingIOError:
            return n
    finally:
        os.close(r)
        os.close(w)


def case_git_child_input_beyond_pipe():
    """The input of a git child that does not fit into a pipe is written whole and stdin is closed, also when the
    child reads nothing of it in the first waits of 0.1 s of _run_git. Main at 406e3fa, CI run 47306163468 (job
    quick, Python 3.12.3): Popen.communicate called again after TimeoutExpired does not go on writing the input
    before Python 3.13, so `git hash-object --stdin-paths` over the real tree (272 kB of paths) waited for the rest
    until the time limit of 120 s ended it. Here a stand-in git holds the real one for 0.5 s, which makes that
    deterministic; the time limit is 30 s, far above what the work needs."""
    cap = pipe_capacity()
    slow = 'for a in "$@"; do if [ "$a" = --stdin-paths ]; then sleep 0.5; fi; done'
    names = [f"long/{i:03d}-" + "x" * 200 + ".txt" for i in range(32)]
    d = make_repo({n: f"file {i}\n" for i, n in enumerate(names)})
    tmp = standin_git(slow)
    saved = {k: os.environ.get(k) for k in ("PATH", RP.TIMEOUT_ENV)}
    try:
        want = {n: git(d, "hash-object", "--", n).decode().strip() for n in names}
        paths = names * (2 * cap // sum(len(n) + 1 for n in names) + 1)
        size = sum(len(n) + 1 for n in paths)
        os.environ.update({"PATH": tmp + os.pathsep + os.environ.get("PATH", ""), RP.TIMEOUT_ENV: "30"})
        t0 = time.monotonic()
        try:
            got, error = RP._work_oids(d, paths), None
        except SystemExit as e:              # the time limit: the error the tool raises (not an Exception)
            got, error = None, str(e)
        took = time.monotonic() - t0
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
    record(f"git hash-object --stdin-paths given {size} bytes of paths (more than twice the {cap} a pipe takes) by a "
           "git that reads nothing in its first 0.5 s: every path is written, stdin is closed and the ids are git's "
           "own, well within the time limit", got == want and error is None and took < 30,
           (error, round(took, 2), sys.version.split()[0]))
    shutil.rmtree(d)
    # ... and the same through record-release, whose decision phase hashes every tracked file of the tree
    extra = {f"long/{i:04d}-" + "y" * 200 + ".txt": f"file {i}\n" for i in range(2 * cap // 210 + 1)}
    d = txn_repo(extra=extra)
    try:
        tracked = len([p for p in git(d, "ls-files", "-z").split(b"\0") if p])
        rc, out = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", ""), RP.TIMEOUT_ENV: "30"},
                          "record-release", "v1.3.0", HEX, d)
        staged = sorted(p for p in git(d, "diff", "--cached", "--name-only").decode().split("\n") if p)
        record(f"record-release on a tree of {tracked} tracked files under a git that reads nothing of its "
               "stdin in its first 0.5 s: staged the commit record and the managed files only, nothing left",
               rc == 0 and staged == sorted({f for f, _ in RP.MANAGED} | {"docs/release-notes/v1.3.0.commit"})
               and leftovers(d) == [], (rc, out, staged))
    finally:
        shutil.rmtree(d)
        shutil.rmtree(tmp)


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
    tracked or not; the files of .git/objects; and, for a refusal, every file of .git with its SHA-256 (but the
    lock file and the private directory of a command: see leftovers)."""
    tree, gitdir = {}, {}
    for base, dirs, files in os.walk(repo):
        rel = os.path.relpath(base, repo)
        if rel == ".git" or rel.startswith(".git" + os.sep):
            if rel == os.path.join(".git", RP.PROBE) or rel.startswith(os.path.join(".git", RP.PROBE) + os.sep):
                continue
            for f in dirs + files:
                full = os.path.join(base, f)
                if (os.path.islink(full) or f in files) and (rel, f) != (".git", RP.LOCK):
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


def changes(a, b, keys=("head", "index", "tree", "objects", "git"), most=5):
    """For a failure's detail only (decides nothing): what differs between two snapshots, per key; for the tree and
    .git, the first paths that were added, removed or changed, with their two values."""
    out = {}
    for k in unchanged(a, b, keys):
        if isinstance(a[k], dict):
            paths = sorted(p for p in set(a[k]) | set(b[k]) if a[k].get(p) != b[k].get(p))
            out[k] = [(p, a[k].get(p), b[k].get(p)) for p in paths[:most]] + ([f"... {len(paths) - most} more"]
                                                                            if len(paths) > most else [])
        elif isinstance(a[k], list):
            out[k] = {"added": sorted(set(b[k]) - set(a[k]))[:most], "removed": sorted(set(a[k]) - set(b[k]))[:most]}
        else:
            out[k] = (a[k], b[k])
    return out


RESTORED = ("head", "index", "tree")   # after a rollback: unreachable objects may stay in the object database
SAME = ("head", "index", "tree", "objects", "git")


def leftovers(repo):
    """What a command may leave in .git only while it runs or after it was killed: the journal, its remains, the
    lock file, the private directory, an index.lock."""
    return [n for n in (RP.JOURNAL, RP.DONE, RP.LOCK, RP.PROBE, "index.lock")
            if os.path.lexists(os.path.join(repo, ".git", n))] + quarantines(repo)


def gone(path):
    if os.path.lexists(path):
        os.remove(path)


def quarantines(repo):
    return sorted(n for n in os.listdir(os.path.join(repo, ".git")) if n.startswith(RP.ABANDONED))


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
               rc == 1 and "refused" in out and expect in out and "Traceback" not in out and not diff
               and leftovers(d) == [], (rc, out, diff, leftovers(d)))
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
    # the real tree: the same index tree as the earlier implementation
    d, ref = copy_real_tree(), copy_real_tree()
    try:
        for x in (d, ref):
            write(x, "docs/release-notes/v9.9.9.md", "# notes\n")
            commit_all(x, "notes v9.9.9")
        want_tree = old_record_release(ref, "v9.9.9", HEX)
        rc, out = cli("record-release", "v9.9.9", HEX, d)
        record("real tree: record-release leaves in the index the tree the earlier in-place implementation left",
               rc == 0 and git(d, "write-tree").decode().strip() == want_tree and leftovers(d) == [], out)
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
    points = (["journal-unarmed", "armed-tmp", "journal-armed", "blobs"] + [f"replaced-{k}" for k in range(1, n + 1)]
              + ["created", "added", "index-locked", "installed", "verified"])
    for point in points:
        d = txn_repo()
        before = snapshot(d)
        rc, out = cli_env(fault(point + ":raise"), "record-release", "v1.3.0", HEX, d)
        diff = unchanged(before, snapshot(d), RESTORED)
        rc_c, out_c = cli("check", d)
        record(f"an exception at step boundary {point} of record-release is rolled back completely",
               rc == 1 and f"injected fault at {point}" in out and "rolled back" in out and not diff
               and leftovers(d) == [] and rc_c == 0, (rc, out, diff, leftovers(d), out_c))
        shutil.rmtree(d)
    d = txn_repo()
    rc, out = cli_env(fault("replaced-9:raise"), "record-release", "v1.3.0", HEX, d)
    record(f"there are exactly {n} replacements (a fault at the next boundary never fires) and the hook is inert at "
           "other points", rc == 0 and "injected" not in out, out)
    shutil.rmtree(d)
    # real failures of git in the commit phase (a stand-in git): the object store, the private refresh of the
    # candidate index, and a completed index whose tree is not the validated one
    for name, body, expect in (
            ("`git hash-object -w` fails",
             'if [ -z "${GIT_INDEX_FILE:-}" ]; then for a in "$@"; do if [ "$a" = -w ]; then echo boom >&2; '
             'exit 7; fi; done; fi', "git hash-object -w --no-filters --stdin failed: boom"),
            ("the private `git update-index --refresh` fails",
             'for a in "$@"; do if [ "$a" = --refresh ]; then echo "README.md: needs update"; exit 1; fi; done',
             "the working tree is not what the candidate index holds: README.md: needs update"),
            ("the completed index has another tree",
             'if [ -z "${GIT_OBJECT_DIRECTORY:-}" ]; then for a in "$@"; do if [ "$a" = write-tree ]; then '
             'echo 4b825dc642cb6eb9a060e54bf8d69288fbee4904; exit 0; fi; done; fi', "not the validated")):
        d = txn_repo()
        tmp = standin_git(body)
        before = snapshot(d)
        rc, out = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", "")}, "record-release", "v1.3.0", HEX,
                          d)
        diff = unchanged(before, snapshot(d), RESTORED)
        record(f"in the commit phase, {name}: rolled back completely, the index never touched",
               rc == 1 and expect in out and "rolled back" in out and not diff and leftovers(d) == [],
               (rc, out, diff, leftovers(d)))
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
               and leftovers(d) == [], (rc, out, diff))
        shutil.rmtree(d)
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli("rewrite", "v1.3.0", d)
    after = snapshot(d)
    record("rewrite does not touch the index or the object database and leaves no journal",
           rc == 0 and not unchanged(before, after, ("head", "index", "objects")) and before["tree"] != after["tree"]
           and leftovers(d) == [], out)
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
    record("SIGKILL after 2 replacements: every managed file holds its old or its new bytes, none is partial, the "
           "index is untouched and the journal is left", rc == -9 and kinds.count("new") == 2
           and kinds.count("old") == len(files) - 2 and os.path.isfile(os.path.join(d, JOURNAL, "ARMED"))
           and snapshot(d)["index"] == before["index"], (rc, out, kinds))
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
           rc == 1 and "kept" in out and "--abandon" in out and not unchanged(mid, snapshot(d), SAME)
           and os.path.isdir(os.path.join(d, JOURNAL)), (rc, out))
    with open(os.path.join(d, JOURNAL, "backup", "0"), "wb") as fh:
        fh.write(backup)
    rc, out = cli("recover", d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("recover after SIGKILL restores the exact state before the run (HEAD, index bytes, working tree) "
           "and removes the journal, the lock file and the private directory",
           rc == 0 and "2 file(s) restored" in out and not diff and leftovers(d) == [], (rc, out, diff, leftovers(d)))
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
    diff = unchanged(before, snapshot(d), RESTORED)
    record("SIGKILL while the third file is being written: the file itself is still the old one, complete; recover "
           "removes the temporary file and restores the exact state",
           rc == -9 and len(temps) == 1 and [f for f in files if now[f] != old_bytes[f]] == files[:2] and rc2 == 0
           and not diff, (rc, temps, out2, diff))
    shutil.rmtree(d)

    # SIGKILL around the installation of the index
    for point, index_new, lock in (("added", False, False), ("index-locked", False, True), ("installed", True, False),
                                   ("verified", True, False)):
        d, before, old_bytes, rc, out = killed(point)
        mid = snapshot(d)
        state = (mid["index"][0] != before["index"][0], os.path.exists(os.path.join(d, ".git/index.lock")))
        rc2, out2 = cli("recover", d)
        diff = unchanged(before, snapshot(d), RESTORED)
        record(f"SIGKILL at {point}: the index is " + ("the new one" if index_new else "still the old one")
               + (", index.lock holds the new one whole" if lock else "") + "; recover restores every file, removes "
               "the record and leaves the exact index of before",
               rc == -9 and state == (index_new, lock) and rc2 == 0 and "1 created file(s) removed" in out2
               and ("index restored" in out2) == index_new and not diff and leftovers(d) == [],
               (rc, state, out2, diff, leftovers(d)))
        shutil.rmtree(d)

    # SIGKILL during recover itself, then recover again
    for point in ("restored-2", "restore-locked", "index-restored", "undone"):
        d, before, old_bytes, rc, out = killed("verified")
        rc2, out2 = cli_env(fault(point + ":kill"), "recover", d)
        lock = os.path.exists(os.path.join(d, ".git/index.lock"))
        rc3, out3 = cli("recover", d)
        diff = unchanged(before, snapshot(d), RESTORED)
        record(f"recover killed at {point} and run again restores the exact state",
               rc == -9 and rc2 == -9 and lock == (point in ("restored-2", "restore-locked")) and rc3 == 0
               and not diff and leftovers(d) == [], (rc2, lock, rc3, out3, diff, leftovers(d)))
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
           and "not armed" in out2 and "nothing had been changed" in out2 and not diff and leftovers(d) == [],
           (rc, out_c, out2, diff))
    shutil.rmtree(d)

    # signals a handler catches: rolled back by the process itself
    for action, signame, point in (("term", "SIGTERM", "replaced-2"), ("int", "SIGINT", "created"),
                                   ("hup", "SIGHUP", "installed"), ("term", "SIGTERM", "journal-unarmed"),
                                   ("quit", "SIGQUIT", "replaced-2")):
        d = txn_repo()
        before = snapshot(d)
        rc, out = cli_env(fault(f"{point}:{action}"), "record-release", "v1.3.0", HEX, d)
        diff = unchanged(before, snapshot(d), RESTORED)
        record(f"{signame} in the commit phase (at {point}) is rolled back; exit 5",
               rc == 5 and f"interrupted by {signame} in the commit phase" in out and "rolled back" in out
               and "injected" not in out and not diff
               and leftovers(d) == [], (rc, out, diff))
        shutil.rmtree(d)
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli_env(fault("replaced-1:term"), "rewrite", "v1.3.0", d)
    diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    record("SIGTERM during rewrite is rolled back; exit 5", rc == 5 and "rolled back" in out and not diff,
           (rc, out, diff))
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
               rc == 1 and expect in out and "nothing had been changed" in out and theirs and leftovers(d) == []
               and not os.path.exists(os.path.join(d, "docs/release-notes/v1.3.0.commit")), (rc, out))
        shutil.rmtree(d)
        shutil.rmtree(tmp)

    # SIGTERM from outside while a git command of the commit phase runs (a stand-in git that waits there)
    d = txn_repo()
    mark = os.path.join(d, ".git", "in-commit-git")
    tmp = standin_git(f'if [ -z "${{GIT_INDEX_FILE:-}}" ]; then for a in "$@"; do if [ "$a" = -w ]; then '
                      f': > "{mark}"; exec sleep 60; fi; done; fi')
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
    os.remove(mark)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("SIGTERM from outside while a git command of the commit phase runs is rolled back by the handler",
           reached and p.returncode == 5 and "SIGTERM" in out and "rolled back" in out and not diff
           and leftovers(d) == [], (reached, p.returncode, out, diff))
    shutil.rmtree(d)
    shutil.rmtree(tmp)

    # a command in progress in another process (it holds the lock): no second one, and no recover under it
    if RP.fcntl is not None:
        d, before, old_bytes, rc, out = killed("replaced-2")
        fresh = txn_repo()
        before_fresh = snapshot(fresh)
        mid = snapshot(d)
        fds = []
        for repo in (d, fresh):
            fds.append(os.open(os.path.join(repo, ".git", RP.LOCK), os.O_RDWR | os.O_CREAT, 0o666))
            RP.fcntl.flock(fds[-1], RP.fcntl.LOCK_EX)
        rc1, out1 = cli("record-release", "v1.3.0", HEX, fresh)
        rc2, out2 = cli("recover", d)
        diff = unchanged(before_fresh, snapshot(fresh), RESTORED + ("objects",)) + unchanged(mid, snapshot(d), SAME)
        for fd in fds:
            os.close(fd)
        rc3, out3 = cli("recover", d)
        record("while another process holds the lock, record-release refuses and recover does not touch the "
               "journal; both write nothing",
               rc1 == 1 and "another release-pins command is running" in out1 and rc2 == 1
               and "another release-pins command is running" in out2 and not diff and rc3 == 0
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
# The index is installed and restored through git's own lock; recover acts only on a journal this tool wrote and
# on a repository an interrupted run left; whatever it refuses, `recover --abandon` ends.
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


def original_mode(before, path):
    """Read the pre-transaction fixture permissions independently of the recovery journal and host umask."""
    return int(before["tree"][path][0], 8) & 0o777


def recover_refuses(name, d, expect, hint=True):
    """recover exits 1 with the message (and names the way out), changes nothing and keeps the journal."""
    mid = snapshot(d)
    rc, out = cli("recover", d)
    diff = unchanged(mid, snapshot(d), SAME)
    record(f"recover refuses, changes nothing and keeps the journal: {name}",
           rc == 1 and expect in out and "Traceback" not in out and not diff and (not hint or "--abandon" in out)
           and os.path.lexists(os.path.join(d, JOURNAL)), (rc, out, diff))


def recovers(name, d, before, keys=RESTORED):
    rc, out = cli("recover", d)
    diff = unchanged(before, snapshot(d), keys)
    record(name, rc == 0 and not diff and leftovers(d) == [], (rc, out, diff, leftovers(d)))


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


def before_head(d):
    return git(d, "rev-parse", "HEAD").decode().strip()


def case_txn_index_protocol():
    """No git command of the run writes the live index: the candidate is completed privately and installed by
    git's lock protocol; a rollback restores the same way."""
    # after success git sees nothing to refresh: the installed index knows the files as they are
    d = txn_repo()
    rc, out = cli("record-release", "v1.3.0", HEX, d)
    r = subprocess.run(["git", "-C", d, "diff-files", "--quiet"], env=ENV)
    st = status(d).splitlines()
    record("after success `git diff-files` finds no file to refresh and `git status` shows the record and the "
           "managed files staged, nothing unstaged or untracked",
           rc == 0 and r.returncode == 0 and len(st) == len({f for f, _ in RP.MANAGED}) + 1
           and all(ln[:2] in ("M ", "A ") for ln in st), (out, r.returncode, st))
    shutil.rmtree(d)
    # no git command of the commit phase gets the live index to write (a stand-in git that records them)
    d = txn_repo()
    log = os.path.join(d, ".git", "git-calls.log")
    tmp = standin_git(f'if [ -z "${{GIT_INDEX_FILE:-}}" ]; then echo "$*" >> "{log}"; fi')
    rc, out = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", "")}, "record-release", "v1.3.0", HEX, d)
    with open(log, encoding="utf-8") as fh:
        calls = sorted({ln.split()[2] for ln in fh if ln.strip()})
    record("the only git commands that run without a private index are rev-parse, hash-object and cat-file (none "
           "of them writes an index)", rc == 0 and calls == ["cat-file", "hash-object", "rev-parse"], (out, calls))
    shutil.rmtree(d)
    shutil.rmtree(tmp)
    # index.lock is taken exclusively: a lock that appears at the last moment is not overwritten
    appear = ("_f = RP._fault\n"
              "def fault(point):\n"
              "    if point == POINT:\n"
              "        with open(os.path.join(REPO, '.git', 'index.lock'), 'x') as fh: fh.write('another git\\n')\n"
              "    return _f(point)\n"
              "RP._fault = fault\n")
    d = txn_repo()
    before = snapshot(d)
    rc, out = patched_cli(f"REPO, POINT = {d!r}, 'added'\n" + appear, "record-release", "v1.3.0", HEX, d)
    lock = read(d, ".git/index.lock") if os.path.exists(os.path.join(d, ".git/index.lock")) else None
    kept = os.path.isdir(os.path.join(d, JOURNAL))
    same_index = snapshot(d)["index"] == before["index"]
    rc_r, out_r = cli("recover", d)
    still = read(d, ".git/index.lock") if os.path.exists(os.path.join(d, ".git/index.lock")) else None
    gone(os.path.join(d, ".git/index.lock"))
    rc2, out2 = cli("recover", d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("an index.lock of another process that appears just before the installation is not overwritten: the "
           "run stops, the index is untouched, the journal is kept while the lock is there, and recover restores "
           "once it is gone",
           rc == 1 and "index.lock exists" in out and lock == "another git\n" and kept and same_index and rc_r == 1
           and "index.lock exists" in out_r and still == "another git\n" and rc2 == 0 and not diff
           and leftovers(d) == [], (rc, out, lock, rc_r, out_r, rc2, out2, diff))
    shutil.rmtree(d)
    d, before, rc = killed_at("installed")
    late = ("_link = os.link\n"
            "def link(src, dst, *a, **k):\n"
            "    if str(dst).endswith('index.lock') and not os.path.lexists(dst):\n"
            "        with open(dst, 'x') as fh: fh.write('another git\\n')\n"
            "    return _link(src, dst, *a, **k)\n"
            "os.link = link\n")
    mid = snapshot(d)
    rc1, out1 = patched_cli(late, "recover", d)
    lock = read(d, ".git/index.lock") if os.path.exists(os.path.join(d, ".git/index.lock")) else None
    same = not unchanged(mid, snapshot(d), ("head", "index", "tree"))
    gone(os.path.join(d, ".git/index.lock"))
    rc2, out2 = cli("recover", d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("a rollback takes index.lock exclusively too: a lock that appears at that instant stays, nothing is "
           "restored, and the next recover restores", rc1 == 1 and "index.lock appeared" in out1
           and lock == "another git\n" and same and rc2 == 0 and not diff, (rc1, out1, lock, rc2, out2, diff))
    shutil.rmtree(d)
    # what is installed is read back: an index that is not the candidate after the rename stops the run
    tamper = ("import shutil\n_f = RP._fault\n"
              "def fault(point):\n"
              "    if point == 'installed':\n"
              "        shutil.copyfile(os.path.join(REPO, '.git/release-pins-txn/backup/index'), "
              "os.path.join(REPO, '.git/index'))\n"
              "    return _f(point)\n"
              "RP._fault = fault\n")
    d = txn_repo()
    before = snapshot(d)
    rc, out = patched_cli(f"REPO = {d!r}\n" + tamper, "record-release", "v1.3.0", HEX, d)
    diff = unchanged(before, snapshot(d), ("head", "tree"))
    record("an index that is not the validated candidate right after the installation: the run does not commit; "
           "it rolls back", rc == 1 and "the installed index is not the validated candidate" in out
           and "rolled back" in out and not diff and leftovers(d) == []
           and snapshot(d)["index"][0] == before["index"][0], (rc, out, diff))
    shutil.rmtree(d)
    # the index is the very file that was index.lock (git's protocol), when installed and when restored
    note = ("_f = RP._fault\n"
            "def fault(point):\n"
            "    if point in ('index-locked', 'restore-locked'):\n"
            "        with open(NOTE, 'a') as fh: fh.write(f'{point} {os.stat(LOCK).st_ino}\\n')\n"
            "    return _f(point)\n"
            "RP._fault = fault\n")
    d = txn_repo()
    notes = os.path.join(d, ".git", "inodes.log")
    head = f"NOTE, LOCK = {notes!r}, {os.path.join(d, '.git/index.lock')!r}\n"
    rc, out = patched_cli(head + note, "record-release", "v1.3.0", HEX, d, env=fault("verified:kill"))
    installed = os.stat(os.path.join(d, ".git/index")).st_ino
    rc2, out2 = patched_cli(head + note, "recover", d)
    restored = os.stat(os.path.join(d, ".git/index")).st_ino
    with open(notes, encoding="utf-8") as fh:
        seen = dict(ln.split() for ln in fh)
    record("the installed index is the file that was index.lock, and so is the restored one",
           rc == -9 and rc2 == 0 and seen.get("index-locked") == str(installed)
           and seen.get("restore-locked") == str(restored) and installed != restored, (rc, rc2, out2, seen))
    shutil.rmtree(d)
    # the lock of the command: if its file is replaced between open and flock, the new file is locked
    d = txn_repo()
    path = os.path.join(d, ".git", RP.LOCK)
    swap = (f"PATH_ = {path!r}\n"
            "import fcntl\n_flock, _f, state = RP.fcntl.flock, RP._fault, []\n"
            "class F:\n"
            "    LOCK_EX, LOCK_NB = fcntl.LOCK_EX, fcntl.LOCK_NB\n"
            "    @staticmethod\n"
            "    def flock(fd, op):\n"
            "        _flock(fd, op)\n"
            "        if not state:\n"
            "            state.append(1); os.unlink(PATH_); open(PATH_, 'w').close()\n"
            "def fault(point):\n"
            "    if point == 'journal-armed':\n"
            "        fd = os.open(PATH_, os.O_RDWR)\n"
            "        try: _flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB); print('SECOND LOCK TAKEN')\n"
            "        except BlockingIOError: print('SECOND LOCK REFUSED')\n"
            "        os.close(fd)\n"
            "    return _f(point)\n"
            "RP.fcntl, RP._fault = F, fault\n")
    rc, out = patched_cli(swap, "record-release", "v1.3.0", HEX, d)
    record("the lock file that is locked is the one that has the name: a file replaced between open and flock is "
           "locked again", rc == 0 and "SECOND LOCK REFUSED" in out and "TAKEN" not in out and leftovers(d) == [],
           (rc, out))
    shutil.rmtree(d)
    # a git child that does not end is killed after the timeout: in the decision, in the commit phase, in a rollback
    hang = {"the decision phase": ('for a in "$@"; do if [ "$a" = ls-tree ]; then exec sleep 60; fi; done', {}),
            "the commit phase": ('if [ -z "${GIT_INDEX_FILE:-}" ]; then for a in "$@"; do if [ "$a" = -w ]; '
                                 'then exec sleep 60; fi; done; fi', {}),
            "a rollback": ('if [ -z "${GIT_OBJECT_DIRECTORY:-}" ]; then for a in "$@"; do if [ "$a" = --verify ]; '
                           'then exec sleep 60; fi; done; fi', fault("replaced-2:raise"))}
    for where, (body, extra) in hang.items():
        d = txn_repo()
        tmp = standin_git(body)
        before = snapshot(d)
        t0 = time.time()
        rc, out = cli_env(dict({"PATH": tmp + os.pathsep + os.environ.get("PATH", ""), RP.TIMEOUT_ENV: "1"}, **extra),
                          "record-release", "v1.3.0", HEX, d)
        took = time.time() - t0
        journal = os.path.isdir(os.path.join(d, JOURNAL))
        rc2, out2 = cli("recover", d)
        diff = unchanged(before, snapshot(d), RESTORED)
        record(f"a git command that hangs in {where} is killed after the timeout: exit 1, and the state is "
               + ("restored by recover from the kept journal" if where == "a rollback" else "as before"),
               rc == 1 and "did not end within 1 s" in out and took < 30 and journal == (where == "a rollback")
               and rc2 == 0 and not diff and leftovers(d) == [], (rc, out, took, journal, out2, diff))
        shutil.rmtree(d)
        shutil.rmtree(tmp)
    # a signal during a rollback, to the tool and then to its whole process group: the tool goes on, and the git
    # child of the rollback (in a process group of its own) is not reached by it, so the rollback completes
    d = txn_repo()
    mark = os.path.join(d, ".git", "in-rollback-git")
    tmp = standin_git(f'if [ -z "${{GIT_OBJECT_DIRECTORY:-}}" ]; then for a in "$@"; do if [ "$a" = --verify ]; then '
                      f': > "{mark}"; sleep 2; : > "{mark}.lived"; fi; done; fi')
    before = snapshot(d)
    p = subprocess.Popen([sys.executable, "-I", TOOL, "record-release", "v1.3.0", HEX, d], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, start_new_session=True,
                         env=dict(os.environ, PATH=tmp + os.pathsep + os.environ.get("PATH", ""),
                                  **fault("replaced-2:raise")))
    for _ in range(600):
        if os.path.exists(mark) or p.poll() is not None:
            break
        time.sleep(0.05)
    reached = os.path.exists(mark) and p.poll() is None
    p.send_signal(signal.SIGTERM)
    time.sleep(0.5)
    alive = p.poll() is None
    os.killpg(p.pid, signal.SIGTERM)          # as a CI runner ends a job: the whole process group
    try:
        out = p.communicate(timeout=20)[0]
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out = "timeout: " + p.communicate()[0]
    os.remove(mark)
    lived = os.path.exists(mark + ".lived")
    gone(mark + ".lived")
    diff = unchanged(before, snapshot(d), RESTORED)
    record("SIGTERM during a rollback does not stop the rollback; sent to the whole process group of the tool (as "
           "a terminal or a CI runner does) it does not reach the git child the rollback waits for, which runs in "
           "a group of its own: the child finishes, the rollback completes (exit 1 for the failure that began it), "
           "no journal is left and the state is the one of before",
           reached and alive and lived and p.returncode == 1 and "rolled back" in out and "DID NOT FINISH" not in out
           and not diff and leftovers(d) == [], (reached, alive, lived, p.returncode, out, diff, leftovers(d)))
    shutil.rmtree(d)
    shutil.rmtree(tmp)


def case_txn_io_errors():
    """An I/O error is never read as 'not there'; ARMED appears whole or not at all; a full disk bricks nothing."""
    eio = ("import errno\n_l, _s = os.lstat, os.stat\n"
           "def _bad(f):\n"
           "    def g(p, *a, **k):\n"
           "        if str(p).endswith(TARGET): raise OSError(errno.EIO, 'injected I/O error', str(p))\n"
           "        return f(p, *a, **k)\n"
           "    return g\n"
           "os.lstat, os.stat = _bad(_l), _bad(_s)\n")
    for point, target, what in (("replaced-2", "release-pins-txn/ARMED", "the marker ARMED"),
                                ("created", "v1.3.0.commit", "the created record"),
                                ("installed", "README.md", "a managed file"),
                                ("installed", ".git/index", "the index")):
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
    recover_refuses("journal.json is gone but ARMED is there", d, "has ARMED but no journal.json")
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
           and rc2 == 0 and "not armed" in out2 and not diff and leftovers(d) == [], (rc, state, out2, diff))
    shutil.rmtree(d)
    d, before, rc = killed_at("armed-tmp")
    write(d, JOURNAL + "/ARMED.tmp", "")
    recovers("an empty ARMED.tmp is not armed either", d, before, ("head", "index", "tree", "objects"))
    shutil.rmtree(d)
    # not armed, and git has rewritten its index since (git status after touching a file): still only removed
    for point in ("journal-unarmed", "armed-tmp"):
        d, before, rc = killed_at(point)
        os.utime(os.path.join(d, "lakefile.toml"))
        git(d, "status")
        changed = snapshot(d)["index"] != before["index"]
        rc2, out2 = cli("recover", d)
        record(f"a journal that is not armed ({point}) is removed although git has rewritten the index since",
               changed and rc2 == 0 and "not armed" in out2 and leftovers(d) == [], (changed, rc2, out2))
        shutil.rmtree(d)

    # every write into the journal directory fails (a full disk), then space is back: nothing is bricked
    full = ("import errno\n_w, _o, fds = os.write, os.open, set()\n"
            "def oopen(p, flags, *a, **k):\n"
            "    fd = _o(p, flags, *a, **k)\n"
            "    ours = 'release-pins-txn' in str(p) and not str(p).endswith('.lock') and flags & os.O_CREAT\n"
            "    if ours and len(SKIP) >= N: fds.add(fd)\n"
            "    elif ours: SKIP.append(1)\n"
            "    return fd\n"
            "def owrite(fd, data):\n"
            "    if fd in fds: raise OSError(errno.ENOSPC, 'No space left on device')\n"
            "    return _w(fd, data)\n"
            "os.open, os.write, SKIP = oopen, owrite, []\n")
    results = []
    for n in range(0, 60):
        d = txn_repo()
        before = snapshot(d)
        rc1, out1 = patched_cli(f"N = {n}\n" + full, "record-release", "v1.3.0", HEX, d)
        if rc1 == 0:
            shutil.rmtree(d)
            break
        rc2, out2 = cli("recover", d)
        diff = unchanged(before, snapshot(d), RESTORED)
        results.append((n, rc1, rc2, diff, leftovers(d), out1[-200:], out2[-200:]))
        shutil.rmtree(d)
    bad = [r for r in results if r[2] != 0 or r[3] or r[4]]
    record(f"a disk that fills at any of the {len(results)} file creations of a run (every file of the journal, "
           "every temporary file of a managed file and of the record, the index to install and the index to "
           "restore): the run fails, and recover (with space again) leaves the exact state of before and no journal",
           len(results) >= 24 and not bad, (len(results), bad[:2]))
    # a flock that fails is not 'another command'
    d = txn_repo()
    before = snapshot(d)
    rc, out = patched_cli("import errno\n"
                          "def flock(fd, op): raise OSError(errno.ENOLCK, 'no locks available')\n"
                          "RP.fcntl.flock = flock\n", "record-release", "v1.3.0", HEX, d)
    diff = unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
    record("a flock that fails is reported as such, not as another command; nothing is written",
           rc == 1 and "refused" in out and "cannot take the lock" in out and "another" not in out and not diff,
           (rc, out, diff))
    shutil.rmtree(d)


def forged(d, **change):
    """A self-consistent armed journal for the clean repository d (as record-release v1.3.0 HEX writes it, with no
    file replaced yet), changed by `change`."""
    j = {"version": 4, "command": "record-release", "tag": "v1.3.0", "sha": HEX, "head": before_head(d),
         "ref": "refs/heads/main",
         "index": {"existed": True, "path": "<git-dir>/index", "sha256": file_sha(os.path.join(d, ".git/index")),
                   "mtime_ns": os.stat(os.path.join(d, ".git/index")).st_mtime_ns,
                   "tree": git(d, "rev-parse", "HEAD^{tree}").decode().strip(),
                   "candidate_sha256": file_sha(os.path.join(d, ".git/index")), "candidate_mtime_ns": 0},
         "replace": [], "create": [{"path": "docs/release-notes/v1.3.0.commit",
                                    "new_sha256": hashlib.sha256((HEX + "\n").encode()).hexdigest()}]}
    j.update(change)
    shutil.rmtree(os.path.join(d, JOURNAL), ignore_errors=True)
    for sub in ("backup", "new"):
        os.makedirs(os.path.join(d, JOURNAL, sub))
    for name in ("backup/index", "new/index"):
        shutil.copyfile(os.path.join(d, ".git/index"), os.path.join(d, JOURNAL, name))
    write(d, JOURNAL + "/new/record", HEX + "\n")
    write(d, JOURNAL + "/journal.json", json.dumps(j))
    rearm(d)


def case_txn_recover_validation():
    """recover acts only on a journal this tool wrote, and only on a repository an interrupted run left."""
    # forged, self-consistent journals in a clean repository
    d = txn_repo()
    victim = d + "-victim.txt"
    with open(victim, "w", encoding="utf-8") as fh:
        fh.write(HEX + "\n")
    write(d, "lakefile.toml", read(d, "lakefile.toml") + "# an uncommitted edit\n")
    h_new = hashlib.sha256((HEX + "\n").encode()).hexdigest()
    h_old = hashlib.sha256(("f" * 40 + "\n").encode()).hexdigest()
    entry = {"path": "lakefile.toml", "sha256": h_new, "mode": 0o644, "mtime_ns": 0, "new_sha256": h_new}
    for name, change, expect in (
            ("replaces a file that is no managed file", {"replace": [entry]}, "not a journal this tool writes"),
            ("removes a file outside the repository",
             {"create": [{"path": "../" + os.path.basename(victim), "new_sha256": h_new}]},
             "not a journal this tool writes"),
            ("removes a tracked file that is no commit record",
             {"create": [{"path": "docs/release-notes/v1.2.3.md", "new_sha256": h_new}]},
             "not a journal this tool writes"),
            ("has an absolute path",
             {"create": [{"path": os.path.join(d, "docs/release-notes/v1.3.0.commit"), "new_sha256": h_new}]},
             "not a journal this tool writes"),
            ("names the commit record of another release than its own",
             {"create": [{"path": "docs/release-notes/v1.2.3.commit", "new_sha256": h_new}]},
             "not a journal this tool writes"),
            ("says the record holds other bytes than its own commit",
             {"create": [{"path": "docs/release-notes/v1.3.0.commit", "new_sha256": h_old}]},
             "not a journal this tool writes"),
            ("names as created a commit record that HEAD holds (the tracked record of v1.2.3)",
             {"tag": "v1.2.3", "create": [{"path": "docs/release-notes/v1.2.3.commit", "new_sha256": h_new}]},
             "docs/release-notes/v1.2.3.commit is a file of HEAD")):
        forged(d, **change)
        if "HEAD holds" in name:              # the tracked record even holds the bytes the journal says it wrote
            write(d, "docs/release-notes/v1.2.3.commit", HEX + "\n")
            commit_all(d, "a record with these bytes")
            forged(d, **change)
        recover_refuses(f"a forged journal that {name}", d, expect)
    record("the forged journals destroyed nothing", os.path.exists(victim)
           and read(d, "lakefile.toml").endswith("# an uncommitted edit\n")
           and os.path.exists(os.path.join(d, "docs/release-notes/v1.2.3.md"))
           and os.path.exists(os.path.join(d, "docs/release-notes/v1.2.3.commit")))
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
        j["version"] = 2

    def twice(j):
        j["replace"].append(dict(j["replace"][0]))

    def other_tag(j):
        j["tag"] = "v1.4.0"
        j["create"][0]["path"] = "docs/release-notes/v1.4.0.commit"

    def other_new(d):
        write(d, JOURNAL + "/new/0", "something else\n")
        edit_journal(d, lambda j: j["replace"][0].update(
            new_sha256=hashlib.sha256(b"something else\n").hexdigest()))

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
    damaged("journal.json is cut short", lambda d: write(d, JOURNAL + "/journal.json", '{"version": 3, "comm'),
            "ARMED does not name journal.json")
    damaged("the copy of the new bytes does not have its recorded SHA-256",
            lambda d: write(d, JOURNAL + "/new/0", "something else\n"), "new/0 is missing or does not have")
    damaged("the new bytes are not the old bytes with the managed lines set to the journal's tag (a consistent "
            "journal for another tag)", lambda d: edit_journal(d, other_tag), "are not its old bytes with the")
    damaged("the new bytes are not what this tool writes (consistent hashes)", other_new,
            "are not its old bytes with the")
    damaged("the journal holds a file this tool does not write",
            lambda d: write(d, JOURNAL + "/backup/99", "x"), "is not part of a journal")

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

    # the repository was changed after the kill: refused, with the way out named
    def repo_changed(name, point, change, expect):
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
    repo_changed("the index was changed after the kill (an entry removed)", "installed",
                 lambda d: git(d, "rm", "-q", "--cached", "lakefile.toml"),
                 "the index is neither the one of before the transaction nor the one the transaction installed")
    repo_changed("the index was changed after the kill (a bit set on an entry)", "replaced-2",
                 lambda d: git(d, "update-index", "--assume-unchanged", "lakefile.toml"),
                 "the index is neither the one of before the transaction nor the one the transaction installed")
    repo_changed("a file of another name sits at a temporary name", "replaced-2",
                 lambda d: write(d, ".README.md" + RP.OLD_SUFFIX, "not ours\n"), "is not a temporary file of this")
    # HEAD moved: refused with the way back named; back there, recover restores; or the journal is abandoned
    d, before, rc = killed_at("verified")
    git(d, "commit", "-q", "-m", "pins")
    recover_refuses("HEAD moved after the kill (the applied state was committed)", d,
                    f"git reset --soft {before['head']}")
    git(d, "reset", "-q", "--soft", before["head"])
    recovers("with HEAD moved back (git reset --soft), recover restores the exact state", d, before)
    shutil.rmtree(d)

    # what git itself does to the index or the files after a kill is not an 'external modification'
    def git_after(name, point, action, keys=RESTORED):
        d, before, rc = killed_at(point)
        action(d)
        changed = snapshot(d)["index"] != before["index"]
        recovers(f"after a kill at {point} and {name}, recover restores the exact state (index bytes and file "
                 "times too)", d, before, keys)
        record(f"({name} had rewritten the index)", changed)
        shutil.rmtree(d)

    for point in ("replaced-2", "created", "installed", "verified"):
        d, before, rc = killed_at(point)
        t = os.stat(os.path.join(d, "lakefile.toml")).st_mtime_ns
        os.utime(os.path.join(d, "lakefile.toml"))
        git(d, "status")
        os.utime(os.path.join(d, "lakefile.toml"), ns=(t, t))
        changed = snapshot(d)["index"] != before["index"]
        recovers(f"after a kill at {point} and a `git status` that rewrote the index (a touched file), recover "
                 "restores the exact state, index bytes too", d, before)
        record(f"(the `git status` after the kill at {point} had rewritten the index)", changed)
        shutil.rmtree(d)
    git_after("`git add -A` by hand (the same entries)", "verified", lambda d: git(d, "add", "-A"))

    def checkout(d):
        stale = os.path.join(d, "docs/release-notes/v1.2.3.md")   # the fixture's stat-dirty file: checkout writes it
        t = os.stat(stale).st_mtime_ns
        git(d, "checkout", "--", ".")
        os.utime(stale, ns=(t, t))
    git_after("`git checkout -- .` (which wrote the replaced files back, with new times)", "replaced-2", checkout)
    # a rolled-back run, then a killed run, then git status
    d = txn_repo()
    before = snapshot(d)
    rc1, out1 = cli_env(fault("verified:raise"), "record-release", "v1.3.0", HEX, d)
    rc2, out2 = cli_env(fault("replaced-2:kill"), "record-release", "v1.3.0", HEX, d)
    git(d, "status")
    recovers("a rolled-back run, then a killed run, then `git status`: recover restores the exact state", d, before)
    shutil.rmtree(d)
    # a file that appears during the commit phase is not this tool's business
    d, before, rc = killed_at("installed")
    write(d, "late.txt", "late\n")
    rc2, out2 = cli("recover", d)
    os.remove(os.path.join(d, "late.txt"))
    record("a file another process made during the commit phase does not stop recover (it is left alone)",
           rc2 == 0 and not unchanged(before, snapshot(d), ("head", "index")) and leftovers(d) == [], (rc2, out2))
    shutil.rmtree(d)


def case_txn_unarmed_and_abandon():
    """No state bricks a checkout: what was never armed is removed, and `recover --abandon` ends the rest."""
    # a journal directory without journal.json: whatever of its own parts it holds, it was never armed
    def empty(p):
        pass

    def parts(*names):
        def make(p):
            for n in names:
                if n.endswith("/"):
                    os.makedirs(os.path.join(p, n))
                else:
                    with open(os.path.join(p, n), "w", encoding="utf-8") as fh:
                        fh.write("x")
        return make

    for name, make in (("nothing", empty), ("FINISHED.tmp", parts("FINISHED.tmp")),
                       ("FINISHED", parts("FINISHED")), ("journal.json.tmp", parts("journal.json.tmp")),
                       ("ARMED.tmp and empty directories", parts("ARMED.tmp", "backup/", "new/")),
                       ("backups and journal.json.tmp", parts("backup/", "backup/0", "backup/index",
                                                              "journal.json.tmp", "FINISHED.tmp"))):
        d = txn_repo()
        before = snapshot(d)
        os.mkdir(os.path.join(d, JOURNAL))
        make(os.path.join(d, JOURNAL))
        rc_c, out_c = cli("check", d)
        rc, out = cli("recover", d)
        rc2, out2 = cli("check", d)
        record(f"a journal directory without journal.json holding {name} was never armed: check refuses, recover "
               "removes it, check passes", rc_c == 1 and rc == 0 and "not armed" in out and rc2 == 0
               and not unchanged(before, snapshot(d)) and leftovers(d) == [], (rc, out, out2))
        shutil.rmtree(d)
    # --abandon is not a way around recover or around the check
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli("recover", "--abandon", d)
    rc2, out2 = cli("recover", "--abandon", "--abandon", d)
    rc3, out3 = cli("recover", "--clear-abandoned", d)
    record("`recover --abandon` without a journal refuses (exit 1) and changes nothing; wrong flags are a usage "
           "error", rc == 1 and "nothing to abandon" in out and rc2 == 2 and rc3 in (1, 2)
           and not unchanged(before, snapshot(d)) and leftovers(d) == [], (rc, out, rc2, rc3, out3))
    shutil.rmtree(d)
    for name, point in (("an armed journal recover can roll back", "replaced-2"),
                        ("a journal that was never armed", "journal-unarmed")):
        d, before, rc = killed_at(point)
        mid = snapshot(d)
        rc1, out1 = cli("recover", "--abandon", d)
        same = not unchanged(mid, snapshot(d), SAME)
        recovers(f"`recover --abandon` refuses {name} (exit 1, nothing changed, 'use recover'); recover then "
                 "restores", d, before)
        record(f"(the refusal of --abandon for {name})", rc1 == 1 and "run `tools/release_pins.py recover`" in out1
               and same, (rc1, out1))
        shutil.rmtree(d)

    # the full course of a MIXED state: kill in the commit phase, an edit so that recover refuses, --abandon,
    # repair by hand, --clear-abandoned
    d, before, rc = killed_at("replaced-2")
    write(d, "README.md", read(d, "README.md") + "my own edit\n")
    mid = snapshot(d)
    rc0, out0 = cli("recover", d)
    rc1, out1 = cli("recover", "--abandon", d)
    after = snapshot(d)
    q = quarantines(d)
    marker = {}
    if len(q) == 1:
        with open(os.path.join(d, ".git", q[0], "ABANDONED.json"), encoding="utf-8") as fh:
            marker = json.load(fh)
    kept = len(q) == 1 and {k[len(JOURNAL) + 1:]: v for k, v in mid["git"].items() if k.startswith(JOURNAL + os.sep)} \
        == {k[len(".git/" + q[0] + "/journal") + 1:]: v for k, v in after["git"].items()
            if k.startswith(os.path.join(".git", q[0], "journal") + os.sep)}
    states = {f["path"]: f["state"] for f in marker.get("files", [])}
    record("--abandon of a mixed state: exit 3, 'NOT VERIFIED'; the journal is moved whole into a quarantine "
           "directory (nothing deleted), with a marker that says mixed and gives each file's state and hashes; the "
           "working tree, the index and HEAD are not touched",
           rc0 == 1 and "README.md holds neither" in out0 and rc1 == 3 and "ABANDONED, not recovered" in out1
           and "THE CHECKOUT IS NOT VERIFIED" in out1 and kept and marker.get("overall") == "mixed"
           and states.get("README.md") == "other" and states.get("docs/downstream.md") == "post"
           and states.get("docs/policy.md") == "pre" and marker.get("index", {}).get("state") == "pre"
           and marker.get("record", {}).get("state") == "pre"
           and all(len(f["sha256_pre"]) == 64 and len(f["sha256_post"]) == 64 for f in marker.get("files", []))
           and "README.md holds neither" in marker.get("recover_said", "")
           and not unchanged(mid, after, ("head", "index", "tree")) and leftovers(d) == q,
           (rc0, rc1, out1, marker, leftovers(d)))
    results = [cli("check", d), cli("record-release", "v1.3.0", HEX, d), cli("rewrite", "v1.3.0", d)]
    still = snapshot(d)
    rc2, out2 = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
    rc_r, out_r = cli("recover", d)
    record("after --abandon: check fails (exit 1) naming the quarantine and --clear-abandoned, record-release and "
           "rewrite refuse, --clear-abandoned refuses while the checkout is not in order, plain recover exits 1 "
           "naming the quarantine; none of them changes anything",
           all(rc == 1 and q and q[0] in out and "--clear-abandoned" in out and "PASS" not in out
               for rc, out in results) and rc2 == 1 and "not in order" in out2 and "README.md" in out2 and rc_r == 1
           and q[0] in out_r and "--clear-abandoned" in out_r
           and not unchanged(still, snapshot(d), SAME) and leftovers(d) == q, (results, rc2, out2, rc_r, out_r))
    git(d, "add", "-A")                       # staging the mixed state does not make it pass: the check decides
    rc_s, out_s = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
    record("--clear-abandoned refuses a mixed state that was merely staged (the working tree is what the index "
           "holds, but the check fails)", rc_s == 1 and "not in order" in out_s and "stale managed pin" in out_s
           and "does not hold what the index holds" not in out_s and leftovers(d) == q, (rc_s, out_s))
    git(d, "reset", "-q")                     # the repair by hand
    git(d, "checkout", "--", ".")
    rc3, out3 = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
    rc4, out4 = cli("check", d)
    rc5, out5 = cli("record-release", "v1.3.0", HEX, d)
    record("after the repair by hand (git checkout -- . and git reset) --clear-abandoned accepts the checkout and "
           "removes the quarantine; check passes and record-release runs",
           rc3 == 0 and "removed" in out3 and rc4 == 0 and rc5 == 0 and leftovers(d) == [], (rc3, out3, out4, out5))
    shutil.rmtree(d)

    # other states recover refuses: each is moved aside, never deleted, and the check fails until it is cleared
    def abandoned(name, d, journal_kind="valid", overall=None, moved=("journal",), clear=True):
        rc0, out0 = cli("recover", d)
        mid = snapshot(d)
        rc, out = cli("recover", "--abandon", d)
        q = quarantines(d)
        marker, inside = {}, []
        if len(q) == 1:
            with open(os.path.join(d, ".git", q[0], "ABANDONED.json"), encoding="utf-8") as fh:
                marker = json.load(fh)
            inside = sorted(os.listdir(os.path.join(d, ".git", q[0])))
        rc_c, out_c = cli("check", d)
        record(f"`recover --abandon` of {name}: recover alone refuses and names it; --abandon exits 3, moves "
               f"{' and '.join(moved)} into a quarantine directory with its marker, touches nothing else, and check "
               "fails",
               rc0 == 1 and "--abandon" in out0 and rc == 3 and "NOT VERIFIED" in out
               and inside == sorted(("ABANDONED.json",) + moved) and marker.get("journal") == journal_kind
               and (overall is None or marker.get("overall") == overall)
               and not unchanged(mid, snapshot(d), ("head", "index", "tree")) and leftovers(d) == q
               and rc_c == 1 and "abandoned" in out_c, (rc0, out0, rc, out, inside, marker, out_c))
        if clear:
            rc2, out2 = cli("recover", "--clear-abandoned", os.path.join(d, ".git", q[0]) if q else "x", d)
            rc3, out3 = cli("check", d)
            record(f"... and since the checkout itself is in order, --clear-abandoned (by path) removes it and "
                   f"check passes ({name})", rc2 == 0 and rc3 == 0 and leftovers(d) == [], (rc2, out2, out3))
        shutil.rmtree(d)

    d, before, rc = killed_at("verified")
    git(d, "commit", "-q", "-m", "pins")
    abandoned("a journal whose HEAD has moved (the complete state was committed)", d, overall="post")
    d, before, rc = killed_at("replaced-2")
    os.remove(os.path.join(d, JOURNAL, "journal.json"))
    abandoned("a damaged journal (ARMED, no journal.json)", d, journal_kind="unreadable", overall="unknown",
              clear=False)
    d = txn_repo()
    os.symlink("/nonexistent", os.path.join(d, JOURNAL))
    abandoned("a journal path that is a symbolic link", d, journal_kind="unreadable", overall="unknown")
    d = txn_repo()
    write(d, ".git/" + RP.DONE, "x")
    abandoned(f"a file named {RP.DONE}", d, journal_kind="none", overall="unknown", moved=("done",))
    d, before, rc = killed_at("index-locked")
    write(d, "README.md", read(d, "README.md") + "my own edit\n")
    abandoned("a journal recover refuses, with the transaction's own index.lock", d, overall="mixed",
              moved=("index.lock", "journal"), clear=False)
    # --clear-abandoned looks at the working tree against the index, and refuses while a journal is open
    d, before, rc = killed_at("verified")
    git(d, "commit", "-q", "-m", "pins")
    rc1, out1 = cli("recover", "--abandon", d)
    q = quarantines(d)
    write(d, "docs/release-notes/v9.9.9.commit", HEX + "\n")
    rc2, out2 = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
    record("--clear-abandoned refuses while an untracked commit record lies in the working tree (the check passes, "
           "but the working tree is not what the index holds): exit 1, the quarantine stays",
           rc1 == 3 and rc2 == 1 and "docs/release-notes/v9.9.9.commit: the working tree does not hold" in out2
           and quarantines(d) == q and len(q) == 1, (rc1, rc2, out2, quarantines(d)))
    os.remove(os.path.join(d, "docs/release-notes/v9.9.9.commit"))
    rc_k, out_k = cli_env(fault("replaced-2:kill"), "rewrite", "v1.2.3", d)   # refused: nothing runs meanwhile
    os.mkdir(os.path.join(d, JOURNAL))
    rc3, out3 = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
    rc4, out4 = cli("recover", d)
    rc5, out5 = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
    record("--clear-abandoned refuses while a commit record of the working tree is not what the index holds "
           "(although the check passes), and while a journal is open; after recover it accepts",
           rc1 == 3 and rc2 == 1 and "docs/release-notes/v9.9.9.commit: the working tree does not hold" in out2
           and rc_k == 1 and "--clear-abandoned" in out_k and rc3 == 1 and "a journal is open" in out3 and rc4 == 1
           and "not armed" in out4 and "--clear-abandoned" in out4 and rc5 == 0 and leftovers(d) == [],
           (out2, rc_k, out_k, out3, out4, out5))
    shutil.rmtree(d)
    # two abandonments never share a quarantine directory
    d, before, rc = killed_at("verified")
    git(d, "commit", "-q", "-m", "pins")
    rc1, out1 = cli("recover", "--abandon", d)
    os.mkdir(os.path.join(d, JOURNAL))
    write(d, JOURNAL + "/ARMED", "x\n")
    rc2, out2 = cli("recover", "--abandon", d)
    q = quarantines(d)
    rc3, out3 = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
    rc4, out4 = cli("check", d)
    rc5, out5 = cli("recover", "--clear-abandoned", q[-1] if q else "x", d)
    rc6, out6 = cli("recover", "--clear-abandoned", RP.ABANDONED + "20000101T000000Z-1", d)
    rc7, out7 = cli("check", d)
    record("a second abandonment gets its own quarantine directory; check fails until each is cleared; a name "
           "that is no quarantine is refused",
           rc1 == 3 and rc2 == 3 and len(q) == 2 and rc3 == 0 and rc4 == 1 and rc5 == 0 and rc6 == 1
           and "not an abandoned journal" in out6 and rc7 == 0 and leftovers(d) == [], (q, out3, out4, out5, out6))
    shutil.rmtree(d)


# The invariant the removal of an unarmed journal rests on: nothing of the live checkout (a file of the working
# tree, the index, a ref, the object database) is changed before a complete, valid journal is armed. This driver
# looks at every mutating call of the tool, from the start of the process: a call whose target is outside the
# tool's own names in the git directory, and every git child that can write the repository, is logged with whether,
# at that instant, ARMED exists, names journal.json, and journal.json is a valid journal.
INVARIANT = r"""
import hashlib, importlib.util, os, subprocess, sys
LOG, GITDIR = os.environ["INV_LOG"], os.environ["INV_GITDIR"]
spec = importlib.util.spec_from_file_location("release_pins", sys.argv[1])
RP = importlib.util.module_from_spec(spec)
spec.loader.exec_module(RP)
_open, _lstat, _valid = open, os.lstat, RP._valid_journal
def armed():
    j = os.path.join(GITDIR, "release-pins-txn")
    try:
        with _open(os.path.join(j, "journal.json"), "rb") as fh: text = fh.read()
        with _open(os.path.join(j, "ARMED"), "rb") as fh: mark = fh.read().decode().strip()
        _valid(text)
        return mark == hashlib.sha256(text).hexdigest()
    except Exception:
        return False
def note(name, target):
    target = os.path.abspath(os.fspath(target)) if not isinstance(target, int) else "fd"
    if target.startswith(os.path.join(GITDIR, "release-pins-")) or target == os.devnull:
        return
    with _open(LOG, "a") as fh:
        fh.write(("OK" if armed() else "VIOLATION") + f" {name} {target}\n")
def wrap(name, arg=0):
    orig = getattr(os, name)
    def f(*a, **k):
        note(name, a[arg])
        return orig(*a, **k)
    setattr(os, name, f)
for n in ("replace", "rename"):
    wrap(n, 1)
for n in ("link",):
    wrap(n, 1)
for n in ("unlink", "mkdir", "rmdir", "utime", "chmod", "truncate", "remove", "makedirs"):
    wrap(n)
_oopen, _P = os.open, subprocess.Popen
def oopen(path, flags, *a, **k):
    if flags & (os.O_CREAT | os.O_WRONLY | os.O_RDWR | os.O_TRUNC | os.O_APPEND):
        note("open-for-writing", path)
    return _oopen(path, flags, *a, **k)
def bopen(path, mode="r", *a, **k):
    if set(mode) & set("wax+"):
        note("open-for-writing", path)
    return _open(path, mode, *a, **k)
READ_ONLY = {"rev-parse", "ls-files", "ls-tree", "cat-file", "check-ignore", "status", "symbolic-ref"}
class P(_P):
    def __init__(self, args, *a, **k):
        env = k.get("env") or os.environ
        sub = [x for x in args[3:] if not x.startswith("-")][:1] if args[:2] == ["git", "-C"] else ["?"]
        private = env.get("GIT_OBJECT_DIRECTORY", "").startswith(os.path.join(GITDIR, "release-pins-"))
        if not private and sub[0] not in READ_ONLY:
            note("git-" + sub[0], args[2])
        super().__init__(args, *a, **k)
os.open, RP.open, subprocess.Popen = oopen, bopen, P
if os.environ.get("INV_PLANT"):               # the control: a mutation moved before the arming
    _wj = RP._write_journal
    def planted(session, *a, **k):
        os.utime(os.path.join(session.repo, "README.md"))
        return _wj(session, *a, **k)
    RP._write_journal = planted
sys.exit(RP.main(sys.argv[2:]))
"""


def case_txn_controls():
    """Controls the repository owner asked for by name; each asserts exit status, message and state."""
    work = tempfile.mkdtemp(prefix="release-pins-inv-")
    driver = os.path.join(work, "invariant.py")
    with open(driver, "w", encoding="utf-8") as fh:
        fh.write(INVARIANT)

    def watched(d, *args, env=None):
        log = os.path.join(work, "log")
        if os.path.exists(log):
            os.remove(log)
        r = subprocess.run([sys.executable, "-I", driver, TOOL, *args, d], capture_output=True, text=True,
                           env=dict(os.environ, INV_LOG=log, INV_GITDIR=os.path.join(d, ".git"), **(env or {})))
        lines = []
        if os.path.exists(log):
            with open(log, encoding="utf-8") as fh:
                lines = [ln.split()[:2] for ln in fh]
        return r.returncode, r.stdout + r.stderr, lines

    # no live mutation before a valid journal is armed
    n = len({f for f, _ in RP.MANAGED})
    for name, args, env, prepare, want_rc, least in (
            ("a record-release that commits", ("record-release", "v1.3.0", HEX), None, None, 0, 3 * n + 8),
            ("a rewrite that commits", ("rewrite", "v1.3.0"), None, None, 0, 2 * n),
            ("a record-release that is rolled back after the installation", ("record-release", "v1.3.0", HEX),
             fault("verified:raise"), None, 1, 5 * n + 12),
            ("a record-release that is refused", ("record-release", "v1.3.0", HEX), None,
             lambda d: write(d, "x.txt", "x\n"), 1, 0),
            ("a record-release whose arming fails (an injected fault before ARMED)",
             ("record-release", "v1.3.0", HEX), fault("armed-tmp:raise"), None, 1, 0),
            ("check", ("check",), None, None, 0, 0)):
        d = txn_repo(None, prepare)
        rc, out, lines = watched(d, *args, env=env)
        bad = [ln for ln in lines if ln[0] != "OK"]
        record(f"no live mutation before a complete, valid journal is armed: {name} ({len(lines)} mutating calls "
               "outside the tool's own names, each made with ARMED present and valid)",
               rc == want_rc and not bad and len(lines) >= least and (least or not lines), (rc, out, bad, len(lines)))
        shutil.rmtree(d)
    d, before, rc = killed_at("verified")
    rc, out, lines = watched(d, "recover")
    record(f"no live mutation of recover without a valid armed journal ({len(lines)} mutating calls)",
           rc == 0 and len(lines) >= 2 * n and all(ln[0] == "OK" for ln in lines), (rc, out, lines[:3]))
    shutil.rmtree(d)
    d, before, rc = killed_at("journal-unarmed")
    rc, out, lines = watched(d, "recover")
    record("recover of a journal that was never armed makes no live mutation at all", rc == 0 and lines == [],
           (rc, out, lines))
    shutil.rmtree(d)
    d = txn_repo()
    rc, out, lines = watched(d, "record-release", "v1.3.0", HEX, env={"INV_PLANT": "1"})
    record("control of that instrument: with one mutation moved before the arming (a file touched in "
           "_write_journal) it reports the violation", [ln for ln in lines if ln[0] == "VIOLATION"] == [
               ["VIOLATION", "utime"]], lines[:4])
    shutil.rmtree(d)
    shutil.rmtree(work)

    # the publication of the journal, interrupted at each of its steps: not armed, the checkout untouched, removable
    for point, want in (("journal-tmp", ["journal.json.tmp"]), ("journal-written", ["journal.json"]),
                        ("journal-unarmed", ["backup", "journal.json", "new"]),
                        ("armed-tmp", ["ARMED.tmp", "backup", "journal.json", "new"])):
        d, before, rc = killed_at(point)
        parts = sorted(os.listdir(os.path.join(d, JOURNAL)))
        untouched = not unchanged(before, snapshot(d), ("head", "index", "tree", "objects"))
        rc_c, out_c = cli("check", d)
        rc2, out2 = cli("recover", d)
        record(f"SIGKILL at {point} of the journal's publication: the journal holds {', '.join(want)}, HEAD, the "
               "index, the working tree and the object database are untouched, check refuses, and recover removes "
               "the journal as never armed",
               rc == -9 and parts == want and untouched and rc_c == 1 and rc2 == 0 and "not armed" in out2
               and not unchanged(before, snapshot(d)) and leftovers(d) == [], (rc, parts, untouched, rc2, out2))
        shutil.rmtree(d)

    # a malformed journal: a key missing
    d, before, rc = killed_at("replaced-2")
    edit_journal(d, lambda j: j.pop("tag") and None)
    recover_refuses("journal.json lacks a key", d, "not a journal this tool writes")
    shutil.rmtree(d)

    # HEAD moved between the kill and recover: another branch, a reset
    d, before, rc = killed_at("replaced-2")
    git(d, "checkout", "-q", "-b", "other")
    recover_refuses("HEAD is on another branch (the same commit)", d, "HEAD is on refs/heads/other, and was on "
                    "refs/heads/main when the transaction began (to go back first: git checkout main")
    git(d, "checkout", "-q", "main")
    git(d, "branch", "-q", "-D", "other")
    recovers("back on the branch, recover restores the exact state", d, before, ("head", "index", "tree"))
    shutil.rmtree(d)
    d, before, rc = killed_at("installed")
    git(d, "reset", "-q", "--soft", "HEAD~1")
    recover_refuses("HEAD was reset to an earlier commit", d, f"git reset --soft {before['head']}")
    git(d, "reset", "-q", "--soft", before["head"])
    recovers("with HEAD reset back, recover restores the exact state", d, before)
    shutil.rmtree(d)

    # external modifications between the kill and recover
    def modified(name, point, change, expect, undo=None):
        d, before, rc = killed_at(point)
        change(d)
        recover_refuses(name, d, expect)
        if undo:
            undo(d)
            recovers(f"... and with that taken back by hand, recover restores the exact state ({name})", d, before)
        shutil.rmtree(d)

    def edit_unrelated(d):
        modified.t = os.stat(os.path.join(d, "lakefile.toml")).st_mtime_ns
        modified.old = read(d, "lakefile.toml")
        write(d, "lakefile.toml", modified.old + "# edited since\n")

    def unedit_unrelated(d):
        write(d, "lakefile.toml", modified.old)
        os.utime(os.path.join(d, "lakefile.toml"), ns=(modified.t, modified.t))

    modified("an unrelated tracked file was edited", "replaced-2", edit_unrelated,
             "lakefile.toml (no file of this transaction) was changed or removed in the working tree",
             unedit_unrelated)
    modified("an unrelated tracked file was edited and staged with git add", "replaced-2",
             lambda d: (edit_unrelated(d), git(d, "add", "lakefile.toml")),
             "the index is neither the one of before the transaction nor the one the transaction installed",
             lambda d: (git(d, "reset", "-q", "lakefile.toml"), unedit_unrelated(d)))
    modified("an unrelated tracked file was removed", "created",
             lambda d: os.remove(os.path.join(d, "lakefile.toml")),
             "lakefile.toml (no file of this transaction) was changed or removed")
    modified("the record was deleted (after the index was being installed)", "verified",
             lambda d: os.remove(os.path.join(d, "docs/release-notes/v1.3.0.commit")),
             "docs/release-notes/v1.3.0.commit is not there although the index was being installed")
    modified("one replaced file was put back by hand", "replaced-2", lambda d: git(d, "checkout", "--", "README.md"),
             "not in an order of old and new that an interrupted run leaves")
    modified("the last replaced file was put back by hand after the record was created", "created",
             lambda d: git(d, "checkout", "--", "examples/consumer/lakefile.toml"),
             "although not every managed file holds its new")


def case_txn_decision_extra():
    """What used to be found only after writing, or not at all, is refused in the decision phase."""
    def refused(name, prepare, expect, extra=None, keys=("head", "index", "tree", "objects", "git")):
        d = txn_repo(extra, prepare)
        before, left = snapshot(d), leftovers(d)
        rc, out = cli("record-release", "v1.3.0", HEX, d)
        diff = unchanged(before, snapshot(d), keys)
        record(f"refused before any write: {name}", rc == 1 and "refused" in out and expect in out
               and "Traceback" not in out and not diff and leftovers(d) == left, (rc, out, diff, leftovers(d)))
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
    def sparse_record(d):                     # as an independent review set it up: the record path alone left out
        git(d, "config", "core.sparseCheckout", "true")
        write(d, ".git/info/sparse-checkout", "/*\n!/docs/release-notes/v1.3.0.commit\n")
        git(d, "read-tree", "-mu", "HEAD")

    refused("a record path outside the sparse-checkout definition", sparse_record,
            "docs/release-notes/v1.3.0.commit: outside the sparse-checkout definition")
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
    # TMPDIR inside the repository: the tool puts nothing there
    d = txn_repo()
    os.mkdir(os.path.join(d, "tmp"))
    rc, out = cli_env({"TMPDIR": os.path.join(d, "tmp")}, "record-release", "v1.3.0", HEX, d)
    record("a TMPDIR inside the repository is no reason to refuse (nothing is put there)",
           rc == 0 and os.listdir(os.path.join(d, "tmp")) == [] and leftovers(d) == [], (rc, out))
    shutil.rmtree(d)
    # a repository path with a colon (the alternates of the private object directory)
    base = tempfile.mkdtemp(prefix="release-pins-")
    d = os.path.join(base, 'a:b "c" #d')
    os.rename(txn_repo(), d)
    rc, out = cli("record-release", "v1.3.0", HEX, d)
    rc_c, out_c = cli("check", d)
    record("a repository path with a colon, a quote and a hash sign works", rc == 0 and rc_c == 0, (out, out_c))
    shutil.rmtree(base)


def case_txn_concurrency_and_signals():
    """Another git's index update is never overwritten; a signal never hangs the tool; exit 0 iff committed."""
    # 1. a `git add` by another process that completes after the decision (a stand-in git that runs it when the
    # tool refreshes its private candidate): found under index.lock, not overwritten
    for name, action, staged, undo in (
            ("a staged-only edit of an unrelated file",
             'cp -p lakefile.toml l.bak; echo "# staged" >> lakefile.toml; "$REAL" add lakefile.toml; '
             'mv l.bak lakefile.toml', "lakefile.toml", lambda d: git(d, "reset", "-q", "lakefile.toml")),
            ("a newly added file", 'echo user > user.txt; "$REAL" add user.txt', "user.txt",
             lambda d: (git(d, "rm", "-q", "--cached", "user.txt"), os.remove(os.path.join(d, "user.txt"))))):
        d = txn_repo()
        tmp = standin_git(f'for a in "$@"; do if [ "$a" = --refresh ]; then ( unset GIT_INDEX_FILE; cd "{d}"; '
                          f'{action} ); fi; done')
        before = snapshot(d)
        rc, out = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", "")}, "record-release", "v1.3.0", HEX,
                          d)
        theirs = git(d, "diff", "--cached", "--name-only").decode().split()
        kept = os.path.isdir(os.path.join(d, JOURNAL))
        lock = os.path.exists(os.path.join(d, ".git/index.lock"))
        rc1, out1 = cli("recover", d)
        still = git(d, "diff", "--cached", "--name-only").decode().split()
        undo(d)
        rc2, out2 = cli("recover", d)
        diff = unchanged(before, snapshot(d), ("head", "tree"))
        record(f"{name} by another process between the decision and the installation is not overwritten: the run "
               "exits 1 and says so, the other's entry stays in the index, no index.lock is left, the journal is "
               "kept; recover refuses while the entry is there and restores once it is taken back",
               rc == 1 and "the index was changed by another process" in out and theirs == [staged] and kept
               and not lock and rc1 == 1 and "the index is neither" in out1 and still == [staged] and rc2 == 0
               and not diff and git(d, "diff", "--cached", "--name-only") == b"" and leftovers(d) == [],
               (rc, out, theirs, kept, lock, rc1, out1, rc2, out2, diff))
        shutil.rmtree(d)
        shutil.rmtree(tmp)
    # ... and the same in recover: an add that lands during recover's last look at the index
    d, before, rc = killed_at("installed")
    tmp = standin_git(f'if [ -z "${{GIT_INDEX_FILE:-}}" ]; then for a in "$@"; do if [ "$a" = --stdin-paths ]; then '
                      f'( unset GIT_INDEX_FILE GIT_OBJECT_DIRECTORY; cd "{d}"; echo user > user.txt; '
                      f'"$REAL" add user.txt ); fi; done; fi')
    mid = snapshot(d)
    rc1, out1 = cli_env({"PATH": tmp + os.pathsep + os.environ.get("PATH", "")}, "recover", d)
    theirs = "user.txt" in git(d, "diff", "--cached", "--name-only").decode().split()
    same = not unchanged(mid, snapshot(d), ("head",)) and os.path.isdir(os.path.join(d, JOURNAL))
    files_same = all(mid["tree"][f] == snapshot(d)["tree"][f] for f in mid["tree"])
    lock = os.path.exists(os.path.join(d, ".git/index.lock"))
    git(d, "rm", "-q", "--cached", "user.txt")
    os.remove(os.path.join(d, "user.txt"))
    rc2, out2 = cli("recover", d)
    diff = unchanged(before, snapshot(d), RESTORED)
    record("a `git add` by another process that lands while recover looks at the index is not overwritten: recover "
           "exits 1, restores nothing, leaves no index.lock and keeps the journal; with the entry taken back it "
           "restores the exact state",
           rc1 == 1 and "the index was changed by another process" in out1 and theirs and same and files_same
           and not lock and rc2 == 0 and not diff and leftovers(d) == [], (rc1, out1, theirs, lock, rc2, out2, diff))
    shutil.rmtree(d)
    shutil.rmtree(tmp)

    # 2. signals from outside at random instants of the decision and the commit phase: the tool never hangs, and
    # ends in the state of before (exit 4 or 5) or the complete state (exit 0)
    work = tempfile.mkdtemp(prefix="release-pins-sig-")
    tpl = txn_repo()
    pre = snapshot(tpl)
    REC, RW = ("record-release", "v1.3.0", HEX), ("rewrite", "v1.3.0")
    took, posts = {}, {}
    for cmd in (REC, RW):
        d = os.path.join(work, "post")
        shutil.copytree(tpl, d, symlinks=True)
        t0 = time.time()
        cli(*cmd, d)
        took[cmd] = time.time() - t0
        posts[cmd] = {p: v[:2] for p, v in snapshot(d)["tree"].items()}
        shutil.rmtree(d)
    # The tool can only answer for a signal once its handlers exist. So the run is started through a wrapper that
    # makes a marker file the moment they are installed, and the signal is sent at a random instant after that:
    # every such run must end in one of the tool's three outcomes, with no exception for anything Python prints.
    # (Signals before the handlers exist are the next case.)
    ready = os.path.join(work, "ready")
    mark_ready = (f"READY = {ready!r}\n_enter = RP._signals.__enter__\n"
                  "def enter(self):\n"
                  "    r = _enter(self)\n"
                  "    if not os.path.exists(READY): open(READY, 'w').close()\n"
                  "    return r\n"
                  "RP._signals.__enter__ = enter\n")

    def start(cmd, d):
        """The command, started; returns when its handlers are installed (or it has ended)."""
        gone(ready)
        p = subprocess.Popen([sys.executable, "-I", "-c", PATCHED, TOOL, mark_ready, *cmd, d],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        while not os.path.exists(ready) and p.poll() is None:
            time.sleep(0.0005)
        return p

    for cmd in (REC, RW):
        d = os.path.join(work, "post")
        shutil.copytree(tpl, d, symlinks=True)
        p = start(cmd, d)
        t0 = time.time()
        p.communicate()
        took[cmd] = time.time() - t0
        shutil.rmtree(d)
    rnd, bad, seen, n = random.Random(20261203), [], {}, 0
    sigs = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT)
    for i in range(1000):
        if n >= 620:
            break
        cmd, sig = (REC, RW)[i % 4 == 3], sigs[i % 4 if i % 4 != 3 else (i // 4) % 4]
        d = os.path.join(work, f"r{i}")
        shutil.copytree(tpl, d, symlinks=True)
        p = start(cmd, d)
        time.sleep(rnd.uniform(0.0, took[cmd] * 1.05))
        delivered = p.poll() is None
        if delivered:
            p.send_signal(sig)
            if i % 9 == 0:
                time.sleep(rnd.uniform(0, 0.05))
                if p.poll() is None:
                    p.send_signal(sigs[(i // 9) % 4])
        try:
            out = p.communicate(timeout=30)[0]
        except subprocess.TimeoutExpired:
            p.kill()
            out = "HANG " + p.communicate()[0]
        n += delivered
        now = snapshot(d)
        is_pre = not unchanged(pre, now, RESTORED)
        is_post = now["head"] == pre["head"] and {q: v[:2] for q, v in now["tree"].items()} == posts[cmd]
        said = "nothing else" in out or "line(s) changed" in out
        kind = {0: "committed", 4: "cancelled", 5: "rolled back"}.get(p.returncode, f"status {p.returncode}")
        seen[kind] = seen.get(kind, 0) + 1
        ok = (not out.startswith("HANG") and "Traceback" not in out and "Error" not in out and leftovers(d) == []
              and ((p.returncode == 0 and is_post and said)
                   or (p.returncode == 4 and is_pre and not said and "cancelled by SIG" in out
                       and "before anything was written" in out)
                   or (p.returncode == 5 and is_pre and not said and "in the commit phase; rolled back" in out)))
        if not ok:
            bad.append((i, cmd[0], sig.name, p.returncode, is_pre, is_post, leftovers(d), out[-300:]))
        shutil.rmtree(d)
    record(f"{n} signals from outside (SIGINT, SIGTERM, SIGHUP, SIGQUIT) at random instants of record-release and "
           f"rewrite after their handlers are installed, a second one soon after in one of nine ({seen}): no run "
           "hangs (30 s watchdog), each ends in the exact state of before (exit 4, cancelled before anything was "
           "written, or exit 5, rolled back) or in the complete state (exit 0 and the result line): never another "
           "exit status, never a traceback, never a result line with another status, never anything left in .git",
           n >= 600 and not bad and seen.get("cancelled", 0) > 50 and seen.get("rolled back", 0) > 20
           and seen.get("committed", 0) > 5, bad[:3])

    # ... and signals while Python is still starting, before the tool's handlers exist (the plain command line,
    # the signal within the first 90 ms). What Python prints then, and the status it ends with, are its own and
    # are not judged. What is judged is the state: a run that did not end in one of the tool's three outcomes
    # must have printed no line of the tool, must not claim success, and must have left the repository, every
    # file of .git included, exactly as it was, with nothing left behind.
    bad, seen = [], {}
    for i in range(160):
        d = os.path.join(work, f"s{i}")
        shutil.copytree(tpl, d, symlinks=True)
        p = subprocess.Popen([sys.executable, "-I", TOOL, *REC, d], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True)
        time.sleep(rnd.uniform(0.0, 0.09))
        if p.poll() is None:
            p.send_signal(sigs[i % 4])
        try:
            out = p.communicate(timeout=30)[0]
        except subprocess.TimeoutExpired:
            p.kill()
            out = "HANG " + p.communicate()[0]
        now = snapshot(d)
        is_pre = not unchanged(pre, now, RESTORED)
        is_post = now["head"] == pre["head"] and {q: v[:2] for q, v in now["tree"].items()} == posts[REC]
        said = "nothing else" in out
        tool = ((p.returncode == 0 and is_post and said)
                or (p.returncode == 4 and is_pre and not said and "before anything was written" in out)
                or (p.returncode == 5 and is_pre and not said and "in the commit phase; rolled back" in out))
        startup = (not tool and "release-pins:" not in out and p.returncode not in (0, 3, 4, 5, 6)
                   and not unchanged(pre, now, SAME))
        kind = "before the handlers" if startup else {0: "committed", 4: "cancelled", 5: "rolled back"}.get(
            p.returncode, f"status {p.returncode}")
        seen[kind] = seen.get(kind, 0) + 1
        if out.startswith("HANG") or leftovers(d) != [] or not (tool or startup):
            bad.append((i, sigs[i % 4].name, p.returncode, is_pre, is_post, leftovers(d), out[-300:]))
        shutil.rmtree(d)
    shutil.rmtree(work)
    shutil.rmtree(tpl)
    record(f"160 signals within the first 90 ms of a record-release, many of them before the tool's handlers exist "
           f"({seen}): a run that Python itself ended (whatever it printed and whatever its status) printed no line "
           "of the tool, did not exit 0, and left HEAD, the index, the working tree and every file of .git exactly "
           "as they were, with nothing left behind; every other run ended in one of the tool's three outcomes; no "
           "run hangs", not bad and seen.get("before the handlers", 0) >= 10, bad[:3])

    # 3. exit 0 iff committed, also for a signal in the shutdown of the interpreter (when Python has already put
    # the default action back): from the end of the command on the signals are blocked
    late = ("import atexit, signal\n"
            "def at_exit():\n"
            "    signal.signal(signal.SIGTERM, signal.SIG_DFL)\n"
            "    os.kill(os.getpid(), signal.SIGTERM)\n"
            "atexit.register(at_exit)\n")
    for name, args, prepare, want in (("a record-release that committed", REC, None, 0),
                                      ("a rewrite that committed", RW, None, 0),
                                      ("a refusal", REC, lambda d: write(d, "x.txt", "x\n"), 1)):
        d = txn_repo(None, prepare)
        rc, out = patched_cli(late, *args, d)
        rc_c, out_c = cli("recover", d)
        record(f"a SIGTERM during the shutdown of the interpreter does not change the exit status of {name} "
               f"({want})", rc == want and leftovers(d) == [] and rc_c == 0, (rc, out))
        shutil.rmtree(d)
    d, before, rc = killed_at("installed")
    rc, out = patched_cli(late, "recover", d)
    record("... nor that of a recover that restored (0)", rc == 0 and not unchanged(before, snapshot(d), RESTORED),
           (rc, out))
    shutil.rmtree(d)

    # 5. a directory named like a quarantine that this tool did not make
    d = txn_repo()
    foreign = os.path.join(d, ".git", RP.ABANDONED + "foo")
    os.mkdir(foreign)
    rc, out = cli("check", d)
    rc1, out1 = cli("recover", "--clear-abandoned", RP.ABANDONED + "foo", d)
    rc2, out2 = cli("recover", d)
    os.rmdir(foreign)
    rc3, out3 = cli("check", d)
    record("a directory named like an abandoned transaction that this tool did not make: check fails and says to "
           "look at it and remove it by hand (it does not recommend --clear-abandoned, which refuses the name); "
           "recover exits 1 with the same words; once it is removed by hand, check passes",
           rc == 1 and "this tool did not make it" in out and "by hand" in out and "--clear-abandoned" not in out
           and rc1 == 1 and "not an abandoned journal" in out1 and os.path.isdir(foreign) is False and rc2 == 1
           and "this tool did not make it" in out2 and rc3 == 0, (rc, out, rc1, out1, rc2, out2, rc3))
    shutil.rmtree(d)

    # 6. the mode of a managed file changed after the kill: refused (the content would be restored with the old
    # mode, undoing the chmod); with the mode put back, recover restores
    d, before, rc = killed_at("replaced-2")
    original = original_mode(before, "README.md")
    changed = 0o600 if original != 0o600 else 0o640
    os.chmod(os.path.join(d, "README.md"), changed)
    recover_refuses("the mode of a replaced file was changed after the kill", d,
                    f"README.md has the mode {changed:o}, and had {original:o} before and after the transaction's write")
    os.chmod(os.path.join(d, "README.md"), original)
    recovers("with the mode put back, recover restores the exact state", d, before)
    shutil.rmtree(d)
    # an unrelated file edited after the kill without a change of size or time, in a repository whose git compares
    # sizes and whole seconds only: found, because the candidate index is looked at with its own time
    d = txn_repo()
    git(d, "config", "core.checkStat", "minimal")
    git(d, "config", "core.trustctime", "false")
    path = os.path.join(d, "lakefile.toml")
    when = (int(time.time()) + 2) * 10 ** 9   # a whole second that the run's candidate index is older than
    os.utime(path, ns=(when, when))
    before = snapshot(d)
    rc, out = cli_env(fault("replaced-2:kill"), "record-release", "v1.3.0", HEX, d)
    old = read(d, "lakefile.toml")
    write(d, "lakefile.toml", old.replace("mathlib", "MATHLIB"))
    os.utime(path, ns=(when, when))
    time.sleep(max(0.0, when / 10 ** 9 + 1.5 - time.time()))
    recover_refuses("an unrelated file was edited after the kill with the same size and time (core.checkStat="
                    "minimal)", d, "lakefile.toml (no file of this transaction) was changed")
    write(d, "lakefile.toml", old)
    os.utime(path, ns=(when, when))
    recovers("with that edit taken back, recover restores the exact state", d, before)
    shutil.rmtree(d)


def case_txn_exact_bytes():
    """What git does not show is still seen: decisions rest on the objects of HEAD and of the index and on the
    bytes that are on disk, not on git's status (its bits, its cache of file sizes and times)."""
    OTHER = "f" * 40
    REC = "docs/release-notes/v1.2.3.commit"

    def hide(d, path, kind, new_text):
        """Change the bytes of path so that git does not show it: behind a bit of the index entry, or (stat) with
        the same size and time in a repository whose git compares sizes and whole seconds only."""
        full = os.path.join(d, path)
        if kind == "stat":
            git(d, "config", "core.trustctime", "false")
            os.utime(full, ns=(15 * 10 ** 17, 15 * 10 ** 17))    # long before the index was written: not racy
            git(d, "update-index", "--refresh")
        elif kind in ("assume-unchanged", "skip-worktree"):
            git(d, "update-index", "--" + kind, "--", path)
        st = os.stat(full)
        with open(full, "w", encoding="utf-8", newline="") as fh:
            fh.write(new_text)
        if kind == "stat":
            os.utime(full, ns=(st.st_atime_ns, st.st_mtime_ns))
        return kind == "plain" or (os.stat(full).st_size == st.st_size or kind != "stat") and status(d) == ""

    # R3-01: the record of the tag is tracked with one commit; the file on disk says another, unseen by git
    for kind in ("plain", "assume-unchanged", "skip-worktree", "stat"):
        d = txn_repo()
        hidden = hide(d, REC, kind, OTHER + "\n")
        before = snapshot(d)
        rc, out = cli("record-release", "v1.2.3", OTHER, d)
        staged = git(d, "show", ":" + REC).decode().strip()
        record(f"an existing record whose bytes on disk differ from HEAD and the index ({kind}"
               + ("" if kind == "plain" else ": git status shows nothing") + ") is not taken as recorded: refused, "
               "the three values named, nothing written (the index would still stage the other commit)",
               hidden and rc == 1 and "refused" in out and f"{REC}: HEAD holds" in out and "the index holds" in out
               and "the working tree holds" in out and staged == HEX and not unchanged(before, snapshot(d))
               and leftovers(d) == [], (hidden, rc, out, staged))
        shutil.rmtree(d)
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli("record-release", "v1.2.3", HEX, d)
    after = snapshot(d)
    # the detail names what changed (finding R2-1 of the session-22 closeout: the failure of PR34's first CI attempt in
    # this case reported only rc and output); the predicate is unchanged
    record("an existing record on which HEAD, the index and the bytes on disk agree is accepted (nothing to write)",
           rc == 0 and not unchanged(before, after), (rc, out, changes(before, after)))
    planted = dict(after, index=(after["index"][0], after["index"][1] + 1),
                   tree=dict(after["tree"], **{"planted.txt": ("0o100644", "0" * 64, 1)}))
    record("the detail of that case names what changed (planted control: index time and one new file)",
           changes(after, after) == {} and changes(after, planted) == {
               "index": (after["index"], planted["index"]), "tree": [("planted.txt", None, ("0o100644", "0" * 64, 1))]},
           changes(after, planted))
    shutil.rmtree(d)
    # ... and any other tracked file that git does not show as changed
    for kind in ("assume-unchanged", "skip-worktree", "stat"):
        d = txn_repo()
        hidden = hide(d, "lakefile.toml", kind, read(d, "lakefile.toml").replace("mathlib", "MATHLIB"))
        before = snapshot(d)
        rc, out = cli("record-release", "v1.3.0", HEX, d)
        record(f"an unrelated tracked file changed where git does not show it ({kind}) stops record-release in the "
               "decision phase: refused, nothing written",
               hidden and rc == 1 and "refused" in out and "lakefile.toml: the working tree holds" in out
               and "git does not show the difference" in out and not unchanged(before, snapshot(d))
               and leftovers(d) == [], (hidden, rc, out))
        shutil.rmtree(d)

    # R3-02: --clear-abandoned compares bytes with index objects, not git's status
    def quarantined():
        d = txn_repo()
        os.mkdir(os.path.join(d, JOURNAL))
        write(d, JOURNAL + "/ARMED", "damaged\n")
        rc, out = cli("recover", "--abandon", d)
        return d, quarantines(d), rc

    for path, text in ((REC, OTHER + "\n"), ("README.md", None)):
        for kind in ("plain", "assume-unchanged", "skip-worktree", "stat"):
            d, q, rc0 = quarantined()
            new_text = text or read(d, "README.md").replace("intro:", "INTRO:")
            hidden = hide(d, path, kind, new_text)
            before = snapshot(d)
            rc, out = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
            rc_c, out_c = cli("check", d)
            record(f"--clear-abandoned refuses while {path} on disk is not what the index holds ({kind}"
                   + ("" if kind == "plain" else ": git status shows nothing") + "): exit 1, the quarantine stays, "
                   "check still fails, nothing changed",
                   rc0 == 3 and hidden and rc == 1 and "not in order" in out and path in out and quarantines(d) == q
                   and len(q) == 1 and rc_c == 1 and not unchanged(before, snapshot(d)), (hidden, rc, out, rc_c))
            shutil.rmtree(d)
    for kind in ("assume-unchanged", "skip-worktree"):
        d, q, rc0 = quarantined()
        git(d, "update-index", "--" + kind, "--", "README.md")
        rc, out = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
        record(f"--clear-abandoned refuses while a managed file's index entry has the {kind} bit, even with the "
               "bytes equal", rc == 1 and "README.md: its index entry has the assume-unchanged or skip-worktree bit"
               in out and quarantines(d) == q, (rc, out))
        shutil.rmtree(d)
    d, q, rc0 = quarantined()
    rc, out = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
    rc_c, out_c = cli("check", d)
    record("--clear-abandoned accepts a checkout whose managed files and records are the index's objects",
           rc0 == 3 and rc == 0 and rc_c == 0 and leftovers(d) == [], (rc, out, out_c))
    shutil.rmtree(d)

    # R3-03: a killed rewrite, then the replaced file is committed: HEAD moved, recover must not write over it
    for move in (False, True):
        d = txn_repo()
        before = snapshot(d)
        rc, out = cli_env(fault("replaced-1:kill"), "rewrite", "v1.3.0", d)
        with open(os.path.join(d, JOURNAL, "journal.json"), encoding="utf-8") as fh:
            j = json.load(fh)
        path = j["replace"][0]["path"]
        new = read(d, path)
        if move:
            git(d, "add", "--", path)
            git(d, "commit", "-q", "-m", "the new pin, committed after the interruption")
        mid = snapshot(d)
        rc1, out1 = cli("recover", d)
        if move:
            after = snapshot(d)
            record("after a killed rewrite and a commit of the replaced file (HEAD moved), recover refuses: the "
                   "journal is kept, the committed file and the index are not touched, the way back is named",
                   rc == -9 and j["head"] == before["head"] and j["ref"] == "refs/heads/main" and rc1 == 1
                   and f"git reset --soft {before['head']}" in out1 and read(d, path) == new
                   and not unchanged(mid, after, SAME) and os.path.isdir(os.path.join(d, JOURNAL)),
                   (rc, rc1, out1, j["ref"], j["head"], before["head"], changes(mid, after, SAME)))
        else:
            record("after a killed rewrite with HEAD where it was, recover restores the exact state",
                   rc == -9 and rc1 == 0 and not unchanged(before, snapshot(d), RESTORED) and leftovers(d) == [],
                   (rc, rc1, out1))
        shutil.rmtree(d)

    # R3-04: the mode of a managed file changed after a kill, its bytes still the old ones
    for point in ("journal-armed", "journal-unarmed"):
        d, before, rc = killed_at(point)
        original = original_mode(before, "README.md")
        os.chmod(os.path.join(d, "README.md"), 0o755)
        mid = snapshot(d)
        rc1, out1 = cli("recover", d)
        refused_unchanged = not unchanged(mid, snapshot(d), SAME) and os.path.isdir(os.path.join(d, JOURNAL))
        mode = os.stat(os.path.join(d, "README.md")).st_mode & 0o777
        os.chmod(os.path.join(d, "README.md"), original)
        os.utime(os.path.join(d, "README.md"), ns=(before["tree"]["README.md"][2],) * 2)
        rc2, out2 = cli("recover", d)
        record(f"a chmod of a managed file after a kill at {point} (its bytes untouched) is an external change: "
               "recover refuses, keeps the journal and leaves the mode; with the mode put back it restores",
               rc == -9 and rc1 == 1 and f"README.md has the mode 755, and had {original:o}" in out1
               and refused_unchanged and mode == 0o755 and rc2 == 0
               and not unchanged(before, snapshot(d), RESTORED) and leftovers(d) == [], (rc1, out1, mode, rc2, out2))
        shutil.rmtree(d)


def case_txn_modes_groups_and_markers():
    """Modes are compared as bytes are; a signal to the process group does not reach the git children; a file
    changed after the journal is not overwritten; the journal names its index; only a marked quarantine is the
    tool's; a refusal that ends by itself is not abandoned."""
    def quarantined():
        d = txn_repo()
        os.mkdir(os.path.join(d, JOURNAL))
        write(d, JOURNAL + "/ARMED", "damaged\n")
        rc, out = cli("recover", "--abandon", d)
        return d, quarantines(d), rc

    def running(pid):
        try:
            with open(f"/proc/{pid}/stat", encoding="utf-8", errors="replace") as fh:
                return fh.read().rsplit(")", 1)[1].split()[0] != "Z"
        except OSError:
            return False

    with_path = lambda tmp: {"PATH": tmp + os.pathsep + os.environ.get("PATH", "")}

    # --clear-abandoned: the mode of a managed file and of a record, not only their bytes
    for path in ("README.md", "docs/release-notes/v1.2.3.commit"):
        d, q, rc0 = quarantined()
        os.chmod(os.path.join(d, path), 0o755)
        before = snapshot(d)
        rc, out = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
        same = not unchanged(before, snapshot(d))
        os.chmod(os.path.join(d, path), 0o644)
        rc1, out1 = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
        record(f"--clear-abandoned refuses while {path} has another mode than its index entry (chmod 755, the "
               "bytes equal): exit 1, the mode named, the quarantine stays, nothing changed; with the mode put "
               "back it is accepted",
               rc0 == 3 and len(q) == 1 and rc == 1 and "not in order" in out
               and f"{path}: the working tree does not hold what the index holds (the file has the mode 100755, the "
               "index entry 100644" in out and same and rc1 == 0 and leftovers(d) == [], (rc0, rc, out, rc1, out1))
        shutil.rmtree(d)
    d, q, rc0 = quarantined()
    git(d, "config", "core.fileMode", "false")
    os.chmod(os.path.join(d, "README.md"), 0o755)
    rc, out = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
    record("with core.fileMode=false the executable bit of a working file is not compared (as git does not): "
           "--clear-abandoned accepts", rc0 == 3 and rc == 0, (rc, out))
    shutil.rmtree(d)
    # ... and in the decision: an unrelated file made executable behind an assume-unchanged bit
    d = txn_repo()
    git(d, "update-index", "--assume-unchanged", "--", "lakefile.toml")
    os.chmod(os.path.join(d, "lakefile.toml"), 0o755)
    hidden = status(d) == ""
    before = snapshot(d)
    rc, out = cli("record-release", "v1.3.0", HEX, d)
    record("an unrelated tracked file whose mode was changed where git does not show it (assume-unchanged) stops "
           "record-release in the decision phase: refused, both modes named, nothing written",
           hidden and rc == 1 and "lakefile.toml: the working tree holds" in out and "with mode 100755" in out
           and "with mode 100644" in out and not unchanged(before, snapshot(d)) and leftovers(d) == [],
           (hidden, rc, out))
    shutil.rmtree(d)
    # a commit record is a plain file: one staged as executable is refused
    for tracked in (False, True):
        d = txn_repo()
        write(d, "docs/release-notes/v1.3.0.commit", HEX + "\n")
        os.chmod(os.path.join(d, "docs/release-notes/v1.3.0.commit"), 0o755)
        if tracked:
            commit_all(d, "the record, executable")
        before = snapshot(d)
        rc, out = cli("record-release", "v1.3.0", HEX, d)
        same = not unchanged(before, snapshot(d))
        if not tracked:
            os.chmod(os.path.join(d, "docs/release-notes/v1.3.0.commit"), 0o644)
            rc1, out1 = cli("record-release", "v1.3.0", HEX, d)
            mode = git(d, "ls-files", "-s", "--", "docs/release-notes/v1.3.0.commit").decode().split()[0]
        else:
            rc1, out1, mode = 0, "", "100644"
        record("an existing commit record with the executable bit (" + ("committed" if tracked else "untracked")
               + ", holding the right commit) is not staged as 100755: refused, the mode named, nothing written"
               + ("" if tracked else "; after chmod 644 the run stages it as 100644"),
               rc == 1 and "docs/release-notes/v1.3.0.commit: staged with the mode 100755" in out and same
               and leftovers(d) == [] and rc1 == 0 and mode == "100644", (rc, out, rc1, out1, mode))
        shutil.rmtree(d)

    # a signal to the whole process group of the tool (Ctrl-C at a terminal, a cancelled CI job) while a git child
    # runs: the child, in a group of its own, is not reached by it; the tool ends it and what it started
    for where, trigger, want, words in (
            ("the decision phase", '[ -n "${GIT_INDEX_FILE:-}" ] && [ "$3" = ls-tree ]', 4,
             "cancelled by SIGTERM before anything was written"),
            ("the commit phase", '[ -z "${GIT_INDEX_FILE:-}" ] && [ "$3 $4" = "hash-object -w" ]', 5,
             "interrupted by SIGTERM in the commit phase; rolled back")):
        d = txn_repo()
        mark = os.path.join(d, ".git", "git-child")
        # the stand-in and the process it starts ignore SIGTERM: only SIGKILL to their group ends them
        tmp = standin_git(f'if {trigger}; then trap "" TERM; sleep 300 & echo $! > "{mark}.pid"; : > "{mark}"; '
                          'wait; fi')
        before = snapshot(d)
        p = subprocess.Popen([sys.executable, "-I", TOOL, "record-release", "v1.3.0", HEX, d], stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, start_new_session=True,
                             env=dict(os.environ, **with_path(tmp)))
        for _ in range(600):
            if os.path.exists(mark) or p.poll() is not None:
                break
            time.sleep(0.05)
        reached = os.path.exists(mark) and p.poll() is None
        pid = int(read(d, ".git/git-child.pid")) if reached else 0
        was_running = running(pid)
        os.killpg(p.pid, signal.SIGTERM)
        try:
            out = p.communicate(timeout=30)[0]
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            out = "HANG " + p.communicate()[0]
        for _ in range(100):
            if not running(pid):
                break
            time.sleep(0.05)
        survivor = running(pid)
        if survivor:
            os.kill(pid, signal.SIGKILL)
        for name in ("git-child", "git-child.pid"):
            gone(os.path.join(d, ".git", name))
        diff = unchanged(before, snapshot(d), RESTORED)
        record(f"SIGTERM to the process group of the tool while a git child of {where} runs: exit {want} with its "
               "message (not a failed git command without a reason), the state of before, nothing left, and the "
               "process the git child had started is ended by the tool",
               reached and was_running and p.returncode == want and words in out and "failed:" not in out
               and not survivor and not diff and leftovers(d) == [],
               (reached, was_running, p.returncode, out, survivor, diff, leftovers(d)))
        shutil.rmtree(d)
        shutil.rmtree(tmp)

    # a managed file changed by someone between the journal and its replacement is not overwritten
    for what, change in (("its bytes", "open(P, 'a').write('edited by someone else\\n')"),
                         ("its mode", "os.chmod(P, (os.stat(P).st_mode & 0o777) ^ 0o040)")):
        d = txn_repo()
        second = sorted({f for f, _ in RP.MANAGED})[1]
        patch = (f"P = {os.path.join(d, second)!r}\n_f = RP._fault\n"
                 "def fault(point):\n"
                 f"    if point == 'writing-2': {change}\n"
                 "    return _f(point)\n"
                 "RP._fault = fault\n")
        before = snapshot(d)
        rc, out = patched_cli(patch, "record-release", "v1.3.0", HEX, d)
        now = snapshot(d)
        theirs = now["tree"][second]
        others = {f: v for f, v in now["tree"].items() if f != second} == {
            f: v for f, v in before["tree"].items() if f != second}
        kept = (read(d, second).endswith("edited by someone else\n") and 'rev = "v1.2.3"' in read(d, second)
                if what == "its bytes" else original_mode(now, second) == (original_mode(before, second) ^ 0o040)
                and theirs[1] == before["tree"][second][1])
        record(f"a managed file changed by another process after the journal was written and before its "
               f"replacement ({what}) is not overwritten: the run stops and rolls back (exit 1), says which file "
               "it left as it was found, the other files, the index and HEAD are as before, no journal is left",
               rc == 1 and f"{second} was changed by another process after the journal was written" in out
               and f"{second} left as it was found" in out and kept and others
               and not unchanged(before, now, ("head", "index")) and leftovers(d) == [], (rc, out, theirs, others))
        shutil.rmtree(d)

    # the journal names the index it was made on: a run under GIT_INDEX_FILE is not recovered on another index
    d = txn_repo()
    alt = os.path.join(d, ".git", "other-index")
    shutil.copy2(os.path.join(d, ".git/index"), alt)
    before, alt_before = snapshot(d), file_sha(alt)
    env = dict(fault("installed:kill"), GIT_INDEX_FILE=alt)
    rc, out = cli_env(env, "record-release", "v1.3.0", HEX, d)
    installed = file_sha(alt) != alt_before and not unchanged(before, snapshot(d), ("index",))
    mid, alt_mid = snapshot(d), file_sha(alt)
    rc1, out1 = cli("recover", d)
    same = not unchanged(mid, snapshot(d), SAME) and file_sha(alt) == alt_mid
    rc_a, out_a = cli("recover", "--abandon", d)
    same_a = (not unchanged(mid, snapshot(d), SAME) and file_sha(alt) == alt_mid and quarantines(d) == []
              and os.path.isdir(os.path.join(d, JOURNAL)))
    rc2, out2 = cli_env({"GIT_INDEX_FILE": alt}, "recover", d)
    record("... that refusal names the index of the journal and the one this command has, says to run recover "
           "again in the environment the journal was recorded under (GIT_INDEX_FILE naming that index), and does "
           "not point to --abandon; `recover --abandon` refuses as well (exit 1): nothing moved, no quarantine",
           rc1 == 1 and "made on the index <git-dir>/other-index" in out1
           and "would act on the index <git-dir>/index" in out1
           and "with GIT_INDEX_FILE naming <git-dir>/other-index" in out1 and "--abandon" not in out1
           and rc_a == 1 and "refused, nothing moved" in out_a and "the transaction was made on the index" in out_a
           and same_a, (rc1, out1, rc_a, out_a, same_a))
    record("a record-release under GIT_INDEX_FILE, killed after it installed that index: recover without the "
           "variable refuses (it would act on another index), changes nothing and keeps the journal; recover with "
           "it restores the files and that index",
           rc == -9 and installed and rc1 == 1 and "the transaction was made on the index" in out1 and same
           and rc2 == 0 and file_sha(alt) == alt_before and not unchanged(before, snapshot(d), ("head", "tree"))
           and [n for n in leftovers(d)] == [], (rc, installed, rc1, out1, same, rc2, out2))
    shutil.rmtree(d)

    # ... and the other way round: a run on the repository's own index, recover under GIT_INDEX_FILE
    d, before, rc = killed_at("installed")
    alt = os.path.join(d, ".git", "other-index")
    shutil.copy2(os.path.join(d, ".git/index"), alt)
    mid, alt_mid = snapshot(d), file_sha(alt)
    rc1, out1 = cli_env({"GIT_INDEX_FILE": alt}, "recover", d)
    rc_a, out_a = cli_env({"GIT_INDEX_FILE": alt}, "recover", "--abandon", d)
    same = not unchanged(mid, snapshot(d), SAME) and file_sha(alt) == alt_mid and quarantines(d) == []
    os.remove(alt)
    rc2, out2 = cli("recover", d)
    record("a record-release on the repository's own index, killed, then recover under a GIT_INDEX_FILE: refused "
           "with both indexes named and `with GIT_INDEX_FILE not set` as the way out, no --abandon in it; `recover "
           "--abandon` under that variable refuses too; nothing changed by either; recover without the variable "
           "restores the exact state",
           rc1 == 1 and "made on the index <git-dir>/index" in out1 and "with GIT_INDEX_FILE not set" in out1
           and "<git-dir>/other-index" in out1 and "--abandon" not in out1 and rc_a == 1
           and "refused, nothing moved" in out_a and same and rc2 == 0
           and not unchanged(before, snapshot(d), RESTORED) and leftovers(d) == [], (rc1, out1, rc_a, out_a, out2))
    shutil.rmtree(d)

    # ... while a repository moved as a whole (its index is still <git-dir>/index) is recovered where it now is
    d, before, rc = killed_at("installed")
    moved = d + "-moved"
    os.rename(d, moved)
    recovers("a repository that was moved as a whole after the kill is recovered at its new place", moved, before)
    shutil.rmtree(moved)

    # only a directory with the tool's own marker is a quarantine: nothing else is offered for clearing or removed
    stamp = "20260101T000000Z"
    for what, fill in (
            ("no marker", lambda q: write(q, "notes.txt", "mine\n")),
            ("a marker that is not JSON", lambda q: write(q, "ABANDONED.json", "not json\n")),
            ("a marker of another time", lambda q: write(q, "ABANDONED.json", json.dumps(
                {"abandoned_at": "19990101T000000Z", "recover_said": "x", "overall": "unknown",
                 "journal": "none"})))):
        d = txn_repo()
        name = RP.ABANDONED + stamp + "-1"
        os.mkdir(os.path.join(d, ".git", name))
        fill(os.path.join(d, ".git", name))
        held = sorted(os.listdir(os.path.join(d, ".git", name)))
        rc, out = cli("check", d)
        rc1, out1 = cli("recover", "--clear-abandoned", name, d)
        still = sorted(os.listdir(os.path.join(d, ".git", name))) if os.path.isdir(os.path.join(d, ".git", name)) \
            else None
        rc2, out2 = cli("record-release", "v1.3.0", HEX, d)
        shutil.rmtree(os.path.join(d, ".git", name), ignore_errors=True)
        rc3, out3 = cli("check", d)
        record(f"a directory with the name of a quarantine and {what}: check fails, says the tool did not make it "
               "and does not recommend --clear-abandoned; --clear-abandoned refuses and removes nothing; "
               "record-release refuses; removed by hand, check passes",
               rc == 1 and "this tool did not make it" in out and "--clear-abandoned" not in out and rc1 == 1
               and "not an abandoned journal" in out1 and still == held and rc2 == 1 and rc3 == 0,
               (rc, out, rc1, out1, still, rc2, rc3))
        shutil.rmtree(d)

    # `recover --abandon` is for a journal recover refuses for good, not for a refusal that ends by itself
    d, before, rc = killed_at("installed")
    write(d, ".git/index.lock", "another git\n")
    mid = snapshot(d)
    rc0, out0 = cli("recover", d)
    rc1, out1 = cli("recover", "--abandon", d)
    same = not unchanged(mid, snapshot(d), SAME) and os.path.isdir(os.path.join(d, JOURNAL))
    q = quarantines(d)
    os.remove(os.path.join(d, ".git/index.lock"))
    rc2, out2 = cli("recover", d)
    record("while all that stops recover is the index.lock of another git command, `recover --abandon` refuses "
           "(exit 1), moves nothing and makes no quarantine; recover's own refusal does not recommend --abandon; "
           "once the lock is gone, recover restores the exact state",
           rc == -9 and rc0 == 1 and "index.lock exists" in out0 and "--abandon" not in out0 and rc1 == 1
           and "ends by itself" in out1 and same and q == [] and rc2 == 0
           and not unchanged(before, snapshot(d), RESTORED) and leftovers(d) == [], (rc0, out0, rc1, out1, q, out2))
    shutil.rmtree(d)
    # ... a journal of an earlier version of the tool is refused for good, and that one can be abandoned
    for form, change in (
            ("the format of the version before (version 3, no name of the index)",
             lambda j: (j.update(version=3), j["index"].pop("path", None)) and None),
            ("the version number of the version before alone", lambda j: j.update(version=3))):
        d, before, rc = killed_at("replaced-2")
        edit_journal(d, change)
        recover_refuses(f"a journal with {form}", d, "not a journal this tool writes")
        rc1, out1 = cli("recover", "--abandon", d)
        record(f"... and `recover --abandon` moves that one aside (exit 3): {form}",
               rc1 == 3 and len(quarantines(d)) == 1 and not os.path.lexists(os.path.join(d, JOURNAL)), (rc1, out1))
        shutil.rmtree(d)

    # another process stages exactly what the transaction wrote: the run says what it did to the index
    d = txn_repo()
    tmp = standin_git(f'for a in "$@"; do if [ "$a" = --refresh ]; then ( unset GIT_INDEX_FILE; cd "{d}"; '
                      f'"$REAL" add -A ); fi; done')
    before = snapshot(d)
    rc, out = cli_env(with_path(tmp), "record-release", "v1.3.0", HEX, d)
    record("another process stages exactly the files the transaction had written (its index has the candidate's "
           "entries) before the installation: the run does not install, rolls back to the exact state of before, "
           "and says what was done to the index without contradicting itself (not installed; the index of before "
           "put in its place, and why)",
           rc == 1 and "the candidate index was not installed over it" in out and "is not overwritten" not in out
           and "index restored (another process had written an index with exactly the entries" in out
           and not unchanged(before, snapshot(d), RESTORED) and leftovers(d) == [], (rc, out))
    shutil.rmtree(d)
    shutil.rmtree(tmp)

    # a tracked file whose name begins with a double quote (git reads such a line of --stdin-paths as quoted)
    d = txn_repo({'"quoted" \\ name.txt': "x\n", '"': "y\n"})
    rc, out = cli("record-release", "v1.3.0", HEX, d)
    rc_c, out_c = cli("check", d)
    record("tracked files whose names begin with a double quote (one with a backslash) do not stop record-release",
           rc == 0 and rc_c == 0 and "staged" in out and leftovers(d) == [], (rc, out, out_c))
    write(d, '"quoted" \\ name.txt', "changed\n")
    git(d, "commit", "-q", "-m", "pins v1.3.0")
    git(d, "update-index", "--assume-unchanged", "--", '"quoted" \\ name.txt')
    add_release(d, "v1.4.0")
    commit_all(d, "notes v1.4.0")
    before = snapshot(d)
    rc, out = cli("record-release", "v1.4.0", HEX, d)
    record("... and a change of such a file that git does not show is still found by its bytes",
           rc == 1 and 'name.txt: the working tree holds' in out and not unchanged(before, snapshot(d)), (rc, out))
    shutil.rmtree(d)

    # documented limits, pinned as they are
    d = txn_repo()
    git(d, "sparse-checkout", "set", "--no-cone", "/*", "!/lakefile.toml")
    absent = not os.path.exists(os.path.join(d, "lakefile.toml")) and status(d) == ""
    before = snapshot(d)
    rc, out = cli("record-release", "v1.3.0", HEX, d)
    record("a sparse checkout that leaves a tracked file out is refused, nothing written (the tool does not take "
           "the skip-worktree bit for the file): documented as intended",
           absent and rc == 1 and "lakefile.toml: the working tree holds no regular file" in out
           and "sparse checkout" in out and not unchanged(before, snapshot(d)) and leftovers(d) == [],
           (absent, rc, out))
    shutil.rmtree(d)
    d = txn_repo({"crlf.txt": b"one\r\ntwo\r\n"})
    git(d, "config", "core.autocrlf", "true")
    clean = status(d) == ""
    before = snapshot(d)
    rc, out = cli("record-release", "v1.3.0", HEX, d)
    record("a committed blob with CRLF line endings under core.autocrlf=true: refused (a false refusal, "
           "documented), the file and the line-ending conversion named, nothing written; --really-refresh is not "
           "advised", clean and rc == 1 and "crlf.txt: the working tree holds" in out
           and "line-ending conversion" in out and "--really-refresh" not in out
           and not unchanged(before, snapshot(d)) and leftovers(d) == [], (clean, rc, out))
    shutil.rmtree(d)


def case_txn_orphaned_children():
    """A git child (and a filter it runs) that outlives a SIGKILL of the tool cannot change the index of the
    repository or a file of the working tree: not before a recovery, not during one, not when it finishes late."""
    hold_filter = ("import os, sys, time\n"
                   "data = sys.stdin.buffer.read()\n"
                   "ctl = os.environ.get('PINS_TEST_HOLD')\n"
                   "if ctl:\n"
                   "    open(os.path.join(ctl, 'filter'), 'w').write(str(os.getpid()))\n"
                   "    stop = time.monotonic() + 150\n"
                   "    while not os.path.exists(os.path.join(ctl, 'go')) and time.monotonic() < stop:\n"
                   "        time.sleep(0.02)\n"
                   "sys.stdout.buffer.write(data)\n")

    def running(pid):
        try:
            with open(f"/proc/{pid}/stat", encoding="utf-8", errors="replace") as fh:
                return fh.read().rsplit(")", 1)[1].split()[0] != "Z"
        except OSError:
            return False

    def wait_for(path, seconds=90):
        stop = time.monotonic() + seconds
        while time.monotonic() < stop and not os.path.exists(path):
            time.sleep(0.02)
        time.sleep(0.02)                      # written in one small write; let it be complete
        return os.path.exists(path)

    # the paused child: (name, which git command of the tool, how it is held, is the journal armed then)
    cases = (
        ("the decision's `git add -A` on the private index, held inside a clean filter (journal not armed)",
         '[ "$3 $4" = "add -A" ]', "filter", False),
        ("the object write `git hash-object -w` after ARMED, held just before the real git runs",
         '[ "$3 $4" = "hash-object -w" ] && [ -z "${GIT_INDEX_FILE:-}" ]', "before", True),
        ("the refresh of the candidate index after the record was written, held just before the real git runs",
         '[ "$3 $4" = "update-index --refresh" ]', "before", True))
    for name, match, how, armed_then in cases:
        ctl = tempfile.mkdtemp(prefix="release-pins-ctl-")
        with open(os.path.join(ctl, "filter.py"), "w", encoding="utf-8") as fh:
            fh.write(hold_filter)

        def prepare(d):
            # an identity clean filter on a file that `git add -A` has to read again (txn_repo gives it a newer
            # time than the index knows); it only pauses where the stand-in asks for it
            write(d, ".gitattributes", "docs/release-notes/v1.2.3.md filter=hold\n")
            git(d, "config", "filter.hold.clean", f'"{sys.executable}" "{os.path.join(ctl, "filter.py")}"')
            git(d, "config", "filter.hold.required", "true")
            commit_all(d, "a clean filter")

        d = txn_repo(None, prepare)
        wait = ("" if how == "filter" else
                f'n=0; while [ ! -e "{ctl}/go" ] && [ $n -lt 7500 ]; do sleep 0.02; n=$((n+1)); done; ')
        tmp = standin_git(f'if {match}; then echo $$ > "{ctl}/child"; '
                          + (f'PINS_TEST_HOLD="{ctl}"; export PINS_TEST_HOLD; ' if how == "filter" else "") + wait
                          + f'"$REAL" "$@" > "{ctl}/late.log" 2>&1; echo $? > "{ctl}/done"; exit 0; fi')
        before = snapshot(d)
        child, p, facts, out_r = None, None, {}, ""
        try:
            p = subprocess.Popen([sys.executable, "-I", TOOL, "record-release", "v1.3.0", HEX, d],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True,
                                 env=dict(os.environ, PATH=tmp + os.pathsep + os.environ.get("PATH", ""),
                                          **{RP.TIMEOUT_ENV: "170"}))
            facts["held"] = wait_for(os.path.join(ctl, "child")) and (
                how != "filter" or wait_for(os.path.join(ctl, "filter")))
            if facts["held"]:
                child = int(read(ctl, "child"))
                facts["tool alive"] = p.poll() is None
                facts["own group"] = os.getpgid(child) == child and os.getpgid(child) != os.getpgid(p.pid)
                facts["armed as expected"] = os.path.exists(os.path.join(d, JOURNAL, "ARMED")) == armed_then
                facts["record written"] = os.path.exists(os.path.join(d, "docs/release-notes/v1.3.0.commit")) == (
                    "refresh" in match)
                facts["index untouched so far"] = not unchanged(before, snapshot(d), ("head", "index"))
                p.kill()
                facts["tool killed"] = p.wait(timeout=10) == -signal.SIGKILL
                facts["child outlives the tool"] = running(child) and not os.path.exists(os.path.join(ctl, "done"))
                rc_r, out_r = cli("recover", d)
                facts["recover exits 0"] = rc_r == 0
                facts["exact state after recover"] = unchanged(before, snapshot(d), RESTORED) == []
                facts["nothing left after recover"] = leftovers(d) == []
                facts["child still alive after recover"] = running(child) and not os.path.exists(
                    os.path.join(ctl, "done"))
                open(os.path.join(ctl, "go"), "w").close()
                facts["child finished"] = wait_for(os.path.join(ctl, "done"), 60)
                for _ in range(200):
                    if not running(child):
                        break
                    time.sleep(0.02)
                facts["exact state after the child's end"] = unchanged(before, snapshot(d), RESTORED) == []
                facts["nothing left after the child's end"] = leftovers(d) == []
                rc_c, out_c = cli("check", d)
                facts["check passes"] = rc_c == 0
        finally:
            open(os.path.join(ctl, "go"), "w").close()
            if p is not None and p.poll() is None:
                p.kill()
                p.wait()
            if child is not None and not os.path.exists(os.path.join(ctl, "done")):
                try:
                    os.killpg(child, signal.SIGKILL)       # the group this test made, and no other
                except (ProcessLookupError, PermissionError):
                    pass
        wrong = [k for k, v in facts.items() if not v]
        record(f"a git child that outlives SIGKILL of the tool ({name}), in a process group of its own: recover, "
               "run while the child lives, exits 0 and restores HEAD, the index (bytes and time) and every file "
               "(bytes, mode, time) exactly, leaving no journal, no remains and no index.lock; when the child then "
               "finishes, all of that is still so",
               len(facts) == 16 and not wrong, (wrong, facts.get("held"), out_r))
        for x in (d, tmp, ctl):
            shutil.rmtree(x, ignore_errors=True)


def case_txn_signals_and_output():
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
           rc == 5 and "SIGTERM" in out and not diff and rc2 == 0, (rc, out, diff, out2))
    shutil.rmtree(d)
    # a signal in the decision phase: nothing written, nothing left; nothing is ever put into TMPDIR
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
    reached = os.path.exists(mark) and p.poll() is None and os.path.isdir(os.path.join(d, ".git", RP.PROBE))
    p.send_signal(signal.SIGTERM)
    try:
        out = p.communicate(timeout=30)[0]
    except subprocess.TimeoutExpired:
        p.kill()
        out = "timeout: " + p.communicate()[0]
    diff = unchanged(before, snapshot(d))
    record("SIGTERM in the decision phase: exit 4, nothing written, the private directory and the lock file gone, "
           "TMPDIR never used",
           reached and p.returncode == 4 and "cancelled by SIGTERM before anything was written" in out
           and not diff and leftovers(d) == [] and os.listdir(own) == [],
           (reached, p.returncode, out, diff, leftovers(d), os.listdir(own)))
    # SIGKILL in the decision phase: the private directory and the lock file stay, and the next command (a run,
    # or recover) removes them
    for nxt in (("record-release", "v1.3.0", HEX), ("recover",)):
        os.remove(mark)
        p = subprocess.Popen([sys.executable, "-I", TOOL, "record-release", "v1.3.0", HEX, d],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                             env=dict(os.environ, PATH=tmp + os.pathsep + os.environ.get("PATH", "")))
        for _ in range(600):
            if os.path.exists(mark) or p.poll() is not None:
                break
            time.sleep(0.05)
        p.kill()
        p.communicate()
        left = leftovers(d)
        same = not unchanged(before, snapshot(d))
        rc_c, out_c = cli("check", d)
        rc, out = cli(*nxt, d)
        record(f"SIGKILL in the decision phase leaves only the lock file and the private directory (check still "
               f"passes); the next `{nxt[0]}` removes both",
               left == [RP.LOCK, RP.PROBE] and same and rc_c == 0 and rc == 0 and leftovers(d) == [],
               (left, rc_c, rc, out, leftovers(d)))
        if nxt[0] != "recover":
            git(d, "reset", "-q", "--hard")
            git(d, "clean", "-q", "-fd")
            before = snapshot(d)
    for x in (d, tmp, own):
        shutil.rmtree(x)
    os.remove(mark)
    # a signal after the commit point does not change the result
    d = txn_repo()
    rc, out = cli_env(fault("committed:term"), "record-release", "v1.3.0", HEX, d)
    rc_c, out_c = cli("check", d)
    record("a signal after the commit point is only noted: the run reports and exits 0",
           rc == 0 and "staged" in out and rc_c == 0 and leftovers(d) == [], (rc, out))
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
    # release-pins-txn.done: named up front; removed by recover if it is empty or holds the marker
    for name, make, provable in (
            ("a file", lambda p: open(p, "w").close(), False),
            ("an empty directory", os.mkdir, True),
            ("a directory with a file and no marker",
             lambda p: (os.mkdir(p), open(os.path.join(p, "journal.json"), "w").close()), False),
            ("a directory with the marker FINISHED",
             lambda p: (os.makedirs(os.path.join(p, "backup")), open(os.path.join(p, "backup", "0"), "w").close(),
                        open(os.path.join(p, "FINISHED"), "w").write("committed\n")), True)):
        d = txn_repo()
        done = os.path.join(d, ".git", RP.DONE)
        make(done)
        before = snapshot(d)
        results = [cli("check", d), cli("record-release", "v1.3.0", HEX, d), cli("rewrite", "v1.3.0", d)]
        same = not unchanged(before, snapshot(d)) and leftovers(d) == [RP.DONE]
        record(f"{RP.DONE} planted as {name}: check, record-release and rewrite refuse, name it and write nothing",
               all(rc == 1 and RP.DONE in out and "recover" in out for rc, out in results) and same, results)
        rc, out = cli("recover", d)
        if provable:
            rc2, out2 = cli("record-release", "v1.3.0", HEX, d)
            record(f"recover removes {RP.DONE} when it is {name}; the next run works",
                   rc == 0 and leftovers(d) == [] and rc2 == 0, (rc, out, out2))
        else:
            rc2, out2 = cli("recover", "--abandon", d)
            q = quarantines(d)
            rc3, out3 = cli("recover", "--clear-abandoned", q[0] if q else "x", d)
            record(f"recover does not remove {RP.DONE} planted as {name}: it says so, names --abandon and changes "
                   "nothing; --abandon moves it aside (exit 3), --clear-abandoned removes that",
                   rc == 1 and "not the remains of a finished transaction" in out and "--abandon" in out
                   and rc2 == 3 and len(q) == 1 and rc3 == 0 and leftovers(d) == [], (rc, out, rc2, out2, out3))
        shutil.rmtree(d)
    # the removal of the journal fails after the commit point: the run says so and exits 0; check refuses until
    # recover has removed the remains; a recover that cannot remove them does not exit 0
    stuck = ("import errno\n_c = RP._clear_done\n"
             "def clear(done):\n"
             "    if os.path.lexists(done): raise OSError(errno.EIO, 'injected I/O error')\n"
             "RP._clear_done = clear\n")
    d = txn_repo()
    rc, out = patched_cli(stuck, "record-release", "v1.3.0", HEX, d)
    rc_c, out_c = cli("check", d)
    rc1, out1 = patched_cli(stuck, "recover", d)
    rc2, out2 = cli("recover", d)
    rc3, out3 = cli("check", d)
    record("an I/O error in the removal of the journal after the commit point: the run exits 0 and names recover; "
           "a recover that fails the same way exits 1; the next recover removes the remains",
           rc == 0 and "staged" in out and "recover" in out and rc_c == 1 and RP.DONE in out_c and rc1 == 1
           and rc2 == 0 and rc3 == 0 and leftovers(d) == [], (rc, out, out_c, rc1, out1, rc2, out2))
    shutil.rmtree(d)
    d, before, rc = killed_at("verified")
    rc1, out1 = patched_cli(stuck, "recover", d)
    left = leftovers(d)
    rc2, out2 = cli("recover", d)
    record("a recover that restores everything but cannot remove the journal's remains exits 1; the next one "
           "removes them", rc1 == 1 and RP.DONE in left and rc2 == 0 and leftovers(d) == []
           and not unchanged(before, snapshot(d), RESTORED), (rc1, out1, left, rc2, out2))
    shutil.rmtree(d)
    # a file of another owner at the old temporary name of the index is not touched
    d = txn_repo()
    write(d, ".git/index.release-pins-txn.old", "not ours\n")
    rc1, out1 = cli_env(fault("installed:raise"), "record-release", "v1.3.0", HEX, d)
    rc2, out2 = cli_env(fault("installed:kill"), "record-release", "v1.3.0", HEX, d)
    rc3, out3 = cli("recover", d)
    rc4, out4 = cli("record-release", "v1.3.0", HEX, d)
    record("a foreign .git/index.release-pins-txn.old is left alone by a rollback, a recover and a clean run",
           rc1 == 1 and rc2 == -9 and rc3 == 0 and rc4 == 0 and leftovers(d) == []
           and read(d, ".git/index.release-pins-txn.old") == "not ours\n", (out1, out3, out4))
    shutil.rmtree(d)
    # check is read-only
    d = txn_repo()
    before = snapshot(d)
    rc, out = cli("check", d)
    record("check writes nothing at all (every file of .git compared)", rc == 0
           and not unchanged(before, snapshot(d)) and leftovers(d) == [], out)
    shutil.rmtree(d)


# ---------------------------------------------------------------------------------------------------------------
# Crash-state enumeration. A driver counts the mutating calls of the tool (rename, replace, link, unlink, mkdir,
# rmdir, utime, creating open, write, the start of a child process) from the creation of the journal directory on
# (for recover: from the start), and at call number N kills the process (SIGKILL) or raises an I/O error, once.
# The invariant, after every such crash and after `recover`: the repository is exactly as before the run, or
# exactly as a completed run leaves it; never a mixed state without a journal, never an index file missing, never
# a journal that recover does not resolve, never an exit code 0 for a run that did not commit.
DRIVER = r'''
import errno, importlib.util, os, signal, subprocess, sys
spec = dict((s[0], int(s[1:])) for s in os.environ.get("ENUM", "").split(",") if s)
count_file = os.environ.get("ENUM_COUNT")
st = {"n": 0, "on": os.environ.get("ENUM_START") == "1", "raised": False}
_open, _kill = open, os.kill
def note(name, arg):
    if not st["on"]:
        if name == "mkdir" and str(arg).endswith("release-pins-txn"):
            st["on"] = True
        else:
            return
    st["n"] += 1
    if count_file:
        with _open(count_file, "w") as fh:
            fh.write(str(st["n"]))
    if spec.get("k") == st["n"]:
        _kill(os.getpid(), signal.SIGKILL)
    if spec.get("r") == st["n"] and not st["raised"]:
        st["raised"] = True
        raise OSError(errno.EIO, "injected I/O error at call %d (%s)" % (st["n"], name))
def wrap(name, arg=0):
    orig = getattr(os, name)
    def f(*a, **k):
        note(name, a[arg] if len(a) > arg else "")
        return orig(*a, **k)
    setattr(os, name, f)
for n in ("replace", "rename", "unlink", "mkdir", "rmdir", "utime"):
    wrap(n)
wrap("link", 1)
_oopen, _owrite, _P = os.open, os.write, subprocess.Popen
def oopen(path, flags, *a, **k):
    if flags & os.O_CREAT:
        note("create", path)
    return _oopen(path, flags, *a, **k)
def owrite(fd, data):
    note("write", fd)
    return _owrite(fd, data)
class P(_P):
    def __init__(self, args, *a, **k):
        note("popen", "")
        super().__init__(args, *a, **k)
os.open, os.write, subprocess.Popen = oopen, owrite, P
s = importlib.util.spec_from_file_location("release_pins", sys.argv[1])
m = importlib.util.module_from_spec(s)
s.loader.exec_module(m)
try:
    code = m.main(sys.argv[2:])
except OSError as e:
    print("release-pins: OSError", e)
    code = 1
sys.stdout.flush()
sys.exit(code)
'''


def case_txn_enumeration():
    full = os.environ.get("RELEASE_PINS_TEST_FULL") == "1"
    work = tempfile.mkdtemp(prefix="release-pins-enum-")
    driver = os.path.join(work, "driver.py")
    with open(driver, "w", encoding="utf-8") as fh:
        fh.write(DRIVER)
    tpl = txn_repo()
    pre = snapshot(tpl)
    seq = [0]

    def fresh(src=None):
        seq[0] += 1
        d = os.path.join(work, f"r{seq[0]}")
        shutil.copytree(src or tpl, d, symlinks=True)
        return d

    def drive(d, args, spec="", start=False, count=None):
        env = dict(os.environ, ENUM=spec, ENUM_START="1" if start else "0")
        if count:
            env["ENUM_COUNT"] = count
        r = subprocess.run([sys.executable, "-I", driver, TOOL, *args, d], capture_output=True, text=True, env=env)
        return r.returncode, r.stdout + r.stderr

    def count(src, args, start=False):
        d, cf = fresh(src), os.path.join(work, "count")
        if os.path.exists(cf):
            os.remove(cf)
        drive(d, args, start=start, count=cf)
        shutil.rmtree(d)
        with open(cf, encoding="utf-8") as fh:
            return int(fh.read())

    REC, RW = ("record-release", "v1.3.0", HEX), ("rewrite", "v1.3.0")
    posts = {}
    for cmd in (REC, RW):
        d = fresh()
        rc, out = cli(*cmd, d)
        s = snapshot(d)
        tree = subprocess.run(["git", "-C", d, "write-tree"], env=ENV, capture_output=True, text=True).stdout.strip()
        posts[cmd] = ({p: v[:2] for p, v in s["tree"].items()}, tree, rc)
        shutil.rmtree(d)

    def classify(d, cmd):
        s = snapshot(d)
        idx = os.path.isfile(os.path.join(d, ".git/index"))
        if not unchanged(pre, s, RESTORED):
            return "pre", idx
        if s["head"] == pre["head"] and {p: v[:2] for p, v in s["tree"].items()} == posts[cmd][0] and idx:
            copy = os.path.join(work, "index-copy")
            shutil.copyfile(os.path.join(d, ".git/index"), copy)
            r = subprocess.run(["git", "-C", d, "write-tree"], env=dict(ENV, GIT_INDEX_FILE=copy),
                               capture_output=True, text=True)
            if r.stdout.strip() == posts[cmd][1]:
                return "post", idx
        return "MIXED", idx

    def journal(d):
        return os.path.lexists(os.path.join(d, JOURNAL)) or os.path.lexists(os.path.join(d, ".git", RP.DONE))

    stats = {"states": 0, "bad": []}

    def settle(d, cmd, label, rc_run=None, mid_check=True):
        """The invariant for the state d is in now, then recover (twice at most), then the final invariant."""
        stats["states"] += 1
        state, idx = classify(d, cmd)
        problems = []
        if mid_check and (not idx or (state == "MIXED" and not journal(d))):
            problems.append(f"after the crash: {state}, index {'there' if idx else 'MISSING'}, journal {journal(d)}")
        if rc_run == 0 and state != "post":
            problems.append(f"exit 0 but the state is {state}")
        outs = []
        for _ in range(2):
            rc, out = cli("recover", d)
            outs.append((rc, out[-300:]))
            if rc == 0:
                break
        state, idx = classify(d, cmd)
        if rc != 0 or state not in ("pre", "post") or leftovers(d) or not idx:
            problems.append(f"after recover: rc {rc}, {state}, left {leftovers(d)}: {outs}")
        if problems:
            stats["bad"].append((label, problems))
        return state

    try:
        posts_ok = posts[REC][2] == 0 and posts[RW][2] == 0
        # A: SIGKILL at every call of record-release and of rewrite, then recover
        totals = {cmd: count(None, cmd) for cmd in (REC, RW)}
        saved = {}
        for cmd in (REC, RW):
            for n in range(1, totals[cmd] + 2):
                d = fresh()
                rc, out = drive(d, cmd, f"k{n}")
                if cmd == REC and journal(d):
                    saved[n] = fresh(d)
                settle(d, cmd, f"{cmd[0]} k{n}")
                shutil.rmtree(d)
        # C: an I/O error at every call of record-release and of rewrite (the rollback of the run itself), then
        # recover if a journal is left
        for cmd in (REC, RW):
            for n in range(1, totals[cmd] + 1):
                d = fresh()
                rc, out = drive(d, cmd, f"r{n}")
                settle(d, cmd, f"{cmd[0]} r{n}", rc_run=rc)
                shutil.rmtree(d)
        # depth 2. B, D: from a state SIGKILL left, SIGKILL or an I/O error at every call of recover, then recover.
        # C2: an I/O error at call n of record-release, then SIGKILL at a later call (in the rollback), then recover.
        every = sorted(saved)
        chosen = every if full else [every[i] for i in sorted({0, len(every) // 5, 2 * len(every) // 5,
                                                               3 * len(every) // 5, len(every) - 6,
                                                               len(every) - 3, len(every) - 1})]
        for n in chosen:
            t = count(saved[n], ("recover",), start=True)
            for m in range(1, t + 2):
                for kind in ("k", "r"):
                    d = fresh(saved[n])
                    rc, out = drive(d, ("recover",), f"{kind}{m}", start=True)
                    if kind == "r" and rc == 0 and journal(d):
                        stats["bad"].append((f"k{n} recover r{m}", ["recover exited 0 with a journal left"]))
                    settle(d, REC, f"k{n} recover {kind}{m}")
                    shutil.rmtree(d)
        firsts = range(1, totals[REC] + 1) if full else range(3, totals[REC] + 1, 9)
        for n in firsts:
            d, cf = fresh(), os.path.join(work, "count")
            drive(d, REC, f"r{n}", count=cf)
            shutil.rmtree(d)
            with open(cf, encoding="utf-8") as fh:
                t = int(fh.read())
            for m in range(n + 1, t + 2, 1 if full else 3):
                d = fresh()
                drive(d, REC, f"r{n},k{m}")
                settle(d, REC, f"r{n} k{m}")
                shutil.rmtree(d)
        for d in saved.values():
            shutil.rmtree(d)
        record(f"crash-state enumeration ({'every state' if full else 'depth 2 sampled'}): {stats['states']} states "
               f"(SIGKILL and I/O error at each of the {totals[REC]} mutating calls of record-release and the "
               f"{totals[RW]} of rewrite; from {len(chosen)} of the {len(every)} killed states, SIGKILL and I/O error "
               "at every call of recover; an I/O error followed by a SIGKILL in the rollback): after recover every "
               "one is exactly the state of before or the complete state of after, with no journal, lock or "
               "temporary left; none is mixed without a journal; no exit 0 without a commit",
               posts_ok and stats["states"] > 300 and not stats["bad"], stats["bad"][:3])
    finally:
        shutil.rmtree(work, ignore_errors=True)
        shutil.rmtree(tpl, ignore_errors=True)


def main():
    for case in (case_definition, case_synthetic_valid_rewrite_idempotent, case_records_untouched,
                 case_stale_managed, case_unclassified, case_unrelated_versions, case_malformed, case_real_tree,
                 case_pin_forms, case_frozen_and_result_records, case_record_release, case_git_child_input_beyond_pipe,
                 case_workflow_wiring,
                 case_txn_refusals, case_txn_success, case_txn_fault_injection, case_txn_interruption,
                 case_txn_symlinks, case_txn_index_protocol, case_txn_io_errors, case_txn_recover_validation,
                 case_txn_unarmed_and_abandon, case_txn_controls, case_txn_concurrency_and_signals,
                 case_txn_exact_bytes,
                 case_txn_modes_groups_and_markers, case_txn_orphaned_children, case_txn_decision_extra,
                 case_txn_signals_and_output,
                 case_txn_remains, case_txn_enumeration):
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
