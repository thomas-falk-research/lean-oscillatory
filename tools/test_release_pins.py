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

Usage: python3 -I tools/test_release_pins.py      exit 0 iff every case passes
"""
import hashlib
import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile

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


def main():
    for case in (case_definition, case_synthetic_valid_rewrite_idempotent, case_records_untouched,
                 case_stale_managed, case_unclassified, case_unrelated_versions, case_malformed, case_real_tree,
                 case_pin_forms, case_frozen_and_result_records, case_record_release, case_workflow_wiring):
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
