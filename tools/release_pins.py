#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""The managed release pins: one definition, used by the post-release pins job (.github/workflows/post-release.yml,
`record-release`), the pins check of tools/check_docs.py and the file list of tools/check_release_pin.sh (owner
decision of 2026-12-02, docs/decisions/2026-12-02-release-pins-correction.md). Stdlib only, no network.

A pin is a Lake dependency pin with a quoted value, in any of the forms Lake reads: the TOML key `rev`, `"rev"` or
`'rev'`, then `=` (also `:=`), then a basic, literal or multi-line string; or, in a lakefile.lean, `@ git "..."`
anywhere, or `from git "<url>" @ "..."`, with any whitespace (newlines included) between the parts. Every value counts except a placeholder:
an empty value, or one containing `X.Y.Z`, an ellipsis, or one of the characters < > { } $ % *. A branch name, a
short or upper-case hash and a tag are all pins. Every tracked file is scanned as bytes (no text/binary filter, so a
non-UTF-8 file or one with NUL bytes is scanned too). tools/check_release_pin.sh reads the managed files with its own,
stricter value rules (a value there that is neither a tag nor a 40-hex commit is an error).

Every pin belongs to one class, or the check fails. A new installation instruction cannot be missed silently
(docs/downstream.md was missed in the v0.5.0 pins pull request); it has to be classified here.
  managed      a whole line equal to one of the MANAGED templates, every {tag} slot holding the same release tag
               vX.Y.Z: the live OscInt pins and the release-note references tied to them. The check requires each
               template to match exactly one line of its file (a line differing only inside a slot is reported as
               malformed, any other difference as missing), every managed line to name the latest release recorded
               by a tracked docs/release-notes/<tag>.commit, and every release-note file a managed line names to be
               tracked. The rewrite changes these lines and nothing else, and inside them only the {tag} slots.
  record       a file of a record class. CONTRIBUTING.md, "Hard rules": records (review answers, replay records,
               session logs, pre-registrations, decision memos, release notes, result files) are never edited; with
               them the frozen evidence (statement and challenge files, stamps, anchors). Their pins are history.
  tooling      a tool or test file, by name, whose pins are test data.
  third-party  a file, by name, with OscInt's own dependency pins (Mathlib in lakefile.toml); never rewritten.
Main's pins name the latest recorded release: the pins job of a release older than the latest recorded one (a
backport, which this repository has not had) stops at the check instead of moving the pins backwards.

Usage:
  tools/release_pins.py check [REPO]       exit 0 iff every managed line names the latest recorded release and
                                           every pin of a tracked file is classified
  tools/release_pins.py rewrite TAG [REPO] set every managed line to TAG; writes nothing if TAG is not vX.Y.Z or a
                                           managed line is missing, duplicated or malformed; idempotent
  tools/release_pins.py record-release TAG SHA [REPO]
                                           the post-release pins job: write docs/release-notes/TAG.commit (an
                                           existing one must already hold SHA: a record is never rewritten), rewrite,
                                           stage everything, check, then refuse unless the staged change against HEAD
                                           is that record plus managed lines set to TAG and nothing else
  tools/release_pins.py files              the files that hold managed lines, one per line, sorted
Exit: 0 pass; 1 a check failed or a command refused; 2 usage error.
"""
import fnmatch
import os
import re
import subprocess
import sys

# A release tag as tools/release_preflight.sh and tools/publish_release.sh accept it (ASCII digits only).
TAG = r"v[0-9]+\.[0-9]+\.[0-9]+"

# (file, template): the template is the whole line; {tag} marks the release tag. Changing the wording of one of
# these lines means changing its template here in the same commit (the check fails until both agree).
MANAGED = (
    ("README.md",
     'rev = "{tag}"   # a release tag (pins and notes: docs/release-notes/{tag}.md)'),
    ("docs/downstream.md",
     'rev = "{tag}"   # or the full commit hash from docs/release-notes/{tag}.commit (against a moved tag)'),
    ("docs/policy.md",
     '- Pin a release tag (in `lakefile.toml`: `rev = "{tag}"` under `[[require]] name = "oscint"`, README) and the'),
    ("examples/consumer-release/lakefile.toml",
     'rev = "{tag}"'),
    ("examples/consumer-release/lakefile.toml",
     '# on every proved statement; the release notes, docs/release-notes/{tag}.md, give the SHA-256 of the pinned files.'),
    ("examples/consumer/lakefile.toml",
     '#   rev = "{tag}"'),
)

RECORD_DIRS = ("docs/decisions/", "docs/prereg/", "docs/progress/", "docs/release-notes/", "docs/replay/", "review/",
               "OscInt/Statements/", "Challenge/", "stamps/", "anchors/")
RECORD_GLOBS = ("numerics/results-*", "python/tests/differential-*.txt", "Challenge.lean")
TOOLING = ("tools/check_release_pin.sh", "tools/test_release_pins.py")
THIRD_PARTY = ("lakefile.toml",)

_WS = rb"(?:\s|\xc2\xa0)"          # ASCII whitespace or a no-break space (UTF-8)
_HWS = rb"(?:[ \t]|\xc2\xa0)"      # the same without line breaks (a TOML key and its value share a line)
_VALUE = rb'(?:"""(?P<v1>.*?)"""|\'\'\'(?P<v2>.*?)\'\'\'|"(?P<v3>[^"\n]*)"|\'(?P<v4>[^\'\n]*)\')'
PIN = re.compile(rb"(?:(?<![A-Za-z0-9_.-])(?:rev|\"rev\"|'rev')" + _HWS + rb"*:?=" + _HWS + rb"*"   # TOML key
                 rb"|@" + _WS + rb"*git" + _WS + rb"*"                                               # @ git "..."
                 rb"|(?<![A-Za-z0-9_])from" + _WS + rb"+git" + _WS + rb"+\"[^\"\n]*\"" + _WS + rb"*@" + _WS + rb"*"
                 rb")" + _VALUE, re.S)                                                     # from git "url" @ "..."
PLACEHOLDER = re.compile(r"X\.Y\.Z|…|\.\.\.|[<>{}$%*]")
NOTES_REF = re.compile(r"docs/release-notes/\{tag\}\.(?:md|commit)")


def template_regex(template):
    """The template as a regular expression for a whole line: the first {tag} slot captures the tag, every later
    slot must hold the same tag."""
    parts = template.split("{tag}")
    if len(parts) < 2:
        raise ValueError(f"managed template without a {{tag}} slot: {template!r}")
    rx = re.escape(parts[0])
    for i, p in enumerate(parts[1:]):
        rx += (f"(?P<tag>{TAG})" if i == 0 else "(?P=tag)") + re.escape(p)
    return re.compile(rx)


def loose_regex(template):
    """The template with any token in each slot: a line matching this but not template_regex is malformed."""
    return re.compile(r"[^\s\"'`)/]*".join(re.escape(p) for p in template.split("{tag}")))


def pin_class(path):
    if path.startswith(RECORD_DIRS) or any(fnmatch.fnmatchcase(path, g) for g in RECORD_GLOBS):
        return "record"
    if path in TOOLING:
        return "tooling"
    if path in THIRD_PARTY:
        return "third-party"
    return None


def managed_files(managed=MANAGED):
    return sorted({f for f, _ in managed})


def validate_definition(managed=MANAGED):
    """The definition itself: every template has a slot, no template repeats, no managed file has another class."""
    bad = []
    for f, t in managed:
        if "{tag}" not in t:
            bad.append(f"definition: {f}: template without a {{tag}} slot: {t!r}")
        if pin_class(f):
            bad.append(f"definition: {f} is managed and also of class {pin_class(f)}")
    if len(set(managed)) != len(managed):
        bad.append("definition: a managed (file, template) pair is listed twice")
    return bad


def pins_in(data):
    """(line number of the value, value) of every pin in data (bytes or text); line numbers from 1."""
    if isinstance(data, str):
        data = data.encode("utf-8", "surrogateescape")
    out = []
    for m in PIN.finditer(data):
        key = next(k for k in ("v1", "v2", "v3", "v4") if m.group(k) is not None)
        value = m.group(key).decode("utf-8", "replace").strip()
        if value and not PLACEHOLDER.search(value):
            out.append((data.count(b"\n", 0, m.start(key)) + 1, value))
    return out


def locate(texts, managed=MANAGED):
    """For each managed (file, template): (file, template, line number, tag) if exactly one line matches; problems
    otherwise. texts maps a path to its text, or to None if the file is missing or not UTF-8."""
    found, bad = [], []
    for f, t in managed:
        text = texts.get(f)
        if text is None:
            bad.append(f"{f}: missing or not UTF-8 (it holds a managed pin line of tools/release_pins.py)")
            continue
        strict, loose = template_regex(t), loose_regex(t)
        hits, near = [], []
        for n, line in enumerate(text.split("\n"), 1):
            m = strict.fullmatch(line)
            if m:
                hits.append((n, m.group("tag")))
            elif loose.fullmatch(line):
                near.append(n)
        for n in near:
            bad.append(f"{f}:{n}: malformed managed line (it must be exactly {t!r} with one release tag vX.Y.Z "
                       "in every {tag} slot)")
        if len(hits) == 1:
            found.append((f, t, hits[0][0], hits[0][1]))
        elif not hits and not near:
            bad.append(f"{f}: no line is the managed line {t!r} (a change of its wording changes the template in "
                       "tools/release_pins.py too)")
        elif len(hits) > 1:
            bad.append(f"{f}: {len(hits)} lines (" + ", ".join(str(n) for n, _ in hits) +
                       f") are the managed line {t!r}; exactly one is required")
    return found, bad


def version_key(tag):
    return tuple(int(x) for x in tag[1:].split("."))


def latest_release(tracked):
    tags = [p[len("docs/release-notes/"):-len(".commit")] for p in tracked
            if p.startswith("docs/release-notes/") and p.endswith(".commit")]
    tags = [t for t in tags if re.fullmatch(TAG, t)]
    return max(tags, key=version_key) if tags else None


def check_tree(texts, tracked, managed=MANAGED, scan=None):
    """All problems of a tree. texts: path -> text (None if missing) for every managed file; tracked: the set of
    tracked paths; scan: path -> bytes (or text) of every tracked file to scan for pins (default: texts)."""
    bad = validate_definition(managed)
    found, located = locate(texts, managed)
    bad += located
    latest = latest_release(tracked)
    if latest is None:
        bad.append("no tracked docs/release-notes/vX.Y.Z.commit records a release")
    on_managed = set()
    for f, t, n, tag in found:
        on_managed.add((f, n))
        if latest and tag != latest:
            bad.append(f"{f}:{n}: pins {tag}, but the latest recorded release is {latest} "
                       f"(docs/release-notes/{latest}.commit): a stale managed pin")
        for ref in NOTES_REF.findall(t):
            p = ref.replace("{tag}", tag)
            if p not in tracked:
                bad.append(f"{f}:{n}: names {p}, which is not a tracked file")
    mfiles = set(managed_files(managed))
    scan = texts if scan is None else scan
    for f in sorted(scan):
        data = scan[f]
        if data is None or pin_class(f):
            continue
        for n, v in pins_in(data):
            if (f, n) in on_managed:
                continue
            where = "a managed file, outside its managed lines" if f in mfiles else "an unclassified file"
            bad.append(f"{f}:{n}: unclassified pin {v!r} in {where}: a live installation instruction becomes a "
                       "MANAGED template in tools/release_pins.py; history belongs in a record class")
    return bad


def rewrite_texts(texts, tag, managed=MANAGED):
    """(new texts of the changed files, list of (file, line, old line, new line)); raises ValueError, changing
    nothing, if the tag is not vX.Y.Z or a managed line is missing, duplicated or malformed."""
    if not isinstance(tag, str) or not re.fullmatch(TAG, tag):
        raise ValueError(f"{tag!r} is not a release tag vX.Y.Z")
    bad = validate_definition(managed)
    found, located = locate(texts, managed)
    bad += located
    if bad:
        raise ValueError("\n".join(bad))
    lines = {f: texts[f].split("\n") for f in managed_files(managed)}
    changes = []
    for f, t, n, _old in found:
        new = t.replace("{tag}", tag)
        if lines[f][n - 1] != new:
            changes.append((f, n, lines[f][n - 1], new))
            lines[f][n - 1] = new
    changed = {f for f, _, _, _ in changes}
    return {f: "\n".join(lines[f]) for f in changed}, changes


def staged_scope(before, after, tag, sha, managed=MANAGED):
    """Problems of a staged change (before/after: path -> bytes or None, for every path that differs) unless it is
    exactly docs/release-notes/<tag>.commit holding sha (new, or unchanged) plus managed lines set to tag."""
    bad = []
    record = f"docs/release-notes/{tag}.commit"
    mfiles = set(managed_files(managed))
    for p in sorted(set(before) | set(after)):
        b, a = before.get(p), after.get(p)
        if b == a:
            continue
        if p == record:
            if b is not None:
                bad.append(f"{p}: an existing record changed (records are never rewritten)")
            elif a is None or a.decode("utf-8", "replace").strip() != sha:
                bad.append(f"{p}: does not hold exactly {sha}")
            continue
        if p not in mfiles or b is None or a is None:
            bad.append(f"{p}: changed, and it holds no managed line")
            continue
        try:
            bl, al = b.decode("utf-8").split("\n"), a.decode("utf-8").split("\n")
        except UnicodeDecodeError:
            bad.append(f"{p}: not UTF-8")
            continue
        if len(bl) != len(al):
            bad.append(f"{p}: its number of lines changed")
            continue
        allowed = {}
        for f, t in managed:
            if f == p:
                rx = template_regex(t)
                allowed.update({i: t for i, x in enumerate(bl) if rx.fullmatch(x)})
        for i, (x, y) in enumerate(zip(bl, al)):
            if x != y and (i not in allowed or y != allowed[i].replace("{tag}", tag)):
                bad.append(f"{p}:{i + 1}: a change that is not a managed line set to {tag}")
    return bad


def _git(repo, *args, ok=(0,)):
    r = subprocess.run(["git", "-C", repo, *args], capture_output=True)
    if r.returncode not in ok:
        raise SystemExit(f"release-pins: git {' '.join(args)} failed: {r.stderr.decode(errors='replace').strip()}")
    return r.stdout


def _read_bytes(repo, path):
    p = os.path.join(repo, path)
    if not os.path.isfile(p):
        return None
    with open(p, "rb") as fh:
        return fh.read()


def _text(data):
    if data is None:
        return None
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return None


def repo_state(repo, managed=MANAGED):
    """(texts of the managed files, tracked paths, bytes of every tracked file) of the working tree."""
    tracked = set(os.fsdecode(p) for p in _git(repo, "ls-files", "-z").split(b"\0")) - {""}
    scan = {p: _read_bytes(repo, p) for p in sorted(tracked)}
    texts = {f: (_text(scan.get(f)) if f in tracked else None) for f in managed_files(managed)}
    return texts, tracked, scan


def check(repo, managed=MANAGED):
    texts, tracked, scan = repo_state(repo, managed)
    return check_tree(texts, tracked, managed, scan)


def rewrite(repo, tag, managed=MANAGED):
    texts, _, _ = repo_state(repo, managed)
    new, changes = rewrite_texts(texts, tag, managed)
    for f, text in sorted(new.items()):
        with open(os.path.join(repo, f), "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
    return changes


def record_release(repo, tag, sha, managed=MANAGED):
    """The post-release pins job; returns problems (empty: the index holds exactly the intended change)."""
    if not re.fullmatch(TAG, tag or ""):
        return [f"{tag!r} is not a release tag vX.Y.Z"]
    if not re.fullmatch(r"[0-9a-f]{40}", sha or ""):
        return [f"{sha!r} is not a full lower-case commit hash"]
    record = f"docs/release-notes/{tag}.commit"
    old = _read_bytes(repo, record)
    if old is not None and old.decode("utf-8", "replace").strip() != sha:
        return [f"{record} exists and holds another commit; a record is never rewritten"]
    if old is None:
        with open(os.path.join(repo, record), "w", encoding="utf-8", newline="") as fh:
            fh.write(sha + "\n")
    try:
        rewrite(repo, tag, managed)
    except ValueError as e:
        return str(e).split("\n")
    _git(repo, "add", "-A")
    bad = check(repo, managed)
    paths = [os.fsdecode(p) for p in _git(repo, "diff", "--cached", "--no-renames", "--name-only", "-z", "HEAD")
             .split(b"\0") if p]
    before, after = {}, {}
    for p in paths:
        r = subprocess.run(["git", "-C", repo, "cat-file", "-e", f"HEAD:{p}"], capture_output=True)
        before[p] = _git(repo, "show", f"HEAD:{p}") if r.returncode == 0 else None
        r = subprocess.run(["git", "-C", repo, "cat-file", "-e", f":{p}"], capture_output=True)
        after[p] = _git(repo, "show", f":{p}") if r.returncode == 0 else None
    return bad + staged_scope(before, after, tag, sha, managed)


def main(argv):
    if argv[:1] == ["files"] and len(argv) == 1:
        print("\n".join(managed_files()))
        return 0
    if argv[:1] == ["check"] and len(argv) <= 2:
        repo = argv[1] if len(argv) == 2 else "."
        texts, tracked, scan = repo_state(repo)
        bad = check_tree(texts, tracked, MANAGED, scan)
        for b in bad:
            print(f"release-pins: {b}")
        n = sum(len(pins_in(d)) for d in scan.values() if d is not None)
        print(f"release-pins: {'PASS' if not bad else 'FAIL'} ({len(bad)} problem(s); {len(MANAGED)} managed lines, "
              f"latest recorded release {latest_release(tracked)}, {n} pins in {len(scan)} tracked files)")
        return 0 if not bad else 1
    if argv[:1] == ["rewrite"] and len(argv) in (2, 3):
        repo = argv[2] if len(argv) == 3 else "."
        try:
            changes = rewrite(repo, argv[1])
        except ValueError as e:
            for line in str(e).split("\n"):
                print(f"release-pins: rewrite refused: {line}")
            return 1
        for f, n, old, new in changes:
            print(f"release-pins: {f}:{n}: {old!r} -> {new!r}")
        print(f"release-pins: rewrite to {argv[1]}: {len(changes)} line(s) changed"
              + ("" if changes else " (nothing to change)"))
        return 0
    if argv[:1] == ["record-release"] and len(argv) in (3, 4):
        repo = argv[3] if len(argv) == 4 else "."
        bad = record_release(repo, argv[1], argv[2])
        for b in bad:
            print(f"release-pins: record-release refused: {b}")
        if not bad:
            print(f"release-pins: record-release {argv[1]}: staged docs/release-notes/{argv[1]}.commit and the managed "
                  "lines, nothing else")
        return 0 if not bad else 1
    print(__doc__.split("Usage:")[1].split("Exit:")[0].rstrip(), file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
