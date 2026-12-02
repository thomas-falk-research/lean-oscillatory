#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""The managed release pins: one definition, used by the post-release rewrite (.github/workflows/post-release.yml),
the pins check of tools/check_docs.py and the file list of tools/check_release_pin.sh (owner decision of
2026-12-02, docs/decisions/2026-12-02-release-pins-correction.md). Stdlib only, no network.

A pin is a dependency pin as Lake writes it and tools/check_release_pin.sh recognises it: `rev = "..."` or
`rev = '...'` (any spacing), `@ "..."` or `@ git "..."`, whose value is a release tag (an optional `refs/tags/`
prefix, vX.Y.Z, an optional pre-release suffix) or a full 40-hex commit. Placeholders such as vX.Y.Z are not pins.

Every pin in a tracked text file belongs to one class, or the check fails. A new installation instruction cannot
be missed silently (docs/downstream.md was missed in the v0.5.0 pins pull request); it has to be classified here.
  managed      a whole line equal to one of the MANAGED templates, every {tag} slot holding the same release tag:
               the live OscInt pins and the release-note references tied to them. The check requires each template
               to match exactly one line of its file, every managed line to name the latest release recorded by a
               tracked docs/release-notes/<tag>.commit, and every release-note file a managed line names to be
               tracked. The rewrite changes these lines and nothing else, and inside them only the {tag} slots.
  record       a file of a record class. CONTRIBUTING.md, "Hard rules": records (review answers, replay records,
               session logs, pre-registrations, decision memos, release notes, result files) are never edited; with
               them the frozen evidence (statement and challenge files, stamps, anchors). Their pins are history.
  tooling      a tool or test file, by name, whose pins are test data.
  third-party  a file, by name, with OscInt's own dependency pins (Mathlib in lakefile.toml); never rewritten.

Usage:
  tools/release_pins.py check [REPO]         exit 0 iff every managed line names the latest recorded release and
                                             every pin of a tracked text file is classified
  tools/release_pins.py rewrite TAG [REPO]   set every managed line to TAG (vX.Y.Z); writes nothing if a managed
                                             line is missing, duplicated or malformed; a second run changes nothing
  tools/release_pins.py files                the files that hold managed lines, one per line, sorted
Exit: 0 pass; 1 a check failed or the rewrite refused; 2 usage error.
"""
import fnmatch
import os
import re
import subprocess
import sys

# A release tag as tools/release_preflight.sh and tools/publish_release.sh accept it.
TAG = r"v\d+\.\d+\.\d+"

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
     '# docs/release-notes/{tag}.md; it runs only after job `release-pin` has confirmed the tag exists.'),
    ("examples/consumer/lakefile.toml",
     '#   rev = "{tag}"'),
)

RECORD_DIRS = ("docs/decisions/", "docs/prereg/", "docs/progress/", "docs/release-notes/", "docs/replay/", "review/",
               "OscInt/Statements/", "Challenge/", "stamps/", "anchors/")
RECORD_GLOBS = ("numerics/results-*", "Challenge.lean")
TOOLING = ("tools/check_release_pin.sh", "tools/test_release_pins.py")
THIRD_PARTY = ("lakefile.toml",)

PIN = re.compile(r"""(?:\brev\s*=\s*|@\s*(?:git\s+)?)(["'])([^"'\n]*)\1""")
PIN_VALUE = re.compile(r"(?:refs/tags/)?v\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?|[0-9a-f]{40}")
GREP = r"""rev[[:space:]]*=|@[[:space:]]*(git[[:space:]]+)?["']"""   # git grep prefilter, a superset of PIN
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


def pins_in(text):
    """(line number, value) of every pin in text; line numbers from 1."""
    out = []
    for n, line in enumerate(text.split("\n"), 1):
        for m in PIN.finditer(line):
            if PIN_VALUE.fullmatch(m.group(2)):
                out.append((n, m.group(2)))
    return out


def locate(texts, managed=MANAGED):
    """For each managed (file, template): (file, template, line number, tag) if exactly one line matches; problems
    otherwise. texts maps a path to its text, or to None if the file is missing."""
    found, bad = [], []
    for f, t in managed:
        text = texts.get(f)
        if text is None:
            bad.append(f"{f}: missing (it holds a managed pin line of tools/release_pins.py)")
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


def check_tree(texts, tracked, managed=MANAGED):
    """All problems of a tree. texts: path -> text (None if missing) for every managed file and every file that may
    hold a pin; tracked: the set of tracked paths."""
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
    for f in sorted(texts):
        text = texts[f]
        if text is None or pin_class(f):
            continue
        for n, v in pins_in(text):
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


def _git(repo, *args, ok=(0,)):
    r = subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True)
    if r.returncode not in ok:
        raise SystemExit(f"release-pins: git {' '.join(args)} failed: {r.stderr.strip()}")
    return r.stdout


def _read(repo, path):
    p = os.path.join(repo, path)
    if not os.path.isfile(p):
        return None
    with open(p, encoding="utf-8", newline="") as fh:
        return fh.read()


def repo_state(repo, managed=MANAGED):
    """(texts, tracked) of the working tree of the repository's tracked files."""
    tracked = set(_git(repo, "ls-files", "-z").split("\0")) - {""}
    candidates = set(_git(repo, "grep", "-I", "-l", "-z", "-E", GREP, ok=(0, 1)).split("\0")) - {""}
    texts = {}
    for p in sorted(candidates | set(managed_files(managed))):
        texts[p] = _read(repo, p) if p in tracked else None
    return texts, tracked


def check(repo, managed=MANAGED):
    texts, tracked = repo_state(repo, managed)
    return check_tree(texts, tracked, managed)


def rewrite(repo, tag, managed=MANAGED):
    texts, _ = repo_state(repo, managed)
    new, changes = rewrite_texts(texts, tag, managed)
    for f, text in sorted(new.items()):
        with open(os.path.join(repo, f), "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
    return changes


def main(argv):
    if argv[:1] == ["files"] and len(argv) == 1:
        print("\n".join(managed_files()))
        return 0
    if argv[:1] == ["check"] and len(argv) <= 2:
        repo = argv[1] if len(argv) == 2 else "."
        bad = check(repo)
        for b in bad:
            print(f"release-pins: {b}")
        texts, tracked = repo_state(repo)
        n = sum(len(pins_in(t)) for t in texts.values() if t is not None)
        print(f"release-pins: {'PASS' if not bad else 'FAIL'} ({len(bad)} problem(s); {len(MANAGED)} managed lines, "
              f"latest recorded release {latest_release(tracked)}, {n} pins in tracked files)")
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
    print(__doc__.split("Usage:")[1].split("Exit:")[0].rstrip(), file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
