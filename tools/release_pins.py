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

Transaction. `record-release` and `rewrite` change several files, and `record-release` the index too, as one
transaction: all of it happens or none of it.
  Decision phase (writes nothing). Every refusal is decided here: the tag, the hash, the record rule, the managed
    lines, the check of the tree as it would be, the scope of the staged change as it would be, a path that is a
    symbolic link or no regular file (or lies below one), another transaction. `record-release` works on a private
    copy of the index with a private object directory (GIT_INDEX_FILE, GIT_OBJECT_DIRECTORY with the repository's
    own as an alternate, GIT_OPTIONAL_LOCKS=0), both in a temporary directory outside the repository: there it
    runs `git add -A`, puts the bytes it would write on top, and judges the result with check_tree and
    staged_scope. A refusal leaves the working tree, .git/index (byte for byte) and the object database as they
    were.
  Commit phase, in this order:
    1. take the lock <git-dir>/release-pins-txn.lock (flock; the empty file stays) and create the journal
       <git-dir>/release-pins-txn/ (mkdir: a second transaction is refused);
    2. write backup/index (the index bytes) and backup/<k> (the bytes of the k-th file to replace), then
       journal.json (for the index and each file: path, SHA-256, mode and modification time of the old bytes,
       backup name, SHA-256 of the new bytes; the files to create), then, last, ARMED (the SHA-256 of
       journal.json); each is flushed (fsync) before the next. A journal without ARMED means nothing was changed
       yet. A file or an index that no longer holds the bytes the decision was made on stops the run here;
    3. replace each file: new bytes into <dir>/.<name>.release-pins-txn.new (exclusive create, the mode of the
       original, fsync), then one rename over the original;
    4. create docs/release-notes/TAG.commit the same way (hard link from the temporary file: an existing path
       fails);
    5. `record-release` only: `git add -A` on the real index, then `git write-tree`, which must give the tree of
       the candidate index validated in the decision phase;
    6. rename the journal to release-pins-txn.done (the commit point) and remove it.
  Rollback. An exception, a failed git command, a tree other than the validated one, or SIGINT, SIGTERM or SIGHUP
    in steps 2 to 5 undoes the transaction before the process exits with 1: temporary files removed, every
    replaced file put back from its backup (again a temporary file and one rename, with its mode and its
    modification time), created files removed, the index bytes put back with the index's modification time (git
    compares it with the files' times), the journal removed. HEAD, the index (byte for byte) and the bytes, modes
    and modification times of every file of the working tree are then as before.
  Interruption (SIGKILL, power loss). The journal stays. While it exists, `check`, `rewrite` and `record-release`
    refuse and name `recover`, which does the same rollback from the journal: it first compares every backup with
    its recorded SHA-256 (a damaged journal or backup: exit 1, nothing touched, journal kept), can itself be
    interrupted and run again, and with an unarmed journal only removes it. A file is at every moment the old or
    the new one, never truncated or partial.
  Index. A refusal only reads the real index. Success leaves in it what `git add -A` leaves after the writes
    (the record, the managed lines, and nothing else, or it would have been refused). A run that finds the index
    already holding exactly that writes nothing at all.
  Not guaranteed:
    - isolation from other writers. Another process (an editor, a git command) changing the checkout or the index
      during a run can make the run fail and roll back, and a rollback or `recover` puts the journalled files and
      the index back to their state at step 2, discarding such a change to them. Two runs of this tool exclude
      each other (lock and journal), but only where flock exists. Run `recover` only when no run is in progress
      on a platform without flock;
    - atomicity on a file system without atomic rename over an existing file, or durability where fsync does not
      reach the disk (the transaction is then still atomic against a killed process, not against power loss);
    - the inode: a replaced file is a new file. Owner, ACLs, extended attributes and hard links of the original
      are not carried over; the permission bits are;
    - the object database after a rollback: blobs and trees that step 5 wrote stay as unreachable objects (git gc
      removes them); nothing refers to them;
    - a signal that arrives after a failure, in the instant before the rollback starts, or a failing rollback
      (disk full): the journal is then kept and `recover` finishes the job.
  FAULT_ENV names an environment variable that is a test hook (see _fault); it does nothing unless set.

Usage:
  tools/release_pins.py check [REPO]       exit 0 iff every managed line names the latest recorded release and
                                           every pin of a tracked file is classified
  tools/release_pins.py rewrite TAG [REPO] set every managed line to TAG, as one transaction without the index;
                                           writes nothing if TAG is not vX.Y.Z or a managed line is missing,
                                           duplicated or malformed; idempotent
  tools/release_pins.py record-release TAG SHA [REPO]
                                           the post-release pins job, as one transaction: decide everything first
                                           (an existing docs/release-notes/TAG.commit must already hold SHA: a
                                           record is never rewritten; the tree as it would be must pass the check;
                                           the staged change against HEAD must be that record plus managed lines
                                           set to TAG and nothing else), then write the record and the managed
                                           lines and stage everything; a refusal writes nothing
  tools/release_pins.py recover [REPO]     roll back the transaction of a leftover journal; without one, nothing
  tools/release_pins.py files              the files that hold managed lines, one per line, sorted
Exit: 0 pass; 1 a check failed, a command refused, or a transaction failed and was rolled back; 2 usage error.
"""
import fnmatch
import hashlib
import json
import os
import re
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time

try:
    import fcntl
except ImportError:      # no flock on this platform: no lock between two transactions (docstring, "Not guaranteed")
    fcntl = None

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


def _git(repo, *args, ok=(0,), env=None, data=None):
    r = subprocess.run(["git", "-C", repo, *args], capture_output=True, env=env, input=data)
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


def repo_state(repo, managed=MANAGED, env=None):
    """(texts of the managed files, tracked paths, bytes of every tracked file) of the working tree."""
    tracked = set(os.fsdecode(p) for p in _git(repo, "ls-files", "-z", env=env).split(b"\0")) - {""}
    scan = {p: _read_bytes(repo, p) for p in sorted(tracked)}
    texts = {f: (_text(scan.get(f)) if f in tracked else None) for f in managed_files(managed)}
    return texts, tracked, scan


# ---------------------------------------------------------------------------------------------------------------
# The transaction (module docstring, "Transaction"). Decision phase: _Probe. Commit phase: _commit. Undo: _rollback.

JOURNAL = "release-pins-txn"                 # a directory of the git directory, while a transaction is open
NEW_SUFFIX = ".release-pins-txn.new"         # the temporary file of a replacement: <dir>/.<name><suffix>
OLD_SUFFIX = ".release-pins-txn.old"         # the temporary file of a restore
FAULT_ENV = "RELEASE_PINS_TEST_FAULT"        # test only, see _fault
_SIGNALS = tuple(getattr(signal, n) for n in ("SIGINT", "SIGTERM", "SIGHUP") if hasattr(signal, n))


class TransactionError(Exception):
    """The commit phase failed. rolled_back: every change was undone and the journal is gone; otherwise the
    journal is kept for `recover`."""

    def __init__(self, message, rolled_back):
        super().__init__(message)
        self.rolled_back = rolled_back


class _Abort(Exception):
    """A failure inside the commit phase or a rollback (a git command, a comparison, a damaged journal)."""


class _Interrupted(Exception):
    """SIGINT, SIGTERM or SIGHUP during the commit phase."""


def _fault(point):
    """TEST ONLY. Inert unless the environment variable RELEASE_PINS_TEST_FAULT is set, to `<point>:<action>`:
    at that step boundary of the commit phase or of a rollback the process raises an exception (`raise`), kills
    itself with SIGKILL (`kill`) or sends itself SIGTERM, SIGINT or SIGHUP (`term`, `int`, `hup`).
    tools/test_release_pins.py uses it to test rollback and recovery; nothing else may set the variable."""
    spec = os.environ.get(FAULT_ENV)
    if not spec:
        return
    name, _, action = spec.partition(":")
    if name != point:
        return
    if action == "kill":
        os.kill(os.getpid(), signal.SIGKILL)
    if action in ("term", "int", "hup"):
        os.kill(os.getpid(), getattr(signal, "SIG" + action.upper()))
        for _ in range(500):
            time.sleep(0.01)
    raise RuntimeError(f"injected fault at {point}")


def _sha256(data):
    return hashlib.sha256(data).hexdigest()


def _file_bytes(path):
    with open(path, "rb") as fh:
        return fh.read()


def _fsync_dir(path):
    try:
        fd = os.open(path, os.O_RDONLY)
    except OSError:
        return
    try:
        os.fsync(fd)
    except OSError:
        pass
    finally:
        os.close(fd)


def _write_new(path, data, mode=None):
    """A new file holding data, flushed to disk: exclusive create (an existing path is an error), then exactly
    `mode` (default: 0666 under the umask, as open() gives a new file)."""
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0),
                 0o600 if mode is not None else 0o666)
    try:
        if mode is not None:
            os.fchmod(fd, mode)
        view = memoryview(data)
        while view:
            view = view[os.write(fd, view):]
        os.fsync(fd)
    finally:
        os.close(fd)


def _put(path, data, mode, temp, point=None, mtime_ns=None):
    """path holds data with mode (and, if given, that modification time), atomically: a reader sees the old file
    or the new one, never a part."""
    if os.path.lexists(temp):
        os.unlink(temp)
    _write_new(temp, data, mode)
    if mtime_ns is not None:
        os.utime(temp, ns=(mtime_ns, mtime_ns))
    if point:
        _fault(point)
    os.replace(temp, path)
    _fsync_dir(os.path.dirname(path))


def _temp(path, suffix):
    d, name = os.path.split(path)
    return os.path.join(d, "." + name + suffix)


def _git_dir(repo):
    return os.fsdecode(_git(repo, "rev-parse", "--absolute-git-dir")).rstrip("\n")


def _git_path(repo, name):
    return os.path.join(os.path.abspath(repo), os.fsdecode(_git(repo, "rev-parse", "--git-path", name)).rstrip("\n"))


def journal_problem(repo):
    """None, or why nothing may run: a journal of an unfinished transaction is in the git directory."""
    jdir = os.path.join(_git_dir(repo), JOURNAL)
    if not os.path.lexists(jdir):
        return None
    return (f"a transaction journal exists ({jdir}): a record-release or rewrite was interrupted, or is running; "
            "run `tools/release_pins.py recover` first")


def unsafe_paths(repo, paths):
    """Problems of the paths a transaction would replace or create: below the repository every directory on the
    way must be a real directory, the file a regular file (or absent), and the temporary names must be free."""
    bad = []
    for p in paths:
        parts, d, ok = p.split("/"), repo, True
        for i, part in enumerate(parts[:-1]):
            d = os.path.join(d, part)
            if not os.path.lexists(d) or not stat.S_ISDIR(os.lstat(d).st_mode):
                bad.append(f"{p}: {'/'.join(parts[:i + 1])} is a symbolic link or not a directory; nothing is "
                           "written through it")
                ok = False
                break
        if not ok:
            continue
        full = os.path.join(repo, p)
        if os.path.lexists(full) and not stat.S_ISREG(os.lstat(full).st_mode):
            bad.append(f"{p}: a symbolic link or not a regular file; it is not replaced")
        for suffix in (NEW_SUFFIX, OLD_SUFFIX):
            if os.path.lexists(_temp(full, suffix)):
                bad.append(f"{p}: the temporary name {_temp(p, suffix)} is taken (remove that file)")
    return bad


class _Probe:
    """A private copy of the index and a private object directory (the repository's own as an alternate): what
    git commands run with .env read and write there, and neither the index nor the object database of the
    repository changes. The copy keeps the modification time of the index: git trusts the cached size and time of
    an entry only if the entry is older than the index file, so a copy with a new time would hide a file that was
    changed, without a change of size, in the second the index was written (with core.checkStat=minimal nothing
    else tells them apart)."""

    def __init__(self, repo):
        self.dir = tempfile.mkdtemp(prefix="release-pins-probe-")
        try:
            real = _git_path(repo, "index")
            index = os.path.join(self.dir, "index")
            self.index_sha256 = None
            if os.path.isfile(real):
                with open(real, "rb") as fh:
                    st = os.fstat(fh.fileno())
                    data = fh.read()
                self.index_sha256 = _sha256(data)
                with open(index, "wb") as fh:
                    fh.write(data)
                os.utime(index, ns=(st.st_atime_ns, st.st_mtime_ns))
            objects = os.path.join(self.dir, "objects")
            os.mkdir(objects)
            alternates = [_git_path(repo, "objects")]
            if os.environ.get("GIT_ALTERNATE_OBJECT_DIRECTORIES"):
                alternates.append(os.environ["GIT_ALTERNATE_OBJECT_DIRECTORIES"])
            self.env = dict(os.environ, GIT_INDEX_FILE=index, GIT_OBJECT_DIRECTORY=objects,
                            GIT_ALTERNATE_OBJECT_DIRECTORIES=os.pathsep.join(alternates), GIT_OPTIONAL_LOCKS="0")
        except BaseException:
            self.close()
            raise

    def close(self):
        shutil.rmtree(self.dir, ignore_errors=True)


def _lock(gitdir):
    """A file descriptor holding the transaction lock of the git directory (released when the process ends,
    however it ends), None if another process holds it, or -1 where there is no flock."""
    if fcntl is None:
        return -1
    fd = os.open(os.path.join(gitdir, JOURNAL + ".lock"), os.O_RDWR | os.O_CREAT, 0o666)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        os.close(fd)
        return None
    return fd


def _unlock(fd):
    if fd is not None and fd >= 0:
        os.close(fd)


def _on_signal(signum, _frame):
    for s in _SIGNALS:
        signal.signal(s, signal.SIG_IGN)      # one interruption starts the rollback; a second one does not stop it
    raise _Interrupted(signal.Signals(signum).name)


def _git_txn(repo, *args):
    """A git command of the commit phase on the real index. If the phase is interrupted while it runs, it gets
    SIGTERM (git then removes its index.lock) and is waited for."""
    p = subprocess.Popen(["git", "-C", repo, *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        out, err = p.communicate()
    except BaseException:
        p.terminate()
        p.wait()
        raise
    if p.returncode != 0:
        raise _Abort(f"git {' '.join(args)} failed: {err.decode(errors='replace').strip()}")
    return out


def _write_journal(repo, jdir, replace, create, index):
    """The journal of a transaction, in the directory jdir (which exists and is empty), flushed to disk, the
    marker ARMED last. replace: path -> (new bytes, the old bytes the decision was made on); create: path -> new
    bytes; index: None, or the SHA-256 the decision saw (None there: no index file)."""
    os.mkdir(os.path.join(jdir, "backup"))
    journal = {"version": 1, "index": None, "replace": [], "create": []}
    if index is not None:
        path = _git_path(repo, "index")
        data = _file_bytes(path) if os.path.isfile(path) else None
        if (None if data is None else _sha256(data)) != index[0]:
            raise _Abort("the index changed while the release pins were being decided")
        journal["index"] = {"existed": data is not None, "sha256": index[0], "backup": "backup/index",
                            "mtime_ns": os.stat(path).st_mtime_ns if data is not None else None}
        if data is not None:
            _write_new(os.path.join(jdir, "backup", "index"), data)
    for k, (f, (new, old)) in enumerate(sorted(replace.items())):
        full = os.path.join(repo, f)
        st = os.lstat(full)
        if not stat.S_ISREG(st.st_mode) or _file_bytes(full) != old:
            raise _Abort(f"{f} changed while the release pins were being decided")
        _write_new(os.path.join(jdir, "backup", str(k)), old)
        journal["replace"].append({"path": f, "sha256": _sha256(old), "mode": stat.S_IMODE(st.st_mode),
                                   "mtime_ns": st.st_mtime_ns, "backup": f"backup/{k}", "new_sha256": _sha256(new)})
    for f, new in sorted(create.items()):
        if os.path.lexists(os.path.join(repo, f)):
            raise _Abort(f"{f} appeared while the release pins were being decided")
        journal["create"].append({"path": f, "new_sha256": _sha256(new)})
    text = (json.dumps(journal, indent=1, sort_keys=True) + "\n").encode("utf-8")
    _write_new(os.path.join(jdir, "journal.json"), text)
    _fsync_dir(os.path.join(jdir, "backup"))
    _fsync_dir(jdir)
    _fault("journal-unarmed")
    _write_new(os.path.join(jdir, "ARMED"), (_sha256(text) + "\n").encode("ascii"))
    _fsync_dir(jdir)
    _fsync_dir(os.path.dirname(jdir))


def _drop_journal(jdir):
    """The end of a transaction, committed or rolled back: one rename, then the removal of the renamed directory."""
    os.rename(jdir, jdir + ".done")
    _fsync_dir(os.path.dirname(jdir))
    shutil.rmtree(jdir + ".done", ignore_errors=True)


def _rollback(repo, jdir):
    """Undo the transaction of the journal jdir and remove the journal; returns what was done. Idempotent: it can
    be killed at any point and run again. Raises _Abort, changing nothing, if an armed journal or a backup it
    needs is damaged."""
    armed, jpath = os.path.join(jdir, "ARMED"), os.path.join(jdir, "journal.json")
    if not os.path.isfile(armed):
        shutil.rmtree(jdir)
        return "the journal was not armed, so nothing had been changed; journal removed"
    text = _file_bytes(jpath) if os.path.isfile(jpath) else b""
    if _file_bytes(armed).decode("ascii", "replace").strip() != _sha256(text):
        raise _Abort(f"the armed journal {jpath} is damaged; nothing restored")
    journal = json.loads(text)
    backups = {}
    for e in journal["replace"] + ([journal["index"]] if journal["index"] and journal["index"]["existed"] else []):
        b = os.path.join(jdir, e["backup"])
        data = _file_bytes(b) if os.path.isfile(b) else None
        if data is None or _sha256(data) != e["sha256"]:
            raise _Abort(f"the backup {b} is missing or does not have its recorded SHA-256; nothing restored")
        backups[e["backup"]] = data
    restored = removed = 0
    for e in journal["replace"] + journal["create"]:
        temp = _temp(os.path.join(repo, e["path"]), NEW_SUFFIX)
        if os.path.lexists(temp):
            os.unlink(temp)
    for k, e in enumerate(journal["replace"], 1):
        full = os.path.join(repo, e["path"])
        same = (os.path.lexists(full) and stat.S_ISREG(os.lstat(full).st_mode)
                and stat.S_IMODE(os.lstat(full).st_mode) == e["mode"] and _sha256(_file_bytes(full)) == e["sha256"])
        if not same:
            _put(full, backups[e["backup"]], e["mode"], _temp(full, OLD_SUFFIX), mtime_ns=e["mtime_ns"])
            restored += 1
        _fault(f"restored-{k}")
    for e in journal["create"]:
        full = os.path.join(repo, e["path"])
        if os.path.lexists(full):
            os.unlink(full)
            _fsync_dir(os.path.dirname(full))
            removed += 1
    index = ""
    if journal["index"]:
        path = _git_path(repo, "index")
        if not journal["index"]["existed"]:
            if os.path.lexists(path):
                os.unlink(path)
                index = "; index removed (there was none)"
        elif not os.path.isfile(path) or _sha256(_file_bytes(path)) != journal["index"]["sha256"]:
            _put(path, backups["backup/index"], stat.S_IMODE(os.lstat(path).st_mode) if os.path.isfile(path) else None,
                 path + OLD_SUFFIX, mtime_ns=journal["index"]["mtime_ns"])
            index = "; index restored"
        _fault("index-restored")
    _drop_journal(jdir)
    return f"{restored} file(s) restored, {removed} created file(s) removed{index}; journal removed"


def _commit(repo, replace, create, index=None, want_tree=None):
    """The commit phase: journal, replacements, creations and, with index (see _write_journal), `git add -A` on
    the real index, whose tree must then be want_tree. Raises ValueError before anything is written if another
    transaction is open; raises TransactionError after a failure, an exception or a signal, rolled back."""
    gitdir = _git_dir(repo)
    jdir = os.path.join(gitdir, JOURNAL)
    lock = _lock(gitdir)
    if lock is None:
        raise ValueError("another release-pins transaction is running in this repository")
    try:
        shutil.rmtree(jdir + ".done", ignore_errors=True)
        try:
            os.mkdir(jdir)
        except FileExistsError:
            raise ValueError(journal_problem(repo) or "a transaction journal appeared") from None
        handlers = {}
        try:
            if threading.current_thread() is threading.main_thread():
                for s in _SIGNALS:
                    handlers[s] = signal.signal(s, _on_signal)
            _write_journal(repo, jdir, replace, create, index)
            _fault("journal-armed")
            for k, (f, (new, _old)) in enumerate(sorted(replace.items()), 1):
                full = os.path.join(repo, f)
                _put(full, new, stat.S_IMODE(os.lstat(full).st_mode), _temp(full, NEW_SUFFIX), f"writing-{k}")
                _fault(f"replaced-{k}")
            for f, new in sorted(create.items()):
                full = os.path.join(repo, f)
                _write_new(_temp(full, NEW_SUFFIX), new)
                os.link(_temp(full, NEW_SUFFIX), full)     # atomic and exclusive: an existing file is an error
                os.unlink(_temp(full, NEW_SUFFIX))
                _fsync_dir(os.path.dirname(full))
                _fault("created")
            if index is not None:
                _fault("git-add")
                _git_txn(repo, "add", "-A")
                _fault("added")
                tree = _git_txn(repo, "write-tree").decode().strip()
                if tree != want_tree:
                    raise _Abort(f"the index tree after `git add -A` is {tree}, not the validated {want_tree}")
            _fault("verified")
            _drop_journal(jdir)                            # the commit point: the rename inside
        except BaseException as e:
            for s in _SIGNALS:
                if threading.current_thread() is threading.main_thread():
                    signal.signal(s, signal.SIG_IGN)
            if os.path.lexists(jdir):
                cause = f"{type(e).__name__.lstrip('_')}: {e}"
                try:
                    done = _rollback(repo, jdir)
                except BaseException as e2:
                    raise TransactionError(f"{cause}; THE ROLLBACK FAILED ({type(e2).__name__}: {e2}); the journal "
                                           f"{jdir} is kept: run `tools/release_pins.py recover`", False) from None
                raise TransactionError(f"{cause}; rolled back ({done})", True) from None
            # no journal: the rename of the commit point happened, the transaction is committed
            shutil.rmtree(jdir + ".done", ignore_errors=True)
        finally:
            for s, h in handlers.items():
                signal.signal(s, h)
    finally:
        _unlock(lock)


def recover(repo):
    """Roll back the transaction of a leftover journal; returns (exit code, message)."""
    gitdir = _git_dir(repo)
    jdir = os.path.join(gitdir, JOURNAL)
    if not os.path.lexists(jdir) and not os.path.lexists(jdir + ".done"):
        return 0, "no journal: nothing to recover"      # and nothing written, not even the lock file
    lock = _lock(gitdir)
    if lock is None:
        return 1, "a release-pins transaction is running in this repository; nothing recovered"
    try:
        shutil.rmtree(jdir + ".done", ignore_errors=True)
        if not os.path.lexists(jdir):
            return 0, "no journal: nothing to recover"
        try:
            return 0, _rollback(repo, jdir)
        except (_Abort, OSError, ValueError, KeyError) as e:
            return 1, f"recovery failed, the journal {jdir} is kept: {e}"
    finally:
        _unlock(lock)


def check(repo, managed=MANAGED):
    problem = journal_problem(repo)
    if problem:
        return [problem]
    texts, tracked, scan = repo_state(repo, managed)
    return check_tree(texts, tracked, managed, scan)


def rewrite(repo, tag, managed=MANAGED):
    """Set the managed lines to tag, as one transaction (no index). Raises ValueError, having written nothing, if
    it refuses; TransactionError if the writing failed (rolled back)."""
    problem = journal_problem(repo)
    if problem:
        raise ValueError(problem)
    texts, _, scan = repo_state(repo, managed)
    new, changes = rewrite_texts(texts, tag, managed)
    bad = unsafe_paths(repo, managed_files(managed))
    if bad:
        raise ValueError("\n".join(bad))
    if new:
        _commit(repo, {f: (text.encode("utf-8"), scan[f]) for f, text in new.items()}, {})
    return changes


def _index_scope(repo, env):
    """(before, after) of every path whose index entry (the index of env) differs from HEAD, for staged_scope."""
    paths = [os.fsdecode(p) for p in _git(repo, "diff", "--cached", "--no-renames", "--name-only", "-z", "HEAD",
                                          env=env).split(b"\0") if p]
    before, after = {}, {}
    for p in paths:
        r = subprocess.run(["git", "-C", repo, "cat-file", "-e", f"HEAD:{p}"], capture_output=True, env=env)
        before[p] = _git(repo, "show", f"HEAD:{p}", env=env) if r.returncode == 0 else None
        r = subprocess.run(["git", "-C", repo, "cat-file", "-e", f":{p}"], capture_output=True, env=env)
        after[p] = _git(repo, "show", f":{p}", env=env) if r.returncode == 0 else None
    return before, after


def record_release(repo, tag, sha, managed=MANAGED):
    """The post-release pins job; returns problems (empty: the index holds exactly the intended change). With
    problems nothing was written: not the working tree, not the index, not the object database. Raises
    TransactionError if the commit phase failed (rolled back)."""
    problem = journal_problem(repo)
    if problem:
        return [problem]
    if not re.fullmatch(TAG, tag or ""):
        return [f"{tag!r} is not a release tag vX.Y.Z"]
    if not re.fullmatch(r"[0-9a-f]{40}", sha or ""):
        return [f"{sha!r} is not a full lower-case commit hash"]
    record = f"docs/release-notes/{tag}.commit"
    old = _read_bytes(repo, record)
    if old is not None and old.decode("utf-8", "replace").strip() != sha:
        return [f"{record} exists and holds another commit; a record is never rewritten"]
    probe = _Probe(repo)
    try:
        env = probe.env
        texts, _, scan = repo_state(repo, managed, env)
        try:
            new, _ = rewrite_texts(texts, tag, managed)
        except ValueError as e:
            return str(e).split("\n")
        bad = unsafe_paths(repo, managed_files(managed) + [record])
        if bad:
            return bad
        replace = {f: (text.encode("utf-8"), scan[f]) for f, text in new.items()}
        create = {} if old is not None else {record: (sha + "\n").encode("ascii")}
        candidate = {f: new_old[0] for f, new_old in replace.items()}
        candidate.update(create)
        # the tree of the index as it is (None if it cannot be written as a tree, e.g. unmerged entries)
        r = subprocess.run(["git", "-C", repo, "write-tree"], capture_output=True, env=env)
        tree_now = r.stdout.decode().strip() if r.returncode == 0 else None
        # the candidate index: what `git add -A` stages now, then the bytes the commit phase would write
        _git(repo, "add", "-A", env=env)
        for f, data in sorted(candidate.items()):
            blob = _git(repo, "hash-object", "-w", "--path", f, "--stdin", env=env, data=data).decode().strip()
            entry = _git(repo, "ls-files", "-s", "-z", "--", f, env=env)
            mode = entry.split(b" ", 1)[0].decode() if entry else "100644"
            _git(repo, "update-index", "--add", "--cacheinfo", f"{mode},{blob},{f}", env=env)
        tracked = set(os.fsdecode(p) for p in _git(repo, "ls-files", "-z", env=env).split(b"\0")) - {""}
        after = {p: candidate[p] if p in candidate else scan[p] if p in scan else _read_bytes(repo, p)
                 for p in sorted(tracked)}
        texts = {f: (_text(after.get(f)) if f in tracked else None) for f in managed_files(managed)}
        bad = check_tree(texts, tracked, managed, after)
        bad += staged_scope(*_index_scope(repo, env), tag, sha, managed)
        if bad:
            return bad
        want = _git(repo, "write-tree", env=env).decode().strip()
        if not candidate and tree_now == want:
            return []        # the index already holds exactly this: nothing to write
    finally:
        probe.close()        # before the commit phase: a killed run leaves the journal and no temporary directory
    try:
        _commit(repo, replace, create, (probe.index_sha256,), want)
    except ValueError as e:
        return str(e).split("\n")
    return []


def main(argv):
    if argv[:1] == ["files"] and len(argv) == 1:
        print("\n".join(managed_files()))
        return 0
    if argv[:1] == ["check"] and len(argv) <= 2:
        repo = argv[1] if len(argv) == 2 else "."
        problem = journal_problem(repo)
        if problem:
            print(f"release-pins: {problem}")
            print("release-pins: FAIL (1 problem(s); nothing checked)")
            return 1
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
        except TransactionError as e:
            print(f"release-pins: rewrite failed while writing: {e}")
            return 1
        for f, n, old, new in changes:
            print(f"release-pins: {f}:{n}: {old!r} -> {new!r}")
        print(f"release-pins: rewrite to {argv[1]}: {len(changes)} line(s) changed"
              + ("" if changes else " (nothing to change)"))
        return 0
    if argv[:1] == ["record-release"] and len(argv) in (3, 4):
        repo = argv[3] if len(argv) == 4 else "."
        try:
            bad = record_release(repo, argv[1], argv[2])
        except TransactionError as e:
            print(f"release-pins: record-release failed while writing: {e}")
            return 1
        for b in bad:
            print(f"release-pins: record-release refused: {b}")
        if not bad:
            print(f"release-pins: record-release {argv[1]}: staged docs/release-notes/{argv[1]}.commit and the managed "
                  "lines, nothing else")
        return 0 if not bad else 1
    if argv[:1] == ["recover"] and len(argv) <= 2:
        rc, message = recover(argv[1] if len(argv) == 2 else ".")
        print(f"release-pins: recover: {message}")
        return rc
    print(__doc__.split("Usage:")[1].split("Exit:")[0].rstrip(), file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
