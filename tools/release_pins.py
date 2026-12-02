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
    lines, the check of the tree as it would be, the scope of the staged change as it would be (bytes, modes and
    entry types against HEAD), a path that is a symbolic link or no regular file (or lies below one), a managed
    file whose index entry has the assume-unchanged or skip-worktree bit or that lies outside a sparse-checkout
    definition, a record path that a gitignore rule covers, an index.lock, another transaction. (With such a bit
    or a sparse checkout the tool before the transaction exited 0 and silently left that file unstaged; now it
    refuses. What only the real `git add -A` shows, such as a record path outside a sparse definition, is caught
    by the tree comparison of step 5 and rolled back.) `record-release` works on a private copy of the index
    with a private object directory (GIT_INDEX_FILE, GIT_OBJECT_DIRECTORY with the repository's own named in its
    info/alternates, GIT_OPTIONAL_LOCKS=0), both in a temporary directory outside the repository: there it runs
    `git add -A`, puts the bytes it would write on top, and judges the result with check_tree and staged_scope.
    A refusal leaves the working tree, .git/index (byte for byte) and the object database as they were.
  Commit phase, in this order:
    1. take the lock <git-dir>/release-pins-txn.lock (flock; the file is removed at the end) and create the
       journal <git-dir>/release-pins-txn/ (mkdir: a second transaction is refused);
    2. write journal.json (the command; HEAD; for the index its SHA-256, modification time and the validated
       tree; for each file to replace its path, mode, modification time and the SHA-256 of its old and its new
       bytes; the record to create and the SHA-256 of its bytes), then backup/index and backup/<k> (the old bytes)
       and new/<k>, new/record (the new bytes), then, last, ARMED (the SHA-256 of journal.json). journal.json and
       ARMED are written under another name, flushed (fsync) and renamed, so each is there whole or not at all. A
       journal without ARMED means nothing was changed yet. A file or an index that no longer holds the bytes the
       decision was made on stops the run here;
    3. replace each file: new bytes into <dir>/.<name>.release-pins-txn.new (exclusive create, the mode of the
       original, fsync), then one rename over the original;
    4. create docs/release-notes/TAG.commit the same way (hard link from the temporary file: an existing path
       fails);
    5. `record-release` only: `git add -A` on the real index. The git process is recorded in the journal (child:
       pid and start time) before it runs git, and where the kernel can (Linux) it gets SIGTERM when this process
       dies. The tree of the index must then be the tree of the candidate index validated in the decision phase;
    6. write the marker FINISHED and rename the journal to release-pins-txn.done (the commit point), then remove
       it.
  Rollback. An exception, a failed git command, a tree other than the validated one, or SIGINT, SIGTERM, SIGHUP
    or SIGQUIT in steps 2 to 5 undoes the transaction before the process exits with 1. `recover` does the same
    from the journal a killed run left. A rollback first checks, and changes nothing unless all of this holds:
      - the journal is in every key and type one this tool writes, and every path in it is a managed file of
        this definition or a release commit record; ARMED names journal.json; every backup and every copy of new
        bytes has its recorded SHA-256; no path is, or lies below, a symbolic link;
      - every file to restore holds exactly its old or its new bytes, and the record its new bytes (or is not
        there): a file changed since is never overwritten or removed, the message names it;
      - HEAD is the commit it was; the index is the one of before, or one whose tree is the validated tree;
      - the recorded git process has ended, and no index.lock of another process exists (try again later).
    Then, holding <index>.lock as git does (created exclusively), it removes the temporary files, puts every
    replaced file back (a temporary file and one rename, with mode and modification time), removes the created
    record, and replaces the index the way git does: the old bytes, whole, become index.lock, and index.lock is
    renamed to the index (with the index's modification time, which git compares with the files' times). Then
    FINISHED, the rename to release-pins-txn.done, the removal. Every state on the way is one the checks accept
    again, so a rollback that is killed or fails (disk full) is finished by the next `recover`. HEAD, the index
    (byte for byte) and the bytes, modes and modification times of every file of the working tree are then as
    before. A journal without ARMED is removed only if nothing it lists was changed.
  Interruption (SIGKILL, power loss). The journal stays. While it exists (or release-pins-txn.done does), `check`,
    `rewrite` and `record-release` refuse and name `recover`. A file is at every moment the old or the new one,
    never truncated or partial. A refusal of `recover` (exit 1) changes nothing and keeps the journal. What
    `recover` refuses is left to a person: a journal that is damaged, a file edited since, a moved HEAD.
    release-pins-txn.done is removed by `recover` only if it holds the marker FINISHED.
  Index. A refusal only reads the real index. Success leaves in it what `git add -A` leaves after the writes
    (the record, the managed lines, and nothing else, or it would have been refused). A run that finds the index
    already holding exactly that writes nothing at all.
  Output and exit code. The exit code is 0 iff the transaction committed (or there was nothing to do). The
    result line goes to stdout, or to stderr if stdout cannot be written; a closed stdout does not change the
    exit code. A signal after the commit point is ignored: the run reports and exits 0.
  Not guaranteed:
    - isolation from other writers. Another process (an editor, a git command) changing the checkout or the index
      during a run can make the run fail and roll back. Two runs of this tool exclude each other (lock and
      journal), but only where flock exists; without flock, run `recover` only when no run is in progress, and a
      lock a killed rollback left on the index is not told from a live one's;
    - the git child without Linux: elsewhere a killed run can leave its `git add -A` running. `recover` then
      refuses while that process or its index.lock exists, and accepts the index it wrote afterwards. Where
      neither /proc nor `ps` gives a start time, a process that reuses the recorded pid blocks `recover` until
      it ends. A clean filter that git started is not signalled, only git is;
    - atomicity on a file system without atomic rename over an existing file, or durability where fsync does not
      reach the disk (the transaction is then still atomic against a killed process, not against power loss);
    - the inode: a replaced or restored file is a new file. Owner, ACLs, extended attributes and hard links of
      the original are not carried over; the permission bits are. After a rollback git therefore sees the
      restored files as stat-dirty (inode, ctime) until the index is refreshed (`git status`); their bytes are
      the old ones, and the index is left byte for byte rather than refreshed;
    - the object database after a rollback: blobs that step 5 wrote stay as unreachable objects (git gc removes
      them); nothing refers to them;
    - a failing rollback (disk full, an index.lock of another process): the journal is then kept, the working
      tree may hold new files, and `recover` finishes the job.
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
  tools/release_pins.py recover [REPO]     roll back the transaction of a leftover journal, after checking that
                                           the journal and the repository are what an interrupted run leaves;
                                           without a journal, nothing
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


def _git(repo, *args, ok=(0,), env=None, data=None, error=SystemExit):
    r = subprocess.run(["git", "-C", repo, *args], capture_output=True, env=env, input=data)
    if r.returncode not in ok:
        raise error(f"release-pins: git {' '.join(args)} failed: {r.stderr.decode(errors='replace').strip()}")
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
DONE = JOURNAL + ".done"                     # the journal of a finished transaction, for the moment of its removal
LOCK = JOURNAL + ".lock"                     # the flock file of a running transaction or recovery
NEW_SUFFIX = ".release-pins-txn.new"         # the temporary file of a replacement: <dir>/.<name><suffix>
OLD_SUFFIX = ".release-pins-txn.old"         # the temporary file of a restore
FAULT_ENV = "RELEASE_PINS_TEST_FAULT"        # test only, see _fault
RECORD = re.compile(r"docs/release-notes/" + TAG + r"\.commit")
FINISHED = ("committed", "rolled back", "never armed")     # the contents of the marker FINISHED
_SIGNALS = tuple(getattr(signal, n) for n in ("SIGINT", "SIGTERM", "SIGHUP", "SIGQUIT") if hasattr(signal, n))
_HEX64 = re.compile(r"[0-9a-f]{64}")
_OID = re.compile(r"[0-9a-f]{40}(?:[0-9a-f]{24})?")


class TransactionError(Exception):
    """The commit phase failed. rolled_back: every change was undone and the journal is gone; otherwise the
    journal is kept for `recover`."""

    def __init__(self, message, rolled_back):
        super().__init__(message)
        self.rolled_back = rolled_back


class Interrupted(Exception):
    """SIGINT, SIGTERM, SIGHUP or SIGQUIT. In the decision phase nothing was written; in the commit phase it
    starts the rollback."""


class _Abort(Exception):
    """A failure inside the commit phase or a rollback (a git command, a comparison, a journal that is not what
    this tool wrote, a state that is not one this tool left)."""


def _faults():
    return dict(s.partition(":")[::2] for s in os.environ.get(FAULT_ENV, "").split(",") if s)


def _fault(point):
    """TEST ONLY. Inert unless the environment variable RELEASE_PINS_TEST_FAULT is set, to `<point>:<action>`
    (several, separated by commas): at that step boundary of the commit phase or of a rollback the process raises
    an exception (`raise`), kills itself with SIGKILL (`kill`) or sends itself a signal (`term`, `int`, `hup`,
    `quit`). The point `pdeathsig` with the action `off` leaves out the parent-death signal of the git child.
    tools/test_release_pins.py uses it to test rollback and recovery; nothing else may set the variable."""
    action = _faults().get(point) if os.environ.get(FAULT_ENV) else None
    if not action:
        return
    if action == "kill":
        os.kill(os.getpid(), signal.SIGKILL)
    if action in ("term", "int", "hup", "quit"):
        signum = getattr(signal, "SIG" + action.upper())
        os.kill(os.getpid(), signum)
        if signal.getsignal(signum) == signal.SIG_IGN:
            return                            # after the commit point: the signal is ignored, and so is the hook
        for _ in range(500):
            time.sleep(0.01)
    raise RuntimeError(f"injected fault at {point}")


def _sha256(data):
    return hashlib.sha256(data).hexdigest()


def _file_bytes(path):
    with open(path, "rb") as fh:
        return fh.read()


def _lstat(path):
    """os.lstat, or None if nothing has that name. Every other error is raised: an I/O error is never read as
    'absent'."""
    try:
        return os.lstat(path)
    except FileNotFoundError:
        return None


def _regular_bytes(path):
    """(lstat result, bytes) of a regular file; (None, None) if nothing has that name; (lstat result, None) if it
    is something else."""
    st = _lstat(path)
    if st is None or not stat.S_ISREG(st.st_mode):
        return st, None
    return st, _file_bytes(path)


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


def _write_atomic(path, data):
    """path holds data, or is as it was: written as <path>.tmp, flushed, renamed."""
    if _lstat(path + ".tmp") is not None:
        os.unlink(path + ".tmp")
    _write_new(path + ".tmp", data)
    os.replace(path + ".tmp", path)
    _fsync_dir(os.path.dirname(path))


def _put(path, data, mode, temp, point=None, mtime_ns=None):
    """path holds data with mode (and, if given, that modification time), atomically: a reader sees the old file
    or the new one, never a part. A file already at temp must have been checked to be this tool's."""
    if _lstat(temp) is not None:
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


def _git_path(repo, name, error=SystemExit):
    out = _git(repo, "rev-parse", "--git-path", name, error=error)
    return os.path.join(os.path.abspath(repo), os.fsdecode(out).rstrip("\n"))


def journal_problem(repo):
    """None, or why nothing may run: the journal of an unfinished transaction, or the remains of a finished one,
    are in the git directory."""
    gitdir = _git_dir(repo)
    jdir, done = os.path.join(gitdir, JOURNAL), os.path.join(gitdir, DONE)
    if _lstat(jdir) is not None:
        return (f"a transaction journal exists ({jdir}): a record-release or rewrite was interrupted, or is "
                "running; run `tools/release_pins.py recover` first")
    if _lstat(done) is not None:
        return (f"{done} exists: the remains of a finished transaction, or something else of that name; run "
                "`tools/release_pins.py recover` first")
    return None


def unsafe_paths(repo, paths, temps=True):
    """Problems of the paths a transaction would replace or create: below the repository every directory on the
    way must be a real directory, the file a regular file (or absent), and (temps) the temporary names free."""
    bad = []
    for p in paths:
        parts, d, ok = p.split("/"), repo, True
        for i, part in enumerate(parts[:-1]):
            d = os.path.join(d, part)
            st = _lstat(d)
            if st is None or not stat.S_ISDIR(st.st_mode):
                bad.append(f"{p}: {'/'.join(parts[:i + 1])} is a symbolic link or not a directory; nothing is "
                           "written through it")
                ok = False
                break
        if not ok:
            continue
        full = os.path.join(repo, p)
        st = _lstat(full)
        if st is not None and not stat.S_ISREG(st.st_mode):
            bad.append(f"{p}: a symbolic link or not a regular file; it is not replaced")
        for suffix in (NEW_SUFFIX, OLD_SUFFIX) if temps else ():
            if _lstat(_temp(full, suffix)) is not None:
                bad.append(f"{p}: the temporary name {_temp(p, suffix)} is taken (remove that file)")
    return bad


class _Probe:
    """A private copy of the index and a private object directory (the repository's own as an alternate, named
    in the private directory's info/alternates): what git commands run with .env read and write there, and
    neither the index nor the object database of the repository changes. The copy keeps the modification time of
    the index: git trusts the cached size and time of an entry only if the entry is older than the index file, so
    a copy with a new time would hide a file that was changed, without a change of size, in the second the index
    was written (with core.checkStat=minimal nothing else tells them apart). error: what a failing git raises."""

    def __init__(self, repo, error=SystemExit):
        self.repo, self.error = repo, error
        with _masked():                       # a signal neither between making the directory and knowing of it
            self.dir = tempfile.mkdtemp(prefix="release-pins-probe-")
        try:
            real = _git_path(repo, "index", error)
            index = os.path.join(self.dir, "index")
            self.index_sha256 = None
            if _lstat(real) is not None:
                with open(real, "rb") as fh:
                    st = os.fstat(fh.fileno())
                    data = fh.read()
                self.index_sha256 = _sha256(data)
                with open(index, "wb") as fh:
                    fh.write(data)
                os.utime(index, ns=(st.st_atime_ns, st.st_mtime_ns))
            objects = os.path.join(self.dir, "objects")
            os.makedirs(os.path.join(objects, "info"))
            alternate = _git_path(repo, "objects", error)
            if "\n" in alternate:               # one path a line; an absolute path needs no quoting there
                raise error("release-pins: a line break in the path of the object directory")
            with open(os.path.join(objects, "info", "alternates"), "w", encoding="utf-8",
                      errors="surrogateescape") as fh:
                fh.write(alternate + "\n")
            self.env = dict(os.environ, GIT_INDEX_FILE=index, GIT_OBJECT_DIRECTORY=objects, GIT_OPTIONAL_LOCKS="0")
        except BaseException:
            self.close()
            raise

    def git(self, *args, ok=(0,), data=None):
        return _git(self.repo, *args, ok=ok, env=self.env, data=data, error=self.error)

    def tree(self):
        """The tree of the private index, or None if it cannot be written as one (unmerged entries)."""
        r = subprocess.run(["git", "-C", self.repo, "write-tree"], capture_output=True, env=self.env)
        return r.stdout.decode().strip() if r.returncode == 0 else None

    def close(self):
        with _masked():                       # ... nor in the middle of its removal
            shutil.rmtree(self.dir, ignore_errors=True)

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


# --- signals -------------------------------------------------------------------------------------------------
_sig = {"depth": 0, "old": {}}


def _on_signal(signum, _frame):
    _ignore_signals()                         # one interruption starts the rollback; a second one does not stop it
    raise Interrupted(signal.Signals(signum).name)


def _ignore_signals():
    if _sig["depth"] and threading.current_thread() is threading.main_thread():
        for s in _SIGNALS:
            signal.signal(s, signal.SIG_IGN)


class _signals:
    """While open (it nests), SIGINT, SIGTERM, SIGHUP and SIGQUIT raise Interrupted, once. keep: do not put the
    earlier handlers back at the end (the command line: after a commit or a rollback a late signal must not turn
    the exit code of a process that is about to report and exit)."""

    def __init__(self, keep=False):
        self.keep = keep

    def __enter__(self):
        _sig["depth"] += 1
        if _sig["depth"] == 1 and threading.current_thread() is threading.main_thread():
            for s in _SIGNALS:
                _sig["old"][s] = signal.signal(s, _on_signal)
        return self

    def __exit__(self, *exc):
        _sig["depth"] -= 1
        if _sig["depth"] == 0:
            old, _sig["old"] = _sig["old"], {}
            if not self.keep:
                for s, h in old.items():
                    signal.signal(s, h)


class _masked:
    """Signals are held back while open (where the platform can), and delivered at the end."""

    def __enter__(self):
        self.old = None
        if hasattr(signal, "pthread_sigmask") and threading.current_thread() is threading.main_thread():
            self.old = signal.pthread_sigmask(signal.SIG_BLOCK, _SIGNALS)

    def __exit__(self, *exc):
        if self.old is not None:
            signal.pthread_sigmask(signal.SIG_SETMASK, self.old)


# --- the lock, and the git child of the commit phase -----------------------------------------------------------
def _lock(gitdir):
    """A file descriptor holding the transaction lock of the git directory (released when the process ends,
    however it ends), None if another process holds it, or -1 where there is no flock. Raises _Abort if the lock
    cannot be taken for another reason."""
    if fcntl is None:
        return -1
    path = os.path.join(gitdir, LOCK)
    _lock.found = _lstat(path) is not None    # a killed run's lock file: a refusal leaves it as it found it
    while True:
        try:
            fd = os.open(path, os.O_RDWR | os.O_CREAT, 0o666)
        except OSError as e:
            raise _Abort(f"cannot open the transaction lock {path}: {e}") from None
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            os.close(fd)
            return None
        except OSError as e:
            os.close(fd)
            raise _Abort(f"cannot take the transaction lock {path} (flock: {e})") from None
        try:
            st = _lstat(path)
        except OSError:
            st = None
        if st is not None and st.st_ino == os.fstat(fd).st_ino:
            return fd
        os.close(fd)                          # the holder before us removed the file: lock the new one


def _unlock(gitdir, fd, keep=False):
    """Release the lock and remove its file (the lock is held until the descriptor is closed). keep: leave the
    file if it was there before this process took the lock."""
    if fd is None or fd < 0:
        return
    if not (keep and _lock.found):
        try:
            os.unlink(os.path.join(gitdir, LOCK))
        except OSError:
            pass
    os.close(fd)


def _proc_start(pid):
    """What identifies the process pid besides its number: its start time (/proc, else `ps`), or None if there is
    no such process, or "?" if it exists and nothing tells its start."""
    try:
        with open(f"/proc/{pid}/stat", "rb") as fh:
            fields = fh.read().rsplit(b")", 1)[1].split()
        return None if fields[0] == b"Z" else "proc:" + fields[19].decode("ascii")
    except (FileNotFoundError, ProcessLookupError, IndexError):
        if os.path.isdir("/proc/self"):
            return None
    try:
        r = subprocess.run(["ps", "-o", "lstart=", "-p", str(pid)], capture_output=True)
        if r.stdout.strip():
            return "ps:" + r.stdout.decode(errors="replace").strip()
        if r.returncode in (0, 1):
            return None
    except OSError:
        pass
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return None
    except OSError:
        pass
    return "?"


# The git child of the commit phase starts through this: where the kernel can (Linux, prctl PR_SET_PDEATHSIG) it
# gets SIGTERM when this process dies, and it runs git only after this process has recorded it in the journal.
_GATE = """import os, signal, sys
if sys.argv[2] == "1" and sys.platform.startswith("linux"):
    try:
        import ctypes
        ctypes.CDLL(None).prctl(1, int(signal.SIGTERM), 0, 0, 0)
    except Exception:
        pass
if os.getppid() != int(sys.argv[1]) or sys.stdin.buffer.read(1) != b"g":
    os._exit(125)
os.execvp(sys.argv[3], sys.argv[3:])
"""


def _git_txn(repo, jdir, *args):
    """A git command of the commit phase on the real index. Its process is recorded in the journal (child: pid
    and start time) before git runs. If the phase is interrupted while it runs, it gets SIGTERM (git then removes
    its index.lock) and is waited for."""
    pdeathsig = "0" if _faults().get("pdeathsig") == "off" else "1"
    p = subprocess.Popen([sys.executable, "-I", "-c", _GATE, str(os.getpid()), pdeathsig, "git", "-C", repo, *args],
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        child = {"pid": p.pid, "start": _proc_start(p.pid)}
        _write_atomic(os.path.join(jdir, "child"), (json.dumps(child, sort_keys=True) + "\n").encode("utf-8"))
        out, err = p.communicate(b"g")
    except BaseException:
        p.terminate()
        p.wait()
        raise
    if p.returncode != 0:
        raise _Abort(f"git {' '.join(args)} failed: {err.decode(errors='replace').strip()}")
    return out


# --- the journal ----------------------------------------------------------------------------------------------
def _valid_journal(text, managed=MANAGED):
    """The journal of journal.json's bytes if it is, in every key and type, one this tool writes for this
    definition; raises _Abort otherwise. Every path in it is a managed file or a release commit record."""
    def keys(d, *names):
        return type(d) is dict and sorted(d) == sorted(names)

    def number(x, top):
        return type(x) is int and 0 <= x <= top

    def hexa(x, rx):
        return type(x) is str and rx.fullmatch(x) is not None

    try:
        j = json.loads(text.decode("utf-8"))
    except (UnicodeDecodeError, ValueError, RecursionError):
        raise _Abort("journal.json is not JSON") from None
    ok = keys(j, "version", "command", "head", "index", "replace", "create") and j["version"] == 2 \
        and type(j["version"]) is int and j["command"] in ("record-release", "rewrite") \
        and (j["head"] is None or hexa(j["head"], _OID)) and type(j["replace"]) is list and type(j["create"]) is list
    if ok and j["index"] is not None:
        i = j["index"]
        ok = keys(i, "existed", "sha256", "mtime_ns", "tree") and type(i["existed"]) is bool and hexa(i["tree"], _OID) \
            and ((hexa(i["sha256"], _HEX64) and number(i["mtime_ns"], 2 ** 63)) if i["existed"]
                 else (i["sha256"] is None and i["mtime_ns"] is None))
    if ok:
        ok = all(keys(e, "path", "sha256", "mode", "mtime_ns", "new_sha256") and type(e["path"]) is str
                 and e["path"] in managed_files(managed) and hexa(e["sha256"], _HEX64)
                 and hexa(e["new_sha256"], _HEX64) and number(e["mode"], 0o7777) and number(e["mtime_ns"], 2 ** 63)
                 for e in j["replace"]) \
            and len({e["path"] for e in j["replace"]}) == len(j["replace"]) and len(j["create"]) <= 1 \
            and all(keys(e, "path", "new_sha256") and type(e["path"]) is str and RECORD.fullmatch(e["path"])
                    and hexa(e["new_sha256"], _HEX64) for e in j["create"])
    if ok:
        ok = (j["index"] is None and not j["create"]) if j["command"] == "rewrite" \
            else (j["index"] is not None and j["head"] is not None)
    if not ok:
        raise _Abort("journal.json is not a journal this tool writes (keys, types, or a path that is neither a "
                     "managed file nor a release commit record)")
    return j


def _write_journal(repo, jdir, command, replace, create, index, head, managed):
    """The journal of a transaction, in the directory jdir (which exists and is empty), flushed to disk:
    journal.json, then backup/ and new/, the marker ARMED last; journal.json and ARMED appear by rename, whole.
    replace: path -> (new bytes, the old bytes the decision was made on); create: path -> new bytes; index: None,
    or (the SHA-256 the decision saw, or None for no index file; the validated tree)."""
    journal = {"version": 2, "command": command, "head": head, "index": None, "replace": [], "create": []}
    index_data = None
    if index is not None:
        path = _git_path(repo, "index", _Abort)
        st, index_data = _regular_bytes(path)
        if st is not None and index_data is None:
            raise _Abort("the index is not a regular file")
        if (None if index_data is None else _sha256(index_data)) != index[0]:
            raise _Abort("the index changed while the release pins were being decided")
        if _lstat(path + ".lock") is not None:
            raise _Abort(f"{path}.lock appeared: a git command is running on this index")
        journal["index"] = {"existed": index_data is not None, "sha256": index[0], "tree": index[1],
                            "mtime_ns": st.st_mtime_ns if index_data is not None else None}
    for f, (new, old) in sorted(replace.items()):
        st, data = _regular_bytes(os.path.join(repo, f))
        if data is None or data != old:
            raise _Abort(f"{f} changed while the release pins were being decided")
        journal["replace"].append({"path": f, "sha256": _sha256(old), "mode": stat.S_IMODE(st.st_mode),
                                   "mtime_ns": st.st_mtime_ns, "new_sha256": _sha256(new)})
    for f, new in sorted(create.items()):
        if _lstat(os.path.join(repo, f)) is not None:
            raise _Abort(f"{f} appeared while the release pins were being decided")
        journal["create"].append({"path": f, "new_sha256": _sha256(new)})
    text = (json.dumps(journal, indent=1, sort_keys=True) + "\n").encode("utf-8")
    _valid_journal(text, managed)             # what is written is what recover accepts
    _write_atomic(os.path.join(jdir, "journal.json"), text)
    for sub in ("backup", "new"):
        os.mkdir(os.path.join(jdir, sub))
    if index_data is not None:
        _write_new(os.path.join(jdir, "backup", "index"), index_data)
    for k, (f, (new, old)) in enumerate(sorted(replace.items())):
        _write_new(os.path.join(jdir, "backup", str(k)), old)
        _write_new(os.path.join(jdir, "new", str(k)), new)
    for f, new in sorted(create.items()):
        _write_new(os.path.join(jdir, "new", "record"), new)
    _fsync_dir(os.path.join(jdir, "backup"))
    _fsync_dir(os.path.join(jdir, "new"))
    _fsync_dir(jdir)
    _fault("journal-unarmed")
    _write_new(os.path.join(jdir, "ARMED.tmp"), (_sha256(text) + "\n").encode("ascii"))
    _fault("armed-tmp")
    os.replace(os.path.join(jdir, "ARMED.tmp"), os.path.join(jdir, "ARMED"))
    _fsync_dir(jdir)
    _fsync_dir(os.path.dirname(jdir))


def _clear_done(done):
    """Remove the remains of a finished transaction, the marker FINISHED last; raises _Abort, removing nothing,
    if `done` is not a directory holding that marker."""
    st = _lstat(done)
    if st is None:
        return
    mst, marker = _regular_bytes(os.path.join(done, "FINISHED")) if stat.S_ISDIR(st.st_mode) else (None, None)
    if marker is None or marker.decode("ascii", "replace").strip() not in FINISHED:
        raise _Abort(f"{done} is not the remains of a finished transaction of this tool (no marker FINISHED); "
                     "nothing removed. Look at it, and remove it by hand if it is nothing you need")
    for base, dirs, files in os.walk(done, topdown=False):
        for name in files:
            if base != done or name != "FINISHED":
                os.unlink(os.path.join(base, name))
        for name in dirs:
            full = os.path.join(base, name)
            os.unlink(full) if os.path.islink(full) else os.rmdir(full)
    os.unlink(os.path.join(done, "FINISHED"))
    os.rmdir(done)


def _finish(jdir, how):
    """The end of a transaction: the marker FINISHED, then one rename of the journal (for a commit, that rename is
    the commit point), then the removal of the renamed directory. An error before the rename is raised; after it,
    nothing is (what is left is `recover`'s to remove)."""
    done = os.path.join(os.path.dirname(jdir), DONE)
    if _lstat(done) is not None:
        raise _Abort(f"{done} exists")
    _write_atomic(os.path.join(jdir, "FINISHED"), (how + "\n").encode("ascii"))
    os.rename(jdir, done)
    try:
        _fault("committed" if how == "committed" else "undone")
        _fsync_dir(os.path.dirname(jdir))
        _clear_done(done)
    except Exception:
        pass


def _journal_names(jdir, sub, allowed):
    """Problems unless the directory jdir/sub is a real directory holding only regular files named in allowed."""
    d = os.path.join(jdir, sub) if sub else jdir
    st = _lstat(d)
    if st is None or not stat.S_ISDIR(st.st_mode):
        return [f"{d} is not a directory"]
    bad = []
    for name in sorted(os.listdir(d)):
        st = _lstat(os.path.join(d, name))
        if name not in allowed or st is None or not (stat.S_ISDIR if allowed[name] == "dir" else stat.S_ISREG)(
                st.st_mode):
            bad.append(f"{os.path.join(d, name)} is not part of a journal of this tool")
    return bad


def _prefix_of(path, data):
    """Problems unless nothing has the name path, or it is a regular file holding a beginning of data (a
    temporary file of this tool, perhaps not written to its end)."""
    st, have = _regular_bytes(path)
    if st is None or (have is not None and data.startswith(have)):
        return []
    return [f"{path} is not a temporary file of this transaction; it is not removed"]


def _rollback(repo, jdir, trusted_index=None, managed=MANAGED):
    """Undo the transaction of the journal jdir and remove the journal; returns what was done. It first checks
    everything and raises _Abort, having changed nothing, unless the journal is one this tool wrote for this
    repository and every file, the index and HEAD are in a state the interrupted transaction can have left
    (trusted_index: the SHA-256 of an index this process itself left). Then it restores; it can be killed at any
    point and run again."""
    st = _lstat(jdir)
    if st is None:
        raise _Abort(f"{jdir} does not exist")
    if not stat.S_ISDIR(st.st_mode):
        raise _Abort(f"{jdir} is not a directory (a symbolic link or a file): not a journal of this tool; look at "
                     "it, and remove it by hand if it is nothing you need")
    bad = _journal_names(jdir, "", {"journal.json": "file", "journal.json.tmp": "file", "ARMED": "file",
                                    "ARMED.tmp": "file", "backup": "dir", "new": "dir", "child": "file",
                                    "child.tmp": "file", "index.lock.token": "file", "index.lock.token.tmp": "file",
                                    "index.restore": "file", "FINISHED": "file", "FINISHED.tmp": "file"})
    if bad:
        raise _Abort("; ".join(bad))
    armed_st, armed = _regular_bytes(os.path.join(jdir, "ARMED"))
    jst, text = _regular_bytes(os.path.join(jdir, "journal.json"))
    if text is None:
        if armed_st is not None or sorted(os.listdir(jdir)) not in ([], ["journal.json.tmp"]):
            raise _Abort(f"the journal {jdir} has no journal.json but other parts: it is damaged")
        _finish(jdir, "never armed")
        return "the journal was not armed, so nothing had been changed; journal removed"
    if armed_st is not None and (armed is None or armed.decode("ascii", "replace").strip() != _sha256(text)):
        raise _Abort(f"the armed journal {jdir} is damaged (ARMED does not name journal.json)")
    j = _valid_journal(text, managed)
    names = {str(k): "file" for k in range(len(j["replace"]))}
    bad = _journal_names(jdir, "backup", dict(names, index="file")) if _lstat(os.path.join(jdir, "backup")) else []
    bad += _journal_names(jdir, "new", dict(names, record="file")) if _lstat(os.path.join(jdir, "new")) else []
    paths = [e["path"] for e in j["replace"] + j["create"]]
    bad += unsafe_paths(repo, paths, temps=False)
    if bad:
        raise _Abort("; ".join(bad))
    index_path = _git_path(repo, "index", _Abort) if j["index"] else None
    index_st, index_now = _regular_bytes(index_path) if j["index"] else (None, None)
    if index_st is not None and index_now is None:
        raise _Abort("the index is not a regular file")

    if armed_st is None:
        # Not armed: the transaction had changed nothing. Believe that only if it is so.
        for e in j["replace"]:
            _, data = _regular_bytes(os.path.join(repo, e["path"]))
            if data is None or _sha256(data) != e["sha256"]:
                bad.append(f"{e['path']} does not hold the bytes it held before the transaction")
        for e in j["create"]:
            if _lstat(os.path.join(repo, e["path"])) is not None:
                bad.append(f"{e['path']} exists")
        if j["index"] and (None if index_now is None else _sha256(index_now)) != j["index"]["sha256"]:
            bad.append("the index is not the one of before the transaction")
        if _lstat(os.path.join(jdir, "child")) is not None:
            bad.append("a git command of the transaction was started")
        if bad:
            raise _Abort(f"the journal {jdir} is not armed (no ARMED), but the transaction has left traces: "
                         + "; ".join(bad) + ". The journal is damaged")
        _finish(jdir, "never armed")
        return "the journal was not armed, so nothing had been changed; journal removed"

    # Armed. Check everything first.
    backups, news, todo = {}, {}, []
    for k, e in enumerate(j["replace"]):
        for which, store, want in (("backup", backups, e["sha256"]), ("new", news, e["new_sha256"])):
            _, data = _regular_bytes(os.path.join(jdir, which, str(k)))
            if data is None or _sha256(data) != want:
                bad.append(f"{os.path.join(jdir, which, str(k))} is missing or does not have its recorded SHA-256")
            store[e["path"]] = data
    for e in j["create"]:
        _, data = _regular_bytes(os.path.join(jdir, "new", "record"))
        if data is None or _sha256(data) != e["new_sha256"]:
            bad.append(f"{os.path.join(jdir, 'new', 'record')} is missing or does not have its recorded SHA-256")
        news[e["path"]] = data
    if j["index"] and j["index"]["existed"]:
        _, backups["index"] = _regular_bytes(os.path.join(jdir, "backup", "index"))
        if backups["index"] is None or _sha256(backups["index"]) != j["index"]["sha256"]:
            bad.append(f"{os.path.join(jdir, 'backup', 'index')} is missing or does not have its recorded SHA-256")
    if bad:
        raise _Abort("; ".join(bad))
    for e in j["replace"]:
        full = os.path.join(repo, e["path"])
        _, data = _regular_bytes(full)
        have = None if data is None else _sha256(data)
        if have == e["new_sha256"] and have != e["sha256"]:
            todo.append(e)
        elif have != e["sha256"]:
            bad.append(f"{e['path']} holds neither the bytes of before the transaction nor the bytes the "
                       "transaction wrote (changed since, or missing); it is not overwritten")
        bad += _prefix_of(_temp(full, NEW_SUFFIX), news[e["path"]]) + _prefix_of(_temp(full, OLD_SUFFIX),
                                                                                  backups[e["path"]])
    for e in j["create"]:
        full = os.path.join(repo, e["path"])
        _, data = _regular_bytes(full)
        if _lstat(full) is not None and (data is None or _sha256(data) != e["new_sha256"]):
            bad.append(f"{e['path']} does not hold the bytes the transaction wrote (changed since); it is not "
                       "removed")
        bad += _prefix_of(_temp(full, NEW_SUFFIX), news[e["path"]])
    if j["head"] is not None:
        r = subprocess.run(["git", "-C", repo, "rev-parse", "--verify", "-q", "HEAD^{commit}"], capture_output=True)
        head = r.stdout.decode(errors="replace").strip()
        if r.returncode != 0 or head != j["head"]:
            bad.append(f"HEAD is {head or 'unreadable'}, and was {j['head']} when the transaction began: the "
                       "repository has moved on, and the state before the transaction is not restored over it")
    lock_ours = False
    if j["index"]:
        cst, child = _regular_bytes(os.path.join(jdir, "child"))
        if cst is not None:
            try:
                c = json.loads(child.decode("utf-8"))
                assert type(c) is dict and sorted(c) == ["pid", "start"] and type(c["pid"]) is int and c["pid"] > 1 \
                    and (c["start"] is None or type(c["start"]) is str)
            except (AttributeError, AssertionError, UnicodeDecodeError, ValueError):
                raise _Abort(f"{os.path.join(jdir, 'child')} is damaged") from None
            now = _proc_start(c["pid"])
            if now is not None and (now == c["start"] or "?" in (now, c["start"]) or c["start"] is None):
                bad.append(f"the git command of the interrupted run (process {c['pid']}) is still running; try "
                           "again when it has ended")
        lst, lock = _regular_bytes(index_path + ".lock")
        _, token = _regular_bytes(os.path.join(jdir, "index.lock.token"))
        if lst is not None:
            lock_ours = lock is not None and ((token is not None and lock == token) or (
                j["index"]["existed"] and _sha256(lock) == j["index"]["sha256"]))
            if not lock_ours:
                bad.append(f"{index_path}.lock exists: a git command is running on this index (or one died and "
                           "left its lock; git itself says how to deal with that); try again when it is gone")
        have = None if index_now is None else _sha256(index_now)
        if have != j["index"]["sha256"] and not (have is not None and have == trusted_index):
            with _Probe(repo, _Abort) as probe:
                tree = probe.tree() if index_now is not None else None
            if tree != j["index"]["tree"]:
                bad.append("the index is neither the one of before the transaction nor the one the transaction "
                           f"staged (its tree is {tree}, not {j['index']['tree']}): changed since; it is not "
                           "overwritten")
    if bad:
        raise _Abort("; ".join(bad))

    # Restore. From here on every state is one the checks above accept again.
    if j["index"]:
        if not lock_ours:
            if _lstat(os.path.join(jdir, "index.lock.token")) is None:
                _write_atomic(os.path.join(jdir, "index.lock.token"),
                              f"release-pins-txn rollback {os.urandom(16).hex()}\n".encode("ascii"))
            try:
                os.link(os.path.join(jdir, "index.lock.token"), index_path + ".lock")    # git's lock, exclusive
            except FileExistsError:
                raise _Abort(f"{index_path}.lock appeared: a git command is running on this index; try again "
                             "when it is gone") from None
        _fault("index-locked")
    restored = removed = 0
    for e in j["replace"] + j["create"]:
        for suffix in (NEW_SUFFIX, OLD_SUFFIX):
            if _lstat(_temp(os.path.join(repo, e["path"]), suffix)) is not None:
                os.unlink(_temp(os.path.join(repo, e["path"]), suffix))
    for k, e in enumerate(j["replace"], 1):
        if e in todo:
            full = os.path.join(repo, e["path"])
            _put(full, backups[e["path"]], e["mode"], _temp(full, OLD_SUFFIX), mtime_ns=e["mtime_ns"])
            restored += 1
        _fault(f"restored-{k}")
    for e in j["create"]:
        full = os.path.join(repo, e["path"])
        if _lstat(full) is not None:
            os.unlink(full)
            _fsync_dir(os.path.dirname(full))
            removed += 1
    index = ""
    if j["index"]:
        have = None if index_now is None else _sha256(index_now)
        if have == j["index"]["sha256"]:
            os.unlink(index_path + ".lock")
        elif not j["index"]["existed"]:
            os.unlink(index_path)
            os.unlink(index_path + ".lock")
            index = "; index removed (there was none)"
        else:
            # git's protocol: the whole new index becomes index.lock (by rename, over our own lock), then the index
            tmp = os.path.join(jdir, "index.restore")
            if _lstat(tmp) is not None:
                os.unlink(tmp)
            _write_new(tmp, backups["index"], stat.S_IMODE(index_st.st_mode))
            os.utime(tmp, ns=(j["index"]["mtime_ns"], j["index"]["mtime_ns"]))
            os.replace(tmp, index_path + ".lock")
            _fault("index-lock-full")
            os.replace(index_path + ".lock", index_path)
            _fsync_dir(os.path.dirname(index_path))
            index = "; index restored"
        _fault("index-restored")
    _finish(jdir, "rolled back")
    return f"{restored} file(s) restored, {removed} created file(s) removed{index}; journal removed"


def _commit(repo, command, replace, create, index=None, head=None, managed=MANAGED):
    """The commit phase: journal, replacements, creations and, with index (see _write_journal), `git add -A` on
    the real index, whose tree must then be the validated one. Raises ValueError before anything is written if
    another transaction is open or the lock cannot be taken; raises TransactionError after a failure, an
    exception or a signal: rolled back, or (rolled_back False) with the journal kept."""
    gitdir = _git_dir(repo)
    jdir = os.path.join(gitdir, JOURNAL)
    try:
        lock = _lock(gitdir)
    except _Abort as e:
        raise ValueError(str(e)) from None
    if lock is None:
        raise ValueError("another release-pins transaction is running in this repository")
    state = {"owned": False, "trusted": None}
    try:
        with _signals():
            try:
                with _masked():               # no signal between the creation of the journal and knowing of it
                    problem = journal_problem(repo)
                    if problem is None:
                        os.mkdir(jdir)
                        state["owned"] = True
                if problem:
                    raise ValueError(problem)
                _write_journal(repo, jdir, command, replace, create, index, head, managed)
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
                    _git_txn(repo, jdir, "add", "-A")
                    _, staged = _regular_bytes(_git_path(repo, "index", _Abort))
                    state["trusted"] = None if staged is None else _sha256(staged)
                    _fault("added")
                    with _Probe(repo, _Abort) as probe:        # the tree of the index as it is now, read-only
                        tree = probe.tree()
                    if tree != index[1]:
                        raise _Abort(f"the index tree after `git add -A` is {tree}, not the validated {index[1]}")
                _fault("verified")
                _ignore_signals()
                _finish(jdir, "committed")                     # the commit point: the rename inside
            except BaseException as e:
                if not state["owned"]:
                    raise
                _ignore_signals()
                cause = f"{type(e).__name__.lstrip('_')}: {e}"
                try:
                    done = _rollback(repo, jdir, state["trusted"], managed)
                except BaseException as e2:
                    raise TransactionError(f"{cause}; THE ROLLBACK DID NOT FINISH ({type(e2).__name__.lstrip('_')}: "
                                           f"{e2}); the journal {jdir} is kept: run `tools/release_pins.py "
                                           "recover`", False) from None
                raise TransactionError(f"{cause}; rolled back ({done})", True) from None
    finally:
        _unlock(gitdir, lock)


def recover(repo, managed=MANAGED):
    """Roll back the transaction of a leftover journal, or remove the remains of a finished one; returns (exit
    code, message). A refusal changes nothing."""
    try:
        gitdir = _git_dir(repo)
        jdir, done = os.path.join(gitdir, JOURNAL), os.path.join(gitdir, DONE)
        if _lstat(jdir) is None and _lstat(done) is None:
            return 0, "no journal: nothing to recover"      # and nothing written, not even the lock file
        lock = _lock(gitdir)
    except (_Abort, OSError) as e:
        return 1, f"recovery not started: {e}"
    if lock is None:
        return 1, "a release-pins transaction is running in this repository; nothing recovered"
    refused = True
    try:
        with _signals():
            message = ""
            if _lstat(done) is not None:
                _clear_done(done)
                message = "the remains of a finished transaction removed"
            if _lstat(jdir) is not None:
                message = _rollback(repo, jdir, None, managed)
            refused = False
            return 0, message or "no journal: nothing to recover"
    except Interrupted as e:
        return 1, f"recovery interrupted by {e}; run it again"
    except (_Abort, SystemExit) as e:
        return 1, f"recovery refused, nothing changed, the journal is kept: {e}"
    except Exception as e:      # an I/O error in the middle: every state on the way is one recover accepts again
        return 1, f"recovery did not finish ({type(e).__name__}: {e}); the journal is kept, run it again"
    finally:
        _unlock(gitdir, lock, keep=refused)


def check(repo, managed=MANAGED):
    problem = journal_problem(repo)
    if problem:
        return [problem]
    texts, tracked, scan = repo_state(repo, managed)
    return check_tree(texts, tracked, managed, scan)


def rewrite(repo, tag, managed=MANAGED):
    """Set the managed lines to tag, as one transaction (no index). Raises ValueError, having written nothing, if
    it refuses; Interrupted if a signal came before anything was written; TransactionError if the writing failed
    (rolled back, or the journal kept)."""
    with _signals():
        problem = journal_problem(repo)
        if problem:
            raise ValueError(problem)
        texts, _, scan = repo_state(repo, managed)
        new, changes = rewrite_texts(texts, tag, managed)
        bad = unsafe_paths(repo, managed_files(managed))
        if bad:
            raise ValueError("\n".join(bad))
        if new:
            _commit(repo, "rewrite", {f: (text.encode("utf-8"), scan[f]) for f, text in new.items()}, {},
                    managed=managed)
        return changes


def _index_scope(probe):
    """(problems, before, after) of the candidate index against HEAD: for every path whose mode or object differs,
    its bytes in HEAD and in the index (None: not there, or not a regular file), for staged_scope; and the
    problems that are not about bytes: an entry that is not a regular file (a symbolic link, an embedded
    repository staged as a gitlink), a changed mode, an unmerged entry. A git command that fails is an error,
    never 'not there'."""
    head, cand, bad = {}, {}, []
    for rec in probe.git("ls-tree", "-r", "-z", "HEAD").split(b"\0"):
        if rec:
            meta, path = rec.split(b"\t", 1)
            mode, _kind, oid = meta.decode().split()
            head[os.fsdecode(path)] = (mode, oid)
    for rec in probe.git("ls-files", "-s", "-z").split(b"\0"):
        if rec:
            meta, path = rec.split(b"\t", 1)
            mode, oid, stage = meta.decode().split()
            if stage != "0":
                bad.append(f"{os.fsdecode(path)}: unmerged in the index")
            cand[os.fsdecode(path)] = (mode, oid)
    before, after = {}, {}
    for p in sorted(set(head) | set(cand)):
        h, c = head.get(p), cand.get(p)
        if h == c:
            continue
        for side in (h, c):
            if side and side[0] not in ("100644", "100755"):
                bad.append(f"{p}: an entry of mode {side[0]} (a symbolic link or an embedded repository), not a "
                           "regular file")
        if h and c and h[0] != c[0]:
            bad.append(f"{p}: its mode changed ({h[0]} -> {c[0]})")
        before[p] = probe.git("cat-file", "blob", h[1]) if h and h[0] in ("100644", "100755") else None
        after[p] = probe.git("cat-file", "blob", c[1]) if c and c[0] in ("100644", "100755") else None
    return bad, before, after


def record_release(repo, tag, sha, managed=MANAGED):
    """The post-release pins job; returns problems (empty: the index holds exactly the intended change). With
    problems nothing was written: not the working tree, not the index, not the object database. Raises
    Interrupted if a signal came before anything was written, TransactionError if the commit phase failed (rolled
    back, or the journal kept)."""
    with _signals():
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
        with _Probe(repo) as probe:
            texts, _, scan = repo_state(repo, managed, probe.env)
            try:
                new, _ = rewrite_texts(texts, tag, managed)
            except ValueError as e:
                return str(e).split("\n")
            bad = unsafe_paths(repo, managed_files(managed) + [record])
            # what `git add -A` would silently not stage (the earlier tool exited 0 and left such a file unstaged)
            for rec in probe.git("ls-files", "-v", "-z", "--", *managed_files(managed)).split(b"\0"):
                if rec and (rec[:1].islower() or rec[:1] in (b"S", b"s")):
                    bad.append(f"{os.fsdecode(rec[2:])}: its index entry has the assume-unchanged or skip-worktree "
                               "bit, so `git add -A` would not stage it (git update-index --no-assume-unchanged "
                               "--no-skip-worktree)")
            r = subprocess.run(["git", "-C", repo, "add", "-n", "--", *managed_files(managed)], capture_output=True,
                               env=probe.env)
            if r.returncode != 0:             # a dry run: git names the paths outside a sparse-checkout definition
                lines = r.stderr.decode(errors="replace").split("\n")
                outside = [f for f in managed_files(managed) if f in lines]
                bad += [f"{f}: outside the sparse-checkout definition, so `git add -A` would not stage it"
                        for f in outside] or [f"`git add` would not stage the managed files: {' '.join(lines)}"]
            r = subprocess.run(["git", "-C", repo, "check-ignore", "-q", "--", record], capture_output=True,
                               env=probe.env)
            if r.returncode == 0:
                bad.append(f"{record}: ignored by a gitignore rule, so `git add -A` would not stage it")
            elif r.returncode != 1:
                raise SystemExit(f"release-pins: git check-ignore failed: {r.stderr.decode(errors='replace').strip()}")
            if _lstat(_git_path(repo, "index") + ".lock") is not None:
                bad.append(f"{_git_path(repo, 'index')}.lock exists: a git command is running on this index (or "
                           "one died and left its lock); nothing is written while it is there")
            if bad:
                return bad
            head = probe.git("rev-parse", "--verify", "HEAD^{commit}").decode().strip()
            replace = {f: (text.encode("utf-8"), scan[f]) for f, text in new.items()}
            create = {} if old is not None else {record: (sha + "\n").encode("ascii")}
            candidate = {f: new_old[0] for f, new_old in replace.items()}
            candidate.update(create)
            tree_now = probe.tree()           # the tree of the index as it is (None: e.g. unmerged entries)
            # the candidate index: what `git add -A` stages now, then the bytes the commit phase would write
            probe.git("add", "-A")
            for f, data in sorted(candidate.items()):
                blob = probe.git("hash-object", "-w", "--path", f, "--stdin", data=data).decode().strip()
                entry = probe.git("ls-files", "-s", "-z", "--", f)
                mode = entry.split(b" ", 1)[0].decode() if entry else "100644"
                probe.git("update-index", "--add", "--cacheinfo", f"{mode},{blob},{f}")
            tracked = set(os.fsdecode(p) for p in probe.git("ls-files", "-z").split(b"\0")) - {""}
            after = {p: candidate[p] if p in candidate else scan[p] if p in scan else _read_bytes(repo, p)
                     for p in sorted(tracked)}
            texts = {f: (_text(after.get(f)) if f in tracked else None) for f in managed_files(managed)}
            bad = check_tree(texts, tracked, managed, after)
            scope, before, staged = _index_scope(probe)
            bad += scope + staged_scope(before, staged, tag, sha, managed)
            if bad:
                return bad
            want = probe.git("write-tree").decode().strip()
            if not candidate and tree_now == want:
                return []        # the index already holds exactly this: nothing to write
            index = (probe.index_sha256, want)
        # the probe is gone before the commit phase: a killed run leaves the journal and no temporary directory
        try:
            _commit(repo, "record-release", replace, create, index, head, managed)
        except ValueError as e:
            return str(e).split("\n")
        return []


def _say(text):
    """One line of output that never raises: to stdout, or to stderr if stdout cannot be written (closed)."""
    for stream in (sys.stdout, sys.stderr):
        try:
            if stream is not None:
                print(text, file=stream)
                stream.flush()
                return
        except (OSError, ValueError):
            continue


def main(argv):
    if argv[:1] == ["files"] and len(argv) == 1:
        _say("\n".join(managed_files()))
        return 0
    if argv[:1] == ["check"] and len(argv) <= 2:
        repo = argv[1] if len(argv) == 2 else "."
        problem = journal_problem(repo)
        if problem:
            _say(f"release-pins: {problem}")
            _say("release-pins: FAIL (1 problem(s); nothing checked)")
            return 1
        texts, tracked, scan = repo_state(repo)
        bad = check_tree(texts, tracked, MANAGED, scan)
        for b in bad:
            _say(f"release-pins: {b}")
        n = sum(len(pins_in(d)) for d in scan.values() if d is not None)
        _say(f"release-pins: {'PASS' if not bad else 'FAIL'} ({len(bad)} problem(s); {len(MANAGED)} managed lines, "
             f"latest recorded release {latest_release(tracked)}, {n} pins in {len(scan)} tracked files)")
        return 0 if not bad else 1
    if argv[:1] == ["rewrite"] and len(argv) in (2, 3):
        repo = argv[2] if len(argv) == 3 else "."
        with _signals(keep=True):
            try:
                changes = rewrite(repo, argv[1])
            except ValueError as e:
                for line in str(e).split("\n"):
                    _say(f"release-pins: rewrite refused: {line}")
                return 1
            except Interrupted as e:
                _say(f"release-pins: rewrite interrupted by {e} before anything was written")
                return 1
            except TransactionError as e:
                _say(f"release-pins: rewrite failed while writing: {e}")
                return 1
            _ignore_signals()
            for f, n, old, new in changes:
                _say(f"release-pins: {f}:{n}: {old!r} -> {new!r}")
            _say(f"release-pins: rewrite to {argv[1]}: {len(changes)} line(s) changed"
                 + ("" if changes else " (nothing to change)"))
            return 0
    if argv[:1] == ["record-release"] and len(argv) in (3, 4):
        repo = argv[3] if len(argv) == 4 else "."
        with _signals(keep=True):
            try:
                bad = record_release(repo, argv[1], argv[2])
            except Interrupted as e:
                _say(f"release-pins: record-release interrupted by {e} before anything was written")
                return 1
            except TransactionError as e:
                _say(f"release-pins: record-release failed while writing: {e}")
                return 1
            _ignore_signals()
            for b in bad:
                _say(f"release-pins: record-release refused: {b}")
            if not bad:
                _say(f"release-pins: record-release {argv[1]}: staged docs/release-notes/{argv[1]}.commit and the "
                     "managed lines, nothing else")
            return 0 if not bad else 1
    if argv[:1] == ["recover"] and len(argv) <= 2:
        rc, message = recover(argv[1] if len(argv) == 2 else ".")
        _say(f"release-pins: recover: {message}")
        return rc
    print(__doc__.split("Usage:")[1].split("Exit:")[0].rstrip(), file=sys.stderr)
    return 2


if __name__ == "__main__":
    try:
        code = main(sys.argv[1:])
    except OSError as e:
        _say(f"release-pins: {type(e).__name__}: {e}")
        code = 1
    try:
        sys.stdout.flush()
    except (OSError, ValueError, AttributeError):   # stdout is closed: the exit code still says what happened
        try:
            os.dup2(os.open(os.devnull, os.O_WRONLY), 1)
        except OSError:
            pass
    sys.exit(code)
