#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Acceptance evidence: generate and check `oscint-acceptance/1` manifests against the repository's git objects
(design docs/design/2026-11-29-acceptance-provenance.md, option B; the owner has not decided it, so nothing here
changes a checker, the statement list or a trust rule). Python 3.11+, standard library only; run with `python3 -I`.

  check --repo DIR --candidate REV (--manifest-path REPO_PATH | --manifest-file FILE) [--stamp-tool PATH]
      REPO_PATH is read as the committed blob at the candidate commit, never from the work tree; FILE is a local
      candidate manifest, for review before it is committed. Exit 0 with the last line `ACCEPTANCE-CHECK PASS (<n>
      entries)` only if every check below was completed and passed for every entry; otherwise exit 1 with one line
      `acceptance: FAIL: ...` per failure and the last line `ACCEPTANCE-CHECK FAIL (<k> failure(s))`. A check that
      could not be completed is a failure: there is no partial pass.
  generate --repo DIR --subject SHA --mapping TSV --output FILE
      Writes the manifest for SUBJECT from a mapping file: one row per statement, four tab-separated columns label,
      replay_commit, record_path, reviews (`review_path@stamp_dir`, joined by `;`); empty lines and lines starting
      with `#` are ignored. name, commitment and proved_by come from stamps/statements.json at SUBJECT, every hash
      from git objects at SUBJECT. It refuses an existing output, writes atomically (temporary file in the same
      directory, fsync, then a no-clobber hard link to the output name, a rename only where links are unsupported)
      and runs only read-only git commands. It joins and hashes; it does not verify: run `check` on its output.
  --self-test
      Builds synthetic git repositories in a temporary directory (git init, commits made by the test, no network)
      and runs the positive controls and every planted negative control, one line each; exit 0 only if every
      positive passes and every negative is rejected for its intended reason (the failure message is asserted).

Exit status: 0 pass, 1 a check failed (for generate: nothing was written), 2 usage error.

Manifest `oscint-acceptance/1`: a JSON object with exactly the keys format, subject_commit (40 lower-case hex),
registry_sha256 (64 lower-case hex: SHA-256 of the raw bytes of stamps/statements.json) and entries, a list of 1 to
4096 objects with exactly label, name, commitment (64 hex), proved_by, replay_commit (40 hex), record_path (under
docs/replay/), record_sha256, log_sha256 (64 hex each) and reviews, a list of 1 to 32 objects with exactly path (under
review/), sha256 (64 hex) and stamp (stamps/<directory>). Parsing is strict: UTF-8 without byte-order mark, at most
8 MiB (read with a bound of 8 MiB + 1), no duplicate key in any object at any depth (after unescaping, so `"a"` and
`"\\u0061"` are one key), no NaN or Infinity, nesting depth at most 32, every string a sequence of Unicode scalar values
(no lone surrogate), exact JSON types, unique labels, unique review paths within an entry; paths are repo-relative,
ASCII, components of [A-Za-z0-9._+-] only, with no `..`, `.` or empty component, no leading `/`, no backslash, no NUL
or line break and no `file:`. The generator writes json.dumps(sort_keys=True, indent=2, ensure_ascii=False) + "\\n"
with entries sorted by label (reviews in mapping order); the checker does not depend on order or layout.

Checks of `check`, each from git objects, never the work tree. Git runs from an argv list (no shell), with a timeout
and a bound on its output, without inherited GIT_* variables, with replace refs disabled (--no-replace-objects,
GIT_NO_REPLACE_OBJECTS) and literal pathspecs. A blob's size is read with `cat-file -s` before the blob. A file must be
a tree entry of mode 100644: a symbolic link (120000), a submodule (160000), an executable (100755) or a tree where a
file is expected fails.
  a. --repo is the top level of a git work tree with SHA-1 objects; the repository is not shallow
     (`rev-parse --is-shallow-repository` is `false`), has no grafts file and no promisor pack (a partial clone would
     fetch missing objects from the network). The candidate resolves to a commit (a 40-hex candidate to itself);
     subject_commit and every replay_commit resolve with `rev-parse --verify <sha>^{commit}` to exactly the 40-hex
     given.
  b. subject_commit is an ancestor of (or equal to) the candidate; each replay_commit is an ancestor of the subject
     (`merge-base --is-ancestor`: exit 1 is reported as "not an ancestor", any other non-zero exit as a git error).
  c. The raw bytes of stamps/statements.json are identical at the subject and at the candidate, and their SHA-256 is
     registry_sha256.
  d. The statement list at the subject (format `oscint-statements 1`, unique labels) has a row with the entry's label
     whose name, commitment and proved_by equal the entry's, proved_by non-empty (an unproved statement is never
     accepted); the row with that label at replay_commit is identical in name, commitment, proved_by, file,
     file_sha256, stamp and stamp_commit.
  e. Source equivalence. Every path of `git diff --no-renames --ignore-submodules=none --no-relative --no-ext-diff
     --name-only -z <replay_commit> <subject>` must be in this allowlist of paths that are not inputs of the replay:
       docs/ (any)       records, design notes, status prose: read by docs-check, which verify-all does not run
       review/ (any)     review answers: read by no stage
       README.md, CHANGELOG.md, llms.txt, CITATION.cff, codemeta.json, .zenodo.json
                         prose and release metadata: read by docs-check and release-preflight only
       python/, rust/    the two certificate checkers, separate packages: verify-all runs `cargo test` in tools/ only
     Any other changed path fails as "replay input changed after the replay", by name: Lean sources, the Lake files,
     toolchain pins, tools/, the Makefile, comparator configurations, stamps/ (statement list, pins, stamp
     directories), Challenge/, examples/, numerics/, .github/, everything not listed. Rename detection is off, so a
     source moved into docs/ is still named. This is conservative: it accepts no change it cannot show to be outside
     the replay. Basis (sources at c9a7bda, the replay commit of batch PRP): `make verify-all` runs
     tools/replay_preflight.py and tools/target/release/verify_all, whose nine steps are make targets that read
     verify-toolchain: toolchain.sha256, lean-toolchain; tools-test: `cargo test` of the tools/ crate (no
     dependencies; one test reads tools/oscint_check.py); guard: OscInt/, Blueprint/, OscInt.lean,
     StatementTypes.lean, comparator*.json; lean: `lake build` of OscInt and Blueprint, Axioms.lean,
     StatementTypes.lean, MathlibNames.lean, GammaFree.lean; lean-replay: the build and build/audited.txt; commit:
     build/commit, stamps/pins.txt, stamp manifests, OscInt/Statements/; comparator: comparator*.json, stamps/pins.txt,
     stamp manifests, Challenge, build/; stamp-verify: stamps/ and the stamped commits' objects; statements-check:
     stamps/, StatementTypes.lean, lake-manifest.json, lean-toolchain, OscInt/Statements/. No source under
     tools/src, no recipe of the Makefile's verify-all chain and no Lean source names a path of the allowlist; the
     lakefile's `readmeFile = "README.md"` is package metadata (Reservoir), not an input of `lake build`. Re-derive
     the allowlist whenever the replay changes.
  f. Record, adapter `session18-verify-all` (any other header form fails as "unknown record format"): the blob at the
     subject has SHA-256 record_sha256; the lines `# ---- log of the run ----` and `# ---- watcher log ----` each
     occur exactly once as whole lines, in this order; the log segment is the bytes strictly between them, hashed
     with no normalisation: its SHA-256 is log_sha256 and the digest the header states on its line `# SHA-256 of the
     log as written by the run (the lines below the marker): <hex>`. The header is comment lines; lines 1-4 are the
     two SPDX lines, `#` and `# make verify-all on <40-hex> ...`; it names `make verify-all on` exactly once, with
     the replay_commit, says `exit code 0` and no other exit code, says `clean tree` and nothing `dirty` or `not
     clean`. In the log segment only (a phrase in the header or the watcher log never counts), as whole lines: it
     ends with verify_all's summary block (an empty line, `== verify-all`, `PASS        <stage>` (the status padded
     to 11 columns, `{:<11} {stage}` in verify_all.rs) for verify-toolchain, tools-test, guard, lean, lean-replay,
     commit, comparator, stamp-verify and statements-check in this order, `RESULT PASS` last); each of these nine
     lines, `== verify-all` and `RESULT PASS` occurs exactly once; no other `RESULT` line, no `verify-all: FAIL` line
     and no stage summary line with FAIL, INCOMPLETE or SKIPPED; exactly one line `TYPE-OK <proved_by> : <name>`;
     exactly one line beginning `commit: <name> `, and it is `commit: <name> matches its stamp <stamp>` with the
     registry's stamp; of the comparator configurations at replay_commit (top-level comparator*.json, as `challenge
     check-all` lists them) exactly one has proved_by in theorem_names; stamps/pins.txt at replay_commit has exactly
     one line `challenge:<file> <stamp>`; and the only log line about that file is `comparator: <file> accepted
     against <stamp>`.
  g. Reviews: each path is a 100644 blob at the subject with SHA-256 sha256; the stamp directory is a tree at the
     subject whose entries are all regular files, with a manifest.txt in the exact format `stamp create` writes
     (stamp.rs, parse_manifest) whose `commit <sha>` resolves exactly and is an ancestor of the subject, and which
     lists `<sha256>  <path>` for the review with the review's SHA-256; the review's bytes at that commit equal those
     at the subject. Timestamp tokens: the stamp tool given by --stamp-tool (the binary of tools/src/bin/stamp.rs)
     runs `stamp verify ROOT DIR` once per stamp directory on a temporary ROOT holding that directory and
     stamps/roots/ as committed at the subject, and a git directory that borrows the repository's objects
     (alternates) with HEAD at the subject; it must exit 0 and report the manifest's commit, `<tsa>: Verification:
     OK` for freetsa, digicert and sectigo, and both OpenTimestamps proof files. Without --stamp-tool this check
     FAILS ("stamp tokens not verified"); it never passes silently.

What this tool does not do. It checks joins and hashes. It does not run Lean, a kernel or the replay, and does not
establish that a replay really happened: a log's hash is integrity, not authenticity (who wrote the record, on which
machine, from which run, is outside it); of the header's prose it reads only the phrases named above. It does not
read the reviews' content or judge whether their dispositions close all findings (a human mapping decision). The
OpenTimestamps proofs are checked by the stamp tool only for committing to the manifest digest, not for their Bitcoin
attestations. It does not compare the candidate's sources with the subject's (only the statement list's bytes): an
acceptance holds for the subject. It trusts the git and the stamp tool it runs, and a manifest pinned by hash is only
as good as the source of the hash.
"""

import argparse
import collections
import contextlib
import errno
import hashlib
import io
import json
import math
import os
import re
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import unicodedata

FORMAT = "oscint-acceptance/1"
REGISTRY_FORMAT = "oscint-statements 1"
REGISTRY_PATH = "stamps/statements.json"
PINS_PATH = "stamps/pins.txt"
ROOTS_PATH = "stamps/roots"
ADAPTER = "session18-verify-all"
MANIFEST_CAP = 8 << 20
REGISTRY_CAP = 8 << 20
MAPPING_CAP = 1 << 20
CONFIG_CAP = 1 << 20
BLOB_CAP = 64 << 20
DIFF_CAP = 64 << 20
TOOL_OUTPUT_CAP = 16 << 20
MAX_DEPTH = 32
MAX_ENTRIES = 4096
MAX_REVIEWS = 32
MAX_PATH = 1024
GIT_TIMEOUT = 300
STAMP_TIMEOUT = 1800
STAGES = ("verify-toolchain", "tools-test", "guard", "lean", "lean-replay", "commit", "comparator", "stamp-verify",
          "statements-check")
ALLOW_PREFIXES = ("docs/", "review/", "python/", "rust/")
ALLOW_FILES = frozenset({"README.md", "CHANGELOG.md", "llms.txt", "CITATION.cff", "codemeta.json", ".zenodo.json"})
TSA_LABELS = ("freetsa", "digicert", "sectigo")
OTS_LABELS = ("a.pool", "b.pool")
LOG_MARKER = b"# ---- log of the run ----"
WATCH_MARKER = b"# ---- watcher log ----"
LOG_HASH_PREFIX = "# SHA-256 of the log as written by the run (the lines below the marker): "
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")
COMPONENT = re.compile(r"[A-Za-z0-9._+-]+")
REV_SYNTAX = re.compile(r"[A-Za-z0-9._/~^@{}-]{1,256}")
TOP_KEYS = frozenset({"format", "subject_commit", "registry_sha256", "entries"})
ENTRY_KEYS = frozenset({"label", "name", "commitment", "proved_by", "replay_commit", "record_path", "record_sha256",
                        "log_sha256", "reviews"})
REVIEW_KEYS = frozenset({"path", "sha256", "stamp"})
REG_FIELDS = ("name", "label", "proved_by", "file", "file_sha256", "commitment", "stamp", "stamp_commit")
SAME_AT_REPLAY = ("name", "commitment", "proved_by", "file", "file_sha256", "stamp", "stamp_commit")
MODE_WORDS = {"120000": "a symbolic link (mode 120000)", "160000": "a submodule (mode 160000)",
              "040000": "a directory (a tree where a file is expected)",
              "100755": "an executable file (mode 100755)"}


class Fail(Exception):
    """An evidence check failed or could not be completed (exit 1)."""


class Usage(Exception):
    """A command-line error (exit 2)."""


def sha256(b):
    return hashlib.sha256(b).hexdigest()


def show(b, limit=200):
    """A byte string as printable text for a message."""
    s = b.decode("utf-8", "replace") if isinstance(b, bytes) else b
    return repr(s if len(s) <= limit else s[:limit] + "...")


# ---------------------------------------------------------------- processes and git

def tool_env():
    """The environment of every child: no inherited GIT_* variable (GIT_DIR, GIT_OBJECT_DIRECTORY, GIT_INDEX_FILE,
    ... would redirect git), replace refs off, literal pathspecs, no prompt, no optional locks, no lazy fetch."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_NO_REPLACE_OBJECTS="1", GIT_LITERAL_PATHSPECS="1", GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0",
               GIT_NO_LAZY_FETCH="1", LC_ALL="C")
    return env


def run_bounded(argv, *, env, label, cwd=None, timeout=GIT_TIMEOUT, cap=1 << 20):
    """Runs argv (a list, never a shell) with stdin closed. Returns (exit code, stdout bytes, stderr text). Fails if
    the program cannot start, runs longer than `timeout` seconds or writes more than `cap` bytes to stdout (it is
    killed, with its process group, in both cases)."""
    with tempfile.TemporaryFile() as errf:
        try:
            p = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                 stderr=errf, start_new_session=True)
        except OSError as e:
            raise Fail(f"cannot run {label}: {e.strerror or e}")
        expired = threading.Event()

        def stop():
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass

        def on_timeout():
            expired.set()
            stop()

        timer = threading.Timer(timeout, on_timeout)
        timer.daemon = True
        timer.start()
        chunks, size, over = [], 0, False
        try:
            while True:
                b = p.stdout.read1(1 << 16)
                if not b:
                    break
                size += len(b)
                if size > cap:
                    over = True
                    stop()
                    break
                chunks.append(b)
        except BaseException:
            stop()
            raise
        finally:
            p.stdout.close()
            p.wait()
            timer.cancel()
        errf.seek(0)
        err = errf.read(1 << 14).decode("utf-8", "replace").strip()
    if expired.is_set():
        raise Fail(f"{label} did not finish within {timeout} s")
    if over:
        raise Fail(f"{label} wrote more than {cap} bytes")
    return p.returncode, b"".join(chunks), err


class Git:
    """Read-only git commands on one repository."""

    def __init__(self, repo):
        self.repo = repo
        self.env = tool_env()

    def run(self, *args, cap=1 << 20, timeout=GIT_TIMEOUT):
        argv = ["git", "--no-pager", "--no-replace-objects", "-c", "core.fsmonitor=false", "-C", self.repo, *args]
        return run_bounded(argv, env=self.env, label=f"git {args[0]}", timeout=timeout, cap=cap)

    def ok(self, *args, what, cap=1 << 20):
        code, out, err = self.run(*args, cap=cap)
        if code != 0:
            tail = err.splitlines()[-1] if err else "no message"
            raise Fail(f"{what}: git {args[0]} failed (exit {code}): {tail}")
        return out


def open_repo(path):
    if not os.path.isdir(path):
        raise Usage(f"--repo {path}: not a directory")
    g = Git(os.path.abspath(path))
    code, out, err = g.run("rev-parse", "--show-toplevel")
    if code != 0:
        raise Usage(f"--repo {path}: not a git work tree ({err.splitlines()[-1] if err else f'exit {code}'})")
    top = out.decode("utf-8", "surrogateescape").rstrip("\n")
    if os.path.realpath(top) != os.path.realpath(path):
        raise Usage(f"--repo {path}: not the top level of its work tree ({top})")
    return g


def repo_sanity(g):
    """Check (a), repository part. Returns the absolute path of the object directory."""
    fmt = g.ok("rev-parse", "--show-object-format", what="(a) object format").strip()
    if fmt != b"sha1":
        raise Fail(f"(a) the repository uses object format {show(fmt)}; manifests name SHA-1 commits")
    sh = g.ok("rev-parse", "--is-shallow-repository", what="(a) shallow test").strip()
    if sh == b"true":
        raise Fail("(a) the repository is shallow: its history is incomplete, so ancestry cannot be decided "
                   "(`git fetch --unshallow`)")
    if sh != b"false":
        raise Fail(f"(a) unexpected answer {show(sh)} of `git rev-parse --is-shallow-repository`")
    paths = g.ok("rev-parse", "--path-format=absolute", "--git-path", "info/grafts", "--git-path", "objects",
                 what="(a) git paths").decode("utf-8", "surrogateescape").splitlines()
    if len(paths) != 2:
        raise Fail(f"(a) unexpected output of `git rev-parse --git-path`: {paths!r}")
    grafts, objects = paths
    if os.path.lexists(grafts):
        raise Fail(f"(a) {grafts} exists: grafts rewrite ancestry, so no ancestor test can be trusted")
    try:
        packs = os.listdir(os.path.join(objects, "pack"))
    except FileNotFoundError:
        packs = []
    except OSError as e:
        raise Fail(f"(a) cannot list {objects}/pack: {e.strerror}")
    if any(n.endswith(".promisor") for n in packs):
        raise Fail("(a) the repository is a partial clone (promisor pack): a missing object would be fetched from "
                   "the network")
    return objects


def resolve(g, rev, what):
    code, out, err = g.run("rev-parse", "--verify", "--quiet", "--end-of-options", rev + "^{commit}")
    if code == 0:
        s = out.decode("ascii", "replace").strip()
        if HEX40.fullmatch(s):
            return s
        raise Fail(f"{what} {rev}: unexpected output of rev-parse {show(s)}")
    if code == 1:
        raise Fail(f"{what} {rev} does not resolve to a commit in this repository")
    raise Fail(f"{what} {rev}: git error while resolving it (rev-parse exit {code}): {err}")


def resolve_exact(g, sha, what):
    if type(sha) is not str or not HEX40.fullmatch(sha):
        raise Fail(f"{what} {sha!r} is not a full commit SHA of 40 lower-case hex characters")
    got = resolve(g, sha, what)
    if got != sha:
        raise Fail(f"{what} {sha} resolves to the commit {got}, not to itself")
    return sha


def is_ancestor(g, a, b):
    """True if commit a is an ancestor of (or equal to) commit b, False if it is not (merge-base exit 1); any other
    exit status is a git error, raised as such."""
    code, _, err = g.run("merge-base", "--is-ancestor", a, b)
    if code == 0:
        return True
    if code == 1:
        return False
    raise Fail(f"git error while testing whether {a} is an ancestor of {b} (merge-base exit {code}): "
               f"{err.splitlines()[-1] if err else 'no message'}")


TreeEntry = collections.namedtuple("TreeEntry", "mode type oid name")


def parse_ls_tree(out, what):
    ents = []
    for rec in out.split(b"\0"):
        if not rec:
            continue
        meta, tab, name = rec.partition(b"\t")
        parts = meta.split(b" ")
        if not tab or len(parts) != 3:
            raise Fail(f"{what}: unexpected output of git ls-tree {show(rec)}")
        ents.append(TreeEntry(parts[0].decode("ascii", "replace"), parts[1].decode("ascii", "replace"),
                              parts[2].decode("ascii", "replace"), name))
    return ents


def tree_entry(g, commit, path):
    out = g.ok("ls-tree", "--full-tree", "-z", commit, "--", path, what=f"listing {path} at {commit[:12]}")
    exact = [e for e in parse_ls_tree(out, path) if e.name == path.encode()]
    if len(exact) > 1:
        raise Fail(f"{path} is listed {len(exact)} times at {commit[:12]}")
    return exact[0] if exact else None


def describe_mode(e):
    return MODE_WORDS.get(e.mode, f"of mode {e.mode} ({e.type})")


def read_oid(g, oid, what, cap):
    s = g.ok("cat-file", "-s", oid, what=f"size of {what}").strip()
    if not s.isdigit():
        raise Fail(f"{what}: unexpected size {show(s)} from git cat-file -s")
    n = int(s)
    if n > cap:
        raise Fail(f"{what} has {n} bytes, more than the limit of {cap}")
    data = g.ok("cat-file", "blob", oid, what=f"reading {what}", cap=n)
    if len(data) != n:
        raise Fail(f"{what}: read {len(data)} bytes, git cat-file -s said {n}")
    return data


def read_blob(g, commit, path, what, cap=BLOB_CAP):
    """The bytes of the regular file (mode 100644) PATH at COMMIT."""
    e = tree_entry(g, commit, path)
    if e is None:
        raise Fail(f"{what} {path} does not exist at {commit[:12]}")
    if e.mode != "100644" or e.type != "blob":
        raise Fail(f"{what} {path} at {commit[:12]} is {describe_mode(e)}; a regular file (mode 100644) is required")
    return read_oid(g, e.oid, f"{what} {path}", cap)


def read_tree(g, commit, path, what):
    """The entries of the directory PATH at COMMIT (one level)."""
    e = tree_entry(g, commit, path)
    if e is None:
        raise Fail(f"{what} {path} does not exist at {commit[:12]}")
    if e.mode != "040000" or e.type != "tree":
        raise Fail(f"{what} {path} at {commit[:12]} is {describe_mode(e)}, not a directory")
    return parse_ls_tree(g.ok("ls-tree", "-z", e.oid, what=f"listing {path} at {commit[:12]}"), path)


def read_local(path, cap, what):
    """At most cap bytes of a local regular file; a symbolic link, a FIFO or any other kind of file is refused
    (opened with O_NOFOLLOW and O_NONBLOCK, so a FIFO cannot block the reader)."""
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | getattr(os, "O_CLOEXEC", 0)
    try:
        fd = os.open(path, flags)
    except OSError as e:
        if e.errno == errno.ELOOP:
            raise Fail(f"{what} {path} is a symbolic link; a regular file is required")
        raise Fail(f"cannot open {what} {path}: {e.strerror}")
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise Fail(f"{what} {path} is not a regular file")
        chunks, size = [], 0
        while size <= cap:
            b = os.read(fd, min(1 << 20, cap + 1 - size))
            if not b:
                break
            chunks.append(b)
            size += len(b)
    finally:
        os.close(fd)
    if size > cap:
        raise Fail(f"{what} {path} has more than {cap} bytes")
    return b"".join(chunks)


# ---------------------------------------------------------------- strict JSON and the manifest schema

def strict_json(data, what, cap):
    if len(data) > cap:
        raise Fail(f"{what} has more than {cap} bytes")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as e:
        raise Fail(f"{what} is not valid UTF-8 (byte {e.start}: {e.reason})")
    if text.startswith("﻿"):
        raise Fail(f"{what} starts with a byte-order mark")

    def pairs(items):
        d = {}
        for k, v in items:
            if k in d:
                raise Fail(f"{what}: duplicate key {k!r} in one object")
            d[k] = v
        return d

    def constant(name):
        raise Fail(f"{what}: {name} is not allowed (JSON has no NaN or Infinity)")

    try:
        obj = json.loads(text, object_pairs_hook=pairs, parse_constant=constant)
    except Fail:
        raise
    except RecursionError:
        raise Fail(f"{what}: nesting depth exceeds {MAX_DEPTH}")
    except ValueError as e:
        raise Fail(f"{what} is not valid JSON: {e}")

    def scalar_text(s):
        try:
            s.encode("utf-8")
        except UnicodeEncodeError:
            raise Fail(f"{what}: a string contains a lone surrogate, not a Unicode scalar value: {s!r}")

    stack = [(obj, 1)]
    while stack:
        v, depth = stack.pop()
        if isinstance(v, (dict, list)):
            if depth > MAX_DEPTH:
                raise Fail(f"{what}: nesting depth exceeds {MAX_DEPTH}")
            if isinstance(v, dict):
                for k, x in v.items():
                    scalar_text(k)
                    stack.append((x, depth + 1))
            else:
                stack.extend((x, depth + 1) for x in v)
        elif isinstance(v, str):
            scalar_text(v)
        elif isinstance(v, float) and not math.isfinite(v):
            raise Fail(f"{what}: a number overflows to infinity")
    return obj


TYPE_NAMES = {dict: "object", list: "list", str: "string", int: "integer", float: "number", bool: "boolean",
              type(None): "null"}


def want(v, typ, where):
    if type(v) is not typ:
        raise Fail(f"{where} must be a JSON {TYPE_NAMES[typ]}, not a JSON {TYPE_NAMES.get(type(v), type(v).__name__)}")
    return v


def keys_exact(obj, keys, where):
    want(obj, dict, where)
    unknown, missing = sorted(set(obj) - keys), sorted(keys - set(obj))
    if unknown:
        raise Fail(f"{where}: unknown key(s) {unknown}")
    if missing:
        raise Fail(f"{where}: missing key(s) {missing}")


def want_hex(v, n, where):
    want(v, str, where)
    if not (HEX40 if n == 40 else HEX64).fullmatch(v):
        raise Fail(f"{where} must be {n} lower-case hex characters, not {v!r}")
    return v


def want_text(v, where, limit=1024):
    """A label or a Lean name: 1 to `limit` characters, no control, format, separator or unassigned character (so
    no whitespace and no tab)."""
    want(v, str, where)
    if not 1 <= len(v) <= limit:
        raise Fail(f"{where} must have 1 to {limit} characters")
    bad = [c for c in v if unicodedata.category(c)[0] in "CZ"]
    if bad:
        raise Fail(f"{where} contains the character U+{ord(bad[0]):04X} (whitespace or control)")
    return v


def want_path(v, where, top=None):
    want(v, str, where)
    if not v:
        raise Fail(f"{where} is empty")
    if "\x00" in v or "\n" in v or "\r" in v:
        raise Fail(f"{where} contains NUL or a line break")
    if "file:" in v.lower():
        raise Fail(f"{where} is a file: URL ({v!r}); a repo-relative path is required")
    if not v.isascii():
        raise Fail(f"{where} is not ASCII ({v!r})")
    if v.startswith("/"):
        raise Fail(f"{where} has a leading '/' (absolute path {v!r}); a repo-relative path is required")
    if "\\" in v:
        raise Fail(f"{where} contains a backslash ({v!r})")
    if len(v) > MAX_PATH:
        raise Fail(f"{where} is longer than {MAX_PATH} characters")
    parts = v.split("/")
    if ".." in parts:
        raise Fail(f"{where} contains '..' (path traversal: {v!r})")
    if any(c in ("", ".") for c in parts):
        raise Fail(f"{where} has an empty or '.' component ({v!r}); a normalised path is required")
    bad = [c for c in parts if not COMPONENT.fullmatch(c)]
    if bad:
        raise Fail(f"{where}: component {bad[0]!r} has a character outside [A-Za-z0-9._+-]")
    if top is not None and not (v.startswith(top + "/") and len(parts) > len(top.split("/"))):
        raise Fail(f"{where} must be under {top}/ ({v!r})")
    return v


def want_stamp(v, where):
    want_path(v, where, "stamps")
    if len(v.split("/")) != 2 or v.split("/")[1] in ("roots", "pins.txt", "statements.json"):
        raise Fail(f"{where} must name a stamp directory stamps/<name> directly under stamps/ (not roots/, pins.txt "
                   f"or statements.json): {v!r}")
    return v


def parse_manifest(data, what="the manifest"):
    obj = strict_json(data, what, MANIFEST_CAP)
    if type(obj) is not dict:
        raise Fail(f"{what}: the top level must be a JSON object")
    keys_exact(obj, TOP_KEYS, what)
    if want(obj["format"], str, f"{what}: format") != FORMAT:
        raise Fail(f"{what}: format {obj['format']!r}; this tool reads only {FORMAT!r} (no other version, older or "
                   "newer, is accepted)")
    want_hex(obj["subject_commit"], 40, f"{what}: subject_commit")
    want_hex(obj["registry_sha256"], 64, f"{what}: registry_sha256")
    ents = want(obj["entries"], list, f"{what}: entries")
    if not 1 <= len(ents) <= MAX_ENTRIES:
        raise Fail(f"{what}: entries must hold at least one entry and at most {MAX_ENTRIES}, not {len(ents)}")
    labels = set()
    for i, e in enumerate(ents):
        where = f"{what}: entries[{i}]"
        keys_exact(e, ENTRY_KEYS, where)
        want_text(e["label"], f"{where}.label", 128)
        if e["label"] in labels:
            raise Fail(f"{what}: duplicate label {e['label']!r}")
        labels.add(e["label"])
        where = f"{what}: entry {e['label']}"
        want_text(e["name"], f"{where}: name")
        want_text(e["proved_by"], f"{where}: proved_by")
        want_hex(e["commitment"], 64, f"{where}: commitment")
        want_hex(e["replay_commit"], 40, f"{where}: replay_commit")
        want_path(e["record_path"], f"{where}: record_path", "docs/replay")
        want_hex(e["record_sha256"], 64, f"{where}: record_sha256")
        want_hex(e["log_sha256"], 64, f"{where}: log_sha256")
        revs = want(e["reviews"], list, f"{where}: reviews")
        if not 1 <= len(revs) <= MAX_REVIEWS:
            raise Fail(f"{where}: reviews must hold 1 to {MAX_REVIEWS} reviews, not {len(revs)}")
        paths = set()
        for j, r in enumerate(revs):
            rw = f"{where}: reviews[{j}]"
            keys_exact(r, REVIEW_KEYS, rw)
            want_path(r["path"], f"{rw}.path", "review")
            want_hex(r["sha256"], 64, f"{rw}.sha256")
            want_stamp(r["stamp"], f"{rw}.stamp")
            if r["path"] in paths:
                raise Fail(f"{where}: review {r['path']} is listed twice")
            paths.add(r["path"])
    return obj


def serialise(manifest):
    return (json.dumps(manifest, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode("utf-8")


# ---------------------------------------------------------------- statement list, stamp manifests, mapping

def parse_registry(data, where):
    obj = strict_json(data, where, REGISTRY_CAP)
    if type(obj) is not dict:
        raise Fail(f"{where}: the top level is not a JSON object")
    if obj.get("format") != REGISTRY_FORMAT:
        raise Fail(f"{where}: format {obj.get('format')!r}; expected {REGISTRY_FORMAT!r}")
    st = obj.get("statements")
    if type(st) is not list:
        raise Fail(f"{where}: statements is not a list")
    rows = {}
    for i, s in enumerate(st):
        if type(s) is not dict or type(s.get("label")) is not str:
            raise Fail(f"{where}: statements[{i}] is not an object with a string label")
        if s["label"] in rows:
            raise Fail(f"{where}: the label {s['label']!r} occurs twice")
        rows[s["label"]] = s
    return rows


def registry_row(rows, label, where):
    s = rows.get(label)
    if s is None:
        raise Fail(f"{where} has no row with label {label!r}")
    for k in REG_FIELDS:
        if k not in s:
            raise Fail(f"{where}: the row {label} has no field {k}")
        if type(s[k]) is not str and not (k == "proved_by" and s[k] is None):
            raise Fail(f"{where}: the row {label} has a field {k} that is not a string")
    return s


def parse_stamp_manifest(data, where):
    """The format `stamp create` writes (stamp.rs, parse_manifest): `OSCINT-MANIFEST 1`, `commit <40 hex>`, one or
    more `<64 hex>  <path>`, one or more `commitment <text>`, zero or more `challenge-export <64 hex>  <name>`, in
    this order, no duplicate path; stricter than stamp.rs in two points: no carriage return, final newline required.
    Returns (commit, {path: sha256})."""
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise Fail(f"{where} is not UTF-8")
    if "\r" in text or not text.endswith("\n"):
        raise Fail(f"{where} has a carriage return or no final newline")
    lines = text[:-1].split("\n")
    if lines[0] != "OSCINT-MANIFEST 1":
        raise Fail(f"{where} does not start with the line `OSCINT-MANIFEST 1`")
    if len(lines) < 2 or not lines[1].startswith("commit ") or not HEX40.fullmatch(lines[1][7:]):
        raise Fail(f"{where}: line 2 is not `commit <40 lower-case hex>`")
    section, files, commitments = 0, {}, 0
    for n, line in enumerate(lines[2:], 3):
        if line.startswith("commitment "):
            if section > 1 or not line[11:].strip():
                raise Fail(f"{where}: line {n} is malformed: {show(line)}")
            section, commitments = 1, commitments + 1
        elif line.startswith("challenge-export "):
            h, sep, name = line[17:].partition("  ")
            if section < 1 or not sep or not HEX64.fullmatch(h) or not name:
                raise Fail(f"{where}: line {n} is malformed: {show(line)}")
            section = 2
        else:
            h, sep, path = line.partition("  ")
            if section != 0 or not sep or not HEX64.fullmatch(h) or not path:
                raise Fail(f"{where}: line {n} is malformed: {show(line)}")
            if path in files:
                raise Fail(f"{where} lists {path} twice")
            files[path] = h
    if not files or not commitments:
        raise Fail(f"{where} lists no file hash or no commitment line")
    return lines[1][7:], files


MapRow = collections.namedtuple("MapRow", "label replay_commit record_path reviews")


def parse_mapping(data, where):
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as e:
        raise Fail(f"{where} is not valid UTF-8 (byte {e.start})")
    if "\r" in text:
        raise Fail(f"{where} contains a carriage return")
    rows, labels = [], set()
    for n, line in enumerate(text.split("\n"), 1):
        if not line or line.startswith("#"):
            continue
        f = line.split("\t")
        if len(f) != 4:
            raise Fail(f"{where}: line {n} has {len(f)} tab-separated field(s); 4 are required (label, replay_commit, "
                       "record_path, reviews)")
        label, rc, rec, revs = f
        want_text(label, f"{where}: line {n}: label", 128)
        if label in labels:
            raise Fail(f"{where}: the label {label!r} occurs twice")
        labels.add(label)
        want_hex(rc, 40, f"{where}: line {n}: replay_commit")
        want_path(rec, f"{where}: line {n}: record_path", "docs/replay")
        items = revs.split(";")
        if not 1 <= len(items) <= MAX_REVIEWS:
            raise Fail(f"{where}: line {n}: 1 to {MAX_REVIEWS} reviews are required, not {len(items)}")
        reviews = []
        for it in items:
            p, at, s = it.partition("@")
            if not at or "@" in s:
                raise Fail(f"{where}: line {n}: the review {it!r} is not review_path@stamp_dir")
            want_path(p, f"{where}: line {n}: review path", "review")
            want_stamp(s, f"{where}: line {n}: review stamp")
            if p in [q for q, _ in reviews]:
                raise Fail(f"{where}: line {n}: the review {p} is listed twice")
            reviews.append((p, s))
        rows.append(MapRow(label, rc, rec, reviews))
    if not rows:
        raise Fail(f"{where} has no rows")
    return rows


# ---------------------------------------------------------------- the replay record (adapter session18-verify-all)

Record = collections.namedtuple("Record", "sha256 log_sha256 stated replay header lines")


def parse_record(raw, where):
    """Splits a record of the known format into its parts. Fails on anything that is not that format."""
    lines = raw.split(b"\n")
    n_log, n_watch = lines.count(LOG_MARKER), lines.count(WATCH_MARKER)
    if n_log != 1 or n_watch != 1:
        raise Fail(f"{where}: each marker line must occur exactly once as a whole line; `{LOG_MARKER.decode()}` "
                   f"occurs {n_log} time(s), `{WATCH_MARKER.decode()}` {n_watch} time(s)")
    i, j = lines.index(LOG_MARKER), lines.index(WATCH_MARKER)
    if j < i:
        raise Fail(f"{where}: the watcher marker precedes the log marker")
    start = sum(len(x) + 1 for x in lines[:i + 1])
    end = sum(len(x) + 1 for x in lines[:j])
    log = raw[start:end]
    unknown = (f"{where}: unknown record format (the only known adapter is {ADAPTER}: comment header whose lines 1-4 "
               "are two SPDX lines, `#` and `# make verify-all on <40-hex> ...`, with one line `" +
               LOG_HASH_PREFIX + "<64 hex>`)")
    try:
        head = [x.decode("utf-8") for x in lines[:i]]
    except UnicodeDecodeError:
        raise Fail(unknown + ": the header is not UTF-8")
    m = re.fullmatch(r"# make verify-all on ([0-9a-f]{40})(?: .*)?", head[3]) if len(head) > 4 else None
    # REUSE-IgnoreStart
    if (m is None or not head[0].startswith("# SPDX-FileCopyrightText: ")
            or not head[1].startswith("# SPDX-License-Identifier: ") or head[2] != "#"
            or any(not (x == "#" or x.startswith("# ")) for x in head)):
        raise Fail(unknown)
    # REUSE-IgnoreEnd
    joined = " ".join(x[2:] for x in head if x != "#")
    if joined.count("make verify-all on ") != 1:
        raise Fail(unknown + f": the header names `make verify-all on` {joined.count('make verify-all on ')} times")
    stated = [x[len(LOG_HASH_PREFIX):] for x in head if x.startswith(LOG_HASH_PREFIX)]
    if len(stated) != 1 or not HEX64.fullmatch(stated[0]):
        raise Fail(unknown + ": no single well-formed line stating the log's SHA-256")
    loglines = log.split(b"\n")
    if log.endswith(b"\n"):
        loglines.pop()
    return Record(sha256(raw), sha256(log), stated[0], m.group(1), joined, loglines)


def header_problems(rec):
    probs = []
    codes = re.findall(r"\bexit (?:code|status) (-?\d+)", rec.header)
    if not re.search(r"\bexit code 0\b", rec.header):
        probs.append("the header does not say `exit code 0`")
    other = sorted({c for c in codes if int(c) != 0})
    if other:
        probs.append(f"the header names the exit code(s) {other}, not only 0")
    if "clean tree" not in rec.header:
        probs.append("the header does not say `clean tree`")
    if re.search(r"\b(?:dirty|not clean)\b", rec.header, re.I):
        probs.append("the header speaks of a dirty or not clean tree")
    return probs


def summary_problems(lines):
    """verify_all's own verdict, from whole lines of the log segment."""
    exact = {s: f"{'PASS':<11} {s}".encode() for s in STAGES}
    stage = re.compile(rb"(PASS|FAIL|SKIPPED|INCOMPLETE)\s+(" + b"|".join(re.escape(s.encode()) for s in STAGES) +
                       rb")\s*")
    probs = []
    for x in lines:
        m = stage.fullmatch(x)
        if m and m.group(1) != b"PASS":
            probs.append(f"stage summary line {show(x)}: {m.group(1).decode()}")
        elif m and x != exact[m.group(2).decode()]:
            probs.append(f"stage summary line {show(x)} is not in the exact form {show(exact[m.group(2).decode()])}")
        elif x.startswith(b"verify-all: FAIL"):
            probs.append(f"verify_all reported {show(x)}")
    for s in STAGES:
        n = lines.count(exact[s])
        if n != 1:
            probs.append(f"stage {s}: {n} line(s) {show(exact[s])} in the log segment; exactly 1 is required")
    for x in lines:
        if x.startswith(b"RESULT") and x != b"RESULT PASS":
            probs.append(f"a RESULT line other than `RESULT PASS`: {show(x)}")
    n = lines.count(b"RESULT PASS")
    if n != 1:
        probs.append(f"{n} line(s) `RESULT PASS` in the log segment; exactly 1 is required")
    heads = [x for x in lines if x.startswith(b"== verify-all")]
    if heads != [b"== verify-all"]:
        probs.append(f"summary heading(s) {[h.decode('utf-8', 'replace') for h in heads]}; exactly one "
                     "`== verify-all` (a full run, not --only) is required")
    block = [b"", b"== verify-all"] + [exact[s] for s in STAGES] + [b"RESULT PASS"]
    if lines[-len(block):] != block:
        probs.append("the log segment does not end with verify_all's summary block (an empty line, `== verify-all`, "
                     "the nine PASS lines in stage order, `RESULT PASS` last)")
    return probs


def about(lines, *prefixes):
    return [x for x in lines if any(x.startswith(p.encode()) for p in prefixes)]


# ---------------------------------------------------------------- check

class Checker:
    def __init__(self, g, stamp_tool):
        self.g, self.stamp_tool = g, stamp_tool
        self.fails, self.done = [], set()
        self.cache, self.token_report = {}, {}

    def fail(self, msg):
        self.fails.append(msg)

    @staticmethod
    def ok(msg):
        print(f"acceptance: ok: {msg}")

    def cached(self, key, fn):
        """fn() once per key; a Fail is cached and raised again."""
        if key not in self.cache:
            try:
                self.cache[key] = (True, fn())
            except Fail as e:
                self.cache[key] = (False, e)
        good, v = self.cache[key]
        if not good:
            raise v
        return v

    def registry_at(self, commit):
        return self.cached(("registry", commit), lambda: parse_registry(
            read_blob(self.g, commit, REGISTRY_PATH, "the statement list", REGISTRY_CAP),
            f"the statement list at {commit[:12]}"))

    def record(self, path):
        return self.cached(("record", path), lambda: parse_record(
            read_blob(self.g, self.subject, path, "the record"), path))

    def configs(self, rc):
        def load():
            res = []
            for e in parse_ls_tree(self.g.ok("ls-tree", "--full-tree", "-z", rc, what=f"listing {rc[:12]}"), rc):
                lossy = e.name.decode("utf-8", "replace")
                if not (lossy.startswith("comparator") and lossy.endswith(".json")):
                    continue
                try:
                    n = e.name.decode("utf-8")
                except UnicodeDecodeError:
                    raise Fail(f"a comparator configuration name at replay_commit {rc[:12]} is not UTF-8: {lossy!r}")
                if e.mode != "100644" or e.type != "blob":
                    raise Fail(f"the comparator configuration {n} at replay_commit {rc[:12]} is {describe_mode(e)}; "
                               "a regular file (mode 100644) is required")
                cfg = strict_json(read_oid(self.g, e.oid, n, CONFIG_CAP), f"{n} at replay_commit {rc[:12]}",
                                  CONFIG_CAP)
                names = cfg.get("theorem_names") if type(cfg) is dict else None
                if type(names) is not list or any(type(x) is not str for x in names):
                    raise Fail(f"{n} at replay_commit {rc[:12]}: theorem_names is not a list of strings")
                res.append((n, names))
            if not res:
                raise Fail(f"no comparator*.json configuration at replay_commit {rc[:12]}")
            return res
        return self.cached(("configs", rc), load)

    def challenge_pin(self, rc, cfg):
        text = self.cached(("pins", rc), lambda: read_blob(self.g, rc, PINS_PATH, "the pin file"))
        try:
            text = text.decode("utf-8")
        except UnicodeDecodeError:
            raise Fail(f"{PINS_PATH} at replay_commit {rc[:12]} is not UTF-8")
        key = f"challenge:{cfg}"
        vals = [x.split(" ", 1)[1].strip() for x in text.split("\n")
                if not x.startswith("#") and " " in x and x.split(" ", 1)[0] == key]
        if len(vals) != 1:
            raise Fail(f"{PINS_PATH} at replay_commit {rc[:12]} has {len(vals)} line(s) `{key} <stamp>`; exactly 1 "
                       "is required")
        return vals[0]

    def stamp(self, sd):
        """Structural check of a stamp directory at the subject: (commit, {path: sha256})."""
        def load():
            ents = read_tree(self.g, self.subject, sd, "the stamp directory")
            for e in ents:
                if e.mode != "100644" or e.type != "blob":
                    raise Fail(f"{sd}/{e.name.decode('utf-8', 'replace')} at the subject is {describe_mode(e)}; stamp "
                               "files must be regular files")
            man = [e for e in ents if e.name == b"manifest.txt"]
            if not man:
                raise Fail(f"the stamp directory {sd} has no manifest.txt")
            commit, files = parse_stamp_manifest(read_oid(self.g, man[0].oid, f"{sd}/manifest.txt", BLOB_CAP),
                                                 f"{sd}/manifest.txt")
            resolve_exact(self.g, commit, f"the commit of {sd}/manifest.txt")
            if not is_ancestor(self.g, commit, self.subject):
                raise Fail(f"the commit {commit} of {sd}/manifest.txt is not an ancestor of the subject {self.subject}")
            return commit, files
        return self.cached(("stamp", sd), load)

    # -- per-entry checks; each returns a list of problems (empty: passed)

    def check_d(self, e):
        lab = e["label"]
        row = registry_row(self.registry_at(self.subject), lab, "the statement list at the subject")
        probs = []
        for k in ("name", "commitment"):
            if row[k] != e[k]:
                probs.append(f"{k}: the manifest has {e[k]!r}, the statement list at the subject {row[k]!r}")
        if not row["proved_by"]:
            probs.append(f"the statement list at the subject gives no proved_by for {lab} (proved_by "
                         f"{row['proved_by']!r}): an unproved statement is never accepted")
        elif row["proved_by"] != e["proved_by"]:
            probs.append(f"proved_by: the manifest has {e['proved_by']!r}, the statement list at the subject "
                         f"{row['proved_by']!r}")
        rc = e["replay_commit"]
        old = registry_row(self.registry_at(rc), lab, f"the statement list at replay_commit {rc[:12]}")
        for k in SAME_AT_REPLAY:
            if old[k] != row[k]:
                probs.append(f"{k} differs between the statement list at replay_commit {rc[:12]} ({old[k]!r}) and at "
                             f"the subject ({row[k]!r})")
        if not probs:
            self.ok(f"{lab} (d) name, commitment and proved_by {row['proved_by']} match the statement list at the "
                    f"subject; the row is identical at replay_commit {rc[:12]}")
        return probs

    def check_f(self, e):
        lab, path, rc = e["label"], e["record_path"], e["replay_commit"]
        rec = self.record(path)
        probs = []
        if rec.sha256 != e["record_sha256"]:
            probs.append(f"record_sha256 {e['record_sha256']} is not the SHA-256 of {path} at the subject "
                         f"({rec.sha256})")
        if rec.log_sha256 != e["log_sha256"]:
            probs.append(f"log_sha256 {e['log_sha256']} is not the SHA-256 of the log segment of {path} "
                         f"({rec.log_sha256})")
        if rec.stated != rec.log_sha256:
            probs.append(f"the header states the log digest {rec.stated}, but the log segment of {path} has SHA-256 "
                         f"{rec.log_sha256}")
        if rec.replay != rc:
            probs.append(f"the header names `make verify-all on {rec.replay}`, not the replay_commit {rc}")
        probs += header_problems(rec)
        probs += summary_problems(rec.lines)
        name, pb = e["name"], e["proved_by"]
        n = rec.lines.count(f"TYPE-OK {pb} : {name}".encode())
        if n != 1:
            probs.append(f"{n} line(s) `TYPE-OK {pb} : {name}` in the log segment; exactly 1 is required")
        row = registry_row(self.registry_at(self.subject), lab, "the statement list at the subject")
        want_line = f"commit: {name} matches its stamp {row['stamp']}".encode()
        got = about(rec.lines, f"commit: {name} ")
        if got != [want_line]:
            probs.append(f"the log segment's lines beginning `commit: {name} ` are {[show(x) for x in got[:3]]}; "
                         f"exactly {show(want_line)} (the registry's stamp) is required")
        hits = [c for c, names in self.configs(rc) if pb in names]
        if len(hits) != 1:
            probs.append(f"{len(hits)} comparator configuration(s) at replay_commit {rc[:12]} list {pb} in "
                         f"theorem_names ({', '.join(hits) or 'none'}); exactly 1 is required")
            cfg = stamp = None
        else:
            cfg = hits[0]
            stamp = self.challenge_pin(rc, cfg)
            want_line = f"comparator: {cfg} accepted against {stamp}".encode()
            got = about(rec.lines, f"comparator: {cfg} ", f"comparator: {cfg}:")
            if got != [want_line]:
                probs.append(f"the log segment's lines about {cfg} are {[show(x) for x in got[:3]]}; exactly "
                             f"{show(want_line)} (the stamp pinned for challenge:{cfg} at replay_commit) is required")
        if not probs:
            self.ok(f"{lab} (f) {path}: record and log hashes match (log {rec.log_sha256}, also stated by the "
                    f"header); make verify-all on {rc[:12]}, exit code 0, clean tree; the nine stages PASS, RESULT "
                    f"PASS; TYPE-OK {pb} : {name}; commit: ... matches its stamp {row['stamp']}; comparator: {cfg} "
                    f"accepted against {stamp}")
        return probs

    def check_g(self, e):
        lab, probs = e["label"], []
        for r in e["reviews"]:
            p, h, sd = r["path"], r["sha256"], r["stamp"]
            try:
                b = read_blob(self.g, self.subject, p, "the review")
                if sha256(b) != h:
                    probs.append(f"{p} has SHA-256 {sha256(b)} at the subject; the manifest says {h}")
                commit, files = self.stamp(sd)
                listed = files.get(p)
                if listed is None:
                    probs.append(f"the stamp manifest {sd}/manifest.txt does not list {p}")
                elif listed != sha256(b):
                    probs.append(f"the stamp manifest {sd}/manifest.txt lists {listed} for {p}; the review has "
                                 f"{sha256(b)} at the subject")
                if read_blob(self.g, commit, p, "the review at the stamp's commit:") != b:
                    probs.append(f"the bytes of {p} at the stamp's commit {commit[:12]} differ from those at the "
                                 "subject")
            except Fail as ex:
                probs.append(str(ex))
        if not probs:
            self.ok(f"{lab} (g) " + "; ".join(f"{r['path']} sha256 {r['sha256'][:16]}... listed by {r['stamp']}"
                                              for r in e["reviews"]))
        return probs

    def verify_tokens(self, sd, objects):
        commit, _ = self.stamp(sd)
        with tempfile.TemporaryDirectory(prefix="oscint-acceptance-") as t:
            gd = os.path.join(t, ".git")
            for d in ("objects/info", "refs/heads", "refs/tags"):
                os.makedirs(os.path.join(gd, d))
            for name, text in (("HEAD", self.subject + "\n"), ("objects/info/alternates", objects + "\n"),
                               ("config", "[core]\n\trepositoryformatversion = 0\n\tbare = false\n")):
                with open(os.path.join(gd, name), "x", encoding="utf-8") as f:
                    f.write(text)
            for path in (ROOTS_PATH, sd):
                dest = os.path.join(t, *path.split("/"))
                os.makedirs(dest)
                for e in read_tree(self.g, self.subject, path, "the stamp files"):
                    n = e.name.decode("utf-8", "replace")
                    if e.mode != "100644" or e.type != "blob" or not COMPONENT.fullmatch(n) or n in (".", ".."):
                        raise Fail(f"{path}/{n} at the subject is {describe_mode(e)} or badly named; stamp files must "
                                   "be regular files")
                    with open(os.path.join(dest, n), "xb") as f:
                        f.write(read_oid(self.g, e.oid, f"{path}/{n}", BLOB_CAP))
            code, out, err = run_bounded([self.stamp_tool, "verify", t, os.path.join(t, *sd.split("/"))],
                                         env=tool_env(), cwd=t, label="the stamp tool", timeout=STAMP_TIMEOUT,
                                         cap=TOOL_OUTPUT_CAP)
        lines = out.decode("utf-8", "replace").splitlines()
        if code != 0:
            last = next((x for x in reversed(lines) if x.strip()), err.splitlines()[-1] if err else "no output")
            return [f"the stamp tool rejected {sd} (exit {code}): {last}"]
        probs = []
        pat = re.compile(r"manifest: \d+ file hashes match commit ([0-9a-f]{40}), exactly its tracked files")
        ms = [m.group(1) for m in map(pat.fullmatch, lines) if m]
        if ms != [commit]:
            probs.append(f"the stamp tool exited 0 but did not report the manifest of {sd} as matching its commit "
                         f"{commit}")
        for t_ in TSA_LABELS:
            if sum(x.startswith(f"{t_}: Verification: OK") for x in lines) != 1:
                probs.append(f"the stamp tool exited 0 but did not report `{t_}: Verification: OK` for {sd}")
        for c in OTS_LABELS:
            if lines.count(f"opentimestamps {c}: proof file commits to the manifest digest (attestation not checked "
                           "here)") != 1:
                probs.append(f"the stamp tool exited 0 but did not report the OpenTimestamps proof {c} for {sd}")
        if any(x.startswith("stamp: FAIL") for x in lines):
            probs.append(f"the stamp tool exited 0 but printed a FAIL line for {sd}")
        self.token_report[sd] = [x for x in lines if x.startswith(tuple(f"{t_}: " for t_ in TSA_LABELS))]
        return probs

    def run(self, candidate_rev, manifest_path, manifest_file):
        g = self.g
        objects = repo_sanity(g)
        candidate = resolve(g, candidate_rev, "(a) the candidate")
        self.candidate = candidate
        if HEX40.fullmatch(candidate_rev) and candidate != candidate_rev:
            raise Fail(f"(a) the candidate {candidate_rev} resolves to the commit {candidate}, not to itself")
        if manifest_path is not None:
            data = read_blob(g, candidate, manifest_path, "(a) the manifest", MANIFEST_CAP)
            src = f"{manifest_path} at the candidate {candidate}"
        else:
            data = read_local(manifest_file, MANIFEST_CAP, "the manifest file")
            src = manifest_file
        m = parse_manifest(data)
        entries = sorted(m["entries"], key=lambda e: e["label"])
        print(f"acceptance: manifest {src} (sha256 {sha256(data)}, {len(entries)} entries)")
        rcs = sorted({e["replay_commit"] for e in entries})
        stamp_dirs = sorted({r["stamp"] for e in entries for r in e["reviews"]})
        required = {"a", "b", "c"} | {f"e {rc}" for rc in rcs} | {f"tokens {sd}" for sd in stamp_dirs}
        required |= {f"{e['label']} {k}" for e in entries for k in "dfg"}

        self.subject = subject = resolve_exact(g, m["subject_commit"], "(a) subject_commit")
        good_rc, a_ok = set(), True
        for rc in rcs:
            try:
                resolve_exact(g, rc, "(a) replay_commit")
                good_rc.add(rc)
            except Fail as ex:
                self.fail(str(ex))
                a_ok = False
        if a_ok:
            self.done.add("a")
            self.ok(f"(a) not shallow, no grafts, no promisor pack; candidate {candidate_rev} = {candidate}; "
                    f"subject_commit {subject} and {len(rcs)} replay_commit(s) resolve to themselves")

        b_ok = a_ok
        for a_, b_, what in [(subject, candidate, f"(b) subject_commit {subject} is not an ancestor of the candidate "
                                                  f"{candidate}")] + \
                [(rc, subject, f"(b) replay_commit {rc} is not an ancestor of the subject {subject}") for rc in rcs
                 if rc in good_rc]:
            try:
                if not is_ancestor(g, a_, b_):
                    self.fail(what)
                    b_ok = False
            except Fail as ex:
                self.fail(f"(b) {ex}")
                b_ok = False
        if b_ok:
            self.done.add("b")
            self.ok(f"(b) the subject is an ancestor of the candidate; every replay_commit is an ancestor of the "
                    "subject")

        try:
            at_s = read_blob(g, subject, REGISTRY_PATH, "(c) the statement list", REGISTRY_CAP)
            at_c = read_blob(g, candidate, REGISTRY_PATH, "(c) the statement list", REGISTRY_CAP)
            c_ok = True
            if at_s != at_c:
                self.fail(f"(c) {REGISTRY_PATH} differs between the subject (sha256 {sha256(at_s)}) and the "
                          f"candidate (sha256 {sha256(at_c)})")
                c_ok = False
            if sha256(at_s) != m["registry_sha256"]:
                self.fail(f"(c) registry_sha256 {m['registry_sha256']} is not the SHA-256 of {REGISTRY_PATH} at the "
                          f"subject ({sha256(at_s)})")
                c_ok = False
            if c_ok:
                self.done.add("c")
                self.ok(f"(c) {REGISTRY_PATH} is byte-identical at the subject and the candidate, sha256 "
                        f"{sha256(at_s)} = registry_sha256")
        except Fail as ex:
            self.fail(str(ex))

        for rc in rcs:
            labs = ", ".join(e["label"] for e in entries if e["replay_commit"] == rc)
            if rc not in good_rc:
                self.fail(f"(e) not checked for replay_commit {rc}: it does not resolve (entries {labs})")
                continue
            try:
                out = g.ok("diff", "--no-renames", "--ignore-submodules=none", "--no-relative", "--no-ext-diff",
                           "--name-only", "-z", rc, subject, "--", what="(e) git diff", cap=DIFF_CAP)
                changed = [p for p in out.split(b"\0") if p]
                bad = [p for p in changed if not (p.startswith(tuple(x.encode() for x in ALLOW_PREFIXES))
                                                  or p.decode("utf-8", "surrogateescape") in ALLOW_FILES)]
                for p in bad:
                    self.fail(f"(e) replay input changed after the replay: {p.decode('utf-8', 'backslashreplace')} "
                              f"(changed between replay_commit {rc[:12]} and the subject; entries {labs})")
                if not bad:
                    self.done.add(f"e {rc}")
                    self.ok(f"(e) {len(changed)} path(s) changed between replay_commit {rc[:12]} and the subject, "
                            f"all in the allowlist (entries {labs})")
            except Fail as ex:
                self.fail(f"(e) {ex}")

        for e in entries:
            for k, fn in (("d", self.check_d), ("f", self.check_f), ("g", self.check_g)):
                if k in "df" and e["replay_commit"] not in good_rc:
                    self.fail(f"{e['label']} ({k}) not checked: replay_commit {e['replay_commit']} does not resolve")
                    continue
                try:
                    probs = fn(e)
                except Fail as ex:
                    probs = [str(ex)]
                for p in probs:
                    self.fail(f"{e['label']} ({k}) {p}")
                if not probs:
                    self.done.add(f"{e['label']} {k}")

        for sd in stamp_dirs:
            labs = ", ".join(e["label"] for e in entries if any(r["stamp"] == sd for r in e["reviews"]))
            if self.stamp_tool is None:
                self.fail(f"(g) stamp tokens not verified: {sd} (no --stamp-tool given, so its RFC 3161 tokens and "
                          f"OpenTimestamps proofs are unchecked; entries {labs})")
                continue
            try:
                probs = self.verify_tokens(sd, objects)
            except Fail as ex:
                probs = [f"stamp tokens not verified: {ex}"]
            for p in probs:
                self.fail(f"(g) {sd}: {p} (entries {labs})")
            if not probs:
                self.done.add(f"tokens {sd}")
                self.ok(f"(g) {sd}: the stamp tool verified the manifest against its commit, three RFC 3161 tokens "
                        "and two OpenTimestamps proof files (attestations not checked): "
                        + " | ".join(self.token_report.get(sd, [])))
        self.candidate_note(subject)
        return len(entries), required

    def candidate_note(self, subject):
        """Informational only, never a failure: does the candidate differ from the subject in a replay input? The
        acceptance is of the subject; this tool does not check the candidate's build (module docstring)."""
        if self.candidate == subject:
            print("acceptance: note: the candidate is the subject")
            return
        try:
            out = self.g.ok("diff", "--no-renames", "--ignore-submodules=none", "--no-relative", "--no-ext-diff",
                            "--name-only", "-z", subject, self.candidate, "--", what="(note) git diff", cap=DIFF_CAP)
        except Fail as ex:
            print(f"acceptance: note: the candidate could not be compared with the subject ({ex})")
            return
        changed = [p for p in out.split(b"\0") if p]
        inputs = [p.decode("utf-8", "backslashreplace") for p in changed
                  if not (p.startswith(tuple(x.encode() for x in ALLOW_PREFIXES))
                          or p.decode("utf-8", "surrogateescape") in ALLOW_FILES)]
        if inputs:
            shown = ", ".join(inputs[:8]) + (f", and {len(inputs) - 8} more" if len(inputs) > 8 else "")
            print(f"acceptance: note: the acceptance is of the subject {subject[:12]}, not of the candidate's build: "
                  f"the candidate {self.candidate[:12]} differs from it in {len(inputs)} replay input(s): {shown}")
        else:
            print(f"acceptance: note: the candidate {self.candidate[:12]} differs from the subject only in "
                  f"{len(changed)} allowlisted path(s)")


def cmd_check(a):
    g = open_repo(a.repo)
    if not REV_SYNTAX.fullmatch(a.candidate) or a.candidate.startswith("-"):
        raise Usage(f"--candidate {a.candidate!r}: not a revision this tool accepts ([A-Za-z0-9._/~^@{{}}-], not "
                    "starting with '-')")
    if a.manifest_path is not None:
        try:
            want_path(a.manifest_path, "--manifest-path")
        except Fail as e:
            raise Usage(str(e))
    tool = None
    if a.stamp_tool is not None:
        tool = os.path.abspath(a.stamp_tool)
        if not os.path.isfile(tool) or not os.access(tool, os.X_OK):
            raise Usage(f"--stamp-tool {a.stamp_tool}: not an executable file")
    c = Checker(g, tool)
    n, required = None, None
    try:
        n, required = c.run(a.candidate, a.manifest_path, a.manifest_file)
    except Fail as e:
        c.fail(str(e))
    except Exception as e:  # fail closed: an unexpected error is a failure, never a pass
        c.fail(f"internal error, the check is incomplete: {type(e).__name__}: {e}")
    if not c.fails and required is not None and required <= c.done:
        print("acceptance: note: joins and hashes only; no Lean was run, a log hash is integrity and not "
              "authenticity, and no review's dispositions were judged")
        print(f"ACCEPTANCE-CHECK PASS ({n} entries)")
        return 0
    if not c.fails:
        c.fail(f"internal error, the check is incomplete: not completed {sorted((required or set()) - c.done)}")
    for f in c.fails:
        print(f"acceptance: FAIL: {f}")
    print(f"ACCEPTANCE-CHECK FAIL ({len(c.fails)} failure(s))")
    return 1


# ---------------------------------------------------------------- generate

def write_new(path, data):
    """Writes data to a new file at path: a temporary file in the same directory, fsync, then a hard link to path
    (which fails if path exists, so nothing is ever overwritten); where hard links are unsupported, a rename after a
    second existence check. The directory is fsynced afterwards."""
    d = os.path.dirname(os.path.abspath(path))
    if os.path.lexists(path):
        raise Fail(f"{path} exists; generate never overwrites")
    fd, tmp = tempfile.mkstemp(prefix=".acceptance-", suffix=".tmp", dir=d)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        os.chmod(tmp, 0o644)
        try:
            os.link(tmp, path)
        except FileExistsError:
            raise Fail(f"{path} appeared while writing; generate never overwrites")
        except OSError as e:
            if e.errno not in (errno.EPERM, errno.EOPNOTSUPP, errno.ENOTSUP, errno.EXDEV, errno.EMLINK):
                raise Fail(f"cannot create {path}: {e.strerror}")
            if os.path.lexists(path):
                raise Fail(f"{path} appeared while writing; generate never overwrites")
            os.rename(tmp, path)
        dfd = os.open(d, os.O_RDONLY | getattr(os, "O_DIRECTORY", 0))
        try:
            os.fsync(dfd)
        finally:
            os.close(dfd)
    finally:
        if os.path.lexists(tmp):
            os.unlink(tmp)


def cmd_generate(a):
    if not HEX40.fullmatch(a.subject):
        raise Usage(f"--subject {a.subject!r}: a full commit SHA of 40 lower-case hex characters is required")
    g = open_repo(a.repo)
    try:
        repo_sanity(g)
        if os.path.lexists(a.output):
            raise Fail(f"{a.output} exists; generate never overwrites")
        if not os.path.isdir(os.path.dirname(os.path.abspath(a.output))):
            raise Fail(f"the directory of {a.output} does not exist")
        subject = resolve_exact(g, a.subject, "--subject")
        rows = parse_mapping(read_local(a.mapping, MAPPING_CAP, "the mapping file"), "the mapping file")
        reg = read_blob(g, subject, REGISTRY_PATH, "the statement list", REGISTRY_CAP)
        regrows = parse_registry(reg, "the statement list at the subject")
        entries = []
        for r in rows:
            row = registry_row(regrows, r.label, "the statement list at the subject")
            if not row["proved_by"]:
                raise Fail(f"{r.label}: the statement list at the subject gives no proved_by; an unproved statement "
                           "is never accepted")
            resolve_exact(g, r.replay_commit, f"{r.label}: replay_commit")
            rec = parse_record(read_blob(g, subject, r.record_path, f"{r.label}: the record"), r.record_path)
            reviews = []
            for p, s in r.reviews:
                b = read_blob(g, subject, p, f"{r.label}: the review")
                read_tree(g, subject, s, f"{r.label}: the stamp directory")
                reviews.append({"path": p, "sha256": sha256(b), "stamp": s})
            entries.append({"label": r.label, "name": row["name"], "commitment": row["commitment"],
                            "proved_by": row["proved_by"], "replay_commit": r.replay_commit,
                            "record_path": r.record_path, "record_sha256": rec.sha256, "log_sha256": rec.log_sha256,
                            "reviews": reviews})
        entries.sort(key=lambda e: e["label"])
        data = serialise({"format": FORMAT, "subject_commit": subject, "registry_sha256": sha256(reg),
                          "entries": entries})
        parse_manifest(data, "the generated manifest")
        write_new(a.output, data)
    except Fail as e:
        print(f"acceptance: FAIL: {e}")
        print("ACCEPTANCE-GENERATE FAIL (nothing written)")
        return 1
    print(f"ACCEPTANCE-GENERATE wrote {a.output} ({len(entries)} entries, sha256 {sha256(data)}); it is not "
          "verified until `check` passes on it")
    return 0


def main(argv=None):
    argv = sys.argv[1:] if argv is None else list(argv)
    if argv == ["--self-test"]:
        return 0 if self_test() else 1
    ap = argparse.ArgumentParser(prog="acceptance.py", description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="verify a manifest against the repository's git objects")
    c.add_argument("--repo", required=True)
    c.add_argument("--candidate", required=True)
    src = c.add_mutually_exclusive_group(required=True)
    src.add_argument("--manifest-path")
    src.add_argument("--manifest-file")
    c.add_argument("--stamp-tool")
    gen = sub.add_parser("generate", help="write a manifest from a mapping file")
    for k in ("--repo", "--subject", "--mapping", "--output"):
        gen.add_argument(k, required=True)
    a = ap.parse_args(argv)
    try:
        return cmd_check(a) if a.cmd == "check" else cmd_generate(a)
    except Usage as e:
        print(f"acceptance: usage error: {e}", file=sys.stderr)
        return 2


# ---------------------------------------------------------------- self-test

FAKE_STAMP = r'''
import hashlib, os, subprocess, sys
MODE = sys.argv[0].rsplit("-", 1)[1]
a = sys.argv[1:]
if len(a) != 3 or a[0] != "verify":
    print("usage: stamp verify ROOT DIR"); sys.exit(2)
root, d = a[1], a[2]
if MODE == "bad":
    print("stamp: FAIL: freetsa: verification failed: planted"); sys.exit(1)
if MODE == "silent":
    sys.exit(0)
m = os.path.join(d, "manifest.txt")
pinned_root = os.path.join(root, "stamps", "roots", "test-root.pem")
if os.path.islink(m) or not os.path.isfile(m) or not os.path.isfile(pinned_root):
    print("stamp: FAIL: no manifest or no pinned root"); sys.exit(1)
lines = open(m, encoding="utf-8").read().split("\n")
commit = lines[1][7:]
def git(*args):
    return subprocess.run(["git", "-C", root, *args], capture_output=True)
if git("merge-base", "--is-ancestor", commit, "HEAD").returncode != 0:
    print(f"stamp: FAIL: commit {commit} is not an ancestor of HEAD"); sys.exit(1)
n = 0
for x in lines[2:]:
    if not x or x.startswith(("commitment ", "challenge-export ")):
        continue
    h, _, p = x.partition("  ")
    r = git("show", f"{commit}:{p}")
    if r.returncode != 0 or hashlib.sha256(r.stdout).hexdigest() != h:
        print(f"stamp: FAIL: {p}: sha256 mismatch"); sys.exit(1)
    n += 1
print(f"manifest: {n} file hashes match commit {commit}, exactly its tracked files")
for t in ("freetsa", "digicert", "sectigo"):
    print(f"{t}: Verification: OK; Time stamp: Jan  1 00:00:00 2026 GMT")
for c in ("a.pool", "b.pool"):
    print(f"opentimestamps {c}: proof file commits to the manifest digest (attestation not checked here)")
'''


class _Synth:
    """A synthetic repository built with git plumbing (a temporary index; the work tree is never used)."""

    def __init__(self, root):
        self.root = root
        self.dir = os.path.join(root, "repo")
        os.mkdir(self.dir)
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        self.env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", LC_ALL="C",
                        GIT_AUTHOR_NAME="Self Test", GIT_AUTHOR_EMAIL="self-test@example.invalid",
                        GIT_COMMITTER_NAME="Self Test", GIT_COMMITTER_EMAIL="self-test@example.invalid",
                        GIT_AUTHOR_DATE="2026-01-01T00:00:00Z", GIT_COMMITTER_DATE="2026-01-01T00:00:00Z")
        self.index = os.path.join(root, "index")
        self.git("init", "-q", "--template=", "-b", "main")

    def git(self, *args, data=None, env=None, cwd=None):
        r = subprocess.run(["git", "-C", cwd or self.dir, *args], input=data, capture_output=True, timeout=120,
                           env={**self.env, **(env or {})})
        if r.returncode != 0:
            raise AssertionError(f"git {args}: {r.stderr.decode('utf-8', 'replace')}")
        return r.stdout

    def blob(self, data):
        return self.git("hash-object", "-w", "--stdin", data=data).decode().strip()

    def commit(self, parent, files, msg):
        env = {"GIT_INDEX_FILE": self.index}
        if os.path.exists(self.index):
            os.unlink(self.index)
        self.git("read-tree", *([parent] if parent else ["--empty"]), env=env)
        for path, v in files.items():
            if v is None or isinstance(v, tuple):
                self.git("update-index", "--force-remove", "--", path, env=env)
        for path, v in files.items():
            if v is None:
                continue
            if isinstance(v, tuple):
                kind, payload = v
                mode, oid = {"link": ("120000", None), "gitlink": ("160000", payload), "exec": ("100755", None)}[kind]
                if oid is None:
                    oid = self.blob(payload.encode() if isinstance(payload, str) else payload)
            else:
                mode, oid = "100644", self.blob(v)
            self.git("update-index", "--add", "--cacheinfo", f"{mode},{oid},{path}", env=env)
        tree = self.git("write-tree", env=env).decode().strip()
        return self.git("commit-tree", tree, *(["-p", parent] if parent else []), "-m", msg).decode().strip()

    def stamp_files(self, commit, commitments):
        lines = ["OSCINT-MANIFEST 1", f"commit {commit}"]
        for e in parse_ls_tree(self.git("ls-tree", "-r", "-z", commit), "self-test"):
            lines.append(f"{sha256(self.git('cat-file', 'blob', e.oid))}  {e.name.decode()}")
        lines += [f"commitment {c}  {n}" for c, n in commitments]
        manifest = ("\n".join(lines) + "\n").encode()
        ots = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94\x01\x08" + \
            hashlib.sha256(manifest).digest()
        return {"manifest.txt": manifest, "freetsa.tsr": b"token\n", "digicert.tsr": b"token\n",
                "sectigo.tsr": b"token\n", "manifest.a.pool.ots": ots, "manifest.b.pool.ots": ots}


def self_test():
    results = []
    with tempfile.TemporaryDirectory(prefix="oscint-acceptance-self-test-") as tmp:
        try:
            _self_test(tmp, results)
        except Exception as e:  # a broken fixture is a failed self-test, never a pass
            tb = e.__traceback__
            while tb.tb_next and tb.tb_next.tb_frame.f_code.co_filename == __file__:
                tb = tb.tb_next
            results.append((False, f"self-test fixture (line {tb.tb_lineno}): {type(e).__name__}: {e}"))
    for ok, name in results:
        print(f"acceptance self-test: {'PASS' if ok else 'FAIL'}: {name}")
    n_bad = sum(not ok for ok, _ in results)
    print(f"acceptance self-test: {len(results) - n_bad} of {len(results)} controls as intended"
          + ("" if not n_bad else f"; {n_bad} NOT"))
    return bool(results) and n_bad == 0


def _run_cli(argv):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            code = main(argv)
        except SystemExit as e:
            code = e.code if isinstance(e.code, int) else 2
    return code, out.getvalue() + err.getvalue()


def _self_test(tmp, results):
    sy = _Synth(tmp)
    H = lambda s: sha256(s.encode())  # noqa: E731
    FREEZE, CHAL = "stamps/20260101T000000Z-0000000000aa", "stamps/20260101T000000Z-0000000000bb"
    STMTS = [("T-1", "OscInt.Statements.S1Statement", "OscInt.proof1", H("c1")),
             ("T-2′", "OscInt.Statements.S2Statement", "OscInt.proof2", H("c2")),
             ("T-3", "OscInt.Statements.S3Statement", None, H("c3"))]

    def registry(stmts=STMTS, file_sha=H("file")):
        rows = [{"name": n, "label": lab, "summary": "synthetic", "proved_by": pb, "file": "OscInt/Statements/S.lean",
                 "file_sha256": file_sha, "commitment": c, "stamp": FREEZE, "stamp_commit": "a" * 40}
                for lab, n, pb, c in stmts]
        return (json.dumps({"format": REGISTRY_FORMAT, "generated_by": "self-test", "package": "synthetic",
                            "lean_toolchain": "x", "mathlib_rev": "y", "statements": rows, "statement_files": []},
                           indent=2, ensure_ascii=False) + "\n").encode()

    def config(names):
        return json.dumps({"challenge_module": "Challenge", "solution_module": "OscInt", "theorem_names": names,
                           "definition_names": [], "permitted_axioms": ["propext"]}).encode()

    PINS = (f"# synthetic pins\nOscInt.Statements.S1Statement {FREEZE}\nchallenge:comparator.json {FREEZE}\n"
            f"challenge:comparator-T.json {CHAL}\n").encode()
    REC = "docs/replay/2026-01-02-T-verify-all.txt"
    PRE, POST = "review/2026-01-01-T-preproof-answers.md", "review/2026-01-01-T-post-proof-answers.md"
    base = {"Makefile": b"verify-all:\n\t@echo synthetic\n", "OscInt/Statements/S.lean": b"def S1 : Prop := True\n",
            "OscInt/Proof.lean": b"theorem proof1 : True := trivial\n", "lakefile.toml": b"name = \"synthetic\"\n",
            "comparator-T.json": config(["OscInt.proof1", "OscInt.proof2"]), "comparator.json": config(["OscInt.x"]),
            REGISTRY_PATH: registry(), PINS_PATH: PINS, "stamps/roots/test-root.pem": b"root\n",
            "README.md": b"# synthetic\n", "docs/STATUS.md": b"status\n", "python/x.py": b"x = 1\n"}
    C1 = sy.commit(None, base, "base")
    C2 = sy.commit(C1, {PRE: b"pre-proof answers\n", POST: b"post-proof answers\n"}, "reviews")
    SD = f"stamps/20260102T000000Z-{C2[:12]}"
    COMMITS = [(c, n) for _, n, _, c in STMTS]
    R = sy.commit(C2, {f"{SD}/{k}": v for k, v in sy.stamp_files(C2, COMMITS).items()}, "stamp of the reviews")

    def log_lines():
        return (["cd tools && cargo build --release --locked --quiet",
                 "mkdir -p build/skipped; echo \"stamp-verify: SKIPPED: no pinned stamp yet\" (a recipe, not a "
                 "summary line)",
                 "TYPE-OK OscInt.proof1 : OscInt.Statements.S1Statement",
                 "TYPE-OK OscInt.proof2 : OscInt.Statements.S2Statement"]
                + [f"commit: {n} matches its stamp {FREEZE}" for _, n, _, _ in STMTS]
                + [f"comparator: comparator-T.json accepted against {CHAL}",
                   f"comparator: comparator.json accepted against {FREEZE}", "Your solution is okay!",
                   "stamp directories: 1 verified, 0 failed", "", "== verify-all"]
                + [f"{'PASS':<11} {s}" for s in STAGES] + ["RESULT PASS"])

    # REUSE-IgnoreStart
    def header(replay, digest, exit_code="0", clean="clean tree", on="make verify-all on"):
        return [f"# SPDX-FileCopyrightText: 2026 Synthetic Self-Test", "# SPDX-License-Identifier: CC-BY-4.0", "#",
                # REUSE-IgnoreEnd
                f"# {on} {replay} ({clean}: `git status --porcelain` empty before the launch and",
                f"# after the end). Synthetic record of the self-test, exit code {exit_code}, on the test machine.",
                "# Result: RESULT PASS; TYPE-OK OscInt.proof1 : OscInt.Statements.S1Statement (a header phrase never "
                "counts).",
                LOG_HASH_PREFIX + digest, "# The watcher's lines follow the log."]

    def record(replay, lines=None, head=None, digest=None, watcher=None, **kw):
        log = ("\n".join(log_lines() if lines is None else lines) + "\n").encode()
        hd = head or header(replay, digest or sha256(log), **kw)
        w = watcher or ["2026-01-02T00:00:00Z 0 foreign Lean process(es); free 1000 bytes (0.00 GB)",
                        "2026-01-02T01:00:00Z process 1 has ended"]
        return ("\n".join(hd) + "\n").encode() + LOG_MARKER + b"\n" + log + WATCH_MARKER + b"\n" + \
            ("\n".join(w) + "\n").encode(), log

    REC_BYTES, LOG_BYTES = record(R)
    S = sy.commit(R, {REC: REC_BYTES, "README.md": b"# synthetic, updated\n", "python/x.py": b"x = 2\n",
                      "docs/STATUS.md": b"status: replayed\n", "review/2026-01-03-other-answers.md": b"other\n"},
                  "record of the replay")
    MAPPING = (f"# label\treplay_commit\trecord_path\treviews\n"
               f"T-1\t{R}\t{REC}\t{PRE}@{SD};{POST}@{SD}\n\nT-2′\t{R}\t{REC}\t{POST}@{SD}\n")
    tools = {}
    for mode in ("ok", "bad", "silent"):
        p = os.path.join(tmp, f"fake-stamp-{mode}")
        with open(p, "w", encoding="utf-8") as f:
            f.write(f"#!{sys.executable} -I\n" + FAKE_STAMP)
        os.chmod(p, 0o755)
        tools[mode] = p
    n_file = [0]

    def write(data, name=None):
        n_file[0] += 1
        p = os.path.join(tmp, name or f"m{n_file[0]}.json")
        with open(p, "wb") as f:
            f.write(data if isinstance(data, bytes) else serialise(data))
        return p

    def generate(subject, mapping=MAPPING):
        mp = write(mapping.encode(), f"map{n_file[0] + 1}.tsv")
        out = os.path.join(tmp, f"gen{n_file[0]}.json")
        code, text = _run_cli(["generate", "--repo", sy.dir, "--subject", subject, "--mapping", mp, "--output", out])
        if code != 0:
            raise AssertionError(f"generate for {subject[:12]} failed: {text}")
        with open(out, "rb") as f:
            return f.read()

    def check(candidate, manifest=None, path=None, tool="ok", repo=None):
        argv = ["check", "--repo", repo or sy.dir, f"--candidate={candidate}"]
        argv += ["--manifest-path", path] if path else ["--manifest-file",
                                                       manifest if isinstance(manifest, str) else write(manifest)]
        if tool:
            argv += ["--stamp-tool", tools[tool]]
        return _run_cli(argv)

    def record_result(name, ok, detail=""):
        results.append((ok, name + ("" if ok else f" -- {detail}")))

    def positive(name, code_out, n):
        code, out = code_out
        lines = out.splitlines()
        ok = code == 0 and lines[-1:] == [f"ACCEPTANCE-CHECK PASS ({n} entries)"] and \
            not any(x.startswith("acceptance: FAIL") for x in lines)
        record_result(name, ok, f"exit {code}; " + " | ".join(x for x in lines if "FAIL" in x)[:600])

    def negative(name, code_out, needle, code=1):
        got, out = code_out
        lines = out.splitlines()
        fails = [x for x in lines if x.startswith("acceptance: FAIL") or x.startswith("acceptance: usage error")
                 or x.startswith("usage:") or "error:" in x]
        ok = got == code and any(needle in x for x in fails) and \
            not any(x.startswith(("ACCEPTANCE-CHECK PASS", "ACCEPTANCE-GENERATE wrote")) for x in lines)
        if code == 1:
            ok = ok and bool(lines) and (lines[-1].startswith("ACCEPTANCE-CHECK FAIL")
                                         or lines[-1].startswith("ACCEPTANCE-GENERATE FAIL"))
        record_result(f"{name} [rejected: {needle}]", ok,
                      f"exit {got}; " + " | ".join(fails)[:900])

    # ---- positive controls
    GEN = generate(S)
    gm = json.loads(GEN)
    indep = gm["entries"][0]
    record_result("generate computes record_sha256 and log_sha256 equal to independent hashes of the planted bytes",
                  indep["record_sha256"] == sha256(REC_BYTES) and indep["log_sha256"] == sha256(LOG_BYTES)
                  and gm["registry_sha256"] == sha256(registry()) and gm["subject_commit"] == S
                  and [e["label"] for e in gm["entries"]] == ["T-1", "T-2′"],
                  repr(indep)[:300])
    record_result("generate is deterministic (a second run writes the same bytes, in canonical serialisation)",
                  generate(S) == GEN and serialise(json.loads(GEN)) == GEN)
    K = sy.commit(S, {"docs/acceptance/manifest.json": GEN}, "acceptance manifest")
    sy.git("update-ref", "refs/heads/main", K)
    MP = "docs/acceptance/manifest.json"
    positive("check of the committed manifest at the candidate (--manifest-path) passes", check(K, path=MP), 2)
    positive("check of the generated file (--manifest-file) with candidate = subject passes", check(S, GEN), 2)
    code_k, out_k = check(K, path=MP)
    record_result("the note says the candidate differs from the subject only in allowlisted paths (docs/ only)",
                  code_k == 0 and "differs from the subject only in 1 allowlisted path(s)" in out_k, out_k[-400:])
    KX = sy.commit(K, {"OscInt/Extra.lean": b"theorem extra : True := trivial\n"}, "a replay input after the subject")
    code_x, out_x = check(KX, path=MP)
    positive("a candidate that changes a replay input after the subject still passes (acceptance is of the subject)",
             (code_x, out_x), 2)
    record_result("  and the note names that input and says the acceptance is not of the candidate's build",
                  "not of the candidate's build" in out_x and "OscInt/Extra.lean" in out_x, out_x[-400:])
    pad = GEN + b" " * (MANIFEST_CAP - len(GEN))
    positive("a manifest of exactly 8 MiB (the cap) passes", check(K, pad), 2)
    blob = sy.git("rev-parse", f"{S}:{REC}").decode().strip()
    planted = sy.blob(REC_BYTES.replace(b"Your solution is okay!", b"Your solution is planted"))
    sy.git("replace", blob, planted)
    seen = sy.git("cat-file", "blob", blob)
    positive("replace refs are ignored (a replacement of the record blob does not change what is checked)",
             check(K, path=MP), 2)
    record_result("  (the replacement is effective for plain git, so the control above is meaningful)",
                  b"planted" in seen)
    sy.git("replace", "-d", blob)

    # ---- (a) repository and resolution
    clone = os.path.join(tmp, "shallow")
    sy.git("clone", "-q", "--depth", "1", "file://" + sy.dir, clone, cwd=tmp)
    negative("shallow history", check("HEAD", path=MP, repo=clone), "the repository is shallow")
    grafts = sy.git("rev-parse", "--path-format=absolute", "--git-path", "info/grafts").decode().strip()
    os.makedirs(os.path.dirname(grafts), exist_ok=True)
    with open(grafts, "w") as f:
        f.write(f"{S} {C1}\n")
    negative("grafts file present", check(K, path=MP), "grafts rewrite ancestry")
    os.unlink(grafts)
    negative("candidate does not resolve", check("0" * 40, path=MP), "does not resolve to a commit")
    negative("subject_commit does not resolve", check(K, {**gm, "subject_commit": "1" * 40}),
             "subject_commit 1111111111111111111111111111111111111111 does not resolve")
    negative("replay_commit does not resolve", check(K, {**gm, "entries": [{**gm["entries"][0],
                                                                            "replay_commit": "2" * 40}]}),
             "replay_commit 2222222222222222222222222222222222222222 does not resolve")
    side = sy.commit(C1, {"docs/side.md": b"side\n"}, "side branch")
    negative("subject not an ancestor of the candidate", check(side, gm), "is not an ancestor of the candidate")
    R2 = sy.commit(C2, {"docs/r2.md": b"r2\n"}, "a replay commit on a side branch")
    negative("replay_commit not an ancestor of the subject",
             check(K, {**gm, "entries": [{**gm["entries"][0], "replay_commit": R2}]}),
             f"(b) replay_commit {R2} is not an ancestor of the subject")

    class _StubGit:
        def __init__(self, code):
            self.code = code

        def run(self, *args, **kw):
            return self.code, b"", "fatal: planted"

    try:
        is_ancestor(_StubGit(128), "a" * 40, "b" * 40)
        ok = False
    except Fail as e:
        ok = "git error" in str(e) and "exit 128" in str(e)
    record_result("merge-base: exit 0 is an ancestor, exit 1 is not, exit 128 is a git error (distinct message)",
                  ok and is_ancestor(_StubGit(0), "a" * 40, "b" * 40) is True
                  and is_ancestor(_StubGit(1), "a" * 40, "b" * 40) is False)

    # ---- manifest source
    negative("manifest path missing at the candidate", check(K, path="docs/acceptance/none.json"), "does not exist")
    KL = sy.commit(S, {MP: ("link", "../../docs/STATUS.md")}, "manifest as a symlink")
    negative("manifest path is a symlink in the candidate", check(KL, path=MP), "a symbolic link (mode 120000)")
    KD = sy.commit(S, {MP + "/x": GEN}, "manifest as a directory")
    negative("manifest path is a directory in the candidate", check(KD, path=MP), "a tree where a file is expected")
    fifo = os.path.join(tmp, "fifo.json")
    os.mkfifo(fifo)
    negative("manifest file is a FIFO (bounded, no hang)", check(K, fifo), "is not a regular file")
    link = os.path.join(tmp, "link.json")
    os.symlink(write(GEN), link)
    negative("manifest file is a symlink", check(K, link), "is a symbolic link")

    # ---- strict parsing and schema
    text = GEN.decode()
    E0 = gm["entries"][0]

    def entry(**kw):
        e = json.loads(json.dumps(E0))
        e.update(kw)
        return {**gm, "entries": [e]}

    for name, data, needle in [
        ("duplicate key inside an entry", text.replace('"label": "T-1"', '"label": "T-1", "label": "T-1"', 1).encode(),
         "duplicate key 'label'"),
        ("duplicate key spelled with a Unicode escape",
         text.replace('"label": "T-1"', '"label": "T-1", "\\u006cabel": "T-1"', 1).encode(), "duplicate key 'label'"),
        ("NaN", text.replace('"format": "oscint-acceptance/1"', '"format": NaN').encode(), "NaN is not allowed"),
        ("number overflowing to infinity", text.replace('"entries"', '"x": 1e999, "entries"', 1).encode(),
         "overflows to infinity"),
        ("invalid UTF-8", text.replace("T-1", "T-\udcff1", 1).encode("utf-8", "surrogateescape"), "not valid UTF-8"),
        ("byte-order mark", b"\xef\xbb\xbf" + GEN, "byte-order mark"),
        ("lone surrogate escape", text.replace('"label": "T-1"', '"label": "T-1\\ud800"', 1).encode(),
         "lone surrogate"),
        ("nesting depth 33", text.replace('"entries"', '"deep": ' + "[" * 32 + "]" * 32 + ', "entries"', 1).encode(),
         "nesting depth exceeds 32"),
        ("more than 8 MiB", GEN + b" " * (MANIFEST_CAP + 1 - len(GEN)), "has more than 8388608 bytes"),
        ("not JSON", b"{", "is not valid JSON"),
        ("top level is a list", b"[]", "the top level must be a JSON object"),
    ]:
        negative(name, check(K, data), needle)
    for name, obj, needle in [
        ("version downgrade", {**gm, "format": "oscint-acceptance/0"}, "this tool reads only 'oscint-acceptance/1'"),
        ("unknown top-level key", {**gm, "extra": 1}, "unknown key(s) ['extra']"),
        ("missing key", {**gm, "entries": [{k: v for k, v in E0.items() if k != "log_sha256"}]},
         "missing key(s) ['log_sha256']"),
        ("unknown key in an entry", entry(extra="x"), "unknown key(s) ['extra']"),
        ("unknown key in a review", entry(reviews=[{**E0["reviews"][0], "extra": "x"}]), "unknown key(s) ['extra']"),
        ("wrong type", entry(record_sha256=5), "record_sha256 must be a JSON string, not a JSON integer"),
        ("reviews not a list", entry(reviews={}), "reviews must be a JSON list, not a JSON object"),
        ("upper-case hex", entry(record_sha256=E0["record_sha256"].upper()), "must be 64 lower-case hex"),
        ("abbreviated subject_commit", {**gm, "subject_commit": S[:12]}, "subject_commit must be 40 lower-case hex"),
        ("abbreviated replay_commit", entry(replay_commit=R[:12]), "replay_commit must be 40 lower-case hex"),
        ("no entries", {**gm, "entries": []}, "entries must hold at least one entry"),
        ("duplicate label", {**gm, "entries": [E0, E0]}, "duplicate label 'T-1'"),
        ("label with whitespace", entry(label="T 1"), "whitespace or control"),
        ("no reviews", entry(reviews=[]), "reviews must hold 1 to 32 reviews, not 0"),
        ("33 reviews", entry(reviews=[{**E0["reviews"][0], "path": f"review/r{i}.md"} for i in range(33)]),
         "reviews must hold 1 to 32 reviews, not 33"),
        ("review listed twice", entry(reviews=[E0["reviews"][0], E0["reviews"][0]]), "is listed twice"),
        ("path traversal", entry(record_path="docs/replay/../replay/x.txt"), "contains '..' (path traversal"),
        ("absolute path", entry(record_path="/docs/replay/x.txt"), "has a leading '/'"),
        ("backslash", entry(record_path="docs\\replay\\x.txt"), "contains a backslash"),
        ("file: URL", entry(record_path="file:docs/replay/x.txt"), "is a file: URL"),
        ("newline in a path", entry(record_path="docs/replay/a\nb.txt"), "contains NUL or a line break"),
        ("NUL in a path", entry(record_path="docs/replay/a\x00b.txt"), "contains NUL or a line break"),
        ("non-ASCII path", entry(record_path="docs/replay/é.txt"), "is not ASCII"),
        ("unnormalised path", entry(record_path="docs/replay/./x.txt"), "empty or '.' component"),
        ("record outside docs/replay/", entry(record_path="review/x.txt"), "must be under docs/replay/"),
        ("review outside review/", entry(reviews=[{**E0["reviews"][0], "path": "docs/x.md"}]),
         "must be under review/"),
        ("stamp outside stamps/", entry(reviews=[{**E0["reviews"][0], "stamp": "docs/x"}]), "must be under stamps/"),
        ("stamps/roots as a stamp", entry(reviews=[{**E0["reviews"][0], "stamp": "stamps/roots"}]),
         "must name a stamp directory"),
    ]:
        negative(name, check(K, obj), needle)

    # ---- (c) statement list
    K2 = sy.commit(K, {REGISTRY_PATH: registry() + b"\n"}, "the statement list changes after the subject")
    negative("stale statement list at the candidate", check(K2, path=MP),
             f"(c) {REGISTRY_PATH} differs between the subject")
    negative("registry_sha256 of another version of the statement list",
             check(K, {**gm, "registry_sha256": sha256(registry() + b"\n")}), "(c) registry_sha256")

    # ---- (d) tuple
    negative("commitment differs from the statement list", check(K, entry(commitment=H("other"))),
             "T-1 (d) commitment: the manifest has")
    negative("name differs from the statement list", check(K, entry(name="OscInt.Statements.Other")),
             "T-1 (d) name: the manifest has")
    negative("proved_by differs from the statement list", check(K, entry(proved_by="OscInt.other")),
             "T-1 (d) proved_by: the manifest has")
    negative("an entry for a statement without proved_by (null) at the subject",
             check(K, entry(label="T-3", name="OscInt.Statements.S3Statement", commitment=H("c3"),
                            proved_by="OscInt.proof3")), "gives no proved_by for T-3")
    negative("label absent from the statement list", check(K, entry(label="T-9")), "has no row with label 'T-9'")
    S_reg = sy.commit(S, {REGISTRY_PATH: registry(file_sha=H("file2"))}, "statement list row changed after replay")
    negative("row at replay_commit differs from the row at the subject", check(S_reg, generate(S_reg)),
             "T-1 (d) file_sha256 differs between the statement list at replay_commit")

    # ---- (e) source equivalence
    S_src = sy.commit(S, {"OscInt/Proof.lean": b"theorem proof1 : True := by trivial\n"}, "proof source changed")
    negative("proof source changed after the replay (statement commitment unchanged)", check(S_src, generate(S_src)),
             "(e) replay input changed after the replay: OscInt/Proof.lean")
    S_mv = sy.commit(S, {"OscInt/Proof.lean": None, "docs/Proof.lean": base["OscInt/Proof.lean"]}, "rename to docs")
    negative("a source renamed into docs/ (rename detection off)", check(S_mv, generate(S_mv)),
             "(e) replay input changed after the replay: OscInt/Proof.lean")
    S_tool = sy.commit(S, {"tools/src/x.rs": b"fn main() {}\n", "Makefile": b"verify-all:\n\t@true\n"}, "tools")
    negative("tools/ and the Makefile changed after the replay", check(S_tool, generate(S_tool)),
             "(e) replay input changed after the replay: tools/src/x.rs")
    S_sub = sy.commit(S, {"docs/sub": ("gitlink", C1), "Challenge/sub": ("gitlink", C1)}, "submodules")
    negative("a submodule added outside the allowlist", check(S_sub, generate(S_sub)),
             "(e) replay input changed after the replay: Challenge/sub")

    # ---- (f) record
    def variant(name, lines=None, replay_files=None, subject_files=None, use_generate=True, manifest=None,
                needle="", rec_kw=None, mapping=None):
        rc = R if replay_files is None else sy.commit(R, replay_files, name + " (replay)")
        rec, _ = record(rc, lines, **(rec_kw or {}))
        s = sy.commit(rc, {REC: rec, **(subject_files or {})}, name)
        if manifest is not None:
            obj = manifest(s, rc, rec)
        elif use_generate:
            obj = generate(s, (mapping or MAPPING).replace(R, rc))
        else:
            obj = {**gm, "subject_commit": s}
        negative(name, check(s, obj), needle)

    tampered = [x.replace("Your solution is okay!", "Your solution is tampered") for x in log_lines()]
    variant("tampered log, header digest recomputed, manifest unchanged", tampered, use_generate=False,
            needle="T-1 (f) record_sha256")
    variant("tampered log, record_sha256 updated, log_sha256 not", tampered,
            manifest=lambda s, rc, rec: {**gm, "subject_commit": s, "entries": [
                {**e, "record_sha256": sha256(rec)} for e in gm["entries"]]}, needle="T-1 (f) log_sha256")
    variant("log changed after its digest was stated in the header", tampered,
            rec_kw={"digest": sha256(LOG_BYTES)}, needle="the header states the log digest")
    other = record(C2)[0]
    s_other = sy.commit(R, {REC: other}, "record of another commit")
    negative("record names another commit than replay_commit", check(s_other, generate(s_other)),
             f"the header names `make verify-all on {C2}`, not the replay_commit")
    variant("missing TYPE-OK line", [x for x in log_lines() if not x.startswith("TYPE-OK OscInt.proof1")],
            needle="0 line(s) `TYPE-OK OscInt.proof1 : OscInt.Statements.S1Statement`")
    variant("TYPE-OK only in the header and the watcher log",
            [x for x in log_lines() if not x.startswith("TYPE-OK OscInt.proof1")],
            rec_kw={"watcher": ["TYPE-OK OscInt.proof1 : OscInt.Statements.S1Statement", "process 1 has ended"]},
            needle="0 line(s) `TYPE-OK OscInt.proof1")
    variant("TYPE-OK twice", log_lines()[:3] + log_lines()[2:],
            needle="2 line(s) `TYPE-OK OscInt.proof1")
    BLOCK = len(STAGES) + 3  # "", "== verify-all", the nine stage lines, "RESULT PASS"
    fake = ["RESULT PASS"] + log_lines()[:-BLOCK] + ["", "== verify-all"] + \
        [f"{'FAIL' if s == 'lean' else 'PASS':<11} {s}" for s in STAGES] + ["RESULT FAIL"]
    variant("success phrase printed before a failing run", fake, needle="stage summary line 'FAIL        lean': FAIL")
    variant("partial nine-stage set (comparator missing)", [x for x in log_lines() if x != f"{'PASS':<11} comparator"],
            needle="stage comparator: 0 line(s)")
    partial = log_lines()[:-BLOCK] + ["", "== verify-all (partial: --only lean guard)", f"{'PASS':<11} guard",
                                      f"{'PASS':<11} lean", "RESULT PASS (partial run, not a full verification)"]
    variant("partial run (--only)", partial, needle="RESULT PASS (partial run")
    skipped = [x.replace(f"{'PASS':<11} stamp-verify", f"{'SKIPPED':<11} stamp-verify").replace(
        "RESULT PASS", "RESULT INCOMPLETE") for x in log_lines()]
    variant("skipped stage, RESULT INCOMPLETE", skipped, needle="stamp-verify': SKIPPED")
    variant("stage line not in the exact form", [x.replace(f"{'PASS':<11} guard", "PASS guard") for x in log_lines()],
            needle="is not in the exact form")
    variant("verify_all preflight failure line", log_lines()[:1] + ["verify-all: FAIL: the clone is shallow"] +
            log_lines()[1:], needle="verify_all reported")
    variant("header says another exit code", rec_kw={"exit_code": "2"}, needle="the header does not say `exit code 0`")
    variant("header does not say clean tree", rec_kw={"clean": "tree state unknown"},
            needle="the header does not say `clean tree`")
    variant("header speaks of a dirty tree", rec_kw={"clean": "clean tree, then a dirty tree"},
            needle="dirty or not clean")
    variant("unknown record format", rec_kw={"on": "make check on"}, use_generate=False,
            needle="unknown record format")
    variant("marker line twice", log_lines()[:2] + [LOG_MARKER.decode()] + log_lines()[2:], use_generate=False,
            needle="each marker line must occur exactly once")
    variant("commit line with another stamp",
            [x.replace(f"S1Statement matches its stamp {FREEZE}", "S1Statement matches its stamp stamps/x")
             for x in log_lines()], needle="T-1 (f) the log segment's lines beginning `commit: OscInt.Statements.S1")
    variant("comparator accepted against another stamp",
            [x.replace(f"comparator-T.json accepted against {CHAL}", "comparator-T.json accepted against stamps/x")
             for x in log_lines()], needle="the log segment's lines about comparator-T.json")
    variant("two comparator configurations list the theorem", replay_files={"comparator-U.json":
                                                                           config(["OscInt.proof1"])},
            needle="2 comparator configuration(s)")
    variant("no comparator configuration lists the theorem", replay_files={"comparator-T.json":
                                                                          config(["OscInt.proof2"])},
            needle="0 comparator configuration(s) at replay_commit")
    variant("comparator configuration is a symlink", replay_files={"comparator-T.json": ("link", "comparator.json")},
            needle="comparator-T.json at replay_commit")
    variant("no challenge pin", replay_files={PINS_PATH: PINS.replace(f"challenge:comparator-T.json {CHAL}\n".encode(),
                                                                       b"")},
            needle="0 line(s) `challenge:comparator-T.json <stamp>`")
    variant("challenge pinned twice", replay_files={PINS_PATH: PINS + f"challenge:comparator-T.json {CHAL}\n".encode()},
            needle="2 line(s) `challenge:comparator-T.json <stamp>`")
    S_ln = sy.commit(R, {REC: ("link", "../STATUS.md")}, "record as a symlink")
    negative("record is a symlink", check(S_ln, {**gm, "subject_commit": S_ln}), "a symbolic link (mode 120000)")
    S_dir = sy.commit(R, {REC + "/inner": REC_BYTES}, "record as a directory")
    negative("record is a directory", check(S_dir, {**gm, "subject_commit": S_dir}), "a tree where a file is expected")
    S_ex = sy.commit(R, {REC: ("exec", REC_BYTES)}, "record executable")
    negative("record is executable (mode 100755)", check(S_ex, {**gm, "subject_commit": S_ex}),
             "an executable file (mode 100755)")
    negative("record missing", check(R, {**gm, "subject_commit": R}), f"the record {REC} does not exist")

    # ---- (g) reviews and stamps
    negative("review hash differs", check(K, entry(reviews=[{**E0["reviews"][0], "sha256": H("x")}])),
             f"{PRE} has SHA-256")
    S_gl = sy.commit(S, {POST: ("gitlink", C1)}, "review as a submodule")
    negative("review is a submodule", check(S_gl, {**gm, "subject_commit": S_gl}), "a submodule (mode 160000)")
    negative("reviewer stamp missing", check(K, entry(reviews=[{**E0["reviews"][0],
                                                                "stamp": "stamps/20990101T000000Z-000000000000"}])),
             "the stamp directory stamps/20990101T000000Z-000000000000 does not exist")
    SD1 = f"stamps/20260101T120000Z-{C1[:12]}"
    variant("stamp manifest does not list the review",
            replay_files={f"{SD1}/{k}": v for k, v in sy.stamp_files(C1, COMMITS).items()},
            mapping=MAPPING.replace(f"{PRE}@{SD}", f"{PRE}@{SD1}"), needle=f"{SD1}/manifest.txt does not list {PRE}")
    S_rv = sy.commit(S, {POST: b"post-proof answers, edited after the stamp\n"}, "review edited after its stamp")
    negative("review edited after its stamp", check(S_rv, generate(S_rv)),
             f"the stamp manifest {SD}/manifest.txt lists")
    Y = sy.commit(C2, {"docs/y.md": b"y\n"}, "a stamped commit on a side branch")
    SDY = f"stamps/20260102T120000Z-{Y[:12]}"
    variant("stamp commit not an ancestor of the subject",
            replay_files={f"{SDY}/{k}": v for k, v in sy.stamp_files(Y, COMMITS).items()},
            mapping=MAPPING.replace(f"{PRE}@{SD}", f"{PRE}@{SDY}"), needle=f"is not an ancestor of the subject")
    SDB = "stamps/20260103T000000Z-badbadbadbad"
    variant("stamp manifest malformed", replay_files={f"{SDB}/manifest.txt": b"OSCINT-MANIFEST 2\ncommit x\n"},
            mapping=MAPPING.replace(f"{PRE}@{SD}", f"{PRE}@{SDB}"), needle="does not start with the line")
    SDL = "stamps/20260103T000000Z-111111111111"
    variant("stamp directory holds a symlink",
            replay_files={**{f"{SDL}/{k}": v for k, v in sy.stamp_files(C2, COMMITS).items()},
                          f"{SDL}/freetsa.tsr": ("link", "../x")},
            mapping=MAPPING.replace(f"{PRE}@{SD}", f"{PRE}@{SDL}"), needle=f"{SDL}/freetsa.tsr at the subject is a "
                                                                            "symbolic link")
    negative("no --stamp-tool", check(K, path=MP, tool=None), "stamp tokens not verified")
    negative("stamp tool rejects the tokens", check(K, path=MP, tool="bad"), "the stamp tool rejected")
    negative("stamp tool exits 0 without verifying", check(K, path=MP, tool="silent"),
             "the stamp tool exited 0 but did not report")

    # ---- usage and generate
    negative("candidate starting with '-'", check("-x", path=MP), "not a revision this tool accepts", code=2)
    negative("both --manifest-path and --manifest-file",
             _run_cli(["check", "--repo", sy.dir, "--candidate", K, "--manifest-path", MP, "--manifest-file", "x"]),
             "not allowed with argument", code=2)
    negative("--repo is not the top level of a work tree", check(K, path=MP, repo=os.path.join(sy.dir, ".git")),
             "--repo", code=2)
    existing = write(b"x", "existing.json")
    mp = write(MAPPING.encode(), "map-existing.tsv")
    negative("generate refuses an existing output",
             _run_cli(["generate", "--repo", sy.dir, "--subject", S, "--mapping", mp, "--output", existing]),
             "exists; generate never overwrites")
    with open(existing, "rb") as f:
        record_result("  (the existing output is unchanged)", f.read() == b"x")
    S_unk = sy.commit(R, {REC: record(R, on="make check on")[0]}, "unknown record format for generate")
    for name, subj, mapping, needle in [
        ("generate rejects a statement without proved_by", S, f"T-3\t{R}\t{REC}\t{POST}@{SD}\n", "gives no proved_by"),
        ("generate rejects a malformed mapping line", S, f"T-1\t{R}\t{REC}\n", "has 3 tab-separated field(s)"),
        ("generate rejects a duplicated label", S, f"T-1\t{R}\t{REC}\t{POST}@{SD}\n" * 2, "occurs twice"),
        ("generate rejects a review without a stamp", S, f"T-1\t{R}\t{REC}\t{POST}\n", "is not review_path@stamp_dir"),
        ("generate rejects an unknown record format", S_unk, MAPPING, "unknown record format"),
    ]:
        mp = write(mapping.encode(), f"map-{len(results)}.tsv")
        out = os.path.join(tmp, f"never-{len(results)}.json")
        negative(name, _run_cli(["generate", "--repo", sy.dir, "--subject", subj, "--mapping", mp, "--output", out]),
                 needle)
        if os.path.lexists(out):
            record_result(f"  ({name}: nothing written)", False, "an output was written")


if __name__ == "__main__":
    sys.exit(main())
