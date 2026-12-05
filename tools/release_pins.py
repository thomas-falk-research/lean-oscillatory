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
transaction: all of it happens or none of it. No git command of a run writes the index of the repository: the
new index is prepared privately, and installed and (if need be) put back by git's own lock protocol.
  Decision phase. Every refusal is decided here, before anything of the repository is written: the tag, the
    hash, the record rule, the managed lines, the check of the tree as it would be, the scope of the staged
    change as it would be (bytes, modes and entry types against HEAD), a path that is a symbolic link or no
    regular file (or lies below one), what `git add -A` would not stage (see "Changed" below), an index.lock,
    another command. `record-release` builds the candidate index in a private directory inside the git directory
    (<git-dir>/release-pins-probe: GIT_INDEX_FILE, GIT_OBJECT_DIRECTORY with the repository's own named in its
    info/alternates, GIT_OPTIONAL_LOCKS=0): there it runs `git add -A`, puts the bytes it would write on top, and
    judges the result with check_tree and staged_scope. A command holds the lock <git-dir>/release-pins-txn.lock
    (flock) from its first write to its last; the lock file and the private directory are removed at the end, and
    what a killed command left of them is removed by the next record-release, rewrite or recover. A refusal
    leaves the working tree, .git/index (byte for byte) and the object database as they were. Nothing is ever
    written to TMPDIR.
  Commit phase, in this order:
    1. create the journal <git-dir>/release-pins-txn/ (mkdir: a second transaction is refused);
    2. write journal.json (the command, its tag and commit; HEAD; for the index which file it is (relative to
       the git directory, or the resolved path GIT_INDEX_FILE names), its SHA-256 and modification time, the
       validated tree, the SHA-256 of the candidate index; for each file to replace its path, mode,
       modification time and the SHA-256 of its old and its new bytes; the record to create and the SHA-256 of
       its bytes), then backup/index and backup/<k> (the old bytes) and new/index, new/<k>, new/record (the
       candidate index and the new bytes), then, last, ARMED (the SHA-256 of journal.json). journal.json and
       ARMED are written under another name, flushed (fsync) and renamed, so each is there whole or not at all.
       NOTHING OUTSIDE THE JOURNAL DIRECTORY IS WRITTEN BEFORE ARMED EXISTS. A file or an index that no longer
       holds the bytes the decision was made on stops the run here;
    3. `record-release`: write the objects of the candidate index that HEAD does not have into the object
       database (`git hash-object -w`, checked with `git cat-file -e`). They are unreachable, and harmless, if
       the transaction is undone;
    4. replace each file: new bytes into <dir>/.<name>.release-pins-txn.new (exclusive create, the mode of the
       original, fsync); then the original is read once more, and if its bytes or its mode are no longer what the
       journal has (someone changed it since), the run stops and rolls back, leaving that file as it was found
       and saying so; then one rename over the original;
    5. create docs/release-notes/TAG.commit the same way (hard link from the temporary file: an existing path
       fails);
    6. `record-release`: complete the candidate index privately. A copy in the journal (index.next) is refreshed
       against the files as they now are (`git update-index --refresh` with GIT_INDEX_FILE on the copy: it fails
       if a file does not hold the bytes of its entry), and its tree must be the validated tree. So the index
       that is installed knows the files' sizes and times, as the one `git add -A` wrote did: `git status` and
       `git diff-files` find nothing to refresh. (Installing the candidate as built in the decision phase would
       leave the replaced files stat-dirty until git's next refresh; harmless, but not what the tool left
       before.) Then INSTALL is written: the SHA-256 of that index;
    7. install it by git's lock protocol: <index>.lock is created exclusively (a hard link to the complete
       index.next: the lock never holds a part; if a lock exists the run stops and rolls back). With the lock
       held, the live index is read again: if it is not, byte for byte, the index the decision was made on
       (another process ran `git add` meanwhile), the lock is removed and the run stops: the candidate is not
       installed over the other's index. (The rollback that follows keeps the journal if that index has an entry
       that is neither of before nor the transaction's: see "A competing git add" below.) Then the lock is
       renamed onto the index. What is installed is then read back
       through a private copy: its bytes are INSTALL's and
       its tree the validated one;
    8. write the marker FINISHED and rename the journal to release-pins-txn.done (the commit point), then
       remove it.
    `rewrite` does steps 1, 2, 4 and 8; its journal records HEAD and the branch too, and its rollback refuses
    if they moved.
  Rollback. An exception, a failed or timed-out git command, a tree other than the validated one, or SIGINT,
    SIGTERM, SIGHUP or SIGQUIT in steps 2 to 7 undoes the transaction before the process exits with 1. `recover`
    does the same from the journal a killed run left. A rollback first checks, and changes nothing unless all of
    this holds:
      - the journal is in every key and type one this tool writes; every path in it is a managed file of this
        definition, or the commit record of the journal's own tag holding the journal's own commit, a path HEAD
        does not have; ARMED names journal.json; every backup and every copy of new bytes has its recorded
        SHA-256, and the new bytes of a file are its old bytes with the managed lines set to the tag; no path
        is, or lies below, a symbolic link;
      - every file to restore holds exactly its old or its new bytes, and the record its new bytes (or is not
        there): a file changed since is never overwritten or removed, the message names it; so is a managed file
        whose permission bits were changed since (restoring it would undo the chmod: refused);
      - HEAD is the commit it was, on the branch it was on; the index this command acts on is the file the
        journal names. If it is not (a run under GIT_INDEX_FILE recovered without it, or the other way round),
        the refusal names both indexes and says to run `recover` again in the environment the journal was
        recorded under; that is a mistake of the environment and not a fault of the journal, so the refusal does
        not point to `--abandon`, and `recover --abandon` refuses too while it is the only obstacle;
      - the managed files are old and new in an order the protocol leaves (replaced in the journal's order, the
        record after them, INSTALL after the record; an undo, marked by UNDO in the journal, restores in the same
        order), so a single file or the record put back or removed by hand is seen;
      - every other tracked file holds the bytes of its entry in the candidate index, as it did when the run
        began (an unrelated file edited or removed since is reported; untracked files are not looked at). This
        is compared by object id, as described under "Bytes, not git's word";
      - the index is, byte for byte, the one of before or the one INSTALL names; or (git rewrites the index when
        it refreshes its cached file times, as `git status` does) every entry of it, with its bits, is an entry
        of the index of before, or of the candidate index. Any other index was changed by someone: refused;
      - no index.lock of another process exists (try again when it is gone; `recover --abandon` refuses too
        while that is all that stops `recover`). A lock that holds, whole, the index of before or the index to
        install is this transaction's own, left by a kill.
    Then it takes <index>.lock as git does (exclusively, a hard link to the whole index of before) and, with the
    lock held, reads the live index again: if it is no longer the index that was just checked, the lock is
    removed and the rollback refuses, the journal kept. Then it removes the temporary files, puts every
    replaced file back (a temporary file and one rename, with mode and modification
    time; a file that already holds its old bytes only gets its time back), removes the created record, and
    renames the lock onto the index if the index is not the one of before (with its modification time, which git
    compares with the files' times). Then FINISHED, the rename to release-pins-txn.done, the removal. Every
    state on the way is one the checks accept again, so a rollback that is killed or fails (disk full) is
    finished by the next `recover`. HEAD, the index (byte for byte) and the bytes, modes and modification times
    of every file the transaction touched are then as before.
  Bytes, not git's word. git decides what changed from its cache of file sizes and times and from the
    assume-unchanged and skip-worktree bits of an entry; a file edited without a change of size or time (with
    core.trustctime=false nothing else is compared) or behind such a bit is invisible to `git add`, `git status`
    and `git diff`. Where a decision rests on "the working tree is what the index holds", this tool therefore
    compares objects itself: the stage-0 entries of the index (`git ls-files -s`), HEAD's entries (`git ls-tree`),
    and the object id of the bytes on disk, which `git hash-object --stdin-paths` computes by reading each file
    and passing it through the clean filter of its path (so the id is the one `git add` would store, also with
    line-ending conversion or a filter; nothing is written). It does so
      - in the decision of `record-release`, for every entry of the candidate index that the run does not write
        (a difference git does not show is a refusal), and for an existing record: it counts as recorded only
        if HEAD, the index and the bytes on disk agree, and the refusal names the three;
      - in a rollback and in `recover`, for every tracked file the transaction does not own; the files it owns
        are classified old or new by the SHA-256 of their bytes and by their mode;
      - in `recover --clear-abandoned`, for every managed file and every commit record, with no unmerged and no
        hidden-flag entry among them.
    `check` reads the bytes of every tracked file of the working tree and judges those; it does not compare them
    with the index (a working tree under edit is its normal subject).
    Modes. Where core.fileMode is true (git's default) the executable bit of a file is compared with the mode of
    its entry in the same places, and a mode that differs is a difference like any other. A commit record must
    be staged as 100644; a managed file keeps the mode HEAD has for it (a changed mode is a refusal). With
    core.fileMode=false git does not read the bit and neither does this tool: only the modes of the entries are
    compared, with each other.
  A competing git add. If another process stages something while a `record-release` is in its commit phase, the
    run does not install its index (step 7) and rolls back. If the other's entry is of a file the transaction
    does not own, the rollback refuses as well, since it would have to write the index of before over that entry:
    the run exits 1 with the journal kept, the managed files new and the record present. That state is safe (the
    other's entry is intact; `check` and every command refuse and name `recover`) and it is left like this:
    `git diff --cached --name-only` names the entry; `git reset -q -- <path>` takes it back (for a file that was
    not tracked: `git rm --cached -- <path>`); then `tools/release_pins.py recover` restores the state of
    before, and the entry can be staged again. If the other process staged exactly the files the transaction had
    written, its index has the candidate's entries: the rollback then puts the index of before in its place
    together with the files, and says so.
  Not armed. A journal directory without ARMED is the trace of a run that had written nothing outside it. Without
    journal.json it is simply removed, whatever of its own parts it holds. With journal.json it is removed if
    every listed file still holds its old bytes and the record does not exist (someone may have removed ARMED);
    the index is not looked at, since git rewrites it on its own and this tool does not touch it before ARMED.
  Interruption (SIGKILL, power loss). The journal stays. While it exists (or release-pins-txn.done does), `check`,
    `rewrite` and `record-release` refuse and name `recover`. A file is at every moment the old or the new one,
    never truncated or partial; so is the index. A refusal of `recover` (exit 1) changes nothing and keeps the
    journal as evidence; it names what it found and how to take it back by hand (a moved HEAD: `git reset --soft
    <the commit named>`; an edited file: `git checkout -- <path>` or look at it), after which `recover` restores.
    `recover` exits 0 only if no journal, no remains and no abandoned transaction are left. A journal written by
    an earlier version of this tool (its "version" is not the one this tool writes) is refused like a damaged
    one, armed or not: recover with the version that wrote it, or put the files right by hand and use `recover
    --abandon`.
  Abandoning. `recover --abandon` is for a journal `recover` refuses for good. It is neither a rollback nor a
    completion, and no way around the check: it refuses (exit 1) if there is no journal or if `recover` can deal
    with it; otherwise it deletes nothing and restores nothing. It moves the journal, whole (with
    release-pins-txn.done, and an index.lock that is provably the transaction's), into a new directory
    <git-dir>/release-pins-txn.abandoned-<UTC time>-<n> (never an existing one), writes there ABANDONED.json (for
    each file, the record and the index: as before, as written, or neither, with the SHA-256s; overall pre, post,
    mixed or unknown; what recover said), prints that the checkout is NOT VERIFIED and exits 3. While such a
    directory exists, `check` fails and `rewrite` and `record-release` refuse, naming it. Only `recover
    --clear-abandoned NAME` removes it, and only if NAME holds the marker ABANDONED.json this tool wrote, no
    journal is open, the check passes, and the managed files and commit records of the working tree are what the
    index holds, in bytes and mode: the checkout has to be put right by hand first. No state is left that
    `recover`, or `recover --abandon` and a repair by hand, does not end. A
    quarantine directory that someone removes or renames by hand is outside the tool's control: removed, `check`
    judges the checkout as it is; renamed to another name of that prefix, or without that marker (whatever its
    name), `check` fails and says that the tool did not make it and that it is to be looked at and removed by
    hand; the tool never removes such a directory.
  What is tested and what is claimed. Recovery from a crash of the process is tested: SIGKILL and an injected
    I/O error at every mutating call of a run and of a recovery (tools/test_release_pins.py enumerates them),
    the four signals, a full disk. The instrument that checks "nothing live before ARMED" sees the calls Python
    makes and the git children it starts, not what a git child does inside: git itself may set a new
    modification time on loose objects it finds already present and on a shared index file, before the arming
    and in a run that refuses (no name, size or content changes). Durability after a power loss is not tested
    and not claimed beyond this: every
    file is flushed (fsync) before the rename that publishes it, and the directories after it; what a file
    system does with that is its own.
  Signals and time limits. SIGINT, SIGTERM, SIGHUP and SIGQUIT are handled from the start of `record-release` and
    `rewrite`. The handler only notes the signal; it takes effect at the next step boundary or in the wait for a
    git child (a loop of short waits; the child is ended and reaped first), never at an arbitrary instant inside
    the standard library. Every git child runs in a session and process group of its own: a signal sent to the
    tool's process group (Ctrl-C at a terminal, a cancelled CI job) reaches the tool, not the child. The tool
    ends the child itself, and everything in the child's group (a filter it started): SIGTERM, then SIGKILL. In
    a rollback the child is left to finish. (If the tool itself is killed with SIGKILL, a git child of that
    instant runs on to its end: see "Not guaranteed".) Before
    the journal exists it ends the run with nothing written, in the commit phase it
    starts the rollback. During a rollback, a `recover` and after the commit point signals are only noted:
    nothing but SIGKILL interrupts a rollback, and that leaves the journal for `recover`. The handlers are Python
    functions, so a git child starts with the default action for these signals (it does not inherit "ignore").
    From the end of the command to the exit of the process the four signals are blocked, so that one arriving
    during the shutdown of the interpreter does not change the exit status. A signal that arrives while Python
    is still starting, before the handlers exist, ends the process as it would any other (nothing was written).
    Three outcomes of a signal, each with its own message and exit status: before anything was changed, the run
    is cancelled (exit 4: nothing written, no journal); in the commit phase the transaction is rolled back (exit
    5; or, if the rollback itself fails, exit 6 with the journal kept for `recover`); after the commit point the
    transaction is complete and the run exits 0. Every git
    child is killed after RELEASE_PINS_GIT_TIMEOUT seconds (default 120); in the decision phase that ends the run
    (exit 1, nothing written), in the commit phase it starts the rollback, in a rollback it keeps the journal.
  Output and exit code. The exit code is 0 iff the transaction committed (or there was nothing to do). The
    result line goes to stdout, or to stderr if stdout cannot be written; a closed stdout does not change the
    exit code. If the journal's remains could not be removed after the commit point, the run still exits 0 and
    says so; `check` then refuses until `recover` has removed them.
  Changed against the tool before the transaction (it wrote in place, ran `git add -A`, then checked). The index
    a successful run leaves has the same entries (tested on the real tree). These states are now refusals, with
    nothing written:
      - a managed file whose index entry has the assume-unchanged or skip-worktree bit, or that lies outside a
        sparse-checkout definition; a record path outside it, or covered by a gitignore rule. (`git add -A`
        silently did not stage such a path: the old tool exited 0 and left it unstaged, or, for an ignored
        record, failed after it had written.)
      - a mode change of any file, an embedded repository (staged as a gitlink), a staged symbolic link: the
        old scope rule compared bytes only and let them through;
      - a missing docs/release-notes directory, a symbolic link on the way to a managed file or the record, an
        existing index.lock: the old tool failed half-way, or wrote through the link.
  Not guaranteed:
    - isolation from other writers. Another process (an editor, a git command) changing the checkout or the index
      during a run can make the run fail and roll back, or make a rollback refuse (an index.lock: try again; a
      file or an index changed: the way out above). An index update by a git command that keeps to git's lock
      protocol is detected (the index is read again with index.lock held) and never silently overwritten; a
      writer that ignores that protocol, or one that changes a working-tree file in the instant between the
      check and the rename, is out of scope: each managed file is read again last before its rename (step 4),
      and what was changed until then is not overwritten, but between that read and the rename an instant
      remains that no file system call closes; an edit made in it is replaced by the new bytes, and (if the
      run then rolls back) by the old ones. Two commands of this tool exclude each other, but only where flock
      exists; without flock, run `recover` only when no run is in progress;
    - the index.lock of a killed rollback in a repository that had no index file at all: it is empty, and is
      not told from another git's fresh lock;
    - atomicity on a file system without atomic rename over an existing file or without hard links, or
      durability where fsync does not reach the disk (the transaction is then still atomic against a killed
      process, not against power loss);
    - the inode: a replaced or restored file is a new file, and so is the installed or restored index. Owner,
      ACLs, extended attributes and hard links of the original are not carried over; the permission bits are.
      After a rollback git sees the restored files as stat-dirty (inode, ctime) until the index is refreshed
      (`git status`); their bytes and times are the old ones, and the index is left byte for byte;
    - the object database after a rollback: the objects of step 3, and the trees step 6 wrote, stay as
      unreachable objects (git gc removes them); nothing refers to them;
    - files of other names: a file another process creates during the run is not looked at;
    - a sparse checkout: every regular-file entry of the index must have its bytes in the working tree,
      because the tool does not take git's word (the skip-worktree bit) for a file that is not there.
      `record-release` refuses in any checkout that leaves tracked files out; run it in a full checkout, as the
      pins job does. This is intended, not narrowed to the managed files: the scope rule is about every path;
    - an unrelated file behind an assume-unchanged bit whose bytes ARE the entry's is accepted (the bit alone is
      refused only on a managed file or, in `--clear-abandoned`, on a managed file or a record);
    - line endings under core.autocrlf=true (or a text attribute) when a committed blob itself holds CRLF: `git
      add` leaves such a file alone, `git hash-object` converts it, so the tool sees a difference that is not
      one and refuses (a false refusal, never a false acceptance). Renormalise the file (`git add --renormalize`,
      commit) or run the job without that setting, as the pins job does;
    - core.fileMode=false: the executable bit of a working file is not compared (see "Modes");
    - a process that a git child started and that left the child's process group (a daemon) is not ended with
      it;
    - children after SIGKILL of the tool. A git child of that instant, and a filter it started, run on in their
      own session until they end by themselves; nothing bounds them any more (the time limit is the tool's, and
      the tool is dead), and a `recover` or a new run can take place while they still run. What such a child can
      write: objects into the object database (`git hash-object -w`; unreachable, harmless); the private index
      and objects of <git-dir>/release-pins-probe (the decision's `git add -A`), if that directory still or
      again exists; the journal's own index.next (the `git update-index --refresh` of step 6), if that file
      still or again exists. In the last two cases a later run whose private file the late child rewrites
      checks what it then holds against the bytes on disk and the validated tree, and fails and rolls back
      rather than install it. What it cannot write: the index of the repository (no git command of a run that
      writes an index has the repository's as its index) and the files of the working tree (no git command of
      a run writes there). The tests pin
      this at three boundaries (a child held in the decision's `git add -A` by a clean filter; held before the
      object write after ARMED; held before the refresh of the candidate after the record was written): the
      tool is killed, `recover` runs while the child lives, the child then finishes, and HEAD, the index and
      every file are compared each time. They do not cover every interleaving, nor a filter or hook that
      itself writes into the repository;
    - `recover` on another index than the run's (GIT_INDEX_FILE): refused, as described under "Rollback", until
      it is run in the environment of the interrupted command; the tool does not guess which index was meant.
  FAULT_ENV names an environment variable that is a test hook (see _fault); it does nothing unless set.

Usage:
  tools/release_pins.py check [REPO]       exit 0 iff every managed line names the latest recorded release and
                                           every pin of a tracked file is classified; writes nothing
  tools/release_pins.py rewrite TAG [REPO] set every managed line to TAG, as one transaction without the index;
                                           writes nothing if TAG is not vX.Y.Z or a managed line is missing,
                                           duplicated or malformed; idempotent
  tools/release_pins.py record-release TAG SHA [REPO]
                                           the post-release pins job, as one transaction: decide everything first
                                           (an existing docs/release-notes/TAG.commit must already hold SHA: a
                                           record is never rewritten; the tree as it would be must pass the check;
                                           the staged change against HEAD must be that record plus managed lines
                                           set to TAG and nothing else), then write the record and the managed
                                           lines and install the index that stages them; a refusal writes nothing
  tools/release_pins.py recover [REPO]     roll back the transaction of a leftover journal, after checking that
                                           the journal and the repository are what an interrupted run leaves;
                                           without a journal, nothing
  tools/release_pins.py recover --abandon [REPO]
                                           move a journal `recover` refuses into a quarantine directory, restore
                                           nothing; exit 3; the checkout then counts as not verified
  tools/release_pins.py recover --clear-abandoned NAME [REPO]
                                           remove that quarantine directory, if the checkout is in order
  tools/release_pins.py files              the files that hold managed lines, one per line, sorted
Exit: 0 pass; 1 a check failed, a command refused, or a transaction failed and was rolled back; 2 usage error;
3 `recover --abandon` moved a journal aside (the checkout is not verified); 4 cancelled by a signal before anything
was changed; 5 interrupted by a signal in the commit phase and rolled back; 6 the same, but the rollback did not
finish and the journal is kept for `recover`.
"""
import fnmatch
import hashlib
import json
import os
import re
import select
import selectors
import shutil
import signal
import stat
import subprocess
import sys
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


JOURNAL = "release-pins-txn"                 # a directory of the git directory, while a transaction is open
DONE = JOURNAL + ".done"                     # the journal of a finished transaction, for the moment of its removal
LOCK = JOURNAL + ".lock"                     # the flock file of a running record-release, rewrite or recover
PROBE = "release-pins-probe"                 # the private directory of a running command, in the git directory
NEW_SUFFIX = ".release-pins-txn.new"         # the temporary file of a replacement: <dir>/.<name><suffix>
OLD_SUFFIX = ".release-pins-txn.old"         # the temporary file of a restore
FAULT_ENV = "RELEASE_PINS_TEST_FAULT"        # test only, see _fault
TIMEOUT_ENV = "RELEASE_PINS_GIT_TIMEOUT"     # seconds a git child may run (default 120)
RECORD = re.compile(r"docs/release-notes/" + TAG + r"\.commit")
FINISHED = ("committed", "rolled back", "never armed")     # the contents of the marker FINISHED
ABANDONED = JOURNAL + ".abandoned-"          # + <UTC time>-<n>: a journal moved aside by `recover --abandon`
JOURNAL_NAMES = {"journal.json": "file", "journal.json.tmp": "file", "ARMED": "file", "ARMED.tmp": "file",
                 "backup": "dir", "new": "dir", "INSTALL": "file", "INSTALL.tmp": "file", "index.next": "file",
                 "index.next.lock": "file", "index.restore": "file", "UNDO": "file", "UNDO.tmp": "file",
                 "FINISHED": "file", "FINISHED.tmp": "file"}
ABANDON = ("By hand: put the repository in the state you want and run `recover` again; if it still refuses, "
           "`tools/release_pins.py recover --abandon` moves the journal aside as evidence (the checkout then counts "
           "as not verified until `recover --clear-abandoned`).")
EXIT_ABANDONED = 3                           # `recover --abandon` did what it says: neither a pass nor a refusal
EXIT_CANCELLED = 4                           # a signal before anything was changed: nothing written, no journal
EXIT_INTERRUPTED = 5                         # a signal in the commit phase: the transaction was rolled back
EXIT_INTERRUPTED_KEPT = 6                    # ... and the rollback did not finish: the journal is kept for recover
_SIGNALS = tuple(getattr(signal, n) for n in ("SIGINT", "SIGTERM", "SIGHUP", "SIGQUIT") if hasattr(signal, n))
_HEX64 = re.compile(r"[0-9a-f]{64}")
_OID = re.compile(r"[0-9a-f]{40}(?:[0-9a-f]{24})?")


class TransactionError(Exception):
    """The commit phase failed. rolled_back: every change was undone and the journal is gone; otherwise the
    journal is kept for `recover`."""

    def __init__(self, message, rolled_back, signal_name=None):
        super().__init__(message)
        self.rolled_back, self.signal_name = rolled_back, signal_name

    def exit_code(self):
        return 1 if self.signal_name is None else EXIT_INTERRUPTED if self.rolled_back else EXIT_INTERRUPTED_KEPT


class Interrupted(Exception):
    """SIGINT, SIGTERM, SIGHUP or SIGQUIT. In the decision phase nothing was written; in the commit phase it
    starts the rollback."""


class _Abort(Exception):
    """A failure inside the commit phase or a rollback (a git command, a comparison, a journal that is not what
    this tool wrote, a state that is not one this tool left)."""


class _Wait(_Abort):
    """A refusal that ends by itself: another git command holds index.lock, or changed the index at this instant.
    Nothing is wrong with the journal; `recover --abandon` does not act on it."""


class _OtherIndex(_Abort):
    """A refusal the caller can put right: this command runs on another index than the journal was recorded on
    (GIT_INDEX_FILE is not what it was). Nothing is wrong with the journal; `recover --abandon` does not act on
    it."""


def _faults():
    return dict(s.partition(":")[::2] for s in os.environ.get(FAULT_ENV, "").split(",") if s)


def _fault(point):
    """TEST ONLY. Inert unless the environment variable RELEASE_PINS_TEST_FAULT is set, to `<point>:<action>`
    (several, separated by commas): at that step boundary of the commit phase or of a rollback the process raises
    an exception (`raise`), kills itself with SIGKILL (`kill`) or sends itself a signal (`term`, `int`, `hup`,
    `quit`). tools/test_release_pins.py uses it to test rollback and recovery; nothing else may set the
    variable."""
    _checkpoint()                             # every step boundary is also a point where a signal takes effect
    action = _faults().get(point) if os.environ.get(FAULT_ENV) else None
    if not action:
        return
    if action == "kill":
        os.kill(os.getpid(), signal.SIGKILL)
    if action in ("term", "int", "hup", "quit"):
        os.kill(os.getpid(), getattr(signal, "SIG" + action.upper()))
        for _ in range(200):                  # the handler has run when the flag is set, or the signal is blocked
            if _sig["pending"] is not None or _sig["blocked"]:
                break
            time.sleep(0.005)
        _checkpoint()
        if _sig["defer"]:
            return                            # in a rollback or after the commit point a signal is only noted
    raise RuntimeError(f"injected fault at {point}")


def _timeout():
    try:
        return max(1.0, float(os.environ.get(TIMEOUT_ENV, "120")))
    except ValueError:
        return 120.0


def _signal_group(p, signum):
    """Send signum to the process group of a git child (it leads its own: see _run_git), or to the child alone
    where there are no process groups. Only called while the child is not reaped, so the number is still its."""
    try:
        if hasattr(os, "killpg"):
            os.killpg(p.pid, signum)
        else:
            p.send_signal(signum)
    except (ProcessLookupError, PermissionError):
        pass


def _end_child(p):
    """End a git child and everything in its process group (a filter or a hook it started) for good, reap it, and
    let go of its pipes. SIGTERM to the group, up to two seconds for the child to end (it is looked at without
    being reaped, so its process group cannot be another's meanwhile), then SIGKILL to the group: none survives."""
    try:
        if p.returncode is None:
            _signal_group(p, signal.SIGTERM)
            deadline = time.monotonic() + 2
            while time.monotonic() < deadline:
                if hasattr(os, "waitid"):
                    if os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None:
                        break
                    time.sleep(0.01)
                else:
                    try:
                        p.wait(2)
                    except subprocess.TimeoutExpired:
                        pass
                    break
            if p.returncode is None:
                _signal_group(p, signal.SIGKILL)
            p.wait()
    finally:
        for pipe in (p.stdin, p.stdout, p.stderr):
            try:
                if pipe is not None:
                    pipe.close()
            except OSError:
                pass


def _stopping(deadline):
    """Whether the wait for a git child ends here: a signal is pending (see _checkpoint) or the time limit passed."""
    return (_sig["pending"] is not None and not _sig["defer"]) or time.monotonic() > deadline


def _exchange(p, data, deadline, fed):
    """(stdout, stderr) of the git child p once it has been given all of data (if any), both of its pipes have
    ended and it has exited; None as soon as _stopping, looked at after every wait of at most 0.1 s that leaves the
    exchange unfinished. fed[0]: the bytes of data written so far (named in the error of a run that was ended).
    POSIX only (selectors on pipes).

    Its own loop, not Popen.communicate(timeout=0.1) called again after each TimeoutExpired: up to Python 3.12 (the
    python3 of the CI runner is 3.12.3) a communicate() called again does not go on writing the input
    (Lib/subprocess.py registers stdin for writing only `if self.stdin and input`, and input is None from the second
    call on), so the part of data that had not gone into the pipe within the first 0.1 s was never written and
    stdin was never closed. `git hash-object --stdin-paths` with the paths of the whole tree (about 270 kB, more
    than a pipe holds) then waited for the rest of its input until the time limit ended it (main at 406e3fa, CI run
    47306163468, job quick)."""
    view, written = memoryview(data or b""), 0
    chunks = {p.stdout: [], p.stderr: []}
    with (selectors.PollSelector if hasattr(selectors, "PollSelector") else selectors.SelectSelector)() as sel:
        if p.stdin is not None:
            if len(view):
                sel.register(p.stdin, selectors.EVENT_WRITE)
            else:
                p.stdin.close()
        for pipe in (p.stdout, p.stderr):
            sel.register(pipe, selectors.EVENT_READ)
        while sel.get_map():
            for key, _ in sel.select(0.1):
                if key.fileobj is p.stdin:
                    try:      # at most PIPE_BUF bytes: a write the selector reported ready for does not block
                        written += os.write(key.fd, view[written:written + getattr(select, "PIPE_BUF", 512)])
                        fed[0] = written
                    except BrokenPipeError:   # the child stopped reading: its exit code and stderr say why
                        written = len(view)
                    if written >= len(view):
                        sel.unregister(p.stdin)
                        p.stdin.close()
                else:
                    chunk = os.read(key.fd, 32768)
                    if chunk:
                        chunks[key.fileobj].append(chunk)
                    else:
                        sel.unregister(key.fileobj)
                        key.fileobj.close()
            if sel.get_map() and _stopping(deadline):
                return None
    while True:
        try:
            p.wait(0.1)
            return b"".join(chunks[p.stdout]), b"".join(chunks[p.stderr])
        except subprocess.TimeoutExpired:
            if _stopping(deadline):
                return None


def _communicate_loop(p, data, deadline, fed):
    """_exchange where selectors do not work on pipes (not POSIX): Popen.communicate in waits of 0.1 s. There the
    first call writes all of data and closes stdin before it waits (a blocking write), so nothing is lost."""
    first = True
    while True:
        try:
            return p.communicate(data if first else None, timeout=0.1)
        except subprocess.TimeoutExpired:
            first, fed[0] = False, len(data or b"")
            if _stopping(deadline):
                return None


def _run_git(repo, args, env=None, data=None, error=SystemExit):
    """(exit code, stdout, stderr) of a git command. The wait for it is a loop of short waits (_exchange): a signal
    that arrived (see _checkpoint) or the time limit ends the child and its process group, and the child is reaped
    before the error is raised."""
    _checkpoint()
    # its own session: a signal sent to the tool's process group (Ctrl-C at a terminal, a cancelled CI job) reaches
    # the tool only, which then ends the child itself (_end_child) or, in a rollback, lets it finish
    p = subprocess.Popen(["git", "-C", repo, *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env,
                         stdin=subprocess.PIPE if data is not None else subprocess.DEVNULL,
                         start_new_session=os.name == "posix")
    deadline, fed = time.monotonic() + _timeout(), [0]
    try:
        result = (_exchange if os.name == "posix" else _communicate_loop)(p, data, deadline, fed)
    except BaseException:
        _end_child(p)
        raise
    if result is None:
        _end_child(p)
        _checkpoint()
        given = "" if data is None else f" ({fed[0]} of the {len(data)} bytes of its input written)"
        raise error(f"release-pins: git {' '.join(args)} did not end within {_timeout():g} s "
                    f"({TIMEOUT_ENV}){given}; it was ended") from None
    return p.returncode, result[0], result[1]


def _git(repo, *args, ok=(0,), env=None, data=None, error=SystemExit):
    rc, out, err = _run_git(repo, args, env, data, error)
    if rc not in ok:
        raise error(f"release-pins: git {' '.join(args)} failed: {err.decode(errors='replace').strip()}")
    return out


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
# The transaction (module docstring, "Transaction"). Decision: _decide. Commit: _commit. Undo: _rollback.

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


def _write_new(path, data, mode=None, mtime_ns=None):
    """A new file holding data, flushed to disk: exclusive create (an existing path is an error), then exactly
    `mode` (default: 0666 under the umask, as open() gives a new file) and, if given, that modification time."""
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
    if mtime_ns is not None:
        os.utime(path, ns=(mtime_ns, mtime_ns))


def _write_atomic(path, data):
    """path holds data, or is as it was: written as <path>.tmp, flushed, renamed."""
    if _lstat(path + ".tmp") is not None:
        os.unlink(path + ".tmp")
    _write_new(path + ".tmp", data)
    os.replace(path + ".tmp", path)
    _fsync_dir(os.path.dirname(path))


def _put(path, data, mode, temp, point=None, mtime_ns=None, guard=None):
    """path holds data with mode (and, if given, that modification time), atomically: a reader sees the old file
    or the new one, never a part. A file already at temp must have been checked to be this tool's. guard: called
    last before the rename (it raises if the file to replace is no longer the one that was decided on)."""
    if _lstat(temp) is not None:
        os.unlink(temp)
    _write_new(temp, data, mode, mtime_ns)
    if point:
        _fault(point)
    if guard:
        guard()
    os.replace(temp, path)
    _fsync_dir(os.path.dirname(path))


def _remove_tree(path):
    """Remove a file, a symbolic link (not what it points to) or a directory tree; nothing if there is none."""
    st = _lstat(path)
    if st is None:
        return
    if not stat.S_ISDIR(st.st_mode):
        os.unlink(path)
        return
    for base, dirs, files in os.walk(path, topdown=False):
        for name in files:
            os.unlink(os.path.join(base, name))
        for name in dirs:
            full = os.path.join(base, name)
            os.unlink(full) if os.path.islink(full) else os.rmdir(full)
    os.rmdir(path)


def _temp(path, suffix):
    d, name = os.path.split(path)
    return os.path.join(d, "." + name + suffix)


def _git_dir(repo):
    return os.fsdecode(_git(repo, "rev-parse", "--absolute-git-dir")).rstrip("\n")


def _git_path(repo, name, error=SystemExit):
    out = _git(repo, "rev-parse", "--git-path", name, error=error)
    return os.path.join(os.path.abspath(repo), os.fsdecode(out).rstrip("\n"))


def _index_identity(repo, gitdir, error=SystemExit):
    """(path of the index this command acts on, its identity for the journal): the path relative to the git
    directory if it lies in it (so a repository that was moved as a whole is still the same), else the resolved
    absolute path (GIT_INDEX_FILE names another file)."""
    path = _git_path(repo, "index", error)
    real, base = os.path.realpath(path), os.path.realpath(gitdir)
    inside = os.path.commonpath([real, base]) == base
    return path, ("<git-dir>/" + os.path.relpath(real, base).replace(os.sep, "/")) if inside else real


def _stage0(listing):
    """(path -> (mode, object id) of the stage-0 entries, unmerged paths) of a `git ls-files -s -z` listing."""
    entries, unmerged = {}, set()
    for rec in listing.split(b"\0"):
        if rec:
            meta, path = rec.split(b"\t", 1)
            mode, oid, stage = meta.decode().split()
            if stage == "0":
                entries[os.fsdecode(path)] = (mode, oid)
            else:
                unmerged.add(os.fsdecode(path))
    return entries, unmerged


def _work_oids(repo, paths, env=None, error=SystemExit):
    """path -> the object id of the bytes that are in the working tree now, None where the path is no regular
    file. `git hash-object --stdin-paths` reads each file itself and passes it through the clean filter of its
    path, so the id is the one `git add` would store; nothing is written (no -w), and nothing is taken from the
    index: not its entries, not its cache of file sizes and times, not its assume-unchanged or skip-worktree bits."""
    there = []
    for path in paths:
        st = _lstat(os.path.join(repo, path))
        if st is not None and stat.S_ISREG(st.st_mode):
            if "\n" in path:
                raise error(f"release-pins: a line break in the path {path!r}")
            there.append(path)
    oids = {path: None for path in paths}
    if there:
        # git reads a line that begins with a double quote as a C-style quoted path: quote such a path
        lines = [b'"' + os.fsencode(path).replace(b"\\", b"\\\\").replace(b'"', b'\\"') + b'"'
                 if path.startswith('"') else os.fsencode(path) for path in there]
        out = _git(repo, "hash-object", "--stdin-paths", env=env, error=error,
                   data=b"".join(line + b"\n" for line in lines)).decode().split()
        if len(out) != len(there):
            raise error("release-pins: git hash-object --stdin-paths gave another number of ids than paths")
        oids.update(zip(there, out))
    return oids


def _modes_count(repo, env=None, error=SystemExit):
    """Whether the executable bit of a file in the working tree means something here: core.fileMode, true unless
    the repository says otherwise (git sets it to false where the file system does not keep the bit)."""
    rc, out, err = _run_git(repo, ["config", "--type=bool", "--get", "core.filemode"], env, error=error)
    if rc not in (0, 1):
        raise error(f"release-pins: git config core.filemode failed: {err.decode(errors='replace').strip()}")
    return out.decode().strip() != "false"


def _work_mode(repo, path):
    """The mode git would give the regular file at path (100755 if its owner may execute it, else 100644); None
    if the path is no regular file."""
    st = _lstat(os.path.join(repo, path))
    if st is None or not stat.S_ISREG(st.st_mode):
        return None
    return "100755" if st.st_mode & 0o100 else "100644"


def _not_as_indexed(repo, entries, skip, env=None, error=SystemExit):
    """(path, what the working tree holds or None, what the entry holds) for every regular-file entry, not in skip,
    whose file in the working tree is not the entry's: its bytes (compared by object id, never by what git's
    status says) or, where core.fileMode is true, its mode. What is held is named by the object id, with the
    mode where the modes differ."""
    regular = sorted(p for p, (mode, _) in entries.items() if mode in ("100644", "100755") and p not in skip)
    work = _work_oids(repo, regular, env, error)
    modes = _modes_count(repo, env, error) if regular else False
    out = []
    for p in regular:
        mode = _work_mode(repo, p) if modes else None
        if work[p] is not None and mode is not None and mode != entries[p][0]:
            out.append((p, f"{work[p]} with mode {mode}", f"{entries[p][1]} with mode {entries[p][0]}"))
        elif work[p] != entries[p][1]:
            out.append((p, work[p], entries[p][1]))
    return out


def journal_problem(repo):
    """None, or why nothing may run: the journal of an unfinished transaction, or the remains of a finished one,
    are in the git directory. Read-only."""
    return _journal_at(_git_dir(repo))


def _journal_at(gitdir):
    jdir, done = os.path.join(gitdir, JOURNAL), os.path.join(gitdir, DONE)
    if _lstat(jdir) is not None:
        return (f"a transaction journal exists ({jdir}): a record-release or rewrite was interrupted, or is "
                "running; run `tools/release_pins.py recover` first")
    if _lstat(done) is not None:
        return (f"{done} exists: the remains of a finished transaction, or something else of that name; run "
                "`tools/release_pins.py recover` first")
    for name in _quarantines(gitdir):
        return (f"{os.path.join(gitdir, name)} exists: a transaction that was abandoned, not undone and not "
                "finished. The checkout is not verified. Put it right by hand (the file ABANDONED.json there says "
                f"what state it was left in), then `tools/release_pins.py recover --clear-abandoned {name}`")
    for name in sorted(n for n in os.listdir(gitdir) if n.startswith(ABANDONED)):
        return (f"{os.path.join(gitdir, name)} exists: it is named like an abandoned transaction, but this tool "
                "did not make it (its directories are named <UTC time>-<n> and hold the file ABANDONED.json it "
                "writes, with that time; an empty one may be what a killed `recover --abandon` left). Look at it, "
                "and remove or rename it by hand")
    return None


def _quarantines(gitdir):
    """The directories `recover --abandon` made, sorted: a real directory named <prefix><UTC time>-<n> that holds
    the marker ABANDONED.json this tool writes, with that time. Nothing else of that prefix is the tool's, and
    nothing else is ever removed by `recover --clear-abandoned`."""
    found = []
    for n in sorted(os.listdir(gitdir)):
        m = re.fullmatch(re.escape(ABANDONED) + r"([0-9]{8}T[0-9]{6}Z)-[0-9]+", n)
        st = _lstat(os.path.join(gitdir, n))
        if m is None or st is None or not stat.S_ISDIR(st.st_mode):
            continue
        try:
            _, text = _regular_bytes(os.path.join(gitdir, n, "ABANDONED.json"))
            mark = json.loads(text.decode("utf-8")) if text is not None else None
        except (OSError, UnicodeDecodeError, ValueError, RecursionError):
            mark = None
        if type(mark) is dict and mark.get("abandoned_at") == m.group(1) and type(mark.get("recover_said")) is str \
                and mark.get("overall") in ("pre", "post", "mixed", "unknown") \
                and mark.get("journal") in ("valid", "unreadable", "none"):
            found.append(n)
    return found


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


# --- signals -------------------------------------------------------------------------------------------------
_sig = {"depth": 0, "old": {}, "defer": False, "pending": None, "blocked": False}


def _on_signal(signum, _frame):
    """The handler only notes the signal. Nothing is raised from here: an exception at an arbitrary instant, inside
    the standard library's process handling, has left the tool hanging."""
    if _sig["pending"] is None:
        _sig["pending"] = signum


def _checkpoint():
    """Where a noted signal takes effect: at the step boundaries and in the wait for a git child. The first one
    raises Interrupted, once; in a rollback, a recovery and after the commit point (_defer_signals) none does."""
    if _sig["pending"] is not None and not _sig["defer"]:
        _sig["defer"] = True                  # one interruption starts the rollback; a second one does not stop it
        raise Interrupted(signal.Signals(_sig["pending"]).name)


def _defer_signals():
    """From here on a signal is only noted. The handlers stay Python functions: a child process starts with the
    default action for these signals, not with 'ignore'."""
    _sig["defer"] = True


def _block_signals():
    """From here to the end of the process the four signals are held back by the signal mask (where the platform
    can): the command has done its work and no child follows, and a signal during the shutdown of the interpreter
    must not turn the exit status of a run that committed."""
    if hasattr(signal, "pthread_sigmask") and threading.current_thread() is threading.main_thread():
        signal.pthread_sigmask(signal.SIG_BLOCK, _SIGNALS)
        _sig["blocked"] = True


class _signals:
    """While open (it nests), SIGINT, SIGTERM, SIGHUP and SIGQUIT raise Interrupted, once. keep: do not put the
    earlier handlers back at the end (the command line: after a commit or a rollback a late signal must not turn
    the exit code of a process that is about to report and exit)."""

    def __init__(self, keep=False):
        self.keep = keep

    def __enter__(self):
        _sig["depth"] += 1
        if _sig["depth"] == 1 and threading.current_thread() is threading.main_thread():
            _sig["defer"], _sig["pending"] = False, None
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


# --- the lock of a command, and its private directory -----------------------------------------------------------
class _Session:
    """One record-release, rewrite or recover: it holds the lock <git-dir>/release-pins-txn.lock (flock: released
    when the process ends, however it ends; where there is no flock, nothing is held) from before its first write
    to after its last, and it owns the private directory <git-dir>/release-pins-probe. Both are removed at the
    end; what a killed command left of them is removed at the start of the next. Raises ValueError if another
    command holds the lock, or the lock cannot be taken."""

    def __init__(self, repo):
        self.repo, self.gitdir, self.fd = repo, _git_dir(repo), None
        self.jdir, self.done = os.path.join(self.gitdir, JOURNAL), os.path.join(self.gitdir, DONE)
        self.probe = os.path.join(self.gitdir, PROBE)

    def __enter__(self):
        path = os.path.join(self.gitdir, LOCK)
        while fcntl is not None:
            try:
                fd = os.open(path, os.O_RDWR | os.O_CREAT, 0o666)
            except OSError as e:
                raise ValueError(f"cannot open the lock {path}: {e}") from None
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                os.close(fd)
                raise ValueError("another release-pins command is running in this repository") from None
            except OSError as e:
                os.close(fd)
                raise ValueError(f"cannot take the lock {path} (flock: {e})") from None
            st = _lstat(path)
            if st is not None and st.st_ino == os.fstat(fd).st_ino:
                self.fd = fd
                break
            os.close(fd)                      # the holder before us removed the file: lock the new one
        try:
            _remove_tree(self.probe)          # of a killed command
        except BaseException:
            self.__exit__()
            raise
        return self

    def __exit__(self, *exc):
        try:
            _remove_tree(self.probe)
        except OSError:
            pass
        if self.fd is not None:
            try:
                os.unlink(os.path.join(self.gitdir, LOCK))
            except OSError:
                pass
            os.close(self.fd)
            self.fd = None


class _Probe:
    """A private index and a private object directory (the repository's own as an alternate, named in the private
    directory's info/alternates), in the session's private directory inside the git directory: what git commands
    run with .env read and write there, and neither the index nor the object database of the repository changes.
    index: the bytes of the private index (default: the repository's index now). The private index keeps the
    modification time of the index it copies: git trusts the cached size and time of an entry only if the entry
    is older than the index file, so a copy with a new time would hide a file that was changed, without a change
    of size, in the second the index was written. error: what a failing git raises."""

    def __init__(self, session, error=SystemExit, index=None, mtime_ns=None):
        self.repo, self.error, self.dir = session.repo, error, session.probe
        try:
            _remove_tree(self.dir)
            os.mkdir(self.dir)
            self.index = os.path.join(self.dir, "index")
            self.index_sha256, self.index_mtime_ns = None, mtime_ns
            if index is None:
                real = _git_path(self.repo, "index", error)
                if _lstat(real) is not None:
                    with open(real, "rb") as fh:
                        st = os.fstat(fh.fileno())
                        index = fh.read()
                    self.index_mtime_ns = st.st_mtime_ns
            if index is not None:
                self.index_sha256 = _sha256(index)
                _write_new(self.index, index, None, self.index_mtime_ns)
            objects = os.path.join(self.dir, "objects")
            os.makedirs(os.path.join(objects, "info"))
            alternate = _git_path(self.repo, "objects", error)
            if "\n" in alternate:               # one path a line; an absolute path needs no quoting there
                raise error("release-pins: a line break in the path of the object directory")
            with open(os.path.join(objects, "info", "alternates"), "w", encoding="utf-8",
                      errors="surrogateescape") as fh:
                fh.write(alternate + "\n")
            self.env = dict(os.environ, GIT_INDEX_FILE=self.index, GIT_OBJECT_DIRECTORY=objects,
                            GIT_OPTIONAL_LOCKS="0")
        except BaseException:
            self.close()
            raise

    def git(self, *args, ok=(0,), data=None):
        return _git(self.repo, *args, ok=ok, env=self.env, data=data, error=self.error)

    def tree(self):
        """The tree of the private index, or None if it cannot be written as one (unmerged entries)."""
        rc, out, _ = _run_git(self.repo, ["write-tree"], self.env, error=self.error)
        return out.decode().strip() if rc == 0 else None

    def entries(self):
        """Every entry of the private index: tag (with the assume-unchanged and skip-worktree bits), mode, object,
        stage, path."""
        return self.git("ls-files", "-s", "-v", "-z")

    def close(self):
        try:
            _remove_tree(self.dir)
        except OSError:
            pass

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


# --- the journal ----------------------------------------------------------------------------------------------
def _valid_journal(text, managed=MANAGED):
    """The journal of journal.json's bytes if it is, in every key and type, one this tool writes for this
    definition; raises _Abort otherwise. Every path in it is a managed file, or the commit record of the
    journal's own tag holding the journal's own commit."""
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
    ok = keys(j, "version", "command", "tag", "sha", "head", "ref", "index", "replace", "create") \
        and (j["ref"] is None or (type(j["ref"]) is str and j["ref"].startswith("refs/"))) \
        and type(j["version"]) is int and j["version"] == 4 and j["command"] in ("record-release", "rewrite") \
        and type(j["tag"]) is str and re.fullmatch(TAG, j["tag"]) is not None \
        and (j["head"] is None or hexa(j["head"], _OID)) and type(j["replace"]) is list and type(j["create"]) is list
    if ok and j["index"] is not None:
        i = j["index"]
        ok = keys(i, "existed", "path", "sha256", "mtime_ns", "tree", "candidate_sha256", "candidate_mtime_ns") \
            and type(i["path"]) is str and (i["path"].startswith("<git-dir>/") or os.path.isabs(i["path"])) \
            and type(i["existed"]) is bool and hexa(i["tree"], _OID) and hexa(i["candidate_sha256"], _HEX64) \
            and number(i["candidate_mtime_ns"], 2 ** 63) \
            and ((hexa(i["sha256"], _HEX64) and number(i["mtime_ns"], 2 ** 63)) if i["existed"]
                 else (i["sha256"] is None and i["mtime_ns"] is None))
    if ok:
        ok = all(keys(e, "path", "sha256", "mode", "mtime_ns", "new_sha256") and type(e["path"]) is str
                 and e["path"] in managed_files(managed) and hexa(e["sha256"], _HEX64)
                 and hexa(e["new_sha256"], _HEX64) and number(e["mode"], 0o7777) and number(e["mtime_ns"], 2 ** 63)
                 for e in j["replace"]) \
            and len({e["path"] for e in j["replace"]}) == len(j["replace"]) and len(j["create"]) <= 1 \
            and all(keys(e, "path", "new_sha256") and type(e["path"]) is str and hexa(e["new_sha256"], _HEX64)
                    for e in j["create"])
    if ok and j["command"] == "rewrite":
        ok = j["index"] is None and not j["create"] and j["sha"] is None
    elif ok:
        ok = j["index"] is not None and j["head"] is not None and type(j["sha"]) is str \
            and re.fullmatch(r"[0-9a-f]{40}", j["sha"]) is not None \
            and all(e["path"] == f"docs/release-notes/{j['tag']}.commit"
                    and e["new_sha256"] == _sha256((j["sha"] + "\n").encode("ascii")) for e in j["create"])
    if not ok:
        raise _Abort("journal.json is not a journal this tool writes (keys, types, or a path that is neither a "
                     "managed file nor the commit record of the journal's own release)")
    return j


def _write_journal(session, command, tag, sha, plan, managed):
    """The journal of a transaction, in the journal directory (which exists and is empty), flushed to disk:
    journal.json, then backup/ (the old bytes of the index and of each file) and new/ (the new bytes of each file
    and of the record, and the candidate index), the marker ARMED last; journal.json and ARMED appear by rename,
    whole. Nothing outside the journal directory is written here."""
    repo, jdir = session.repo, session.jdir
    journal = {"version": 4, "command": command, "tag": tag, "sha": sha, "head": plan["head"],
               "ref": plan["ref"], "index": None, "replace": [], "create": []}
    index_data = None
    if plan["index"] is not None:
        path, identity = _index_identity(repo, session.gitdir, _Abort)
        st, index_data = _regular_bytes(path)
        if st is not None and index_data is None:
            raise _Abort("the index is not a regular file")
        if (None if index_data is None else _sha256(index_data)) != plan["index"]["sha256"]:
            raise _Abort("the index changed while the release pins were being decided")
        if _lstat(path + ".lock") is not None:
            raise _Abort(f"{path}.lock appeared: a git command is running on this index")
        journal["index"] = {"existed": index_data is not None, "path": identity, "sha256": plan["index"]["sha256"],
                            "mtime_ns": st.st_mtime_ns if index_data is not None else None,
                            "tree": plan["index"]["tree"], "candidate_sha256": _sha256(plan["index"]["candidate"]),
                            "candidate_mtime_ns": plan["index"]["candidate_mtime_ns"]}
    for f, (new, old) in sorted(plan["replace"].items()):
        st, data = _regular_bytes(os.path.join(repo, f))
        if data is None or data != old:
            raise _Abort(f"{f} changed while the release pins were being decided")
        journal["replace"].append({"path": f, "sha256": _sha256(old), "mode": stat.S_IMODE(st.st_mode),
                                   "mtime_ns": st.st_mtime_ns, "new_sha256": _sha256(new)})
    for f, new in sorted(plan["create"].items()):
        if _lstat(os.path.join(repo, f)) is not None:
            raise _Abort(f"{f} appeared while the release pins were being decided")
        journal["create"].append({"path": f, "new_sha256": _sha256(new)})
    text = (json.dumps(journal, indent=1, sort_keys=True) + "\n").encode("utf-8")
    _valid_journal(text, managed)             # what is written is what recover accepts
    _write_new(os.path.join(jdir, "journal.json.tmp"), text)
    _fault("journal-tmp")
    os.replace(os.path.join(jdir, "journal.json.tmp"), os.path.join(jdir, "journal.json"))
    _fsync_dir(jdir)
    _fault("journal-written")
    for sub in ("backup", "new"):
        os.mkdir(os.path.join(jdir, sub))
    if index_data is not None:
        _write_new(os.path.join(jdir, "backup", "index"), index_data)
    if plan["index"] is not None:
        _write_new(os.path.join(jdir, "new", "index"), plan["index"]["candidate"])
    for k, (f, (new, old)) in enumerate(sorted(plan["replace"].items())):
        _write_new(os.path.join(jdir, "backup", str(k)), old)
        _write_new(os.path.join(jdir, "new", str(k)), new)
    for f, new in sorted(plan["create"].items()):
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
    return journal


def _journal_names(d, allowed):
    """Problems unless d is a real directory holding only the names of allowed, each a regular file or (value
    "dir") a real directory."""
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


def _journal_tree_problems(jdir, count=64):
    """Problems unless jdir holds only what a journal of this tool can hold (whatever its state)."""
    names = {str(k): "file" for k in range(count)}
    bad = _journal_names(jdir, JOURNAL_NAMES)
    for sub, more in (("backup", {"index": "file"}), ("new", {"index": "file", "record": "file"})):
        st = _lstat(os.path.join(jdir, sub))
        if not bad and st is not None:
            bad += _journal_names(os.path.join(jdir, sub), dict(names, **more))
    return bad


def _clear_done(done):
    """Remove the remains of a finished transaction, the marker FINISHED last; raises _Abort, removing nothing,
    unless `done` is an empty directory or a journal directory holding that marker."""
    if _lstat(done) is None:
        return
    _done_problem(done)
    for sub in ("backup", "new"):
        _remove_tree(os.path.join(done, sub))
    for name in sorted(os.listdir(done)):
        if name != "FINISHED":
            os.unlink(os.path.join(done, name))
    if _lstat(os.path.join(done, "FINISHED")) is not None:
        os.unlink(os.path.join(done, "FINISHED"))
    os.rmdir(done)


def _done_problem(done):
    """Raises _Abort unless `done` is an empty directory or a journal directory holding the marker FINISHED."""
    st = _lstat(done)
    ours = st is not None and stat.S_ISDIR(st.st_mode) and not _journal_tree_problems(done)
    if ours and os.listdir(done):
        _, marker = _regular_bytes(os.path.join(done, "FINISHED"))
        ours = marker is not None and marker.decode("ascii", "replace").strip() in FINISHED
    if not ours:
        raise _Abort(f"{done} is not the remains of a finished transaction of this tool (not empty, and no marker "
                     "FINISHED); nothing removed. Look at it. " + ABANDON)


def _finish(session, how):
    """The end of a transaction: the marker FINISHED, then one rename of the journal (for a commit, that rename is
    the commit point), then the removal of the renamed directory. An error before the rename is raised. After it
    nothing is raised: the result is whether the remains are gone (if not, `recover` removes them)."""
    if _lstat(session.done) is not None:
        raise _Abort(f"{session.done} exists")
    _write_atomic(os.path.join(session.jdir, "FINISHED"), (how + "\n").encode("ascii"))
    os.rename(session.jdir, session.done)
    try:
        _fault("committed" if how == "committed" else "undone")
        _fsync_dir(session.gitdir)
        _clear_done(session.done)
        return True
    except Exception:
        return False


def _prefix_of(path, data):
    """Problems unless nothing has the name path, or it is a regular file holding a beginning of data (a
    temporary file of this tool, perhaps not written to its end)."""
    st, have = _regular_bytes(path)
    if st is None or (have is not None and data.startswith(have)):
        return []
    return [f"{path} is not a temporary file of this transaction; it is not removed"]


def _expected_new(path, old, tag, managed):
    """The bytes this tool writes for a managed file that held `old` when its lines are set to tag; None if `old`
    is not a file this tool rewrites."""
    try:
        new, _ = rewrite_texts({path: old.decode("utf-8")}, tag, tuple(m for m in managed if m[0] == path))
    except (ValueError, UnicodeDecodeError):
        return None
    return new.get(path, old.decode("utf-8")).encode("utf-8")


def _rollback(session, managed=MANAGED, dry=False, untouched=()):
    """Undo the transaction of the journal and remove the journal; returns what was done. It first checks
    everything and raises _Abort, having changed nothing, unless the journal is one this tool wrote for this
    repository and every file, the index and HEAD are in a state the interrupted transaction can have left. Then
    (unless dry) it restores; it can be killed at any point and run again. untouched: paths of the journal that
    the run which calls this knows it never wrote (it found them changed by someone else just before its
    replace): they are left exactly as they are. Only a running commit phase knows that; `recover` does not."""
    repo, jdir = session.repo, session.jdir
    st = _lstat(jdir)
    if st is None:
        raise _Abort(f"{jdir} does not exist")
    if not stat.S_ISDIR(st.st_mode):
        raise _Abort(f"{jdir} is not a directory (a symbolic link or a file): not a journal of this tool. Look at "
                     "it. " + ABANDON)
    bad = _journal_tree_problems(jdir)
    if bad:
        raise _Abort("; ".join(bad) + ". " + ABANDON)
    armed_st, armed = _regular_bytes(os.path.join(jdir, "ARMED"))
    _, text = _regular_bytes(os.path.join(jdir, "journal.json"))
    if text is None:
        if armed_st is not None:
            raise _Abort(f"the journal {jdir} has ARMED but no journal.json: it is damaged. " + ABANDON)
        # No journal.json and no ARMED: the run ended before it wrote anything outside the journal directory
        # (nothing outside it is written before ARMED exists), whatever of its own parts the directory holds.
        if dry:
            return "would remove a journal that was never armed"
        _finish(session, "never armed")
        return "the journal was not armed, so nothing had been changed; journal removed"
    if armed_st is not None and (armed is None or armed.decode("ascii", "replace").strip() != _sha256(text)):
        raise _Abort(f"the armed journal {jdir} is damaged (ARMED does not name journal.json). " + ABANDON)
    try:
        j = _valid_journal(text, managed)
    except _Abort as e:
        raise _Abort(f"{e}. " + ABANDON) from None
    paths = [e["path"] for e in j["replace"] + j["create"]]
    bad = unsafe_paths(repo, paths, temps=False)
    if bad:
        raise _Abort("; ".join(bad) + ". " + ABANDON)

    if armed_st is None:
        # journal.json but no ARMED: by the order of the protocol nothing was changed. Someone may have removed
        # ARMED, though: believe it only if no listed file was changed (the index is not looked at: git itself
        # rewrites it, and this tool does not touch it before ARMED).
        for e in j["replace"]:
            st, data = _regular_bytes(os.path.join(repo, e["path"]))
            if data is None or _sha256(data) != e["sha256"]:
                bad.append(f"{e['path']} does not hold the bytes it held before the transaction")
            elif stat.S_IMODE(st.st_mode) != e["mode"]:
                bad.append(f"{e['path']} has the mode {stat.S_IMODE(st.st_mode):o}, and had {e['mode']:o}")
        for e in j["create"]:
            if _lstat(os.path.join(repo, e["path"])) is not None:
                bad.append(f"{e['path']} exists")
        if bad:
            raise _Abort(f"the journal {jdir} is not armed (no ARMED), but: " + "; ".join(bad) + ". Either ARMED "
                         "was removed, or these files were changed since: look at them. " + ABANDON)
        if dry:
            return "would remove a journal that was never armed"
        _finish(session, "never armed")
        return "the journal was not armed, so nothing had been changed; journal removed"

    # Armed. Check everything first.
    backups, news, todo, times = {}, {}, [], []
    for k, e in enumerate(j["replace"]):
        for which, store, want in (("backup", backups, e["sha256"]), ("new", news, e["new_sha256"])):
            _, data = _regular_bytes(os.path.join(jdir, which, str(k)))
            if data is None or _sha256(data) != want:
                bad.append(f"{os.path.join(jdir, which, str(k))} is missing or does not have its recorded SHA-256")
            store[e["path"]] = data
        if not bad and _expected_new(e["path"], backups[e["path"]], j["tag"], managed) != news[e["path"]]:
            bad.append(f"the journal's new bytes of {e['path']} are not its old bytes with the managed lines set "
                       f"to {j['tag']}")
    for e in j["create"]:
        _, data = _regular_bytes(os.path.join(jdir, "new", "record"))
        if data is None or _sha256(data) != e["new_sha256"]:
            bad.append(f"{os.path.join(jdir, 'new', 'record')} is missing or does not have its recorded SHA-256")
        news[e["path"]] = data
    if j["index"]:
        for name, want in (("backup/index", j["index"]["sha256"]), ("new/index", j["index"]["candidate_sha256"])):
            _, backups[name] = _regular_bytes(os.path.join(jdir, name))
            if want is not None and (backups[name] is None or _sha256(backups[name]) != want):
                bad.append(f"{os.path.join(jdir, name)} is missing or does not have its recorded SHA-256")
    if bad:
        raise _Abort("; ".join(bad) + ". " + ABANDON)
    wait = []
    for e in j["replace"]:
        full = os.path.join(repo, e["path"])
        if e["path"] in untouched:
            bad += _prefix_of(_temp(full, NEW_SUFFIX), news[e["path"]])
            continue
        st, data = _regular_bytes(full)
        have = None if data is None else _sha256(data)
        if have == e["new_sha256"] and have != e["sha256"]:
            todo.append(e)
        elif have != e["sha256"]:
            bad.append(f"{e['path']} holds neither the bytes of before the transaction nor the bytes the "
                       "transaction wrote (changed since, or missing); it is not overwritten")
        elif st.st_mtime_ns != e["mtime_ns"]:
            times.append(e)                   # the old bytes, written again by someone (git checkout)
        if st is not None and data is not None and stat.S_IMODE(st.st_mode) != e["mode"]:
            bad.append(f"{e['path']} has the mode {stat.S_IMODE(st.st_mode):o}, and had {e['mode']:o} before and "
                       f"after the transaction's write: it was changed since (chmod {e['mode']:o} {e['path']})")
        bad += _prefix_of(_temp(full, NEW_SUFFIX), news[e["path"]]) + _prefix_of(_temp(full, OLD_SUFFIX),
                                                                                  backups[e["path"]])
    for e in j["create"]:
        full = os.path.join(repo, e["path"])
        _, data = _regular_bytes(full)
        if _lstat(full) is not None and (data is None or _sha256(data) != e["new_sha256"]):
            bad.append(f"{e['path']} does not hold the bytes the transaction wrote (changed since); it is not "
                       "removed")
        bad += _prefix_of(_temp(full, NEW_SUFFIX), news[e["path"]])
    # the order of the protocol: files are replaced in the journal's order, then the record is created, then
    # INSTALL is written; an undo (marked by UNDO) restores the files in that order, then removes the record
    undo = _lstat(os.path.join(jdir, "UNDO")) is not None
    flags = [e in todo for e in j["replace"]]
    record_there = any(_lstat(os.path.join(repo, e["path"])) is not None for e in j["create"])
    installing = _lstat(os.path.join(jdir, "INSTALL")) is not None
    bits = "".join("n" if f else "o" for f in flags)
    if not bad:
        if (undo and "o" in bits.strip("o")) or (not undo and "on" in bits):
            bad.append("the managed files are not in an order of old and new that an interrupted run leaves: one "
                       "of them was put back or rewritten since")
        elif not undo and (record_there or installing) and not all(flags):
            bad.append("the record exists (or the index was being installed) although not every managed file "
                       "holds its new bytes: a file was put back since")
        elif not undo and installing and j["create"] and not record_there:
            bad.append(f"{j['create'][0]['path']} is not there although the index was being installed: it was "
                       "removed since")
    if j["head"] is not None:
        rc, out, _ = _run_git(repo, ["symbolic-ref", "-q", "HEAD"], error=_Abort)
        ref = out.decode(errors="replace").strip() or None
        if rc not in (0, 1) or ref != j["ref"]:
            bad.append(f"HEAD is on {ref or 'no branch'}, and was on {j['ref'] or 'no branch'} when the "
                       "transaction began (to go back first: git checkout "
                       f"{(j['ref'] or j['head']).replace('refs/heads/', '')}, with the files left as they are)")
        rc, out, _ = _run_git(repo, ["rev-parse", "--verify", "-q", "HEAD^{commit}"], error=_Abort)
        head = out.decode(errors="replace").strip()
        if rc != 0 or head != j["head"]:
            bad.append(f"HEAD is {head or 'unreadable'}, and was {j['head']} when the transaction began: the "
                       "repository has moved on, and the state before the transaction is not restored over it "
                       f"(to go back first: git reset --soft {j['head']})")
        else:
            for e in j["create"]:
                if _git(repo, "ls-tree", "-z", "HEAD", "--", e["path"], error=_Abort):
                    bad.append(f"{e['path']} is a file of HEAD: this run cannot have created it")
    index_path = index_st = index_now = None
    lock_ours = restore_index = False
    index_was, elsewhere = "installed", None
    if j["index"]:
        index_path, identity = _index_identity(repo, session.gitdir, _Abort)
        if identity != j["index"]["path"]:
            # a mistake of the environment, not a fault of the journal: the index is not looked at, and the answer
            # is to run recover as the interrupted command was run
            then = ("with GIT_INDEX_FILE not set" if j["index"]["path"] == "<git-dir>/index"
                    else f"with GIT_INDEX_FILE naming {j['index']['path']}")
            elsewhere = (f"the transaction was made on the index {j['index']['path']}, and this command would act "
                         f"on the index {identity}: GIT_INDEX_FILE is not what it was for the interrupted command. "
                         "Nothing is wrong with the journal for that. Run `tools/release_pins.py recover` again in "
                         f"the environment the journal was recorded under ({then})")
    if j["index"] and elsewhere is None:
        index_st, index_now = _regular_bytes(index_path)
        if index_st is not None and index_now is None:
            raise _Abort("the index is not a regular file")
        have = None if index_now is None else _sha256(index_now)
        _, install = _regular_bytes(os.path.join(jdir, "INSTALL"))
        install = install.decode("ascii", "replace").strip() if install is not None else None
        pre = backups["backup/index"] if j["index"]["existed"] else b""
        lst, lock = _regular_bytes(index_path + ".lock")
        if lst is not None:
            # index.lock is this transaction's if it holds, whole, the index of before or the index to install
            lock_ours = lock is not None and _sha256(lock) in (_sha256(pre), install)
            if not lock_ours:
                wait.append(f"{index_path}.lock exists: a git command is running on this index (or one died and "
                           "left its lock; git itself says how to deal with that); try again when it is gone")
        if have != j["index"]["sha256"]:
            restore_index = True
            if have is None or have != install:
                # neither the index of before nor the installed one, byte for byte: git may have refreshed its
                # cached file times. Accept it if every entry is an entry of one of the two.
                with _Probe(session, _Abort, index=index_now if index_now is not None else b"") as probe:
                    now = probe.entries() if index_now is not None else b""
                with _Probe(session, _Abort, index=pre) as probe:
                    before = probe.entries() if j["index"]["existed"] else b""
                with _Probe(session, _Abort, index=backups["new/index"]) as probe:
                    after = probe.entries()
                index_was = "refreshed" if now == before else "candidate"
                if now not in (before, after):
                    bad.append("the index is neither the one of before the transaction nor the one the transaction "
                               "installed (its entries differ from both): it was changed since, and is not "
                               "overwritten (git status and git diff --cached show what it holds; git reset "
                               "<path> takes an entry back)")
        # every other tracked file held, when the run began, the bytes of its entry in the candidate index:
        # compared object by object with the bytes that are there now, not through git's status
        with _Probe(session, _Abort, index=backups["new/index"]) as probe:
            candidate, _ = _stage0(probe.git("ls-files", "-s", "-z"))
        for path, now, then in _not_as_indexed(repo, candidate, paths, error=_Abort):
            bad.append(f"{path} (no file of this transaction) was changed or removed in the working tree since the "
                       f"run began (its bytes are now {now or 'not there'}, and were {then}; git checkout -- <path> "
                       "or git stash takes the change away)")
    if bad:
        raise _Abort("; ".join(bad + wait + ([elsewhere] if elsewhere else [])) + ". " + ABANDON)
    if elsewhere:
        raise _OtherIndex(elsewhere)
    if wait:
        raise _Wait("; ".join(wait))

    if dry:
        return "would restore the state of before the transaction"

    # Restore. From here on every state is one the checks above accept again.
    if j["index"]:
        tmp = os.path.join(jdir, "index.restore")
        if _lstat(tmp) is not None:
            os.unlink(tmp)
        mode = stat.S_IMODE(index_st.st_mode) if index_st is not None else None
        _write_new(tmp, pre, mode, j["index"]["mtime_ns"])
        if lock_ours:
            os.replace(tmp, index_path + ".lock")              # our own lock, now holding the index of before
        else:
            try:
                os.link(tmp, index_path + ".lock")             # git's lock: created exclusively, and whole
            except FileExistsError:
                raise _Wait(f"{index_path}.lock appeared: a git command is running on this index; try again "
                            "when it is gone") from None
            os.unlink(tmp)
        # the lock is held: no git that keeps to its protocol writes the index now. Is it still the one that was
        # just classified?
        _, live = _regular_bytes(index_path)
        if (None if live is None else _sha256(live)) != (None if index_now is None else _sha256(index_now)):
            os.unlink(index_path + ".lock")
            raise _Wait("the index was changed by another process (a git add?) while it was being looked at; it "
                        "is not overwritten, and nothing was restored. Run recover again")
    _write_atomic(os.path.join(jdir, "UNDO"), b"the undo has begun\n")
    if j["index"]:
        _fault("restore-locked")
    restored = removed = 0
    for e in j["replace"] + j["create"]:
        for suffix in (NEW_SUFFIX, OLD_SUFFIX):
            if _lstat(_temp(os.path.join(repo, e["path"]), suffix)) is not None:
                os.unlink(_temp(os.path.join(repo, e["path"]), suffix))
    for k, e in enumerate(j["replace"], 1):
        full = os.path.join(repo, e["path"])
        if e in todo:
            _put(full, backups[e["path"]], e["mode"], _temp(full, OLD_SUFFIX), mtime_ns=e["mtime_ns"])
            restored += 1
        elif e in times:
            os.utime(full, ns=(e["mtime_ns"], e["mtime_ns"]))
        _fault(f"restored-{k}")
    for e in j["create"]:
        full = os.path.join(repo, e["path"])
        if _lstat(full) is not None:
            os.unlink(full)
            _fsync_dir(os.path.dirname(full))
            removed += 1
    index = ""
    if j["index"]:
        if not restore_index:
            os.unlink(index_path + ".lock")
        elif not j["index"]["existed"]:
            os.unlink(index_path)
            os.unlink(index_path + ".lock")
            index = "; index removed (there was none)"
        else:
            os.replace(index_path + ".lock", index_path)       # git's protocol: the lock becomes the index
            _fsync_dir(os.path.dirname(index_path))
            index = "; index restored" + {
                "installed": "",
                "refreshed": " (it had the entries of before; another process had refreshed its cached file times)",
                "candidate": " (another process had written an index with exactly the entries this transaction "
                             "stages, from the files the transaction had written; with those files put back, the "
                             "index of before was put in its place)"}[index_was]
        _fault("index-restored")
    _finish(session, "rolled back")
    left = "".join(f"; {f} left as it was found (changed by another process, never written by this transaction)"
                   for f in sorted(untouched))
    return f"{restored} file(s) restored, {removed} created file(s) removed{index}{left}; journal removed"


def _commit(session, command, tag, sha, plan, managed=MANAGED):
    """The commit phase (module docstring). Raises ValueError before anything is written if a journal exists;
    raises TransactionError after a failure, an exception or a signal: rolled back, or (rolled_back False) with
    the journal kept. Returns a note for the result line ("" normally)."""
    repo, jdir = session.repo, session.jdir
    state = {"owned": False, "untouched": ()}

    def still(f, old, mode):
        """Raises unless f holds, right now, the bytes and the mode the journal has for it: what someone changed
        since the journal was written is not overwritten. (Between this look and the rename that follows it
        there is still an instant; no file system call closes it.)"""
        st, data = _regular_bytes(os.path.join(repo, f))
        if data is None or data != old or stat.S_IMODE(st.st_mode) != mode:
            state["untouched"] = (f,)
            raise _Abort(f"{f} was changed by another process after the journal was written (its bytes or its "
                         "mode); it is not overwritten")

    with _signals():
        try:
            problem = _journal_at(session.gitdir)
            if problem is None:
                os.mkdir(jdir)                # a signal is only noted (see _on_signal): nothing comes between
                state["owned"] = True         # the creation of the journal and knowing of it
            if problem:
                raise ValueError(problem)
            journal = _write_journal(session, command, tag, sha, plan, managed)
            modes = {e["path"]: e["mode"] for e in journal["replace"]}
            _fault("journal-armed")
            # the new blobs, into the object database: unreachable and harmless if the transaction is undone
            for want, data in sorted(plan["objects"].items()):
                oid = _git(repo, "hash-object", "-w", "--no-filters", "--stdin", data=data, error=_Abort)
                if oid.decode().strip() != want:
                    raise _Abort(f"an object of the candidate index is {oid.decode().strip()} here, not {want}")
                _git(repo, "cat-file", "-e", want, error=_Abort)
            _fault("blobs")
            for k, (f, (new, old)) in enumerate(sorted(plan["replace"].items()), 1):
                full = os.path.join(repo, f)
                _put(full, new, modes[f], _temp(full, NEW_SUFFIX), f"writing-{k}",
                     guard=lambda f=f, old=old: still(f, old, modes[f]))
                _fault(f"replaced-{k}")
            for f, new in sorted(plan["create"].items()):
                full = os.path.join(repo, f)
                _write_new(_temp(full, NEW_SUFFIX), new)
                os.link(_temp(full, NEW_SUFFIX), full)         # atomic and exclusive: an existing file is an error
                os.unlink(_temp(full, NEW_SUFFIX))
                _fsync_dir(os.path.dirname(full))
                _fault("created")
            if plan["index"] is not None:
                # the candidate index, completed privately: the cached times of the files as they are now
                index_path = _git_path(repo, "index", _Abort)
                nxt = os.path.join(jdir, "index.next")
                st = _lstat(index_path)
                _write_new(nxt, plan["index"]["candidate"], stat.S_IMODE(st.st_mode) if st is not None else None,
                           plan["index"]["candidate_mtime_ns"])
                env = dict(os.environ, GIT_INDEX_FILE=nxt)
                rc, out, err = _run_git(repo, ["update-index", "--refresh"], env, error=_Abort)
                if rc != 0:
                    raise _Abort("the working tree is not what the candidate index holds: "
                                 + (out + err).decode(errors="replace").strip())
                tree = _git(repo, "write-tree", env=env, error=_Abort).decode().strip()
                if tree != plan["index"]["tree"]:
                    raise _Abort(f"the tree of the completed index is {tree}, not the validated "
                                 f"{plan['index']['tree']}")
                _fault("added")
                install = _file_bytes(nxt)
                _write_atomic(os.path.join(jdir, "INSTALL"), (_sha256(install) + "\n").encode("ascii"))
                try:
                    os.link(nxt, index_path + ".lock")         # git's lock: created exclusively, and whole
                except FileExistsError:
                    raise _Abort(f"{index_path}.lock exists: a git command is running on this index") from None
                # the lock is held: no git that keeps to its protocol writes the index now. Is it still the one
                # the decision was made on?
                _, live = _regular_bytes(index_path)
                if (None if live is None else _sha256(live)) != plan["index"]["sha256"]:
                    os.unlink(index_path + ".lock")
                    raise _Abort("the index was changed by another process (a git add, or a git status that "
                                 "refreshed it) after the decision; the candidate index was not installed over it")
                _fault("index-locked")
                os.replace(index_path + ".lock", index_path)   # git's protocol: the lock becomes the index
                _fsync_dir(os.path.dirname(index_path))
                _fault("installed")
                with _Probe(session, _Abort) as probe:         # what is installed, read through a private copy
                    if probe.index_sha256 != _sha256(install) or probe.tree() != plan["index"]["tree"]:
                        raise _Abort("the installed index is not the validated candidate")
            _fault("verified")
            _defer_signals()
            cleared = _finish(session, "committed")            # the commit point: the rename inside
            return "" if cleared else (f" (its journal is still at {session.done}: `tools/release_pins.py "
                                       "recover` removes it)")
        except BaseException as e:
            if not state["owned"]:
                raise
            _defer_signals()
            name = str(e) if isinstance(e, Interrupted) else None
            cause = f"interrupted by {name} in the commit phase" if name else f"{type(e).__name__.lstrip('_')}: {e}"
            try:
                done = _rollback(session, managed, untouched=state["untouched"])
            except BaseException as e2:
                raise TransactionError(f"{cause}; THE ROLLBACK DID NOT FINISH ({type(e2).__name__.lstrip('_')}: "
                                       f"{e2}); the journal {jdir} is kept: run `tools/release_pins.py recover`",
                                       False, name) from None
            raise TransactionError(f"{cause}; rolled back ({done})", True, name) from None


def _state(session, managed):
    """What state the checkout is in against the journal, for the marker of an abandoned transaction: a dict."""
    repo, jdir = session.repo, session.jdir
    out = {"journal": "unreadable", "overall": "unknown", "files": [], "record": None, "index": None}
    try:
        _, text = _regular_bytes(os.path.join(jdir, "journal.json")) \
            if stat.S_ISDIR(os.lstat(jdir).st_mode) else (None, None)
        j = _valid_journal(text, managed) if text is not None else None
    except (_Abort, OSError):
        j = None
    if j is None:
        return out
    out.update(journal="valid", command=j["command"], tag=j["tag"], sha=j["sha"], head_then=j["head"])
    kinds = []
    for e in j["replace"]:
        _, data = _regular_bytes(os.path.join(repo, e["path"]))
        have = None if data is None else _sha256(data)
        kinds.append("pre" if have == e["sha256"] else "post" if have == e["new_sha256"] else "other")
        out["files"].append({"path": e["path"], "state": kinds[-1], "sha256_now": have, "sha256_pre": e["sha256"],
                             "sha256_post": e["new_sha256"]})
    for e in j["create"]:
        _, data = _regular_bytes(os.path.join(repo, e["path"]))
        have = None if data is None else _sha256(data)
        there = _lstat(os.path.join(repo, e["path"])) is not None
        kinds.append("pre" if not there else "post" if have == e["new_sha256"] else "other")
        out["record"] = {"path": e["path"], "state": kinds[-1], "sha256_now": have, "sha256_post": e["new_sha256"]}
    if j["index"]:
        _, data = _regular_bytes(_git_path(repo, "index", _Abort))
        have = None if data is None else _sha256(data)
        _, install = _regular_bytes(os.path.join(jdir, "INSTALL"))
        install = install.decode("ascii", "replace").strip() if install is not None else None
        kinds.append("pre" if have == j["index"]["sha256"] else "post" if have == install else "other")
        out["index"] = {"state": kinds[-1], "sha256_now": have, "sha256_pre": j["index"]["sha256"],
                        "sha256_installed": install}
    out["overall"] = kinds[0] if kinds and len(set(kinds)) == 1 and kinds[0] != "other" else "mixed"
    return out


def _abandon(session, managed):
    """`recover --abandon`: (exit code, message). The journal is never deleted: it is moved, whole, into a new
    directory <git-dir>/release-pins-txn.abandoned-<UTC time>-<n>, with a file ABANDONED.json saying what state
    the checkout was left in. Refused if there is no journal, or if `recover` itself can deal with it."""
    gitdir, jdir, done = session.gitdir, session.jdir, session.done
    if _lstat(jdir) is None and _lstat(done) is None:
        return 1, "no journal: nothing to abandon"
    try:
        if _lstat(done) is not None:
            _done_problem(done)
        if _lstat(jdir) is not None:
            _rollback(session, managed, dry=True)
        return 1, "refused: `recover` can deal with this journal itself; run `tools/release_pins.py recover`"
    except _Wait as e:
        return 1, (f"refused, nothing moved: what stops `recover` now ends by itself ({e}). Run "
                   "`tools/release_pins.py recover` again then")
    except _OtherIndex as e:
        return 1, (f"refused, nothing moved: {e}; a journal that `recover` can deal with on its own index is not "
                   "abandoned")
    except _Abort as e:
        reason = str(e)
    state = _state(session, managed) if _lstat(jdir) is not None else {"journal": "none", "overall": "unknown"}
    stamp = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
    for n in range(1, 1000):
        quarantine = os.path.join(gitdir, f"{ABANDONED}{stamp}-{n}")
        try:
            os.mkdir(quarantine)              # never an earlier one
            break
        except FileExistsError:
            continue
    else:
        return 1, "refused: no free name for the quarantine directory"
    state.update(abandoned_at=stamp, recover_said=reason)
    _write_new(os.path.join(quarantine, "ABANDONED.json"),
               (json.dumps(state, indent=1, sort_keys=True) + "\n").encode("utf-8"))
    moved = []
    if state.get("index"):                    # an index.lock that is provably this transaction's goes with it
        lock = _git_path(session.repo, "index", _Abort) + ".lock"
        _, data = _regular_bytes(lock)
        ours = (state["index"]["sha256_pre"] or _sha256(b""), state["index"]["sha256_installed"])
        if data is not None and _sha256(data) in ours:
            os.rename(lock, os.path.join(quarantine, "index.lock"))
            moved.append("its own index.lock")
    for path, name in ((jdir, "journal"), (done, "done")):
        if _lstat(path) is not None:
            os.rename(path, os.path.join(quarantine, name))
            moved.append(path)
    _fsync_dir(quarantine)
    _fsync_dir(gitdir)
    files = ", ".join(f"{f['path']}: {f['state']}" for f in state.get("files", [])
                      + ([state["record"]] if state.get("record") else []))
    return EXIT_ABANDONED, (
        f"ABANDONED, not recovered: {' and '.join(moved)} moved to {quarantine} (nothing deleted, nothing restored). "
        f"The checkout was left {state['overall']}" + (f" ({files}; index: {state['index']['state']})"
                                                       if state.get("index") else f" ({files})" if files else "")
        + ". THE CHECKOUT IS NOT VERIFIED: check, rewrite and record-release refuse until it has been put right "
        f"by hand and `tools/release_pins.py recover --clear-abandoned {os.path.basename(quarantine)}` has "
        "accepted it")


def _clear_abandoned(session, name, managed):
    """`recover --clear-abandoned NAME`: (exit code, message). Removes that quarantine directory, but only if no
    journal is open and the checkout is in order: the check passes, and for every managed file and every commit
    record (of the index or of the working tree) the bytes in the working tree are the stage-0 object of the
    index, compared by object id (see _work_oids), and its mode the entry's (where core.fileMode is true), with
    no unmerged entry and no hidden-flag entry among them."""
    gitdir, base = session.gitdir, os.path.basename(name.rstrip("/"))
    if os.path.dirname(name.rstrip("/")) not in ("", gitdir) or base not in _quarantines(gitdir):
        return 1, (f"refused: {name} is not an abandoned journal of this repository, made by this tool and "
                   "holding its marker ABANDONED.json; nothing removed ("
                   + (", ".join(_quarantines(gitdir)) or "there is none") + ")")
    if _lstat(session.jdir) is not None or _lstat(session.done) is not None:
        return 1, "refused: a journal is open; run `tools/release_pins.py recover` first"
    texts, tracked, scan = repo_state(session.repo, managed)
    bad = check_tree(texts, tracked, managed, scan)
    with _Probe(session, _Abort) as probe:
        entries, unmerged = _stage0(probe.git("ls-files", "-s", "-z"))
        hidden = {os.fsdecode(rec[2:]) for rec in probe.git("ls-files", "-v", "-z").split(b"\0")
                  if rec and (rec[:1].islower() or rec[:1] in (b"S", b"s"))}
    notes = os.path.join(session.repo, "docs", "release-notes")
    st = _lstat(notes)
    there = {"docs/release-notes/" + n for n in (os.listdir(notes) if st and stat.S_ISDIR(st.st_mode) else [])}
    paths = sorted(set(managed_files(managed)) | {p for p in set(entries) | unmerged | there if RECORD.fullmatch(p)})
    work = _work_oids(session.repo, paths, error=_Abort)
    modes = _modes_count(session.repo, error=_Abort)
    for path in paths:
        mode, indexed = entries.get(path, (None, None))
        on_disk = _work_mode(session.repo, path)
        if path in unmerged:
            bad.append(f"{path}: unmerged in the index")
        elif path in hidden:
            bad.append(f"{path}: its index entry has the assume-unchanged or skip-worktree bit (git update-index "
                       "--no-assume-unchanged --no-skip-worktree)")
        elif indexed is None or work[path] != indexed:
            bad.append(f"{path}: the working tree does not hold what the index holds (the bytes in the working "
                       f"tree are {work[path] or 'not there'}, the index entry is {indexed or 'not there'})")
        elif mode not in ("100644", "100755"):
            bad.append(f"{path}: its index entry has the mode {mode}: not a regular file")
        elif modes and on_disk != mode:
            bad.append(f"{path}: the working tree does not hold what the index holds (the file has the mode "
                       f"{on_disk}, the index entry {mode}; its bytes are the same)")
    if bad:
        return 1, ("refused: the checkout is not in order; nothing removed: " + "; ".join(bad))
    _remove_tree(os.path.join(gitdir, base))
    left = _quarantines(gitdir)
    return 0, (f"{base} removed: the check passes and the managed files and records are what the index holds"
               + (f"; still there: {', '.join(left)}" if left else ""))


def recover(repo, mode=None, name=None, managed=MANAGED):
    """Roll back the transaction of a leftover journal, or remove the remains of a finished one. mode "abandon":
    move the journal aside instead (see _abandon); mode "clear": remove an abandoned journal (see
    _clear_abandoned). Returns (exit code, message). A refusal changes nothing."""
    try:
        gitdir = _git_dir(repo)
        jdir, done = os.path.join(gitdir, JOURNAL), os.path.join(gitdir, DONE)
        leftovers = [p for p in (os.path.join(gitdir, LOCK), os.path.join(gitdir, PROBE)) if _lstat(p) is not None]
        if mode is None and _journal_at(gitdir) is None and not leftovers:
            return 0, "no journal: nothing to recover"      # and nothing written
        with _signals(), _Session(repo) as session:   # the session removes a killed command's lock and directory
            _defer_signals()                  # nothing but SIGKILL interrupts a recovery
            if mode == "abandon":
                return _abandon(session, managed)
            if mode == "clear":
                return _clear_abandoned(session, name, managed)
            message = ""
            if _lstat(done) is not None:
                _clear_done(done)
                message = "the remains of a finished transaction removed"
            if _lstat(jdir) is not None:
                message = _rollback(session, managed)
                _clear_done(done)             # if the rollback could not remove them itself: an error here
            problem = _journal_at(gitdir)     # an abandoned transaction: recover has not made the checkout safe
            if problem:
                return 1, (message + "; but " if message else "") + problem
            return 0, message or "no journal: nothing to recover (what a killed command left was removed)"
    except Interrupted as e:
        return EXIT_CANCELLED, f"recovery cancelled by {e} before it changed anything; run it again"
    except ValueError as e:
        return 1, f"recovery not started: {e}"
    except (_Abort, SystemExit) as e:
        return 1, f"recovery refused, nothing changed, the journal is kept: {e}"
    except Exception as e:      # an I/O error in the middle: every state on the way is one recover accepts again
        return 1, f"recovery did not finish ({type(e).__name__}: {e}); the journal is kept, run it again"


def check(repo, managed=MANAGED):
    problem = journal_problem(repo)
    if problem:
        return [problem]
    texts, tracked, scan = repo_state(repo, managed)
    return check_tree(texts, tracked, managed, scan)


def rewrite(repo, tag, managed=MANAGED):
    """Set the managed lines to tag, as one transaction (no index). Returns (changes, note). Raises ValueError,
    having written nothing, if it refuses; Interrupted if a signal came before anything was written;
    TransactionError if the writing failed (rolled back, or the journal kept)."""
    with _signals():
        problem = journal_problem(repo)
        if problem:
            raise ValueError(problem)
        texts, _, scan = repo_state(repo, managed)
        new, changes = rewrite_texts(texts, tag, managed)
        bad = unsafe_paths(repo, managed_files(managed))
        if bad:
            raise ValueError("\n".join(bad))
        note = ""
        if new:
            rc, out, _ = _run_git(repo, ["rev-parse", "--verify", "-q", "HEAD^{commit}"])
            head = out.decode().strip() if rc == 0 else None        # None: a repository without a commit
            ref = _git(repo, "symbolic-ref", "-q", "HEAD", ok=(0, 1)).decode().strip() or None
            plan = {"replace": {f: (text.encode("utf-8"), scan[f]) for f, text in new.items()}, "create": {},
                    "objects": {}, "index": None, "head": head, "ref": ref if head else None}
            with _Session(repo) as session:
                note = _commit(session, "rewrite", tag, None, plan, managed)
        return changes, note


def _index_scope(probe):
    """(problems, before, after, objects) of the candidate index against HEAD: for every path whose mode or object
    differs, its bytes in HEAD and in the index (None: not there, or not a regular file), for staged_scope; the
    objects of the index that HEAD does not have (object id -> bytes); and the problems that are not about
    bytes: an entry that is not a regular file (a symbolic link, an embedded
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
    before, after, objects = {}, {}, {}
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
        if after[p] is not None:
            objects[c[1]] = after[p]
    return bad, before, after, objects, head, cand


def _not_staged(err, paths):
    """Problems from the stderr of a `git add -n` that failed: the paths git would not stage, and why."""
    text = err.decode(errors="replace")
    why = ("outside the sparse-checkout definition" if "sparse-checkout" in text
           else "ignored by a gitignore rule" if "ignored" in text else None)
    named = [p for p in paths if p in text.split("\n")]
    if why and named:
        return [f"{p}: {why}, so `git add -A` would not stage it" for p in named]
    return ["`git add` would not stage " + ", ".join(paths) + ": " + " ".join(text.split())]


def _decide(session, tag, sha, record, old, managed):
    """The decision phase of record-release, with nothing written outside the session's private directory:
    (problems, plan). plan is None if there are problems, or if the index already holds exactly the change."""
    repo = session.repo
    with _Probe(session) as probe:
        texts, _, scan = repo_state(repo, managed, probe.env)
        try:
            new, _ = rewrite_texts(texts, tag, managed)
        except ValueError as e:
            return str(e).split("\n"), None
        bad = unsafe_paths(repo, managed_files(managed) + [record])
        if bad:
            return bad, None
        # an existing record holds the commit only if HEAD, the index (stage 0) and the bytes on disk agree
        in_head = probe.git("ls-tree", "-z", "HEAD", "--", record).split(b"\t")[0].decode().split()[2:3]
        in_index = _stage0(probe.git("ls-files", "-s", "-z", "--", record))[0].get(record, (None, None))[1]
        on_disk = _work_oids(repo, [record], probe.env)[record]
        if on_disk is not None and any(v is not None and v != on_disk for v in (in_head[0] if in_head else None,
                                                                                 in_index)):
            return [f"{record}: HEAD holds {in_head[0] if in_head else 'nothing'}, the index holds "
                    f"{in_index or 'nothing'}, the working tree holds {on_disk}: an existing record is taken as "
                    "recorded only if all three agree (git status may not show the difference: a bit on the index "
                    "entry, or git's cache of file times)"], None
        # what `git add -A` would silently not stage (the earlier tool exited 0 and left such a file unstaged)
        for rec in probe.git("ls-files", "-v", "-z", "--", *managed_files(managed)).split(b"\0"):
            if rec and (rec[:1].islower() or rec[:1] in (b"S", b"s")):
                bad.append(f"{os.fsdecode(rec[2:])}: its index entry has the assume-unchanged or skip-worktree bit, "
                           "so `git add -A` would not stage it (git update-index --no-assume-unchanged "
                           "--no-skip-worktree)")
        there = managed_files(managed) + ([record] if old is not None else [])
        rc, _, err = _run_git(repo, ["add", "-n", "--", *there], probe.env)
        if rc != 0:                           # a dry run: git names the paths it would not stage
            bad += _not_staged(err, there)
        if old is None:                       # the record to create: the same dry run, in a private work tree
            tree = os.path.join(probe.dir, "worktree")
            os.makedirs(os.path.dirname(os.path.join(tree, record)))
            _write_new(os.path.join(tree, record), (sha + "\n").encode("ascii"))
            rc, _, err = _run_git(tree, ["add", "-n", "--", record],
                                  dict(probe.env, GIT_DIR=session.gitdir, GIT_WORK_TREE=tree))
            if rc != 0:
                bad += _not_staged(err, [record])
        rc, _, err = _run_git(repo, ["check-ignore", "-q", "--", record], probe.env)
        if rc == 0:
            if not any(b.startswith(record + ": ignored") for b in bad):
                bad.append(f"{record}: ignored by a gitignore rule, so `git add -A` would not stage it")
        elif rc != 1:
            raise SystemExit(f"release-pins: git check-ignore failed: {err.decode(errors='replace').strip()}")
        index_path = _git_path(repo, "index")
        if _lstat(index_path + ".lock") is not None:
            bad.append(f"{index_path}.lock exists: a git command is running on this index (or one died and left "
                       "its lock); nothing is written while it is there")
        if bad:
            return bad, None
        head = probe.git("rev-parse", "--verify", "HEAD^{commit}").decode().strip()
        ref = probe.git("symbolic-ref", "-q", "HEAD", ok=(0, 1)).decode().strip() or None
        replace = {f: (text.encode("utf-8"), scan[f]) for f, text in new.items()}
        create = {} if old is not None else {record: (sha + "\n").encode("ascii")}
        blobs = {f: new_old[0] for f, new_old in replace.items()}
        blobs.update(create)
        tree_now = probe.tree()               # the tree of the index as it is (None: e.g. unmerged entries)
        # the candidate index: what `git add -A` stages now, then the bytes the commit phase would write
        probe.git("add", "-A")
        for f, data in sorted(blobs.items()):
            oid = probe.git("hash-object", "-w", "--path", f, "--stdin", data=data).decode().strip()
            entry = probe.git("ls-files", "-s", "-z", "--", f)
            mode = entry.split(b" ", 1)[0].decode() if entry else "100644"
            probe.git("update-index", "--add", "--cacheinfo", f"{mode},{oid},{f}")
        tracked = set(os.fsdecode(p) for p in probe.git("ls-files", "-z").split(b"\0")) - {""}
        after = {p: blobs[p] if p in blobs else scan[p] if p in scan else _read_bytes(repo, p)
                 for p in sorted(tracked)}
        texts = {f: (_text(after.get(f)) if f in tracked else None) for f in managed_files(managed)}
        bad = check_tree(texts, tracked, managed, after)
        scope, before, staged, objects, head_entries, candidate = _index_scope(probe)
        bad += scope + staged_scope(before, staged, tag, sha, managed)
        # the candidate index was built by git, which trusts its bits and its cache of file times. Do not: every
        # other entry must be the object of the bytes that are in the working tree now
        for path, now, entry in _not_as_indexed(repo, candidate, blobs, probe.env):
            bad.append(f"{path}: the working tree holds {now or 'no regular file'}, the index entry is {entry} and "
                       f"HEAD has {head_entries.get(path, (None, 'nothing'))[1]}: git does not show the difference "
                       "(an assume-unchanged or skip-worktree bit as in a sparse checkout, its cache of file times, "
                       "or a line-ending conversion that `git add` and `git hash-object` apply differently). Clear "
                       f"the bit (git update-index --no-assume-unchanged --no-skip-worktree -- {path}) or touch the "
                       "file, then look at git status and git diff; see \"Not guaranteed\" in the tool's "
                       "documentation for sparse checkouts and core.autocrlf")
        if candidate.get(record, ("100644", None))[0] != "100644":
            bad.append(f"{record}: staged with the mode {candidate[record][0]}; a commit record is a plain file "
                       f"(100644): chmod 644 {record}")
        if bad:
            return bad, None
        want = probe.git("write-tree").decode().strip()
        if not blobs and tree_now == want:
            return [], None      # the index already holds exactly this: nothing to write
        st, candidate = _regular_bytes(probe.index)
        return [], {"replace": replace, "create": create, "objects": objects, "head": head, "ref": ref,
                    "index": {"sha256": probe.index_sha256, "tree": want, "candidate": candidate,
                              "candidate_mtime_ns": st.st_mtime_ns}}


def record_release(repo, tag, sha, managed=MANAGED):
    """The post-release pins job; returns (problems, note) (no problems: the index holds exactly the intended
    change). With problems nothing was written: not the working tree, not the index, not the object database.
    Raises Interrupted if a signal came before anything was written, TransactionError if the commit phase failed
    (rolled back, or the journal kept)."""
    with _signals():
        problem = journal_problem(repo)
        if problem:
            return [problem], ""
        if not re.fullmatch(TAG, tag or ""):
            return [f"{tag!r} is not a release tag vX.Y.Z"], ""
        if not re.fullmatch(r"[0-9a-f]{40}", sha or ""):
            return [f"{sha!r} is not a full lower-case commit hash"], ""
        record = f"docs/release-notes/{tag}.commit"
        old = _read_bytes(repo, record)
        if old is not None and old.decode("utf-8", "replace").strip() != sha:
            return [f"{record} exists and holds another commit; a record is never rewritten"], ""
        try:
            with _Session(repo) as session:
                bad, plan = _decide(session, tag, sha, record, old, managed)
                if bad or plan is None:
                    return bad, ""
                return [], _commit(session, "record-release", tag, sha, plan, managed)
        except ValueError as e:
            return str(e).split("\n"), ""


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
                changes, note = rewrite(repo, argv[1])
            except ValueError as e:
                for line in str(e).split("\n"):
                    _say(f"release-pins: rewrite refused: {line}")
                return 1
            except Interrupted as e:
                _block_signals()
                _say(f"release-pins: rewrite cancelled by {e} before anything was written (no journal)")
                return EXIT_CANCELLED
            except TransactionError as e:
                _block_signals()
                _say(f"release-pins: rewrite " + ("" if e.signal_name else "failed while writing: ") + str(e))
                return e.exit_code()
            _block_signals()
            for f, n, old, new in changes:
                _say(f"release-pins: {f}:{n}: {old!r} -> {new!r}")
            _say(f"release-pins: rewrite to {argv[1]}: {len(changes)} line(s) changed"
                 + ("" if changes else " (nothing to change)") + note)
            return 0
    if argv[:1] == ["record-release"] and len(argv) in (3, 4):
        repo = argv[3] if len(argv) == 4 else "."
        with _signals(keep=True):
            try:
                bad, note = record_release(repo, argv[1], argv[2])
            except Interrupted as e:
                _block_signals()
                _say(f"release-pins: record-release cancelled by {e} before anything was written (no journal)")
                return EXIT_CANCELLED
            except TransactionError as e:
                _block_signals()
                _say(f"release-pins: record-release " + ("" if e.signal_name else "failed while writing: ") + str(e))
                return e.exit_code()
            _block_signals()
            for b in bad:
                _say(f"release-pins: record-release refused: {b}")
            if not bad:
                _say(f"release-pins: record-release {argv[1]}: staged docs/release-notes/{argv[1]}.commit and the "
                     "managed lines, nothing else" + note)
            return 0 if not bad else 1
    if argv[:1] == ["recover"]:
        mode, name, rest = None, None, argv[1:]
        if rest[:1] == ["--abandon"]:
            mode, rest = "abandon", rest[1:]
        elif rest[:1] == ["--clear-abandoned"] and len(rest) >= 2:
            mode, name, rest = "clear", rest[1], rest[2:]
        if len(rest) <= 1 and not any(a.startswith("--") for a in rest):
            with _signals(keep=True):
                rc, message = recover(rest[0] if rest else ".", mode, name)
                _block_signals()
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
