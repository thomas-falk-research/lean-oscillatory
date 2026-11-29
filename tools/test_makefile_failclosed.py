# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed controls for Makefile recipes that decide between running a check and skipping it (session 19 audit).

Runs `make -o tools stamp-verify T=<fake>` on a copy of the Makefile in a temporary directory, with a fake `stamp`
that prints its arguments and exits 1, so no Rust build and no repository are needed; works as root (the planted
states are a directory and a dangling symlink, not permissions). Usage: python3 -I tools/test_makefile_failclosed.py
[MAKEFILE] (default: the Makefile at the repository root). Exit 0 iff every control holds.
"""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
MAKEFILE = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parent / "Makefile"


def main():
    fails = 0
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        shutil.copy(MAKEFILE, t / "Makefile")
        (t / "fake").mkdir()
        (t / "fake" / "stamp").write_text('#!/bin/sh\necho "fake stamp $*"\nexit 1\n')
        (t / "fake" / "stamp").chmod(0o755)
        (t / "stamps").mkdir()
        pins = t / "stamps" / "pins.txt"

        def expect(name, ran):
            nonlocal fails
            r = subprocess.run(["make", "--no-print-directory", "-o", "tools", "stamp-verify", "T=fake"], cwd=t,
                               capture_output=True, text=True, timeout=60)
            out = r.stdout + r.stderr
            skipped = (t / "build" / "skipped" / "stamp-verify").exists()
            did_run = "fake stamp verify-every ." in out
            ok = (did_run and r.returncode != 0 and not skipped) if ran else \
                (not did_run and r.returncode == 0 and skipped and "SKIPPED" in out)
            print(f"{'ok  ' if ok else 'FAIL'} {name} (rc {r.returncode}, {'verified' if did_run else 'skipped'})")
            if not ok:
                print(out)
                fails += 1

        expect("control: no pins.txt is skipped (nothing pinned yet)", ran=False)
        pins.write_text("X stamps/S\n")
        expect("control: a regular pins.txt is verified", ran=True)
        pins.unlink()
        pins.mkdir()
        expect("fix: a pins.txt that is a directory is verified (and so rejected), not skipped", ran=True)
        pins.rmdir()
        os.symlink(t / "nowhere", pins)
        expect("fix: a pins.txt that is a dangling symlink is verified (and so rejected), not skipped", ran=True)

        # REP-B: `lean-replay` passes JOBS to the replay as OSCINT_REPLAY_JOBS, over an inherited value; without JOBS
        # the inherited value (or none) reaches it unchanged. The fake replay prints what it received.
        (t / "fake" / "replay").write_text('#!/bin/sh\necho "fake replay jobs=[${OSCINT_REPLAY_JOBS-unset}] $*"\n')
        (t / "fake" / "replay").chmod(0o755)
        for name, args, inherited, want in [
            ("no JOBS, none inherited: unset (replay uses 1)", [], None, "unset"),
            ("JOBS=4", ["JOBS=4"], None, "4"),
            ("no JOBS: the inherited value", [], "2", "2"),
            ("JOBS=3 over an inherited 2", ["JOBS=3"], "2", "3"),
            ("an invalid JOBS is passed on unchanged (replay rejects it)", ["JOBS=x"], None, "x"),
        ]:
            env = {k: v for k, v in os.environ.items() if k not in ("OSCINT_REPLAY_JOBS", "JOBS", "MAKEFLAGS")}
            if inherited is not None:
                env["OSCINT_REPLAY_JOBS"] = inherited
            r = subprocess.run(["make", "--no-print-directory", "-o", "tools", "-o", "build/lean.ok", "lean-replay",
                                "T=fake"] + args, cwd=t, env=env, capture_output=True, text=True, timeout=60)
            ok = r.returncode == 0 and f"fake replay jobs=[{want}] . build/audited.txt build/replay" in r.stdout
            print(f"{'ok  ' if ok else 'FAIL'} lean-replay: {name}")
            if not ok:
                print(r.stdout + r.stderr)
                fails += 1
    print(f"test_makefile_failclosed: {fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
