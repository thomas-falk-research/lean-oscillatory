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
    print(f"test_makefile_failclosed: {fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
