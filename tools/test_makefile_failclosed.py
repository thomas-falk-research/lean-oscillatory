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
        # Session 20 (findings L3, N2 of review/2026-11-29-hop-entry-repb-review-answers.md): only JOBS on the make
        # command line counts; a JOBS in the environment (a generic name) is ignored; the value reaches the replay as
        # an environment variable, never as shell text, so a quote in it is literal; `JOBS=` is passed empty, which the
        # replay rejects, never read as "no JOBS".
        for name, args, inherited, want, env_jobs in [
            ("no JOBS, none inherited: unset (replay uses 1)", [], None, "unset", None),
            ("JOBS=4", ["JOBS=4"], None, "4", None),
            ("no JOBS: the inherited value", [], "2", "2", None),
            ("JOBS=3 over an inherited 2", ["JOBS=3"], "2", "3", None),
            ("an invalid JOBS is passed on unchanged (replay rejects it)", ["JOBS=x"], None, "x", None),
            ("JOBS in the environment is ignored: the inherited value", [], "2", "2", "8"),
            ("JOBS in the environment is ignored: none inherited, unset", [], None, "unset", "8"),
            ("a quote in JOBS reaches the replay literally (no shell text)", ["JOBS=4'x"], None, "4'x", None),
            ("a make function in JOBS reaches the replay literally",
             ["JOBS=$(error unexpected expansion)"], None, "$(error unexpected expansion)", None),
            ("JOBS= on the command line is passed empty (replay rejects it)", ["JOBS="], "2", "", None),
        ]:
            env = {k: v for k, v in os.environ.items() if k not in ("OSCINT_REPLAY_JOBS", "JOBS", "MAKEFLAGS")}
            if inherited is not None:
                env["OSCINT_REPLAY_JOBS"] = inherited
            if env_jobs is not None:
                env["JOBS"] = env_jobs
            r = subprocess.run(["make", "--no-print-directory", "-o", "tools", "-o", "build/lean.ok", "lean-replay",
                                "T=fake"] + args, cwd=t, env=env, capture_output=True, text=True, timeout=60)
            ok = r.returncode == 0 and f"fake replay jobs=[{want}] . build/audited.txt build/replay" in r.stdout
            print(f"{'ok  ' if ok else 'FAIL'} lean-replay: {name}")
            if not ok:
                print(r.stdout + r.stderr)
                fails += 1
        # Owner decision 7 (2026-12-01): `inventory` runs in mode prebuild unless MODE on the command line names one
        # of the three modes; any other MODE reaches the tool as the single word `invalid-mode`, never as shell text.
        (t / "fake" / "inventory").write_text('#!/bin/sh\necho "fake inventory $# [$1] [$2]"\n[ "$1" != invalid-mode ]\n')
        (t / "fake" / "inventory").chmod(0o755)
        for name, args, env_mode, want in [
            ("no MODE: prebuild", [], None, "prebuild"),
            ("MODE=prebuild", ["MODE=prebuild"], None, "prebuild"),
            ("MODE=prebuilt", ["MODE=prebuilt"], None, "prebuilt"),
            ("MODE=postbuild", ["MODE=postbuild"], None, "postbuild"),
            ("MODE in the environment is ignored", [], "postbuild", "prebuild"),
            ("an unknown MODE is rejected", ["MODE=build"], None, "invalid-mode"),
            ("MODE= is rejected, not read as the default", ["MODE="], None, "invalid-mode"),
            ("two words are rejected", ["MODE=prebuild postbuild"], None, "invalid-mode"),
            ("shell text in MODE does not reach the shell", ["MODE=prebuild; touch planted"], None, "invalid-mode"),
            ("a make function in MODE is not expanded", ["MODE=$(shell touch planted)prebuild"], None, "invalid-mode"),
        ]:
            env = {k: v for k, v in os.environ.items() if k not in ("MODE", "MAKEFLAGS")}
            if env_mode is not None:
                env["MODE"] = env_mode
            r = subprocess.run(["make", "--no-print-directory", "-o", "tools", "inventory", "T=fake"] + args, cwd=t,
                               env=env, capture_output=True, text=True, timeout=60)
            ok = (f"fake inventory 2 [{want}] [.]" in r.stdout and (r.returncode != 0) == (want == "invalid-mode")
                  and not (t / "planted").exists())
            print(f"{'ok  ' if ok else 'FAIL'} inventory: {name}")
            if not ok:
                print(r.stdout + r.stderr)
                fails += 1
    print(f"test_makefile_failclosed: {fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
