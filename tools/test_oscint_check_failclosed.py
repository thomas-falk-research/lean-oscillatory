# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed controls for tools/oscint_check.py that need no Lean build (session 18, REP-A).

A fake `lake` on a private PATH stands in for Lean, so these controls test only the checker's handling of process
results and of the file inventory; the real Lean paths are tested by tools/test_oscint_check.sh. Never put the
fake on the PATH of an acceptance run. Usage: python3 -I tools/test_oscint_check_failclosed.py [CHECKER]
(default: the checker next to this file). Exit 0 iff every control holds; with CHECKER = a copy of the checker
before the fix, the controls marked "fix" fail, which is the evidence that they test the fix.
"""
import os
import pathlib
import shutil
import stat
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
CHECKER = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE / "oscint_check.py"

# The fake answers `lake env lean FILE` with the result lines the real prelude would print for each
# `#oscint_check THM STMT MOD` line of FILE, and exits with $FAKE_LEAN_EXIT; `lake env leanchecker M` exits 0
# silently; anything else exits 0. With $FAKE_REPLACE_WITH_FILE = a directory, `lake env lean` first moves that
# directory aside and puts a file in its place: the checker's statement listing has then already run on the real
# directory, and only the later kernel-path listing sees the file (session 19, E-3).
FAKE = r'''#!/usr/bin/env python3
import os, re, sys
a = sys.argv[1:]
if a[:2] == ["env", "lean"]:
    d = os.environ.get("FAKE_REPLACE_WITH_FILE")
    if d:
        os.rename(d, d + ".moved")
        with open(d, "w") as f:
            f.write("a file where the library directory is expected")
    for line in open(a[2], encoding="utf-8"):
        m = re.match(r"#oscint_check (\S+) (\S+) (\S+)", line)
        if m:
            print(f"OSCINT-OK {m[1]} : {m[2]} axioms [propext, Classical.choice, Quot.sound]")
            print(f"OSCINT-MODULES {m[1]} [{m[3]}]")
    sys.exit(int(os.environ.get("FAKE_LEAN_EXIT", "0")))
sys.exit(0)
'''


def run(args, env_extra, cwd):
    env = dict(os.environ, **env_extra)
    r = subprocess.run([sys.executable, "-I", str(CHECKER)] + args, cwd=cwd, env=env, capture_output=True,
                       text=True, timeout=120)
    return r.returncode, r.stdout + r.stderr


def walk_error_control():
    import importlib.util
    spec = importlib.util.spec_from_file_location("oscint_check_under_test", CHECKER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if not hasattr(mod, "lean_sources"):
        print("FAIL fix: listing error inside the walk: the checker has no fail-closed lean_sources")
        return 1
    real = os.scandir
    with tempfile.TemporaryDirectory() as t:
        bad = pathlib.Path(t) / "lib" / "Sub"
        bad.mkdir(parents=True)
        (bad.parent / "A.lean").write_text("")

        def scandir(path="."):
            if pathlib.Path(path) == bad:
                raise PermissionError(13, "planted listing error", str(path))
            return real(path)
        os.scandir = scandir
        try:
            mod.lean_sources(str(bad.parent))
        except OSError as e:
            print(f"ok   fix: listing error inside the walk propagates ({e.strerror})")
            return 0
        finally:
            os.scandir = real
    print("FAIL fix: listing error inside the walk: lean_sources returned a list")
    return 1


def plant_long_path(top, depth=24, width=200):
    """A chain of nested directories under `top` whose full path exceeds PATH_MAX (4096 on Linux), made through
    directory file descriptors. Listing its deepest directory by path fails with ENAMETOOLONG, also as root (file
    permissions do not bind root, so a permission-based control would pass vacuously there)."""
    fd = os.open(top, os.O_RDONLY)
    try:
        for i in range(depth):
            name = f"{i:02d}" + "d" * (width - 2)
            os.mkdir(name, dir_fd=fd)
            nfd = os.open(name, os.O_RDONLY, dir_fd=fd)
            os.close(fd)
            fd = nfd
    finally:
        os.close(fd)


def main():
    fails = 0
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        bindir = t / "bin"
        bindir.mkdir()
        fake = bindir / "lake"
        fake.write_text(FAKE)
        fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
        # a minimal package: statement list, statement files, toolchain and manifest
        pkg = t / "pkg"
        (pkg / "stamps").mkdir(parents=True)
        shutil.copy(ROOT / "stamps" / "statements.json", pkg / "stamps")
        # only the stamped statement files: an unstamped draft in the working tree (a batch before its freeze)
        # must not change the fixture (independent review of bc05e5a, finding 2)
        import json
        (pkg / "OscInt" / "Statements").mkdir(parents=True)
        for f in json.loads((ROOT / "stamps" / "statements.json").read_text(encoding="utf-8"))["statement_files"]:
            shutil.copy(ROOT / f["file"], pkg / f["file"])
        proj = t / "proj"
        proj.mkdir()
        shutil.copy(ROOT / "lean-toolchain", proj)
        shutil.copy(ROOT / "lake-manifest.json", proj)
        env = {"PATH": f"{bindir}{os.pathsep}{os.environ.get('PATH', '')}"}
        stmt = "OscInt.Statements.D4LimitStatement"
        base = ["--project", str(proj), "--oscint", str(pkg), "--statement", stmt]

        def expect(name, rc, needle, args, extra=None, absent=None):
            nonlocal fails
            got, out = run(args, dict(env, **(extra or {})), proj)
            if got == rc and needle in out and not (absent and absent in out):
                print(f"ok   {name} (rc {got})")
            else:
                print(f"FAIL {name}: rc {got} (want {rc}, message {needle!r}"
                      + (f", and not {absent!r}" if absent else "") + f"); output:\n{out}")
                fails += 1

        def without_statement_files(d):
            """The fixture's statements.json with an empty `statement_files` list: no listed file can then be found
            missing, so a listing that silently yields nothing gives exit 0, and the control's exit code alone tells
            fail-closed from fail-open (session 19, E-3)."""
            sj = d / "stamps" / "statements.json"
            data = json.loads(sj.read_text(encoding="utf-8"))
            data["statement_files"] = []
            sj.write_text(json.dumps(data, indent=2), encoding="utf-8")

        # positive control: the fake exits 0, so the fast path gives PARTIAL, not FAIL
        expect("positive: exit 0 with result lines", 0, "oscint-check: PARTIAL", base + ["--fast"])
        # fix: result lines must not override a non-zero exit
        expect("fix: non-zero exit with result lines", 1, "exited with code 1 after printing result lines",
               base + ["--fast"], {"FAKE_LEAN_EXIT": "1"})
        # unchanged: non-zero exit without result lines is an ERROR (exit 2)
        empty = t / "empty"
        empty.mkdir()
        (empty / "lake").write_text("#!/bin/sh\nexit 1\n")
        (empty / "lake").chmod(0o755)
        expect("unchanged: non-zero exit, no result lines", 2, "`lake env lean` failed",
               base + ["--fast"], {"PATH": f"{empty}{os.pathsep}{os.environ.get('PATH', '')}"})
        # fix: a statement directory that cannot be listed is a failure, not an empty inventory
        broken = t / "broken"
        shutil.copytree(pkg, broken)
        shutil.rmtree(broken / "OscInt" / "Statements")
        expect("fix: statement directory missing", 1, "cannot list the statement files",
               ["--project", str(proj), "--oscint", str(broken), "--no-lean"])
        # the kernel path with the fake: the package copy has no Blueprint directory, which is a visible note (the
        # closure reported by Lean is the requirement), and the run passes its kernel step
        expect("positive: kernel path, no Blueprint directory is a note", 0, "no Blueprint directory",
               base + ["--no-commitments"])
        # fix: missing OscInt library directory in the kernel path
        broken2 = t / "broken2"
        shutil.copytree(pkg, broken2)
        shutil.rmtree(broken2 / "OscInt")
        (broken2 / "OscInt").write_text("a file where the library directory is expected")
        expect("fix: OscInt library not a directory", 1, "cannot list the statement files",
               ["--project", str(proj), "--oscint", str(broken2), "--no-lean"])
        # E-3 (session 19): the two controls above fail on the checker before bc05e5a by message only (exit 1 there
        # too, from the statement files listed but missing). With an empty `statement_files` list the same broken
        # trees give exit 0 on a fail-open listing, so these variants are decided by the exit code.
        rc_missing = t / "rc_missing"
        shutil.copytree(broken, rc_missing)
        without_statement_files(rc_missing)
        expect("fix (exit code): statement directory missing", 1, "cannot list the statement files",
               ["--project", str(proj), "--oscint", str(rc_missing), "--no-lean"])
        rc_notdir = t / "rc_notdir"
        shutil.copytree(broken2, rc_notdir)
        without_statement_files(rc_notdir)
        expect("fix (exit code): OscInt library not a directory", 1, "cannot list the statement files",
               ["--project", str(proj), "--oscint", str(rc_notdir), "--no-lean"])
        # E-3 (session 19): the kernel-path listing, without --no-lean. The statement listing runs on the intact
        # package (and must not fail); the fake `lake env lean` then replaces OscInt/ by a file, so only the
        # kernel-path branch can report it.
        kern = t / "kern"
        shutil.copytree(pkg, kern)
        expect("E-3: kernel path, OscInt library not a directory", 1,
               "kernel replay rejected module OscInt: no directory", base[:3] + [str(kern)] + base[4:] +
               ["--no-commitments"], {"FAKE_REPLACE_WITH_FILE": str(kern / "OscInt")},
               absent="cannot list the statement files")
        # E-3 (session 19): an enumeration error during the kernel-path listing. OscInt/ holds a directory chain
        # whose path is longer than PATH_MAX, outside OscInt/Statements/, so the statement listing succeeds and the
        # walk of OscInt/ fails with ENAMETOOLONG (works as root).
        deep = t / "deep"
        shutil.copytree(pkg, deep)
        plant_long_path(str(deep / "OscInt"))
        expect("E-3: kernel path, enumeration error in the library listing", 1,
               "kernel replay rejected module OscInt: cannot list the library sources",
               base[:3] + [str(deep)] + base[4:] + ["--no-commitments"], absent="cannot list the statement files")
        # session 19 audit: a Blueprint path that exists but is not a directory is a failure, not the note above
        bp = t / "bp"
        shutil.copytree(pkg, bp)
        (bp / "Blueprint").write_text("a file where the Blueprint directory is expected")
        expect("fix: kernel path, Blueprint not a directory", 1, "kernel replay rejected module Blueprint",
               base[:3] + [str(bp)] + base[4:] + ["--no-commitments"], absent="note: no Blueprint directory")
    # fix: an error while listing a subdirectory propagates (in-process: os.walk reports it through onerror only)
    fails += walk_error_control()
    print(f"test_oscint_check_failclosed: {fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
