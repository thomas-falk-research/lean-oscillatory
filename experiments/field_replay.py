# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Run the unchanged field verifier against archived and current arithmetic."""

import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PACKET = Path("experiments/oscint-field")
PACKAGE = Path("python/oscint_cert")
OLD = "fd1446c0551369a5b123d30e43551d9c9559edbedadacff31c19ccfe50d79584"
CURRENT = "5bdceaa2b1d180bd1107c25730857535854df88cc651124f538f508d79d3c38d"
OLD_KERNELS = "48e4af37e22f123bd6e2d99ad99cc084a967884031cf8051b418390a7fbff90b"
CURRENT_KERNELS = "854c82c54cd3117ba0b43e19d12a6b87c0280e16b2feb358d6e38950d7b93766"
ARCHIVE = "78f90bf530b90c9737432214f77daedecf92007bf9b070d584479c087119deb5"
UPDATED = "881153ba0f1e0cc7955ab4e85b7f3670924fd334d8c1541c61e1d52d47b737a2"
OLD_PINS = "03fb7ce578ab7368a8db4bde9d11a18a59715eb218a699ebf2a2a21e0e6e6848"
NEW_PINS = "2222823722edaae306dec566270eaab13119d60d1e98423d2f0f93996fafba98"


def checked(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"digest mismatch {path}")
    return data


def stage(source, root, *, current):
    packet, package = root / PACKET, root / PACKAGE
    package.mkdir(parents=True)
    for path in (source / PACKAGE).glob("*.py"):
        (package / path.name).write_bytes(path.read_bytes())
    arithmetic = package / "rational.py"
    kernels = package / "kernels.py"
    data = checked(arithmetic, CURRENT)
    source_code = checked(kernels, CURRENT_KERNELS)
    if not current:
        # Undo only the six lines added by dc06627. Both byte sequences are pinned.
        lines = data.splitlines(keepends=True)
        del lines[181:187]
        arithmetic.write_bytes(b"".join(lines))
        checked(arithmetic, OLD)
        # Restore the single division in ls_d_envelope before c34b676.
        lines = source_code.splitlines(keepends=True)
        lines[63:73] = [b"    e = R.div(c, rt)\n"]
        kernels.write_bytes(b"".join(lines))
        checked(kernels, OLD_KERNELS)

    manifest = checked(source / PACKET / "SHA256SUMS", ARCHIVE)
    for line in manifest.decode().splitlines():
        digest, name = line.split("  ", 1)
        dest = packet / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(checked(source / PACKET / name, digest))
    # Keep the newer gain tests in discovery, separately from the original packet.
    for name in ("oscint_field/gains.py", "tests/test_gains.py", "check_gains.py",
                 "gain_study.py", "notes/GAINS.md"):
        (packet / name).write_bytes((source / PACKET / name).read_bytes())

    # The verifier discovers files dynamically. Reject new inputs that would
    # disappear in the temporary copy, even when every archived byte matches.
    for pattern in ("notes/*.sha256", "tests/**/*.py", "evidence/**/*", "examples/**/*"):
        for path in (source / PACKET).glob(pattern):
            if path.is_file() and not (root / path.relative_to(source)).is_file():
                raise ValueError(f"unstaged file {path}")

    pins = packet / "notes/oscint.sha256"
    if current:
        updated = checked(pins, OLD_PINS).replace(OLD.encode(), CURRENT.encode())
        pins.write_bytes(updated.replace(OLD_KERNELS.encode(), CURRENT_KERNELS.encode()))
        manifest = manifest.replace(OLD_PINS.encode(), NEW_PINS.encode())
    (packet / "SHA256SUMS").write_bytes(manifest)
    checked(packet / "SHA256SUMS", UPDATED if current else ARCHIVE)
    checked(pins, NEW_PINS if current else OLD_PINS)
    for line in pins.read_text().splitlines():
        digest, name = line.split("  ", 1)
        checked(packet / name, digest)


def main():
    for current in (False, True):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            stage(ROOT, root, current=current)
            print("Field replay with rational.py", CURRENT if current else OLD,
                  "and kernels.py", CURRENT_KERNELS if current else OLD_KERNELS, flush=True)
            env = dict(os.environ, PYTHONPATH=str(root / "python"), PYTHONNOUSERSITE="1")
            subprocess.run([sys.executable, "-B", "-u", "verify.py"],
                           cwd=root / PACKET, env=env, check=True)


if __name__ == "__main__":
    main()
