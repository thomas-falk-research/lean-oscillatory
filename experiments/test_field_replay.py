# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Mutations of disposable copies of the field replay inputs."""

import hashlib
from pathlib import Path
import shutil
import tempfile
import unittest

import field_replay as replay


class ReplayTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.source = Path(tmp.name)
        for folder in (replay.PACKET, replay.PACKAGE):
            for src in (replay.ROOT / folder).rglob("*"):
                if src.is_file() and "__pycache__" not in src.parts:
                    dest = self.source / src.relative_to(replay.ROOT)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(src, dest)

    def rejected(self, path, reason):
        for current in (False, True):
            with self.subTest(path=path, current=current), tempfile.TemporaryDirectory() as name:
                with self.assertRaisesRegex(ValueError, reason) as error:
                    replay.stage(self.source, Path(name), current=current)
                self.assertIn(path.name, str(error.exception))

    def test_both_versions_stage(self):
        # A driver rejecting every input would also pass the mutation tests.
        expected = {
            False: "78f90bf530b90c9737432214f77daedecf92007bf9b070d584479c087119deb5",
            True: "881153ba0f1e0cc7955ab4e85b7f3670924fd334d8c1541c61e1d52d47b737a2",
        }
        original = self.source / replay.PACKET
        for current, digest in expected.items():
            with self.subTest(current=current), tempfile.TemporaryDirectory() as name:
                root = Path(name)
                replay.stage(self.source, root, current=current)
                packet = root / replay.PACKET
                manifest = (packet / "SHA256SUMS").read_bytes()
                self.assertEqual(hashlib.sha256(manifest).hexdigest(), digest)
                modules = []
                for module in ("kernels.py", "rational.py"):
                    path = replay.PACKAGE / module
                    data = (root / path).read_bytes()
                    self.assertEqual(data == (self.source / path).read_bytes(), current)
                    modules.append(f"{hashlib.sha256(data).hexdigest()}  ../../{path}\n")
                pins = (packet / "notes/oscint.sha256").read_bytes()
                self.assertEqual(pins, "".join(modules).encode())
                pin_line = f"{hashlib.sha256(pins).hexdigest()}  notes/oscint.sha256"
                self.assertIn(pin_line.encode(), manifest.splitlines())
                if not current:
                    self.assertEqual(manifest, (original / "SHA256SUMS").read_bytes())
                    self.assertEqual(pins, (original / "notes/oscint.sha256").read_bytes())

    def test_edits_in_replaced_lines(self):
        for module, marker in (("kernels.py", b"lo, hi = R.inv(rt)"),
                               ("rational.py", b"return (a[0] ** n, a[1] ** n)")):
            path = replay.PACKAGE / module
            file = self.source / path
            original = file.read_bytes()
            self.assertEqual(original.count(marker), 1)
            file.write_bytes(original.replace(marker, b"pass"))
            self.rejected(path, "digest mismatch")
            file.write_bytes(original)

    def test_digest_change(self):
        for path in (replay.PACKAGE / "rational.py", replay.PACKAGE / "kernels.py",
                     replay.PACKET / "verify.py", replay.PACKET / "SHA256SUMS",
                     replay.PACKET / "notes/oscint.sha256", replay.PACKET / "data/raw/ENSO.dat"):
            file = self.source / path
            original = file.read_bytes()
            file.write_bytes(original + b" ")
            self.rejected(path, "digest mismatch")
            file.write_bytes(original)

    def test_discovery_cannot_silently_drop_files(self):
        for name in ("notes/new.sha256", "tests/test_extra.py", "tests/__init__.py",
                     "evidence/extra.csv", "evidence/peg/extra.json", "examples/extra.csv"):
            path = self.source / replay.PACKET / name
            path.write_bytes(b"unexpected")
            self.rejected(path, "unstaged file")
            path.unlink()


if __name__ == "__main__":
    unittest.main()
