# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Mutations of disposable copies of the field replay inputs."""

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
