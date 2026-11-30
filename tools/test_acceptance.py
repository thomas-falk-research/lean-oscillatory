#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of tools/acceptance.py (stdlib unittest, no network): the tool's own --self-test (synthetic repositories,
positive and planted negative controls) run as a child process, plus unit tests of the bounded parsers and helpers
(strict JSON, paths, stamp manifests, mapping files, the record adapter, verify_all's summary block, bounded local
reads and bounded child processes). Every negative case asserts a specific message, not only a failure.

Usage: python3 -I tools/test_acceptance.py      (or: python3 -I -m unittest discover -s tools -p test_acceptance.py)
"""
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest

TOOL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "acceptance.py")
_spec = importlib.util.spec_from_file_location("acceptance", TOOL)
acc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(acc)
Fail = acc.Fail


class SelfTest(unittest.TestCase):
    def test_self_test_passes_and_names_every_control(self):
        r = subprocess.run([sys.executable, "-I", TOOL, "--self-test"], capture_output=True, text=True, timeout=1800)
        lines = r.stdout.splitlines()
        controls = [x for x in lines if x.startswith("acceptance self-test: PASS: ")
                    or x.startswith("acceptance self-test: FAIL: ")]
        self.assertEqual(r.returncode, 0, r.stdout[-4000:] + r.stderr[-2000:])
        self.assertGreaterEqual(len(controls), 100)
        self.assertTrue(all(": PASS: " in x for x in controls), [x for x in controls if ": FAIL: " in x])
        self.assertRegex(lines[-1], r"^acceptance self-test: (\d+) of \1 controls as intended$")


class StrictJson(unittest.TestCase):
    def ok(self, text, cap=1 << 20):
        return acc.strict_json(text.encode("utf-8") if isinstance(text, str) else text, "t", cap)

    def bad(self, text, needle, cap=1 << 20):
        with self.assertRaises(Fail) as cm:
            self.ok(text, cap)
        self.assertIn(needle, str(cm.exception))

    def test_duplicates_at_any_depth_and_after_unescaping(self):
        self.bad('{"a": 1, "a": 1}', "duplicate key 'a'")
        self.bad('{"x": [{"y": {"a": 1, "a": 2}}]}', "duplicate key 'a'")
        self.bad('{"a": 1, "\\u0061": 1}', "duplicate key 'a'")
        self.assertEqual(self.ok('{"a": {"a": 1}}'), {"a": {"a": 1}})  # the same key in different objects

    def test_constants_and_overflow(self):
        for c in ("NaN", "Infinity", "-Infinity"):
            self.bad('{"a": %s}' % c, "is not allowed")
        self.bad('{"a": 1e999}', "overflows to infinity")

    def test_depth(self):
        self.ok("[" * 32 + "]" * 32)
        self.bad("[" * 33 + "]" * 33, "nesting depth exceeds 32")
        self.bad("[" * 100000 + "]" * 100000, "nesting depth exceeds 32")

    def test_text(self):
        self.bad(b'{"a": "\xff"}', "not valid UTF-8")
        self.bad(b"\xef\xbb\xbf{}", "byte-order mark")
        self.bad('{"a": "\\ud800"}', "lone surrogate")
        self.bad('{"\\udfff": 1}', "lone surrogate")
        self.assertEqual(self.ok('{"a": "\\ud83d\\ude00"}'), {"a": "\U0001F600"})  # a valid pair is one scalar
        self.bad('{"a": "x\ny"}', "is not valid JSON")  # raw control character in a string

    def test_cap(self):
        data = b"{}" + b" " * 98
        self.assertEqual(self.ok(data, cap=100), {})
        self.bad(data + b" ", "has more than 100 bytes", cap=100)


class Paths(unittest.TestCase):
    def test_good(self):
        for p, top in [("docs/replay/2026-11-29-session18-PRP-verify-all.txt", "docs/replay"),
                       ("review/2026-11-29-PRP-post-proof-answers.md", "review"), ("a/b+c_d-e.f", None)]:
            self.assertEqual(acc.want_path(p, "p", top), p)
        self.assertEqual(acc.want_stamp("stamps/20261129T142232Z-97eaf991f6a7", "s"),
                         "stamps/20261129T142232Z-97eaf991f6a7")

    def test_bad(self):
        for p, top, needle in [
            ("", None, "is empty"), ("docs/replay/../x", "docs/replay", "'..'"), ("../x", None, "'..'"),
            ("/docs/replay/x", "docs/replay", "leading '/'"), ("docs\\replay\\x", None, "backslash"),
            ("file:docs/x", None, "file: URL"), ("FILE:/x", None, "file: URL"), ("docs/a\nb", None, "line break"),
            ("docs/a\x00b", None, "NUL"), ("docs/é", None, "not ASCII"), ("docs//x", None, "empty or '.'"),
            ("docs/./x", None, "empty or '.'"), ("docs/x/", None, "empty or '.'"), ("docs/a b", None, "outside"),
            ("docs/a@b", None, "outside"), ("docs/a:b", None, "outside"), ("docs/replay", "docs/replay", "under"),
            ("docs/replayx/a", "docs/replay", "under"), ("review/x.md", "docs/replay", "under docs/replay/"),
            ("a/" * 600 + "x", None, "longer than"),
        ]:
            with self.assertRaises(Fail, msg=p) as cm:
                acc.want_path(p, "p", top)
            self.assertIn(needle, str(cm.exception), p)
        for s in ("stamps/roots", "stamps/pins.txt", "stamps/a/b", "stamps"):
            with self.assertRaises(Fail):
                acc.want_stamp(s, "s")
        with self.assertRaises(Fail):
            acc.want_path(5, "p")


class Manifest(unittest.TestCase):
    def manifest(self):
        h = "0" * 64
        return {"format": acc.FORMAT, "subject_commit": "a" * 40, "registry_sha256": h, "entries": [
            {"label": "S4.1′", "name": "N", "commitment": h, "proved_by": "P", "replay_commit": "b" * 40,
             "record_path": "docs/replay/r.txt", "record_sha256": h, "log_sha256": h,
             "reviews": [{"path": "review/x.md", "sha256": h, "stamp": "stamps/s"}]},
            {"label": "HOP-E", "name": "N2", "commitment": h, "proved_by": "P2", "replay_commit": "b" * 40,
             "record_path": "docs/replay/r.txt", "record_sha256": h, "log_sha256": h,
             "reviews": [{"path": "review/x.md", "sha256": h, "stamp": "stamps/s"}]}]}

    def test_roundtrip_and_order_independence(self):
        m = self.manifest()
        data = acc.serialise(m)
        self.assertEqual(acc.parse_manifest(data), m)
        self.assertTrue(data.endswith(b"}\n") and "S4.1′".encode() in data)  # ensure_ascii=False
        m["entries"].reverse()
        self.assertEqual(acc.parse_manifest(json.dumps(m).encode()), m)  # any order and layout parses

    def test_schema_failures(self):
        m = self.manifest()
        for mutate, needle in [
            (lambda m: m.update(format="oscint-acceptance 1"), "reads only"),
            (lambda m: m["entries"][0].update(proved_by=None), "proved_by must be a JSON string"),
            (lambda m: m["entries"][0].update(proved_by=""), "1 to 1024 characters"),
            (lambda m: m["entries"][0].update(label=True), "label must be a JSON string, not a JSON boolean"),
            (lambda m: m["entries"][0]["reviews"][0].update(sha256="g" * 64), "64 lower-case hex"),
            (lambda m: m["entries"][1].update(label="S4.1′"), "duplicate label"),
            (lambda m: m["entries"].clear(), "at least one entry"),
            (lambda m: m["entries"][0].pop("reviews"), "missing key(s) ['reviews']"),
        ]:
            mm = json.loads(json.dumps(m))
            mutate(mm)
            with self.assertRaises(Fail) as cm:
                acc.parse_manifest(json.dumps(mm).encode())
            self.assertIn(needle, str(cm.exception))


class StampManifest(unittest.TestCase):
    H = "1" * 64
    GOOD = f"OSCINT-MANIFEST 1\ncommit {'c' * 40}\n{H}  a.txt\n{H}  review/x.md\ncommitment {H}  N\n" \
           f"challenge-export {H}  X.ndjson\n"

    def test_good(self):
        self.assertEqual(acc.parse_stamp_manifest(self.GOOD.encode(), "m"),
                         ("c" * 40, {"a.txt": self.H, "review/x.md": self.H}))

    def test_bad(self):
        for text, needle in [
            (self.GOOD.replace("MANIFEST 1", "MANIFEST 2"), "does not start"),
            (self.GOOD.replace("c" * 40, "c" * 12), "line 2"),
            (self.GOOD.rstrip("\n"), "no final newline"),
            (self.GOOD.replace("\n", "\r\n"), "carriage return"),
            (self.GOOD + f"{self.H}  late.txt\n", "malformed"),
            (self.GOOD.replace("a.txt", "review/x.md"), "twice"),
            (self.GOOD.replace(f"commitment {self.H}  N\n", "").replace("challenge-export", "x"), "malformed"),
            (f"OSCINT-MANIFEST 1\ncommit {'c' * 40}\n{self.H}  a.txt\n", "no commitment"),
            (self.GOOD.replace(f"{self.H}  a.txt", f"{'A' * 64}  a.txt"), "malformed"),
            (self.GOOD.replace(f"{self.H}  a.txt", f"{'a' * 63}  a.txt"), "malformed"),
        ]:
            with self.assertRaises(Fail, msg=text) as cm:
                acc.parse_stamp_manifest(text.encode(), "m")
            self.assertIn(needle, str(cm.exception), text)


class Mapping(unittest.TestCase):
    ROW = "PROP-P\t" + "c" * 40 + "\tdocs/replay/r.txt\treview/a.md@stamps/s1;review/b.md@stamps/s2"

    def test_good(self):
        rows = acc.parse_mapping(f"# comment\n\n{self.ROW}\n".encode(), "m")
        self.assertEqual(rows, [acc.MapRow("PROP-P", "c" * 40, "docs/replay/r.txt",
                                           [("review/a.md", "stamps/s1"), ("review/b.md", "stamps/s2")])])

    def test_bad(self):
        for text, needle in [
            (self.ROW + "\r\n", "carriage return"), (self.ROW.rsplit("\t", 1)[0], "3 tab-separated"),
            (self.ROW + "\textra", "5 tab-separated"), (self.ROW + "\n" + self.ROW, "occurs twice"),
            (self.ROW.replace("@stamps/s2", ""), "review_path@stamp_dir"),
            (self.ROW.replace("review/b.md@stamps/s2", "review/a.md@stamps/s2"), "listed twice"),
            (self.ROW.replace("c" * 40, "c" * 12), "40 lower-case hex"), ("# only a comment\n", "no rows"),
            (self.ROW.replace("@stamps/s1", "@stamps/s1@x"), "review_path@stamp_dir"),
        ]:
            with self.assertRaises(Fail, msg=text) as cm:
                acc.parse_mapping(text.encode(), "m")
            self.assertIn(needle, str(cm.exception), text)


def record_bytes(commit="d" * 40, log=b"line\n", header_extra=(), stated=None):
    head = ["# SPDX-FileCopyrightText: 2026 X", "# SPDX-License-Identifier: CC-BY-4.0", "#",
            f"# make verify-all on {commit} (clean tree), exit code 0.", *header_extra,
            acc.LOG_HASH_PREFIX + (stated or hashlib.sha256(log).hexdigest())]
    return ("\n".join(head) + "\n").encode() + acc.LOG_MARKER + b"\n" + log + acc.WATCH_MARKER + b"\nw\n"


class RecordAdapter(unittest.TestCase):
    def test_segment_is_exactly_the_bytes_between_the_markers(self):
        log = b"a\r\nb\n\n  # ---- log of the run ----  \n"  # CR, blank line, a marker that is not a whole line
        rec = acc.parse_record(record_bytes(log=log), "r")
        self.assertEqual(rec.log_sha256, hashlib.sha256(log).hexdigest())
        self.assertEqual(rec.stated, rec.log_sha256)
        self.assertEqual(rec.replay, "d" * 40)
        self.assertEqual(rec.lines, [b"a\r", b"b", b"", b"  # ---- log of the run ----  "])

    def test_unknown_formats(self):
        good = record_bytes()
        for data, needle in [
            (good.replace(b"make verify-all on", b"make check on"), "unknown record format"),
            (good.replace(b"# SPDX-License", b"SPDX-License"), "unknown record format"),
            (good.replace(acc.LOG_HASH_PREFIX.encode(), b"# digest: "), "unknown record format"),
            (record_bytes(header_extra=["# and make verify-all on " + "e" * 40]), "2 times"),
            (good.replace(b"\n", b"\r\n"), "exactly once"),
            (good.replace(acc.WATCH_MARKER + b"\n", b""), "exactly once"),
            (record_bytes(log=acc.WATCH_MARKER + b"\n"), "exactly once"),
        ]:
            with self.assertRaises(Fail) as cm:
                acc.parse_record(data, "r")
            self.assertIn(needle, str(cm.exception))

    def test_header_phrases(self):
        rec = acc.parse_record(record_bytes(header_extra=["# exit status 3 of an earlier attempt"]), "r")
        self.assertTrue(any("exit code(s) ['3']" in p for p in acc.header_problems(rec)))
        rec = acc.parse_record(record_bytes(), "r")
        self.assertEqual(acc.header_problems(rec), [])

    def test_summary_block(self):
        block = [b"", b"== verify-all"] + [f"{'PASS':<11} {s}".encode() for s in acc.STAGES] + [b"RESULT PASS"]
        self.assertEqual(acc.summary_problems([b"PASS  leanchecker OscInt.A"] + block), [])
        self.assertTrue(acc.summary_problems(block + [b"tail"]))  # RESULT PASS must be the last line
        self.assertTrue(acc.summary_problems(block[:-1] + [b"RESULT PASS "]))
        self.assertTrue(acc.summary_problems(block + block))  # two summaries
        self.assertTrue(acc.summary_problems([b"INCOMPLETE  lean"] + block))


class Bounded(unittest.TestCase):
    def test_fifo_and_symlink_are_refused_without_blocking(self):
        with tempfile.TemporaryDirectory() as d:
            fifo = os.path.join(d, "f")
            os.mkfifo(fifo)
            t = time.monotonic()
            with self.assertRaises(Fail) as cm:
                acc.read_local(fifo, 10, "x")
            self.assertIn("not a regular file", str(cm.exception))
            self.assertLess(time.monotonic() - t, 5)
            p = os.path.join(d, "p")
            with open(p, "wb") as f:
                f.write(b"0123456789")
            self.assertEqual(acc.read_local(p, 10, "x"), b"0123456789")
            with self.assertRaises(Fail):
                acc.read_local(p, 9, "x")
            os.symlink(p, os.path.join(d, "l"))
            with self.assertRaises(Fail) as cm:
                acc.read_local(os.path.join(d, "l"), 10, "x")
            self.assertIn("symbolic link", str(cm.exception))

    def test_child_output_and_time_are_bounded(self):
        env = acc.tool_env()
        with self.assertRaises(Fail) as cm:
            acc.run_bounded([sys.executable, "-I", "-c", "import sys; sys.stdout.write('x' * 5000)"], env=env,
                            label="child", cap=1000)
        self.assertIn("more than 1000 bytes", str(cm.exception))
        t = time.monotonic()
        with self.assertRaises(Fail) as cm:
            acc.run_bounded([sys.executable, "-I", "-c", "import time; time.sleep(30)"], env=env, label="child",
                            timeout=1)
        self.assertIn("did not finish within 1 s", str(cm.exception))
        self.assertLess(time.monotonic() - t, 20)
        self.assertEqual(acc.run_bounded([sys.executable, "-I", "-c", "print('ok')"], env=env, label="c")[:2],
                         (0, b"ok\n"))

    def test_tool_env_drops_git_variables(self):
        os.environ["GIT_DIR"] = "/nowhere"
        try:
            env = acc.tool_env()
        finally:
            del os.environ["GIT_DIR"]
        self.assertNotIn("GIT_DIR", env)
        self.assertEqual(env["GIT_NO_REPLACE_OBJECTS"], "1")


class Cli(unittest.TestCase):
    def run_tool(self, *args):
        return subprocess.run([sys.executable, "-I", TOOL, *args], capture_output=True, text=True, timeout=120)

    def test_usage_errors_exit_2(self):
        self.assertEqual(self.run_tool().returncode, 2)
        self.assertEqual(self.run_tool("check", "--repo", ".").returncode, 2)
        with tempfile.TemporaryDirectory() as d:
            r = self.run_tool("check", "--repo", d, "--candidate=HEAD", "--manifest-file", "x")
            self.assertEqual(r.returncode, 2)
            self.assertRegex(r.stderr, "not a git work tree|not the top level of its work tree")
            r = self.run_tool("generate", "--repo", d, "--subject", "HEAD", "--mapping", "m", "--output", "o")
            self.assertEqual(r.returncode, 2)
            self.assertIn("40 lower-case hex", r.stderr)


if __name__ == "__main__":
    unittest.main()
