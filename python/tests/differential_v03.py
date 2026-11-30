# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Differential test of certificate contract 0.3 (docs/contract/certificate-v0.3.md, section 9): every row of
docs/contract/certificate-v0.3-fixtures.tsv with `iface` `both` through the command lines of BOTH checkers, against the
row's expected values and against each other.

Usage, from the repository root: `python3 -I python/tests/differential_v03.py <rust binary>`; exit code 0 iff every row
agrees with its expected values in both implementations and the two agree with each other on the exit code, the
status, the verdict format, the key set, the four acceptance keys, `certificate_sha256`, `statements_sha256` and
`statements_pinned`. Fixtures are checked against SHA256SUMS; the five large ones are derived as DERIVED.txt says and
checked against its digests. Standard library only.
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.getcwd()
FIX = os.path.join(ROOT, "docs", "contract", "fixtures-v0.3")
MATRIX = os.path.join(ROOT, "docs", "contract", "certificate-v0.3-fixtures.tsv")
LAUNCH = ("import sys; sys.path.insert(0, sys.argv[1]); from oscint_cert.__main__ import main; "
          "sys.exit(main(sys.argv[2:]))")
PY = [sys.executable, "-I", "-c", LAUNCH, os.path.join(ROOT, "python")]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def fixtures(tmp):
    paths = {}
    for line in open(os.path.join(FIX, "SHA256SUMS"), encoding="ascii"):
        digest, name = line.split()
        p = os.path.join(FIX, name)
        if sha(open(p, "rb").read()) != digest:
            raise SystemExit(f"fixture {name}: SHA-256 differs from SHA256SUMS")
        paths[name] = p
    derived = {}
    for line in open(os.path.join(FIX, "DERIVED.txt"), encoding="utf-8"):
        if line.startswith("#"):
            continue
        name, size, digest, _rule = line.rstrip("\n").split("\t")
        derived[name] = (int(size.split()[0]), digest.split()[1])
    le3 = open(paths["c-le-0.3.json"], "rb").read()
    mall = open(paths["m-all.json"], "rb").read()
    made = {"c-1mib.json": le3 + b" " * (1048576 - len(le3)), "c-1mib1.json": le3 + b" " * (1048577 - len(le3)),
            "m-8mib.json": mall + b" " * (8388608 - len(mall)), "m-8mib1.json": mall + b" " * (8388609 - len(mall))}
    m = json.loads(mall)
    hope = [e for e in m["entries"] if e["label"] == "HOP-E"][0]
    m["entries"] = sorted((dict(hope, label=f"X-{i}") for i in range(4097)), key=lambda e: e["label"])
    made["m-x-entries4097.json"] = (json.dumps(m, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()
    for name, data in made.items():
        size, digest = derived[name]
        if len(data) != size or sha(data) != digest:
            raise SystemExit(f"derived fixture {name}: does not match DERIVED.txt")
        p = os.path.join(tmp, name)
        with open(p, "wb") as f:
            f.write(data)
        paths[name] = p
    return paths


def pin(value, kind):
    if kind == "right":
        return value
    if kind == "upper":
        return value.upper()
    if kind == "wrong":
        return ("0" if value[0] != "0" else "1") + value[1:]
    return {"len63": value[:63], "len65": value + "0", "nonhex": "g" * 64, "empty": ""}[kind]


def argv(row, paths):
    lst = paths[row["list"]]
    a = ["check", paths[row["cert"]], "--statements", lst]
    if row["spin"] != "absent":
        a += ["--expect-statements-sha256", pin(sha(open(lst, "rb").read()), row["spin"])]
    if row["acc"] != "none":
        a += ["--acceptance", paths[row["acc"]]]
    if row["apin"] != "none":
        acc = row["acc"] if row["acc"] != "none" else "m-all.json"
        a += ["--expect-acceptance-sha256", pin(sha(open(paths[acc], "rb").read()), row["apin"])]
    if row["reqfmt"] != "none":
        a += ["--require-format", row["reqfmt"]]
    return a


def run(cmd):
    r = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, timeout=600)
    return r.returncode, r.stdout


def expect(row, rc, out, who):
    problems = []
    if str(rc) != row["exit"]:
        problems.append(f"{who}: exit {rc}, expected {row['exit']}")
        return problems, None
    if row["exit"] == "3":
        if out:
            problems.append(f"{who}: output on exit 3")
        return problems, None
    v = json.loads(out)
    vf = {"oscint-verdict/0.2": "0.2", "oscint-verdict/0.3": "0.3"}.get(v.get("format"))
    if vf != row["vformat"]:
        problems.append(f"{who}: verdict format {v.get('format')}, expected {row['vformat']}")
    if v.get("status") != row["status"]:
        problems.append(f"{who}: status {v.get('status')}, expected {row['status']}")
    want = {"accepted": row["accepted"], "acceptance_pinned": row["apinned"], "acceptance_subject": row["subject"],
            "acceptance_sha256": row["asha"]}
    for key, w in want.items():
        if w == "absent":
            if key in v:
                problems.append(f"{who}: {key} present in a 0.2 verdict")
        elif key not in v:
            problems.append(f"{who}: {key} missing")
        elif w in ("true", "false"):
            if v[key] is not (w == "true"):
                problems.append(f"{who}: {key} = {v[key]!r}, expected {w}")
        elif w == "null":
            if v[key] is not None:
                problems.append(f"{who}: {key} = {v[key]!r}, expected null")
        elif w == "set":
            if not isinstance(v[key], str) or not v[key]:
                problems.append(f"{who}: {key} = {v[key]!r}, expected a value")
    a_sha = v.get("acceptance_sha256")
    if row["asha"] == "set" and isinstance(a_sha, str) and a_sha != a_sha.lower():
        problems.append(f"{who}: acceptance_sha256 not lower case")
    return problems, v


def main(rust_bin):
    rows = []
    with open(MATRIX, encoding="utf-8") as f:
        header = None
        for line in f:
            if line.startswith("#"):
                continue
            cells = line.rstrip("\n").split("\t")
            if header is None:
                header = cells
                continue
            rows.append(dict(zip(header, cells)))
    both = [r for r in rows if r["iface"] == "both"]
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        paths = fixtures(tmp)
        for row in both:
            a = argv(row, paths)
            prc, pout = run(PY + a)
            rrc, rout = run([rust_bin] + a)
            pp, pv = expect(row, prc, pout, "python")
            rp, rv = expect(row, rrc, rout, "rust")
            cross = []
            if prc != rrc:
                cross.append(f"exit codes differ: python {prc}, rust {rrc}")
            if pv is not None and rv is not None:
                if set(pv) != set(rv):
                    cross.append(f"key sets differ: {sorted(set(pv) ^ set(rv))}")
                for key in ("format", "status", "accepted", "acceptance_pinned", "acceptance_subject",
                            "acceptance_sha256", "certificate_sha256", "statements_sha256", "statements_pinned"):
                    if pv.get(key) != rv.get(key):
                        cross.append(f"{key}: python {pv.get(key)!r}, rust {rv.get(key)!r}")
            problems = pp + rp + cross
            status = "ok" if not problems else "DIFF"
            bad += bool(problems)
            print(f"{row['id']}\t{status}\texit {prc}/{rrc}\t{'; '.join(problems)}")
    print(f"rows (iface both): {len(both)}; rows with a problem: {bad}")
    print("RESULT", "PASS" if bad == 0 else "FAIL")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
