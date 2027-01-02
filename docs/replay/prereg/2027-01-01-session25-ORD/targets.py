# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Extra ORD checks. Run from the subject checkout, with its replay products, passing OUT."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

REG = Path(__file__).resolve().parent
ROOT = Path("build/replay")
PREFIX = "Quot Quot.mk Quot.lift Quot.ind".split()
SUFFIX = ("propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div "
          "Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList "
          "Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam").split()


def require(ok, what):
    if not ok:
        raise ValueError(what)


def rejects(f, reason):
    try:
        f()
    except ValueError as exc:
        if str(exc) == reason:
            print("rejected control", reason)
            return
        raise
    raise RuntimeError("missed control " + reason)


def index(path):
    names = {0: ""}
    thms, axioms = set(), []
    count = 0
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            rec = json.loads(line)
            if "in" in rec:
                part = rec["str"] if "str" in rec else rec["num"]
                base = names[part["pre"]]
                names[rec["in"]] = (base + "." if base else "") + str(part.get("str", part.get("i")))
            elif "inductive" in rec:
                count += sum(len(rec["inductive"][k]) for k in ("types", "ctors", "recs"))
            elif "thm" in rec:
                count += 1
                thms.add(names[rec["thm"]["name"]])
            elif "axiom" in rec:
                count += 1
                axioms.append(names[rec["axiom"]["name"]])
            elif any(k in rec for k in ("def", "quot", "opaque")):
                count += 1
            else:
                require(any(k in rec for k in ("il", "ie", "meta")), "unknown record")
    return count, thms, sorted(axioms), digest.hexdigest()


def timings(lines, thms):
    active = False
    n = 0
    for line in lines:
        if line == "Running lean4lean kernel on solution":
            active = True
        elif line.startswith("[anonymous]"):
            m = re.fullmatch(r"\[anonymous\]:thmDecl (\S+): lean4lean took ([1-9]\d*)", line)
            require(active and m is not None, "timing syntax or position")
            require(m[1] in thms, "unknown timed theorem")
            n += 1
        else:
            active = False
    return n


def exact(lines, expected, what):
    require(lines.count(expected) == 1, what)


def targets(audited, exported, api):
    require(len(audited) == len(set(audited)) == 4229, "audit cardinality")
    require(set(audited) <= exported, "missing audited theorem")
    require(api <= set(audited), "missing public theorem")


def tsa(lines, root):
    for sid in sorted(root.glob("2*/manifest.txt")):
        d = sid.parent
        i, = [k for k, l in enumerate(lines) if l.startswith("== " + str(d) + " (")]
        for j, signer in enumerate(("freetsa", "digicert", "sectigo"), 2):
            raw = subprocess.check_output(["openssl", "ts", "-reply", "-text", "-in",
                                           d / (signer + ".tsr")], stderr=subprocess.PIPE, text=True)
            stamp, = [s.strip() for s in raw.splitlines() if s.startswith("Time stamp:")]
            require(lines[i+j] == f"{signer}: Verification: OK; {stamp}", "token time")


def configurations(lines, files):
    seen = set()
    start = lines.index(next(l for l in lines if "tools/target/release/challenge check-all" in l)) + 1
    for i, line in enumerate(lines):
        if not line.startswith("comparator: "):
            continue
        f = line.split()[1]
        require(f in files and f not in seen, "configuration")
        seen.add(f)
        cfg = json.loads(Path(f).read_bytes())
        require(cfg["solution_module"] == "OscInt" and not cfg["definition_names"], "solution module")
        names = PREFIX + cfg["theorem_names"] + SUFFIX
        block = lines[start:i]
        exact(block, "Building OscInt", "build module")
        exact(block, "Exporting #[" + ", ".join(names) + "] from OscInt", "target list")
        start = i+1
    require(seen == set(files), "configuration set")


def main(out):
    exp = json.loads((REG / "expected.json").read_bytes())
    lines = (out / "raw.log").read_text().splitlines()
    cfg = json.loads((REG / "config.json").read_bytes())
    for row in Path("toolchain.sha256").read_text().splitlines():
        if row.strip():
            h, name, _ = row.split()
            exact(lines, f"verify-toolchain: {name}: sha256 {h} OK", "archive pin")
    root = Path(cfg["lean"]).parent.parent
    pathline = f"verify-toolchain: installed toolchain {root} is byte-identical to {root.name}.tar.zst"
    exact(lines, pathline, "toolchain root")
    rejects(lambda: exact(lines, pathline.replace(str(root), "/other"), "toolchain root"), "toolchain root")
    tsa(lines, Path("stamps"))
    altered = lines.copy()
    j = next(i for i, l in enumerate(lines) if l.startswith("freetsa: ") and "." in l)
    altered[j] = re.sub(r"(\d\d:\d\d:\d\d)\.\d+", r"\1", lines[j])
    rejects(lambda: tsa(altered, Path("stamps")), "token time")
    configurations(lines, exp["comparator_files"])
    altered = [l.replace("OscInt.API.orderPeriod,", "OscInt.API.orderPair,") for l in lines]
    rejects(lambda: configurations(altered, exp["comparator_files"]), "target list")
    print("verified both toolchain pins and root, all token times and exact comparator export lists")
    count, thms, ax, digest = index(ROOT / "export.ndjson")
    audited = Path("build/audited.txt").read_text().splitlines()
    api = {line.split(" : ")[0] for line in exp["type_ok"]}
    targets(audited, thms, api)
    rejects(lambda: targets(audited[:4162], thms, api), "audit cardinality")
    rejects(lambda: targets(audited, thms - {"OscInt.API.orderPeriod"}, api), "missing audited theorem")
    require(ax == sorted(exp["axioms_permitted"]), "axioms")
    line, = [l for l in lines if l.startswith("PASS  leanexport ")]
    require(f"  {count} declarations, {len(audited)} target theorem(s)," in line, "export counts")
    require(line.endswith("; sha256 " + digest), "export digest")
    require(any(l.startswith("PASS  nanoda  ") and l.endswith(
        f"  Checked {count} declarations with no typechecker errors") for l in lines), "nanoda count")
    print("whole-library export", digest, count, "declarations", len(audited), "targets", len(api), "public", ax)
    print("verified timed theorem names and positions", timings(lines, thms))
    slow = "[anonymous]:thmDecl No.such.theorem: lean4lean took 1050"
    rejects(lambda: timings([slow], thms), "timing syntax or position")
    rejects(lambda: timings(["Running lean4lean kernel on solution", slow], thms), "unknown timed theorem")
    for expected in exp["modules"] + exp["kernels"]:
        key = ("leanchecker " + expected) if expected in exp["modules"] else expected
        path = ROOT / "raw" / (key.replace(" ", "_") + ".txt")
        raw = path.read_text().splitlines()
        require(raw[-1] == "[exit status success: true]", "failed raw " + key)
        if expected in exp["kernels"][:-1]:
            result, = [l.split("s)  ", 1)[1] for l in lines if l.startswith("PASS  " + key + "  (")]
            require(any(l == result or l.startswith(result+",") for l in raw), "kernel detail " + key)
        if expected == exp["kernels"][-1]:
            for k in ("Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default"):
                exact(raw, k + " kernel accepts the solution", "raw verdict " + k)
            print("whole-library timed declarations", timings(raw, thms))
    print("TARGETS ALL OK")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
