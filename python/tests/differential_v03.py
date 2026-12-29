# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Differential test of certificate contract 0.3 (docs/contract/certificate-v0.3.md, section 9): every row of
docs/contract/certificate-v0.3-fixtures.tsv with `iface` `both` through the command lines of BOTH checkers, against the
row's expected values and against each other.

Usage, from the repository root: `python3 -I python/tests/differential_v03.py <rust binary>`; exit code 0 iff every row
agrees with its expected values and input digests in both implementations and the two agree with each other on the exit code, the
status, the verdict format, the key set, the four acceptance keys, `certificate_sha256`, `statements_sha256` and
`statements_pinned`. For structurally valid cases, check the kind, assumption
keys and statement reference against the inputs and recomputed bounds against independent brackets and
the input claims. Check the activation reason in N18 and the size diagnostics of the oversized derived fixtures.
Fixtures are checked against SHA256SUMS. The five large ones are derived as DERIVED.txt says and checked
against its digests. Standard library only.
"""
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.getcwd()
FIX = os.path.join(ROOT, "docs", "contract", "fixtures-v0.3")
MATRIX = os.path.join(ROOT, "docs", "contract", "certificate-v0.3-fixtures.tsv")
LAUNCH = ("import sys; sys.path.insert(0, sys.argv[1]); from oscint_cert.__main__ import main; "
          "sys.exit(main(sys.argv[2:]))")
PY = [sys.executable, "-IB", "-c", LAUNCH, os.path.join(ROOT, "python")]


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
    return r.returncode, r.stdout, r.stderr


KEYS_02 = {"format", "status", "kind", "reasons", "checker", "statements_sha256", "statement",
           "numeric_rung", "assumptions", "recomputed", "hypothesis", "certificate_sha256", "statements_pinned"}
KEYS_03 = KEYS_02 | {"accepted", "acceptance_sha256", "acceptance_pinned", "acceptance_subject"}


def alternating(term, n):
    """Bracket an alternating sum of decreasing nonnegative terms, starting positive."""
    partial = sum((-1)**j * term(j) for j in range(n))
    return sorted((partial, partial + (-1)**n * term(n)))


def radical(x, n):
    """Enclose the positive nth root in [0,4] by dyadic subdivision."""
    lo, hi = Fraction(0), Fraction(4)
    for _ in range(400):
        mid = (lo + hi) / 2
        if mid**n <= x:
            lo = mid
        else:
            hi = mid
    return lo, hi


def bessel(n, x):
    # For the three arguments below, successive magnitudes have ratio
    # (x/2)^2 / ((j+1)(j+n+1)) <= 1/2.
    z = Fraction(x) / 2
    return alternating(lambda j: z**(2*j+n) / (math.factorial(j) * math.factorial(j+n)), 64)


@lru_cache(maxsize=6)
def reference(kind, inputs):
    """Independent brackets for the six fixed inputs. See contract 0.1 §4 and 0.2 §8.

    These test the returned enclosures on this matrix only. A change to an input
    requires a new calculation. No use of either implementation's arithmetic.
    """
    args = json.loads(inputs)
    if kind == "lattice-envelope" and args == {"d": 1, "t": "2"}:
        # Machin's identity gives pi from two alternating arctangent series.
        def atan(q):
            return alternating(lambda j: Fraction(1, (2*j+1) * q**(2*j+1)), 90)

        a, b = atan(5), atan(239)
        pi = 16*a[0] - 4*b[1], 16*a[1] - 4*b[0]
        s, c = radical(7, 2), radical(4, 3)
        return tuple(min(1, 4*(1+s[i]) / (3*pi[1-i]*c[1-i])) for i in (0, 1))
    if kind == "bessel-j" and args == {"n": 0, "x": "1"}:
        return bessel(0, 1)
    if kind == "lattice-population" and args == {"n": 1, "t": "1"}:
        return tuple(x*x for x in bessel(1, 2))
    if kind == "vdc-hypothesis" and args == {
        "a": "-1/2", "b": "1/2", "mu": "4/5", "t": "100", "order": 2,
        "phase": [{"amp": "1", "fn": "cos", "freq": 1}],
    }:
        # cos(x) >= 1 - x^2/2 >= 7/8. The bound is 8/sqrt(100 * 4/5).
        return radical(Fraction(4, 5), 2)
    if kind == "hop-entry" and args.get("degree") in (12, 300) and args == {
        "d": 1, "degree": args["degree"], "digits": 20, "domain": {"type": "infinite"},
        "hops": [{"im": "0", "re": "1/2", "z": [j]} for j in (1, -1)],
        "source": [0], "target": [1], "t": "1/2",
    }:
        if args["degree"] == 300:
            return None  # exceeds 256
        # The shifts commute. For displacement +1 the two exponential series
        # contribute terms (i/4)^(2j+1) / ((j+1)! j!), giving i J_1(1/2).
        y = bessel(1, Fraction(1, 2))
        return {"re": (0, 0), "im": y, "amplitude": y, "probability": tuple(x*x for x in y)}
    raise ValueError(f"unrecognised numerical fixture: {kind} {inputs}")


def encloses(got, expected, claim):
    """Require the reference bracket inside the checker output, including endpoints.

    If a future checker returns a tighter correct interval, refine the reference.
    """
    if expected is None:
        return got is None
    if isinstance(expected, dict):
        return (isinstance(got, dict) and got.keys() == expected.keys()
                and all(encloses(got[k], expected[k], claim[k]) for k in expected))
    if not isinstance(got, dict) or got.keys() != {"lo", "hi"}:
        return False
    if not all(isinstance(s, str) and re.fullmatch(r"-?[0-9]{1,512}(?:/[0-9]{1,512})?", s) for s in got.values()):
        return False
    try:
        lo, hi = Fraction(got["lo"]), Fraction(got["hi"])
        lower, upper = Fraction(claim["lo"]), Fraction(claim["hi"])
        if not lo <= expected[0] <= expected[1] <= hi:
            return False
        # These fixtures are well away from rounding thresholds. Every scalar
        # claim either contains the recomputation or lies strictly to one side.
        if expected[1] < lower:
            return hi < lower
        if expected[0] > upper:
            return lo > upper
        return lower <= lo <= hi <= upper
    except (ValueError, ZeroDivisionError):
        return False


def expected_fields(row, paths):
    """Derive bindings from the actual fixture bytes, before either implementation runs."""
    if row["exit"] == "3":
        return {}
    fields = {"format": "oscint-verdict/" + row["vformat"], "status": row["status"],
              "certificate_sha256": sha(Path(paths[row["cert"]]).read_bytes()),
              "statements_sha256": sha(Path(paths[row["list"]]).read_bytes()),
              "statements_pinned": row["spin"] != "absent"}
    if row["vformat"] == "0.3":
        values = {"true": True, "false": False, "null": None}
        fields["accepted"] = values[row["accepted"]]
        fields["acceptance_pinned"] = values[row["apinned"]]
        manifest = Path(paths[row["acc"]]).read_bytes() if row["acc"] != "none" else None
        fields["acceptance_sha256"] = sha(manifest) if row["asha"] == "set" else values[row["asha"]]
        fields["acceptance_subject"] = (json.loads(manifest)["subject_commit"]
                                        if row["subject"] == "set" else values[row["subject"]])
    # Malformed certificates can fail before binding. The four disjoint-claim rows
    # pass binding and only then fail the numerical check.
    if row["status"] in ("CERTIFIED", "UNRESOLVED") or row["id"] in ("O04", "O05", "O12", "O13"):
        cert = json.loads(Path(paths[row["cert"]]).read_text(encoding="utf-8"))
        fields.update(kind=cert["kind"], assumptions=cert["assumptions"], statement=None)
        bounds = reference(cert["kind"], json.dumps(cert["inputs"], sort_keys=True))
        claim = cert["claim"]
        if cert["kind"] == "vdc-hypothesis":
            claim = claim["bound"]
            fields["hypothesis"] = "PASS"
        fields["recomputed"] = bounds, claim
        if cert["statement"] is not None:
            registry = json.loads(Path(paths[row["list"]]).read_text(encoding="utf-8"))
            entry, = (r for r in registry["statements"] if r["label"] == cert["statement"]["label"])
            fields["statement"] = {k: entry[k] for k in ("label", "name", "commitment", "proved_by")}
            if any(fields["statement"][k] != cert["statement"][k] for k in ("name", "commitment")):
                raise ValueError(f"{row['id']}: certificate disagrees with statement list")
    return fields


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r}")
        result[key] = value
    return result


def finite_number(text):
    number = float(text)
    if not math.isfinite(number):
        raise ValueError("nonfinite number")
    return number


def expect(row, rc, out, who, fields, *, stderr=b""):
    if str(rc) != row["exit"]:
        return [f"{who}: exit {rc}, expected {row['exit']}"], None
    if row["exit"] == "3":
        problems = [f"{who}: output on exit 3"] if out else []
        # A missing file can give the same exit as a size limit. Bind the failure
        # to a diagnostic from the checker that actually read the derived input.
        endings = {
            "python": {
                "T23": (b"acceptance manifest (contract 0.3, section 2, step 6): "
                        b"entries: an array of 1 to 4096 objects is required"),
                "T51": b"the acceptance manifest is longer than 8388608 bytes (transport limit); it was not examined",
                "V21": b"the certificate is longer than 1048576 bytes (transport limit); it was not examined",
            },
            "rust": {
                "T23": b"the acceptance manifest is not usable: entries has 4097 entries; a manifest has 1 to 4096",
                "T51": b"the acceptance manifest is longer than 8388608 bytes; it was not read further",
                "V21": b"the certificate is longer than 1048576 bytes; it was not read further and not checked",
            },
        }[who]
        if not stderr.strip():
            problems.append(f"{who}: missing diagnostic on exit 3")
        elif row["id"] in endings and not stderr.rstrip().endswith(endings[row["id"]]):
            problems.append(f"{who}: wrong diagnostic for {row['id']}")
        return problems, None
    try:
        v = json.loads(out.decode("utf-8"), object_pairs_hook=unique_object,
                       parse_constant=finite_number, parse_float=finite_number)
    except (ValueError, RecursionError) as exc:
        return [f"{who}: invalid verdict JSON ({exc})"], None
    if not isinstance(v, dict):
        return [f"{who}: verdict is not an object"], None
    keys = KEYS_02 if row["vformat"] == "0.2" else KEYS_03
    if set(v) != keys:
        return [f"{who}: unexpected verdict key set, difference {sorted(keys ^ set(v))!r}"], None
    problems = []
    for key, want in fields.items():
        # JSON true and 1 compare equal in Python. Require the exact type as well.
        got = v[key]
        if key == "recomputed":
            if not encloses(got, *want):
                problems.append(f"{who}: recomputed mismatch")
            continue
        if key == "hypothesis":
            if not isinstance(got, dict) or got.get("status") != want:
                problems.append(f"{who}: hypothesis mismatch")
            continue
        if key == "assumptions" and isinstance(got, list):
            got = [item.get("key") if isinstance(item, dict) else None for item in got]
        if key == "statement" and isinstance(got, dict) and isinstance(want, dict):
            got = {k: got.get(k) for k in want}
        if type(got) is not type(want) or got != want:
            problems.append(f"{who}: {key} mismatch")
    if row["id"] == "N18":
        # These fixtures target both shipped checkers at this revision. A
        # diagnostic wording change needs review even when the status agrees.
        gates = (
            "hop-entry is gated (contract 0.3, rule 8): the kind is not activated in this checker build "
            "(an owner's decision, section 8)",
            "hop-entry is not activated in this checker build (the activation gate, contract 0.3, "
            "section 5, rule 8, and section 8): activation is the owner's decision",
        )
        if v["reasons"] not in ([gates[0]], [gates[1]]):
            problems.append(f"{who}: reasons mismatch")
    return problems, None if problems else v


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
    if len(both) != 126 or len({r["id"] for r in both}) != 126:
        raise SystemExit("expected 126 distinct shared matrix rows")
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        paths = fixtures(tmp)
        for row in both:
            a = argv(row, paths)
            fields = expected_fields(row, paths)
            prc, pout, perr = run(PY + a)
            rrc, rout, rerr = run([rust_bin] + a)
            pp, pv = expect(row, prc, pout, "python", fields, stderr=perr)
            rp, rv = expect(row, rrc, rout, "rust", fields, stderr=rerr)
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
