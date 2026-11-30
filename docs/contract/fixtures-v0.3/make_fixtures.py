# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Generate the SYNTHETIC fixtures and the expected-status matrix of certificate contract 0.3
(docs/contract/certificate-v0.3.md, section 9). Deterministic; standard library only; uses neither checker.

Run from the repository root: `python3 -I docs/contract/fixtures-v0.3/make_fixtures.py <statement list> <out dir>`.
The committed fixtures were made from `stamps/statements.json` at the commit that adds this file; the list is copied
into the fixtures (statements.json), so the fixtures do not change when the repository's list changes. Every file
whose name begins `c-` is a certificate, `m-` an acceptance manifest, `statements` a statement list. All manifests
are SYNTHETIC test inputs, never acceptance records: subject_commit and replay_commit are 40 times "5", the record
and review paths name SYNTHETIC files that do not exist. The matrix `certificate-v0.3-fixtures.tsv` is written next
to this script's output directory's parent (the out dir's parent), with the SHA-256 of every fixture in SHA256SUMS.
"""
import hashlib
import json
import os
import sys

PRODUCER = "SYNTHETIC fixture (docs/contract/fixtures-v0.3)"
DERIVED = {
    "c-1mib.json": "c-le-0.3.json followed by ASCII spaces (0x20) up to exactly 1048576 bytes",
    "c-1mib1.json": "c-le-0.3.json followed by ASCII spaces (0x20) up to exactly 1048577 bytes",
    "m-8mib.json": "m-all.json followed by ASCII spaces (0x20) up to exactly 8388608 bytes",
    "m-8mib1.json": "m-all.json followed by ASCII spaces (0x20) up to exactly 8388609 bytes",
    "m-x-entries4097.json": "m-all.json with its entries replaced by 4097 copies of its HOP-E entry, labelled X-0 to X-4096",
}
FMT = "oscint-certificate/0.{}"


def dump(obj):
    return (json.dumps(obj, sort_keys=True, indent=1, ensure_ascii=False) + "\n").encode("utf-8")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def main(list_path, out):
    os.makedirs(out, exist_ok=True)
    assert not [n for n in os.listdir(out) if n.startswith(("c-", "m-", "statements")) or n == "SHA256SUMS"], \
        "the output directory already holds fixtures"
    files = {}

    def put(name, data):
        assert name not in files, name
        files[name] = data

    reg_bytes = open(list_path, "rb").read()
    reg = json.loads(reg_bytes)
    rows = {s["label"]: s for s in reg["statements"]}
    put("statements.json", reg_bytes)
    reg_b = json.loads(reg_bytes)
    for s in reg_b["statements"]:
        if s["label"] == "LS-D":
            c = s["commitment"]
            s["commitment"] = c[:-1] + ("0" if c[-1] != "0" else "1")
    put("statements-B.json", (json.dumps(reg_b, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    put("statements-unusable.json", b"{")

    def stmt(label):
        r = rows[label]
        return {"label": r["label"], "name": r["name"], "commitment": r["commitment"]}

    hops = [{"z": [1], "re": "1/2", "im": "0"}, {"z": [-1], "re": "1/2", "im": "0"}]
    he_in = {"d": 1, "hops": hops, "t": "1/2", "degree": 12, "source": [0], "target": [1],
             "domain": {"type": "infinite"}, "digits": 20}
    loose = {"lo": "0", "hi": "1"}
    base = {
        "le": {"kind": "lattice-envelope", "statement": stmt("LS-D"), "inputs": {"d": 1, "t": "2"}, "claim": loose,
               "assumptions": ["unit-l1-datum"]},
        "bj": {"kind": "bessel-j", "statement": None, "inputs": {"n": 0, "x": "1"}, "claim": loose, "assumptions": []},
        "lp": {"kind": "lattice-population", "statement": stmt("LS-K"), "inputs": {"n": 1, "t": "1"}, "claim": loose,
               "assumptions": ["bessel-identification", "single-site-datum"]},
        "vdc": {"kind": "vdc-hypothesis", "statement": stmt("S1.k"),
                "inputs": {"phase": [{"amp": "1", "freq": 1, "fn": "cos"}], "order": 2, "a": "-1/2", "b": "1/2",
                           "mu": "4/5", "t": "100"},
                "claim": {"holds": True, "bound": {"lo": "0", "hi": "1000000"}}, "assumptions": ["amplitude-one"]},
        "he": {"kind": "hop-entry", "statement": stmt("HOP-E"), "inputs": he_in,
               "claim": {"re": {"lo": "-1", "hi": "1"}, "im": {"lo": "-1", "hi": "1"}, "amplitude": loose,
                         "probability": loose},
               "assumptions": ["single-site-datum-zd", "sign-convention"]},
    }

    def cert(key, minor, **change):
        obj = dict(base[key])
        obj = json.loads(json.dumps(obj))
        obj["format"] = FMT.format(minor)
        obj["producer"] = PRODUCER
        for k, v in change.items():
            obj[k] = v
        return obj

    for key in ("le", "bj", "he"):
        for minor in (1, 2, 3):
            put(f"c-{key}-0.{minor}.json", dump(cert(key, minor)))
    for key in ("lp", "vdc"):
        for minor in (2, 3):
            put(f"c-{key}-0.{minor}.json", dump(cert(key, minor)))
    bad_hops = [{"z": [1], "re": "1/2", "im": "1/3"}, {"z": [-1], "re": "1/2", "im": "1/3"}]
    put("c-hebad-0.3.json", dump(cert("he", 3, inputs=dict(he_in, hops=bad_hops))))
    put("c-hebig-0.3.json", dump(cert("he", 3, inputs=dict(he_in, degree=300))))
    hedis = cert("he", 3)
    hedis["claim"]["amplitude"] = {"lo": "2", "hi": "3"}
    put("c-hedis-0.3.json", dump(hedis))
    put("c-ledis-0.3.json", dump(cert("le", 3, claim={"lo": "2", "hi": "3"})))
    badc = cert("le", 3)
    c = badc["statement"]["commitment"]
    badc["statement"]["commitment"] = c[:-1] + ("0" if c[-1] != "0" else "1")
    put("c-le-badcommit-0.3.json", dump(badc))
    put("c-extrakey-0.3.json", dump(cert("le", 3, x=1)))
    put("c-le-0.4.json", dump(cert("le", 4)))
    le3 = dump(cert("le", 3))
    put("c-notjson.json", b"{")
    nof = cert("le", 3)
    del nof["format"]
    put("c-noformat.json", dump(nof))
    put("c-numformat.json", le3.replace(b'"oscint-certificate/0.3"', b"0.3"))
    put("c-nullformat.json", le3.replace(b'"oscint-certificate/0.3"', b"null"))
    put("c-arrayformat.json", le3.replace(b'"oscint-certificate/0.3"', b'["oscint-certificate/0.3"]'))
    put("c-upperformat.json", le3.replace(b'"oscint-certificate/0.3"', b'"OSCINT-CERTIFICATE/0.3"'))
    put("c-spaceformat.json", le3.replace(b'"oscint-certificate/0.3"', b'"oscint-certificate/0.3 "'))
    put("c-dupformat.json", le3.replace(b'"format": "oscint-certificate/0.3",',
                                         b'"format": "oscint-certificate/0.3",\n "format": "oscint-certificate/0.3",'))
    put("c-escvalue.json", le3.replace(b'"oscint-certificate/0.3"', b'"oscint-certificate\\/0.3"'))
    put("c-esckey.json", le3.replace(b'"format":', b'"\\u0066ormat":'))
    put("c-toparray.json", b'["oscint-certificate/0.3"]\n')
    put("c-topstring.json", b'"oscint-certificate/0.3"\n')
    put("c-bom.json", b"\xef\xbb\xbf" + le3)
    put("c-badutf8.json", le3.replace(PRODUCER.encode(), PRODUCER.encode() + b"\xff"))
    put("c-surrogate.json", le3.replace(PRODUCER.encode(), PRODUCER.encode() + b"\\ud800"))
    deep = b"[" * 33 + b"]" * 33
    put("c-depth33.json", le3.replace(b'"producer":', b'"y": ' + deep + b',\n "producer":'))
    put("c-1e400.json", le3.replace(b'"t": "2"', b'"t": 1e400'))
    put("c-301digits.json", le3.replace(b'"t": "2"', b'"t": ' + b"9" * 301))
    pad = 1048576 - len(le3)
    put("c-1mib.json", le3 + b" " * pad)
    put("c-1mib1.json", le3 + b" " * (pad + 1))
    for name, data in list(files.items()):
        if name.startswith("c-") and name not in ("c-notjson.json", "c-dupformat.json", "c-escvalue.json",
                                                  "c-esckey.json", "c-bom.json", "c-badutf8.json",
                                                  "c-surrogate.json", "c-depth33.json", "c-1e400.json",
                                                  "c-301digits.json", "c-toparray.json", "c-topstring.json",
                                                  "c-1mib.json", "c-1mib1.json", "c-numformat.json",
                                                  "c-nullformat.json", "c-arrayformat.json"):
            json.loads(data)                      # sanity: the plain variants parse

    # ---- manifests
    reg_sha = sha(reg_bytes)

    def entry(row_label, **change):
        r = rows[row_label]
        e = {"label": r["label"], "name": r["name"], "commitment": r["commitment"], "proved_by": r["proved_by"],
             "replay_commit": "5" * 40, "record_path": "docs/replay/SYNTHETIC-test-fixture.txt",
             "record_sha256": "a" * 64, "log_sha256": "b" * 64,
             "reviews": [{"path": "review/SYNTHETIC-test-fixture.md", "sha256": "c" * 64,
                          "stamp": "stamps/SYNTHETIC-test-fixture"}]}
        e.update(change)
        return e

    def manifest(entries, **change):
        m = {"format": "oscint-acceptance/1", "subject_commit": "5" * 40, "registry_sha256": reg_sha,
             "entries": sorted(entries, key=lambda e: e["label"])}
        m.update(change)
        return m

    def mdump(m):
        return (json.dumps(m, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode("utf-8")

    all4 = [entry(lb) for lb in ("HOP-E", "LS-D", "LS-K", "S1.k")]
    put("m-all.json", mdump(manifest(all4)))
    put("m-hope.json", mdump(manifest([entry("HOP-E")])))
    put("m-lsd.json", mdump(manifest([entry("LS-D")])))
    put("m-frg.json", mdump(manifest([entry("FRG-E")])))
    mall = files["m-all.json"]
    put("m-8mib.json", mall + b" " * (8388608 - len(mall)))
    put("m-8mib1.json", mall + b" " * (8388609 - len(mall)))
    bad = {}
    bad["extrakey"] = mdump(manifest(all4, x="y"))
    m = manifest(all4)
    del m["entries"]
    bad["missingkey"] = mdump(m)
    bad["toparray"] = b"[" + mall + b"]"
    bad["dupkey"] = mall.replace(b'"format": "oscint-acceptance/1",',
                                 b'"format": "oscint-acceptance/1",\n  "format": "oscint-acceptance/1",')
    bad["dupkey-esc"] = mall.replace(b'"format": "oscint-acceptance/1",',
                                     b'"format": "oscint-acceptance/1",\n  "\\u0066ormat": "oscint-acceptance/1",')
    bad["number"] = mdump(manifest([entry("HOP-E", log_sha256=1)] + all4[1:]))
    bad["boolean"] = mdump(manifest([entry("HOP-E", log_sha256=True)] + all4[1:]))
    bad["null"] = mdump(manifest([entry("HOP-E", log_sha256=None)] + all4[1:]))
    bad["surrogate"] = mall.replace(b'"docs/replay/SYNTHETIC-test-fixture.txt"',
                                    b'"docs/replay/SYNTHETIC-test-fixture\\ud800.txt"', 1)
    bad["bom"] = b"\xef\xbb\xbf" + mall
    bad["badutf8"] = mall.replace(b"SYNTHETIC-test-fixture.md", b"SYNTHETIC-test-fixture\xff.md", 1)
    bad["depth33"] = mall.replace(b'"format":', b'"z": ' + b"[" * 33 + b"]" * 33 + b',\n  "format":', 1)
    bad["entries0"] = mdump(manifest([]))
    many = [entry("HOP-E", label=f"X-{i}") for i in range(4097)]
    bad["entries4097"] = mdump(manifest(many))
    bad["reviews0"] = mdump(manifest([entry("HOP-E", reviews=[])] + all4[1:]))
    revs = [{"path": f"review/SYNTHETIC-test-fixture-{i}.md", "sha256": "c" * 64, "stamp": "stamps/SYNTHETIC-x"}
            for i in range(33)]
    bad["reviews33"] = mdump(manifest([entry("HOP-E", reviews=revs)] + all4[1:]))
    bad["duplabel"] = mdump(manifest(all4 + [entry("HOP-E")]))
    rev2 = entry("HOP-E")["reviews"] * 2
    bad["dupreview"] = mdump(manifest([entry("HOP-E", reviews=rev2)] + all4[1:]))
    bad["upperhex"] = mdump(manifest([entry("HOP-E", record_sha256="A" * 64)] + all4[1:]))
    for k, p in (("path-abs", "/docs/replay/SYNTHETIC.txt"), ("path-dotdot", "docs/replay/../SYNTHETIC.txt"),
                 ("path-dot", "docs/replay/./SYNTHETIC.txt"), ("path-empty", "docs/replay//SYNTHETIC.txt"),
                 ("path-backslash", "docs\\replay\\SYNTHETIC.txt"), ("path-nonascii", "docs/replay/SYNTHÉTIC.txt"),
                 ("path-badchar", "docs/replay/SYNTHETIC fixture.txt"), ("path-top", "docs/other/SYNTHETIC.txt"),
                 ("path-toponly", "docs/replay"), ("path-long", "docs/replay/" + "x" * 1014)):
        bad[k] = mdump(manifest([entry("HOP-E", record_path=p)] + all4[1:]))
    assert len("docs/replay/" + "x" * 1014) == 1026 > 1024
    for k, s in (("stamp-roots", "stamps/roots"), ("stamp-nested", "stamps/a/b"), ("stamp-pins", "stamps/pins.txt")):
        r = [{"path": "review/SYNTHETIC-test-fixture.md", "sha256": "c" * 64, "stamp": s}]
        bad[k] = mdump(manifest([entry("HOP-E", reviews=r)] + all4[1:]))
    bad["fmt0"] = mdump(manifest(all4, format="oscint-acceptance/0"))
    bad["fmt2"] = mdump(manifest(all4, format="oscint-acceptance/2"))
    bad["stale"] = mdump(manifest(all4, registry_sha256=sha(files["statements-B.json"])))
    c = rows["HOP-E"]["commitment"]
    bad["own-commit"] = mdump(manifest([entry("HOP-E", commitment=c[:-1] + ("0" if c[-1] != "0" else "1"))]
                                       + all4[1:]))
    c = rows["LS-D"]["commitment"]
    bad["other-commit"] = mdump(manifest([all4[0], entry("LS-D", commitment=c[:-1] + ("0" if c[-1] != "0" else "1"))]
                                         + all4[2:]))
    bad["own-name"] = mdump(manifest([entry("HOP-E", name=rows["HOP-E"]["name"] + "X")] + all4[1:]))
    bad["own-provedby"] = mdump(manifest([entry("HOP-E", proved_by=rows["HOP-E"]["proved_by"] + "X")] + all4[1:]))
    bad["unknownlabel"] = mdump(manifest(all4 + [entry("HOP-E", label="NOPE-1")]))
    for k, data in bad.items():
        put(f"m-x-{k}.json", data)

    for name, data in sorted(files.items()):
        if name in DERIVED:
            continue
        with open(os.path.join(out, name), "wb") as f:
            f.write(data)
    sums = "".join(f"{sha(files[n])}  {n}\n" for n in sorted(files) if n not in DERIVED)
    with open(os.path.join(out, "SHA256SUMS"), "w", encoding="ascii") as f:
        f.write(sums)
    with open(os.path.join(out, "DERIVED.txt"), "w", encoding="utf-8") as f:
        f.write("# Fixtures too large to commit. A test derives each from a committed fixture by the rule given, in a\n"
                "# temporary directory. For the padded files the bytes are exact and must have the SHA-256 given; the\n"
                "# 4097-entry manifest only has to violate the entry-count rule and nothing else.\n")
        for name, rule in DERIVED.items():
            f.write(f"{name}\t{len(files[name])} bytes\tsha256 {sha(files[name])}\t{rule}\n")
    write_matrix(os.path.join(os.path.dirname(os.path.abspath(out)), "certificate-v0.3-fixtures.tsv"), files, bad)


def write_matrix(path, files, bad):
    H = ["id", "iface", "cert", "list", "spin", "acc", "apin", "reqfmt", "act",
         "exit", "status", "vformat", "accepted", "apinned", "subject", "asha"]
    rows = []

    def r(i, cert, spin="right", acc="none", apin="none", reqfmt="none", act="off", iface="both", lst="statements.json",
          exit_="", status="", vformat="", accepted="", apinned="", subject="", asha=""):
        rows.append([i, iface, cert, lst, spin, acc, apin, reqfmt, act, exit_, status, vformat, accepted, apinned,
                     subject, asha])

    def none3(i, cert, **k):
        r(i, cert, exit_="3", status="NONE", vformat="NONE", accepted="NONE", apinned="NONE", subject="NONE",
          asha="NONE", **k)

    def leg(i, cert, ex, st, **k):
        r(i, cert, exit_=ex, status=st, vformat="0.2", accepted="absent", apinned="absent", subject="absent",
          asha="absent", **k)

    def v3(i, cert, ex, st, acc_value, pinned, **k):
        r(i, cert, exit_=ex, status=st, vformat="0.3", accepted=acc_value, apinned="true" if pinned else "false",
          subject="set" if pinned else "null", asha="set" if pinned else "null", **k)

    P = dict(acc="m-all.json", apin="right")
    # legacy
    leg("L01", "c-le-0.2.json", "0", "CERTIFIED")
    leg("L02", "c-le-0.2.json", "0", "CERTIFIED", spin="absent")
    leg("L03", "c-le-0.1.json", "0", "CERTIFIED")
    leg("L04", "c-he-0.2.json", "2", "UNRESOLVED")
    leg("L05", "c-he-0.2.json", "2", "UNRESOLVED", act="on", iface="internal")
    leg("L06", "c-le-0.2.json", "0", "CERTIFIED", act="on", iface="internal")
    leg("L07", "c-he-0.1.json", "1", "REJECTED")
    leg("L08", "c-bj-0.2.json", "0", "CERTIFIED", spin="absent")
    leg("L09", "c-lp-0.2.json", "0", "CERTIFIED")
    leg("L10", "c-vdc-0.2.json", "0", "CERTIFIED")
    none3("L11", "c-le-0.2.json", **P)
    none3("L12", "c-le-0.1.json", **P)
    none3("L13", "c-he-0.2.json", **P)
    none3("L14", "c-le-0.2.json", reqfmt="0.3")
    none3("L15", "c-le-0.2.json", acc="m-all.json")
    none3("L16", "c-le-0.2.json", spin="absent", **P)
    none3("L17", "c-le-0.2.json", lst="statements-unusable.json", spin="absent")
    none3("L18", "c-le-0.2.json", acc="m-all.json", apin="wrong")
    # format 0.3
    v3("N01", "c-le-0.3.json", "2", "UNRESOLVED", "null", False, spin="absent")
    v3("N02", "c-le-0.3.json", "2", "UNRESOLVED", "null", False)
    v3("N03", "c-le-0.3.json", "0", "CERTIFIED", "true", True, **P)
    v3("N04", "c-le-0.3.json", "0", "CERTIFIED", "true", True, spin="upper", acc="m-all.json", apin="upper")
    v3("N05", "c-le-0.3.json", "2", "UNRESOLVED", "false", True, acc="m-hope.json", apin="right")
    v3("N06", "c-le-0.3.json", "2", "UNRESOLVED", "false", True, acc="m-frg.json", apin="right")
    v3("N07", "c-bj-0.3.json", "2", "UNRESOLVED", "null", False, spin="absent")
    v3("N08", "c-bj-0.3.json", "0", "CERTIFIED", "null", False)
    v3("N09", "c-bj-0.3.json", "0", "CERTIFIED", "null", True, acc="m-frg.json", apin="right")
    v3("N10", "c-lp-0.3.json", "2", "UNRESOLVED", "null", False)
    v3("N11", "c-lp-0.3.json", "0", "CERTIFIED", "true", True, **P)
    v3("N12", "c-lp-0.3.json", "2", "UNRESOLVED", "false", True, acc="m-lsd.json", apin="right")
    v3("N13", "c-vdc-0.3.json", "2", "UNRESOLVED", "null", False)
    v3("N14", "c-vdc-0.3.json", "0", "CERTIFIED", "true", True, **P)
    v3("N15", "c-vdc-0.3.json", "2", "UNRESOLVED", "false", True, acc="m-hope.json", apin="right")
    v3("N16", "c-he-0.3.json", "2", "UNRESOLVED", "null", False)
    v3("N17", "c-he-0.3.json", "2", "UNRESOLVED", "false", True, acc="m-lsd.json", apin="right")
    v3("N18", "c-he-0.3.json", "2", "UNRESOLVED", "true", True, **P)
    v3("N19", "c-he-0.3.json", "0", "CERTIFIED", "true", True, act="on", iface="internal", **P)
    v3("N20", "c-he-0.3.json", "0", "CERTIFIED", "true", True, act="on", iface="internal", acc="m-hope.json",
       apin="right")
    v3("N21", "c-he-0.3.json", "2", "UNRESOLVED", "null", False, act="on", iface="internal", spin="absent")
    v3("N22", "c-he-0.3.json", "2", "UNRESOLVED", "null", False, act="on", iface="internal")
    v3("N23", "c-he-0.3.json", "2", "UNRESOLVED", "false", True, act="on", iface="internal", acc="m-lsd.json",
       apin="right")
    v3("N24", "c-le-0.3.json", "2", "UNRESOLVED", "null", False, reqfmt="0.3")
    v3("N25", "c-le-0.3.json", "0", "CERTIFIED", "true", True, reqfmt="0.3", **P)
    # rule order
    v3("O01", "c-hebad-0.3.json", "1", "REJECTED", "null", False, spin="absent")
    v3("O02", "c-hebad-0.3.json", "1", "REJECTED", "null", True, acc="m-lsd.json", apin="right")
    v3("O03", "c-hebad-0.3.json", "1", "REJECTED", "null", True, act="on", iface="internal", **P)
    v3("O04", "c-hedis-0.3.json", "1", "REJECTED", "null", False, spin="absent")
    v3("O05", "c-hedis-0.3.json", "1", "REJECTED", "false", True, acc="m-lsd.json", apin="right")
    v3("O06", "c-hedis-0.3.json", "1", "REJECTED", "true", True, act="on", iface="internal", **P)
    v3("O07", "c-hebig-0.3.json", "2", "UNRESOLVED", "null", False)
    v3("O08", "c-hebig-0.3.json", "2", "UNRESOLVED", "false", True, acc="m-lsd.json", apin="right")
    v3("O09", "c-hebig-0.3.json", "2", "UNRESOLVED", "true", True, act="on", iface="internal", **P)
    v3("O10", "c-extrakey-0.3.json", "1", "REJECTED", "null", False, spin="absent")
    v3("O11", "c-extrakey-0.3.json", "1", "REJECTED", "null", True, **P)
    v3("O12", "c-ledis-0.3.json", "1", "REJECTED", "null", False)
    v3("O13", "c-ledis-0.3.json", "1", "REJECTED", "true", True, **P)
    v3("O14", "c-le-badcommit-0.3.json", "1", "REJECTED", "null", True, **P)
    # trust inputs (certificate c-he-0.3 unless named)
    none3("T01", "c-he-0.3.json", acc="m-all.json")
    none3("T02", "c-he-0.3.json", apin="right")
    none3("T03", "c-he-0.3.json", spin="absent", **P)
    none3("T04", "c-he-0.3.json", spin="wrong", **P)
    for i, a in enumerate(("wrong", "len63", "len65", "nonhex", "empty"), start=5):
        none3(f"T{i:02d}", "c-he-0.3.json", acc="m-all.json", apin=a)
    n = 10
    for k in bad:
        none3(f"T{n:02d}", "c-he-0.3.json", acc=f"m-x-{k}.json", apin="right")
        n += 1
    none3(f"T{n:02d}", "c-le-0.3.json", acc="m-x-other-commit.json", apin="right")
    n += 1
    none3(f"T{n:02d}", "c-he-0.3.json", acc="m-8mib1.json", apin="right")
    n += 1
    none3(f"T{n:02d}", "c-le-0.3.json", lst="statements-unusable.json", spin="absent")
    n += 1
    none3(f"T{n:02d}", "c-le-0.3.json", lst="statements-unusable.json", spin="absent", **P)
    n += 1
    v3(f"T{n:02d}", "c-le-0.3.json", "0", "CERTIFIED", "true", True, acc="m-8mib.json", apin="right")
    # verdict-format selection (pinned list, no pair unless named)
    for i, c in enumerate(("c-le-0.4.json", "c-notjson.json", "c-noformat.json", "c-numformat.json",
                           "c-nullformat.json", "c-arrayformat.json", "c-upperformat.json", "c-spaceformat.json",
                           "c-dupformat.json", "c-toparray.json", "c-topstring.json", "c-bom.json", "c-badutf8.json",
                           "c-surrogate.json", "c-depth33.json"), start=1):
        leg(f"V{i:02d}", c, "1", "REJECTED")
    v3("V16", "c-escvalue.json", "0", "CERTIFIED", "true", True, **P)
    v3("V17", "c-esckey.json", "0", "CERTIFIED", "true", True, **P)
    v3("V18", "c-1e400.json", "1", "REJECTED", "null", False)
    v3("V19", "c-301digits.json", "1", "REJECTED", "null", False)
    v3("V20", "c-1mib.json", "0", "CERTIFIED", "true", True, **P)
    none3("V21", "c-1mib1.json")
    none3("V22", "c-le-0.4.json", **P)
    none3("V23", "c-notjson.json", **P)
    none3("V24", "c-le-0.4.json", reqfmt="0.3")
    none3("V25", "c-notjson.json", reqfmt="0.3")
    with open(path, "w", encoding="utf-8") as f:
        # REUSE-IgnoreStart
        f.write("# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>\n"
                "# SPDX-License-Identifier: CC-BY-4.0\n"
                "# Expected-status matrix of certificate contract 0.3 revision 1 (docs/contract/certificate-v0.3.md, "
                "section 9). Written by\n# docs/contract/fixtures-v0.3/make_fixtures.py with the fixtures it names "
                "(SHA-256 in docs/contract/fixtures-v0.3/SHA256SUMS).\n"
                "# Column meanings and the API-only and command-line-only cases: section 9 of the page.\n")
        # REUSE-IgnoreEnd
        f.write("\t".join(H) + "\n")
        for row in rows:
            assert len(row) == len(H)
            f.write("\t".join(row) + "\n")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
