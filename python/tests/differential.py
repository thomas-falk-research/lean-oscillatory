#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Differential test of two independent checkers on a shared corpus of certificates
(docs/contract/certificate-v0.md, section 6; docs/contract/certificate-v0.2.md, section 7).
Usage: python3 tests/differential.py PYTHON_PKG_DIR RUST_BINARY STATEMENTS OUTDIR
  e.g. from python/:  python3 tests/differential.py . ../rust/oscint-cert/target/release/oscint-cert ../stamps/statements.json /tmp/corpus
Certificates are produced by the reference `make` and then mutated; each is checked by both implementations
through their command lines. Compared: the status, the exit code, the set of verdict keys, `certificate_sha256`,
`statements_sha256` and `statements_pinned`; then the command-line behaviour that gives no verdict (exit code 3 with
an empty standard output). Fixed seed; the first 1429 certificates are those of the runs of revision 2 (since
contract 0.2 they are written in format 0.2, and the mutation "wrong-format" uses `oscint-certificate/9.9`, because
0.2 is now a valid format).
Contract 0.2 (section 7): a case may carry an expected status written from the contract; the script fails when either
implementation's status differs from it, whether or not the two agree. Verdicts must also have format
`oscint-verdict/0.2`, at most 64 reasons of at most 512 characters, and a `kind` that is a known kind or null."""
import copy, json, os, random, subprocess, sys
from fractions import Fraction as F

pkg, rust, statements, out = sys.argv[1:5]
sys.path.insert(0, pkg)
from oscint_cert import cert as C
from oscint_cert import rational as R

ST, SHA = C.load_statements(statements)
rng = random.Random(20261116)
os.makedirs(out, exist_ok=True)
corpus = []  # (category, raw text, expected status or None)


def add(cat, obj=None, raw=None, expect=None):
    """raw may be text or bytes; expect is the status the contract prescribes, or None where it is not fixed."""
    corpus.append((cat, raw if raw is not None else json.dumps(obj), expect))


def rq(lo, hi, den):
    return R.fmt(F(rng.randint(int(lo * den), int(hi * den)), den))


def rand_inputs(kind):
    if kind == "bessel-j":
        return {"n": rng.randint(-40, 40), "x": rq(-60, 60, rng.choice([1, 10, 1000]))}
    if kind == "lattice-population":
        return {"n": rng.randint(-30, 30), "t": rq(-20, 20, rng.choice([1, 4, 100]))}
    if kind == "lattice-envelope":
        t = rq(-50, 50, rng.choice([1, 4, 100]))
        return {"d": rng.randint(0, 6), "t": t if F(t) != 0 else "1/7"}
    while True:
        terms = [{"amp": rq(-3, 3, 4), "freq": rng.randint(1, 4), "fn": rng.choice(["cos", "sin"])}
                 for _ in range(rng.randint(1, 3))]
        a = F(rng.randint(-30, 20), 10)
        inp = {"phase": terms, "order": rng.randint(2, 4), "a": R.fmt(a), "b": R.fmt(a + F(rng.randint(0, 10), 10)),
               "mu": rq(F(1, 100), 2, 100), "t": rq(F(1, 10), 200, 10)}
        if F(inp["mu"]) > 0:
            return inp


valid = []
for kind in [k for k in C.KINDS if k != "hop-entry"]:  # the four kinds of rev 3 (the first 1429 cases)
    n = 0
    while n < 40:
        inp = rand_inputs(kind)
        try:
            c = C.make(kind, inp, ST, rng.choice([12, 20, 35]))
        except (C.CertError, R.Unresolved):
            if kind == "vdc-hypothesis":
                # keep the failing/unresolved hypothesis as a case: claim a plausible bound anyway
                c = {"format": C.CERT_FORMAT, "kind": kind,
                     "statement": {"label": "S1.k", "name": ST["S1.k"]["name"], "commitment": ST["S1.k"]["commitment"]},
                     "inputs": inp, "claim": {"holds": True, "bound": {"lo": "0", "hi": "1000000"}},
                     "assumptions": ["amplitude-one"], "producer": "corpus"}
                add("vdc-hypothesis-not-established", c)
            continue
        valid.append(c)
        add("valid", c)
        n += 1


def box(c):
    return c["claim"]["bound"] if c["kind"] == "vdc-hypothesis" else c["claim"]


for c in valid[::4]:
    lo, hi = F(box(c)["lo"]), F(box(c)["hi"])
    w = max(hi - lo, F(1, 10**30))
    m = copy.deepcopy(c); box(m)["lo"], box(m)["hi"] = R.fmt(lo + 7 * w), R.fmt(hi + 7 * w); add("claim-shifted", m, expect="REJECTED")
    m = copy.deepcopy(c); box(m)["lo"], box(m)["hi"] = R.fmt(lo - w), R.fmt(hi + w); add("claim-widened", m)
    m = copy.deepcopy(c); box(m)["lo"], box(m)["hi"] = R.fmt(hi), R.fmt(lo) ; add("claim-reversed", m, expect="REJECTED") if hi != lo else None
    m = copy.deepcopy(c); box(m)["hi"] = R.fmt(lo + w / 3); add("claim-cut", m)
    m = copy.deepcopy(c); m["producer"] = "someone else"; add("producer-changed", m)
    m = copy.deepcopy(c); m["extra"] = 1; add("extra-key", m, expect="REJECTED")
    m = copy.deepcopy(c); del m["producer"]; add("missing-key", m, expect="REJECTED")
    m = copy.deepcopy(c); m["assumptions"] = list(reversed(m["assumptions"])) + ["x"]; add("assumptions-altered", m, expect="REJECTED")
    m = copy.deepcopy(c); m["format"] = "oscint-certificate/9.9"; add("wrong-format", m, expect="REJECTED")
    if c["statement"]:
        m = copy.deepcopy(c); m["statement"]["commitment"] = "0" * 64; add("wrong-commitment", m, expect="REJECTED")
        m = copy.deepcopy(c); m["statement"]["label"] = "S1.1"; add("wrong-label", m, expect="REJECTED")
    else:
        m = copy.deepcopy(c); m["statement"] = {"label": "LS-D", "name": "n", "commitment": "c"}; add("statement-on-none", m, expect="REJECTED")
    for bad in [1.5, "1e3", "nan", None, True, "+1", " 1", "1/-2", ".5", "5.", "1_0", "01", "-0", "2/4"]:
        # "01", "-0" and "2/4" are well-formed numerals (rev 3 section 2): their status is not fixed here
        m = copy.deepcopy(c); box(m)["lo"] = bad; add(f"claim-lo-{bad!r}", m, expect=None if bad in ("01", "-0", "2/4") else "REJECTED")
    k0 = sorted(c["inputs"])[-1]
    for bad in [1.5, "1e3", None, True, "x"]:
        m = copy.deepcopy(c); m["inputs"][k0] = bad; add(f"input-{k0}-{bad!r}", m, expect="REJECTED")

# range and hypothesis-of-statement cases
S = lambda lab: {"label": lab, "name": ST[lab]["name"], "commitment": ST[lab]["commitment"]}
wide = {"lo": "-1000000", "hi": "1000000"}
add("bessel-x-401", {"format": C.CERT_FORMAT, "kind": "bessel-j", "statement": None, "inputs": {"n": 0, "x": "401"}, "claim": wide, "assumptions": [], "producer": "c"})
add("bessel-n-huge", {"format": C.CERT_FORMAT, "kind": "bessel-j", "statement": None, "inputs": {"n": 20000, "x": "1"}, "claim": wide, "assumptions": [], "producer": "c"})
add("bessel-n-float", {"format": C.CERT_FORMAT, "kind": "bessel-j", "statement": None, "inputs": {"n": 1.0, "x": "1"}, "claim": wide, "assumptions": [], "producer": "c"})
add("bessel-point-claim-exact", {"format": C.CERT_FORMAT, "kind": "bessel-j", "statement": None, "inputs": {"n": 0, "x": "0"}, "claim": {"lo": "1", "hi": "1"}, "assumptions": [], "producer": "c"})
add("population-t0", {"format": C.CERT_FORMAT, "kind": "lattice-population", "statement": S("LS-K"), "inputs": {"n": 0, "t": "0"}, "claim": {"lo": "1", "hi": "1"}, "assumptions": ["bessel-identification", "single-site-datum"], "producer": "c"})
add("population-t-201", {"format": C.CERT_FORMAT, "kind": "lattice-population", "statement": S("LS-K"), "inputs": {"n": 0, "t": "201"}, "claim": wide, "assumptions": ["bessel-identification", "single-site-datum"], "producer": "c"})
for d, t, cat in [(1, "0", "envelope-t0"), (-1, "1", "envelope-d-neg"), (65, "1", "envelope-d-65"), (0, "5", "envelope-d0"), (1, "1/1000", "envelope-saturated")]:
    add(cat, {"format": C.CERT_FORMAT, "kind": "lattice-envelope", "statement": S("LS-D"), "inputs": {"d": d, "t": t}, "claim": {"lo": "1", "hi": "1"} if cat in ("envelope-d0", "envelope-saturated") else wide, "assumptions": ["unit-l1-datum"], "producer": "c"})
base = {"phase": [{"amp": "1", "freq": 1, "fn": "cos"}], "order": 2, "a": "-1/2", "b": "1/2", "mu": "4/5", "t": "100"}
for cat, ch in [("vdc-mu-too-big", {"mu": "9/10"}), ("vdc-order-1", {"order": 1}), ("vdc-order-17", {"order": 17}), ("vdc-a-gt-b", {"a": "1"}),
                ("vdc-mu-0", {"mu": "0"}), ("vdc-t-0", {"t": "0"}), ("vdc-b-100", {"b": "100"}), ("vdc-empty-phase", {"phase": []}),
                ("vdc-freq-0", {"phase": [{"amp": "1", "freq": 0, "fn": "cos"}]}), ("vdc-freq-1001", {"phase": [{"amp": "1", "freq": 1001, "fn": "cos"}], "a": "0", "b": "1/100"}),
                ("vdc-a-eq-b", {"a": "0", "b": "0"}), ("vdc-third-derivative-zero", {"order": 3, "mu": "1/1000"}),
                ("vdc-near-threshold-below", {"mu": "0.877582561890"}), ("vdc-near-threshold-above", {"mu": "0.877582561891"})]:
    inp = dict(base); inp.update(ch)
    add(cat, {"format": C.CERT_FORMAT, "kind": "vdc-hypothesis", "statement": S("S1.k"), "inputs": inp, "claim": {"holds": True, "bound": {"lo": "0", "hi": "1000000"}}, "assumptions": ["amplitude-one"], "producer": "c"})
good = json.dumps(valid[0])
add("raw-duplicate-key", raw=good[:-1] + ', "kind": "bessel-j"}')
add("raw-not-json", raw="{not json")
add("raw-empty", raw="")
add("raw-array", raw="[" + good + "]", expect="REJECTED")
add("raw-nan-token", raw=good.replace('"producer"', '"z": NaN, "producer"', 1), expect="REJECTED")
add("raw-bom", raw="﻿" + good, expect="REJECTED")



# cases added for revision 3 (after the first 1429, whose order is unchanged)
def cert(kind, inputs, claim):
    label, asm = C.KINDS[kind]
    return {"format": C.CERT_FORMAT, "kind": kind, "statement": None if label is None else S(label), "inputs": inputs,
            "claim": claim, "assumptions": asm, "producer": "c"}


vb = {"holds": True, "bound": {"lo": "0", "hi": "1000000"}}
add("raw-null", raw="null", expect="REJECTED")
add("raw-number", raw="3", expect="REJECTED")
add("raw-string", raw='"x"', expect="REJECTED")
add("raw-not-utf8", raw=b"\xff\xfe\x00", expect="REJECTED")
add("raw-latin1-in-producer", raw=good.encode().replace(b'"producer": "', b'"producer": "\xe9'), expect="REJECTED")
for n in (100, 101):
    x = "1." + "0" * (n - 2)
    add(f"numeral-x-{n}-chars", cert("bessel-j", {"n": 0, "x": x}, wide))
    add(f"numeral-t-{n}-chars", cert("lattice-population", {"n": 1, "t": x}, {"lo": "0", "hi": "1"}))
    add(f"numeral-envelope-t-{n}-chars", cert("lattice-envelope", {"d": 1, "t": x}, {"lo": "0", "hi": "1"}))
    for key in ("a", "b", "mu", "t"):
        inp = dict(base); inp[key] = {"a": "-0." + "5" + "0" * (n - 4), "b": "0.5" + "0" * (n - 3),
                                      "mu": "0.8" + "0" * (n - 3), "t": "100." + "0" * (n - 4)}[key]
        assert len(inp[key]) == n
        add(f"numeral-vdc-{key}-{n}-chars", cert("vdc-hypothesis", inp, vb))
for n in (101, 4000, 4001):
    inp = dict(base); inp["phase"] = [{"amp": "1." + "0" * (n - 2), "freq": 1, "fn": "cos"}]
    add(f"numeral-amp-{n}-chars", cert("vdc-hypothesis", inp, vb))
tiny = "1/" + "9" * 98
add("tiny-mu-claim-false", cert("vdc-hypothesis", dict(base, mu=tiny, t="1"), {"holds": True, "bound": {"lo": "0", "hi": "1"}}))
add("tiny-mu-claim-true", cert("vdc-hypothesis", dict(base, mu=tiny, t="1"), {"holds": True, "bound": {"lo": "0", "hi": "1" + "0" * 51}}))
add("tiny-t-envelope-is-one", cert("lattice-envelope", {"d": 64, "t": "1/1" + "0" * 97}, {"lo": "1", "hi": "1"}))
add("tiny-t-envelope-false", cert("lattice-envelope", {"d": 64, "t": "1/1" + "0" * 97}, {"lo": "0", "hi": "1/2"}))
add("huge-t-envelope", cert("lattice-envelope", {"d": 3, "t": "9" * 99}, {"lo": "0", "hi": "1/1" + "0" * 90}))
add("fail-on-long-interval", cert("vdc-hypothesis", dict(base, a="0", b="20", mu="1/2"), vb))
add("fail-on-long-interval-2", cert("vdc-hypothesis", dict(base, a="-64", b="64", mu="1/2"), vb))
many = [{"amp": "1", "freq": (j % 7) + 1, "fn": "cos"} for j in range(64)]
add("phase-64-terms", cert("vdc-hypothesis", dict(base, phase=many, a="0", b="9", mu="1/1000"), vb))
add("phase-65-terms", cert("vdc-hypothesis", dict(base, phase=many + many[:1]), vb))
add("bessel-large-order", cert("bessel-j", {"n": 10000, "x": "400"}, {"lo": "-1/1" + "0" * 30, "hi": "1/1" + "0" * 30}))
add("bessel-order-10001", cert("bessel-j", {"n": 10001, "x": "1"}, wide))
add("bessel-x-400", cert("bessel-j", {"n": 0, "x": "-400"}, {"lo": "-1", "hi": "1"}))
# cases added in session 18 (after the first 1463, whose order is unchanged): structure before supported range
# (contract section 5, rule 1; packet findings INT-01 to INT-04 and INT-07, reproduced live on 2026-11-29)
one = {"lo": "1", "hi": "1"}
add("s18-malformed-long-x", cert("bessel-j", {"n": 0, "x": "x" * 101}, one), expect="REJECTED")
add("s18-zero-denominator-long-x", cert("bessel-j", {"n": 0, "x": "1/" + "0" * 100}, one), expect="REJECTED")
add("s18-long-x-only", cert("bessel-j", {"n": 0, "x": "1" * 101}, wide), expect="UNRESOLVED")
add("s18-malformed-4001-claim", cert("bessel-j", {"n": 0, "x": "0"}, {"lo": "1/" + "0" * 4000, "hi": "1"}), expect="REJECTED")
for sign in (1, -1):
    add(f"s18-int-301-digits-{sign}", cert("bessel-j", {"n": sign * 10 ** 300, "x": "0"}, one), expect="REJECTED")
    add(f"s18-int-300-digits-{sign}", cert("bessel-j", {"n": sign * (10 ** 300 - 1), "x": "0"}, one), expect="UNRESOLVED")
add("s18-bad-claim-unsupported-n", cert("bessel-j", {"n": 10001, "x": "0"}, {"lo": "bad", "hi": "1"}), expect="REJECTED")
add("s18-order-17-bad-claim", cert("vdc-hypothesis", dict(base, order=17), {"holds": False, "bound": vb["bound"]}), expect="REJECTED")
bad_term = {"amp": "1", "freq": 1, "fn": "tan"}
add("s18-phase-65-last-bad", cert("vdc-hypothesis", dict(base, phase=many + [bad_term]), vb), expect="REJECTED")
add("s18-freq-1001-then-bad", cert("vdc-hypothesis", dict(base, phase=[{"amp": "1", "freq": 1001, "fn": "cos"}, bad_term]), vb), expect="REJECTED")
add("s18-float-1e400", raw=json.dumps(cert("bessel-j", {"n": 0, "x": "0"}, one)).replace('"n": 0', '"n": 1e400'), expect="REJECTED")
add("s18-float-minus-zero", raw=json.dumps(cert("bessel-j", {"n": 0, "x": "0"}, one)).replace('"n": 0', '"n": -0.0'), expect="REJECTED")
add("s18-integer-5000-digits", raw=json.dumps(cert("bessel-j", {"n": 0, "x": "0"}, one)).replace('"n": 0', '"n": ' + "9" * 5000), expect="REJECTED")
add("s18-nested-100000", raw="[" * 100000 + "]" * 100000, expect="REJECTED")
# cases added for contract 0.2 (after the first 1479, whose order is unchanged). Every one carries the status the
# 0.2 page prescribes. The two status disagreements of rev 3 (lone surrogate; two over-long numerals) are permanent.
J0 = cert("bessel-j", {"n": 0, "x": "0"}, one)            # J_0(0) = 1 exactly: CERTIFIED
g0 = json.dumps(J0)
add("v02-j0-exact", J0, expect="CERTIFIED")
add("v02-format-0.1", dict(J0, format="oscint-certificate/0.1"), expect="CERTIFIED")
add("v02-surrogate-producer", raw=g0.replace('"producer": "c"', '"producer": "\\ud800"'), expect="REJECTED")
add("v02-surrogate-low-producer", raw=g0.replace('"producer": "c"', '"producer": "a\\udc00b"'), expect="REJECTED")
add("v02-surrogate-reversed", raw=g0.replace('"producer": "c"', '"producer": "\\udc00\\ud800"'), expect="REJECTED")
add("v02-surrogate-in-key", raw=g0.replace('"producer": "c"', '"producer": "c", "\\ud800": 1'), expect="REJECTED")
add("v02-surrogate-pair-ok", raw=g0.replace('"producer": "c"', '"producer": "\\ud83d\\ude00"'), expect="CERTIFIED")
L = "0" * 4500
add("v02-long-int-a-gt-b", cert("vdc-hypothesis", dict(base, a="2" + L, b="1"), vb), expect="REJECTED")
add("v02-long-int-lo-gt-hi", cert("bessel-j", {"n": 0, "x": "0"}, {"lo": "2" + L, "hi": "1"}), expect="REJECTED")
add("v02-long-dec-lo-gt-hi", cert("bessel-j", {"n": 0, "x": "0"}, {"lo": "2." + L + "1", "hi": "2." + L}), expect="REJECTED")
add("v02-long-dec-zeros-equal", cert("bessel-j", {"n": 0, "x": "0"}, {"lo": "000" + "1." + L, "hi": "1"}), expect="UNRESOLVED")
add("v02-long-neg-lo-gt-hi", cert("bessel-j", {"n": 0, "x": "0"}, {"lo": "-1", "hi": "-2" + L}), expect="REJECTED")
add("v02-long-signs-decide", cert("bessel-j", {"n": 0, "x": "0"}, {"lo": "1" + L + "/3", "hi": "-1/2"}), expect="REJECTED")
add("v02-long-fraction-undecided", cert("bessel-j", {"n": 0, "x": "0"}, {"lo": "1" + L + "/3", "hi": "1/2"}), expect="UNRESOLVED")
add("v02-long-int-vs-short-fraction", cert("bessel-j", {"n": 0, "x": "0"}, {"lo": "1" + L, "hi": "1/2"}), expect="UNRESOLVED")
add("v02-long-ok-order", cert("bessel-j", {"n": 0, "x": "0"}, {"lo": "-2" + L, "hi": "2" + L}), expect="UNRESOLVED")
add("v02-unknown-kind", dict(J0, kind="no-such-kind-" + "x" * 300), expect="REJECTED")
add("v02-depth-33", raw=g0.replace('"producer": "c"', '"producer": "c", "z": ' + "[" * 32 + "]" * 32), expect="REJECTED")
add("v02-depth-32", raw=g0.replace('"producer": "c"', '"producer": "c", "z": ' + "[" * 31 + "]" * 31), expect="REJECTED")
add("v02-many-reasons", cert("vdc-hypothesis", dict(base, phase=[{"amp": "x", "freq": 1, "fn": "tan"}] * 64), vb), expect="REJECTED")
add("v02-padded-to-limit", raw=g0 + " " * (1048576 - len(g0.encode())), expect="CERTIFIED")
# engineering review finding L-4: order 16, a hypothesis that plainly fails (Rust found FAIL, Python 0.3.0 round 1 gave
# UNRESOLVED); rev 3 rule 3 allows no PASS/FAIL difference, and a FAIL is REJECTED
for tag, term, b in (("sin64", {"amp": "1", "freq": 64, "fn": "sin"}, "1"), ("sin1000", {"amp": "1", "freq": 1000, "fn": "sin"}, "1/16"),
                     ("cos64", {"amp": "1", "freq": 64, "fn": "cos"}, "1"), ("cos1000", {"amp": "1", "freq": 1000, "fn": "cos"}, "1/16")):
    add(f"v02-L4-order16-{tag}", cert("vdc-hypothesis", dict(base, phase=[term], order=16, a="0", b=b, mu="1"), vb), expect="REJECTED")
# the kind hop-entry (contract 0.2 section 8, revision 2; gated). A correct certificate is UNRESOLVED: by rule 5 against
# a list where HOP-E has no proof, by the gate against one where it has (the shipped list has had a proved_by since the
# proof was committed, before its replay); never CERTIFIED.
HOP = []
if "hop-entry" in C.KINDS:
    hp = lambda z, re, im="0": {"z": z, "re": re, "im": im}  # noqa: E731
    HOP = [
        ("1d-complex", {"d": 1, "hops": [hp([1], "1/2", "1/3"), hp([-1], "1/2", "-1/3"), hp([0], "-2/5")], "t": "-3/4", "degree": 6,
                         "source": [2], "target": [3], "domain": {"type": "infinite"}, "digits": 20}),
        ("d0-onsite", {"d": 0, "hops": [hp([], "3/4")], "t": "5/2", "degree": 4, "source": [], "target": [], "domain": {"type": "infinite"}, "digits": 12}),
        ("no-hops", {"d": 2, "hops": [], "t": "7", "degree": 3, "source": [0, 0], "target": [0, 0], "domain": {"type": "infinite"}, "digits": 10}),
        ("2d-triangular", {"d": 2, "hops": [hp([1, 0], "1/2"), hp([-1, 0], "1/2"), hp([0, 1], "1/2"), hp([0, -1], "1/2"),
                                             hp([1, 1], "7/40"), hp([-1, -1], "7/40")], "t": "3/2", "degree": 10,
                           "source": [0, 0], "target": [1, -1], "domain": {"type": "infinite"}, "digits": 30}),
        ("t-zero", {"d": 1, "hops": [hp([1], "0", "1"), hp([-1], "0", "-1")], "t": "0", "degree": 2, "source": [0], "target": [0],
                    "domain": {"type": "infinite"}, "digits": 5}),
    ]
    for tag, inp in HOP:
        c = C.make("hop-entry", inp, ST, 30)
        add(f"hop-{tag}", c, expect="UNRESOLVED")
        m = copy.deepcopy(c); lo, hi = F(m["claim"]["re"]["lo"]), F(m["claim"]["re"]["hi"]); w = max(hi - lo, F(1, 10**6))
        m["claim"]["re"] = {"lo": R.fmt(hi + 3 * w), "hi": R.fmt(hi + 4 * w)}; add(f"hop-{tag}-re-disjoint", m, expect="REJECTED")
        m = copy.deepcopy(c); m["claim"]["probability"] = {"lo": "2", "hi": "3"}; add(f"hop-{tag}-probability-disjoint", m, expect="REJECTED")
        m = copy.deepcopy(c); m["claim"]["amplitude"] = {"lo": "-1", "hi": "2"}; add(f"hop-{tag}-amplitude-wide", m, expect="UNRESOLVED")
        m = copy.deepcopy(c); m["format"] = "oscint-certificate/0.1"; add(f"hop-{tag}-format-0.1", m, expect="REJECTED")
        m = copy.deepcopy(c); m["inputs"]["domain"] = {"type": "open", "lo": [0] * inp["d"], "hi": [3] * inp["d"]}; add(f"hop-{tag}-domain-open", m, expect="REJECTED")
        m = copy.deepcopy(c); m["inputs"]["digits"] = 0; add(f"hop-{tag}-digits-0", m, expect="REJECTED")
        m = copy.deepcopy(c); m["inputs"]["degree"] = -1; add(f"hop-{tag}-degree-negative", m, expect="REJECTED")
        m = copy.deepcopy(c); m["inputs"]["degree"] = 257; add(f"hop-{tag}-degree-257", m, expect="UNRESOLVED")
        m = copy.deepcopy(c); m["statement"]["commitment"] = "0" * 64; add(f"hop-{tag}-wrong-commitment", m, expect="REJECTED")
        if inp["hops"] and any(h["im"] != "0" or any(h["z"]) for h in inp["hops"]):
            m = copy.deepcopy(c); m["inputs"]["hops"] = [h for h in m["inputs"]["hops"] if h["z"] != inp["hops"][0]["z"]] if any(inp["hops"][0]["z"]) else m["inputs"]["hops"]
            if m["inputs"]["hops"] != c["inputs"]["hops"]:
                add(f"hop-{tag}-not-hermitian", m, expect="REJECTED")
        m = copy.deepcopy(c); m["inputs"]["hops"] = m["inputs"]["hops"] + m["inputs"]["hops"][:1]
        if m["inputs"]["hops"] != c["inputs"]["hops"]:
            add(f"hop-{tag}-duplicate-offset", m, expect="REJECTED")
    add("hop-d5", cert("hop-entry", {"d": 5, "hops": [], "t": "1", "degree": 1, "source": [0] * 5, "target": [0] * 5,
                                     "domain": {"type": "infinite"}, "digits": 5}, {k: {"lo": "-1", "hi": "1"} for k in ("re", "im", "amplitude", "probability")}), expect="UNRESOLVED")

import hashlib

KEYS = {"format", "status", "kind", "reasons", "checker", "statements_sha256", "statement", "numeric_rung", "assumptions",
        "recomputed", "hypothesis", "certificate_sha256", "statements_pinned"}
CMD = {"python": [sys.executable, "-m", "oscint_cert"], "rust": [rust]}


def run(who, args, stdin=None):
    r = subprocess.run(CMD[who] + args, cwd=pkg if who == "python" else None, capture_output=True,
                       input=stdin, timeout=600)
    try:
        v = json.loads(r.stdout.decode("utf-8"))
        return v["status"], r.returncode, v, r.stdout
    except Exception:
        return f"EXIT{r.returncode}", r.returncode, None, r.stdout


EXIT = {"CERTIFIED": 0, "REJECTED": 1, "UNRESOLVED": 2}
KNOWN_KINDS = set(C.KINDS)
# expected verdict kind for cases where the contract fixes it (0.2, section 3 and its erratum: a text that is not a JSON
# value gives null); every case also requires the two implementations to report the same kind (review finding L-2)
EXPECT_KIND = {"v02-surrogate-producer": None, "v02-surrogate-low-producer": None, "v02-surrogate-reversed": None,
               "v02-surrogate-in-key": None, "v02-depth-33": None, "v02-depth-32": "bessel-j",
               "v02-unknown-kind": None, "v02-surrogate-pair-ok": "bessel-j", "v02-j0-exact": "bessel-j"}
rows, table, defects, wrong = [], {}, [], []
for i, (cat, raw, expect) in enumerate(corpus):
    path = os.path.join(out, f"c{i:04d}.json")
    data = raw if isinstance(raw, bytes) else raw.encode("utf-8")
    open(path, "wb").write(data)
    h = hashlib.sha256(data).hexdigest()
    res, kinds = {}, {}
    for who in ("python", "rust"):
        st, rc, v, _ = run(who, ["check", path, "--statements", statements])
        res[who] = st
        kinds[who] = v["kind"] if v else "NO VERDICT"
        if cat in EXPECT_KIND and kinds[who] != EXPECT_KIND[cat]:
            wrong.append((i, cat, who, f"kind {kinds[who]!r}", f"kind {EXPECT_KIND[cat]!r}"))
        if v is None or rc != EXIT.get(st) or set(v) != KEYS or v["certificate_sha256"] != h \
                or v["statements_sha256"] != SHA or v["statements_pinned"] is not False \
                or v["format"] != "oscint-verdict/0.2" or not isinstance(v["reasons"], list) \
                or len(v["reasons"]) > 64 or any(len(x) > 512 for x in v["reasons"]) \
                or not (v["kind"] is None or v["kind"] in KNOWN_KINDS) \
                or (cat == "v02-unknown-kind" and v["kind"] is not None):
            defects.append((i, cat, who, st, rc, sorted(set(v) ^ KEYS) if v else None))
        if expect is not None and st != expect:
            wrong.append((i, cat, who, st, expect))
    if kinds["python"] != kinds["rust"]:
        defects.append((i, cat, "both", f"kind python {kinds['python']!r}", f"rust {kinds['rust']!r}", None))
    a, b = res["python"], res["rust"]
    table[(a, b)] = table.get((a, b), 0) + 1
    rows.append((i, cat, a, b))
print(f"corpus: {len(corpus)} certificates")
for (a, b), n in sorted(table.items()):
    print(f"  python {a:11s} rust {b:11s}: {n}")
dis = [r for r in rows if r[2] != r[3]]
print(f"disagreements: {len(dis)}")
cats = {}
for i, cat, a, b in dis:
    key = (cat.split("-'")[0] if cat.startswith(("claim-lo", "input-")) else cat, a, b)
    cats.setdefault(key, []).append(i)
for (cat, a, b), ids in sorted(cats.items()):
    print(f"  {cat}: python {a}, rust {b}: {len(ids)} (e.g. c{ids[0]:04d})")
unsafe = [r for r in rows if "CERTIFIED" in (r[2], r[3]) and r[2] != r[3]]
print(f"disagreements in which exactly one side says CERTIFIED: {len(unsafe)}")
for i, cat, a, b in unsafe[:20]:
    print(f"    c{i:04d} {cat}: python {a}, rust {b}")
print(f"verdict-shape defects (exit code, key set, certificate hash, list hash, pin flag): {len(defects)}")
for d in defects[:20]:
    print(f"    c{d[0]:04d} {d[1]}: {d[2]} status {d[3]} exit {d[4]} key difference {d[5]}")
n_exp = sum(1 for _, _, e in corpus if e is not None)
print(f"cases with an expected status: {n_exp}; statuses different from the expected one: {len(wrong)}")
for i, cat, who, st, expect in wrong[:40]:
    print(f"    c{i:04d} {cat}: {who} {st}, expected {expect}")
print("revision-3, session-18 and contract-0.2 cases:")
for i, cat, a, b in rows[1429:]:
    e = corpus[i][2]
    print(f"    c{i:04d} {cat}: python {a}, rust {b}" + (f" (expected {e})" if e else ""))

# command-line behaviour: the pin option and unusable statement lists
gp = os.path.join(out, "good.json")
open(gp, "w").write(good)
entry = '{"label": "LS-D", "name": "n", "commitment": "c", "proved_by": "trust me"}'
lists = {"bare-array": "[]", "empty-object": "{}", "no-statements-key": '{"format": "oscint-statements 1"}',
         "wrong-format": '{"format": "oscint-statements 2", "statements": []}',
         "duplicate-label": '{"format": "oscint-statements 1", "statements": [%s, %s]}' % (entry, entry),
         "entry-without-commitment": '{"format": "oscint-statements 1", "statements": [{"label": "LS-D", "name": "n"}]}',
         "entry-with-empty-name": '{"format": "oscint-statements 1", "statements": [{"label": "LS-D", "name": "", "commitment": "c"}]}',
         "not-json": "not json", "duplicate-key": '{"format": "oscint-statements 1", "format": "oscint-statements 1", "statements": []}'}
cli = []
for name, text in lists.items():
    lp = os.path.join(out, f"list-{name}.json")
    open(lp, "w").write(text)
    cli.append((f"statement list: {name}", ["check", gp, "--statements", lp], 3, None))
lp = os.path.join(out, "list-not-utf8.json")
open(lp, "wb").write(b"\xff\xfe")
cli.append(("statement list: not UTF-8", ["check", gp, "--statements", lp], 3, None))
# contract 0.2, section 5: transport limits (a certificate 1 MiB, a statement list 8 MiB) and section 1 in the list
raw_list = open(statements, "rb").read()
lp = os.path.join(out, "list-surrogate.json")
open(lp, "wb").write(raw_list.replace(b'"format": "oscint-statements 1"', b'"format": "oscint-statements 1", "x": "\\ud800"', 1))
cli.append(("statement list: lone surrogate", ["check", gp, "--statements", lp], 3, None))
# erratum of section 5 (review finding L-1): `statements` an array of objects; numbers integers of at most 300 digits
L1 = {"statements-empty-string": raw_list.replace(b'"statements": [', b'"statements": "", "was": [', 1),
      "statements-object": b'{"format": "oscint-statements 1", "statements": {}}',
      "number-1e400": raw_list.replace(b'"format": "oscint-statements 1"', b'"format": "oscint-statements 1", "x": 1e400', 1),
      "number-fraction": raw_list.replace(b'"format": "oscint-statements 1"', b'"format": "oscint-statements 1", "x": 1.5', 1),
      "integer-400-digits": raw_list.replace(b'"format": "oscint-statements 1"', b'"format": "oscint-statements 1", "x": ' + b"9" * 400, 1)}
for name, data in L1.items():
    lp = os.path.join(out, f"list-{name}.json")
    open(lp, "wb").write(data)
    cli.append((f"statement list: {name}", ["check", gp, "--statements", lp], 3, None))
lp = os.path.join(out, "list-integer-300-digits.json")
open(lp, "wb").write(raw_list.replace(b'"format": "oscint-statements 1"', b'"format": "oscint-statements 1", "x": ' + b"9" * 300, 1))
cli.append(("statement list: an integer of 300 digits", ["check", gp, "--statements", lp], 0, False))
lp = os.path.join(out, "list-8MiB.json")
open(lp, "wb").write(raw_list + b" " * (8388608 - len(raw_list)))
cli.append(("statement list: exactly 8 MiB", ["check", gp, "--statements", lp], 0, False))
lp = os.path.join(out, "list-8MiB-plus-1.json")
open(lp, "wb").write(raw_list + b" " * (8388609 - len(raw_list)))
cli.append(("statement list: 8 MiB + 1 byte", ["check", gp, "--statements", lp], 3, None))
big = os.path.join(out, "cert-1MiB-plus-1.json")
open(big, "wb").write(good.encode() + b" " * (1048577 - len(good.encode())))
cli.append(("certificate: 1 MiB + 1 byte (file)", ["check", big, "--statements", statements], 3, None))
STDIN = {"certificate: 1 MiB + 1 byte (standard input)": (good.encode() + b" " * (1048577 - len(good.encode())), 3),
         "certificate: exactly 1 MiB (standard input)": (good.encode() + b" " * (1048576 - len(good.encode())), 0)}
cli += [("pin: match", ["check", gp, "--statements", statements, "--expect-statements-sha256", SHA], 0, True),
        ("pin: match, upper case", ["check", gp, "--statements", statements, "--expect-statements-sha256", SHA.upper()], 0, True),
        ("pin: mismatch", ["check", gp, "--statements", statements, "--expect-statements-sha256", "0" * 64], 3, None),
        ("no subcommand", [], 3, None), ("check without --statements", ["check", gp], 3, None),
        ("missing certificate file", ["check", os.path.join(out, "nonexistent.json"), "--statements", statements], 3, None),
        ("missing statement list", ["check", gp, "--statements", os.path.join(out, "nonexistent.json")], 3, None),
        ("make: unknown kind", ["make", "no-such-kind", "--inputs", "{}", "--statements", statements], 3, None),
        ("make: hypothesis fails", ["make", "vdc-hypothesis", "--inputs", json.dumps(dict(base, mu="9/10")), "--statements", statements], 3, None),
        ("make: hypothesis undecided", ["make", "vdc-hypothesis", "--inputs", json.dumps(dict(base, b="100")), "--statements", statements], 3, None),
        ("make: beyond the range", ["make", "bessel-j", "--inputs", '{"n": 0, "x": "401"}', "--statements", statements], 3, None),
        ("make: outside the statement", ["make", "lattice-envelope", "--inputs", '{"d": 1, "t": "0"}', "--statements", statements], 3, None)]
for name, (data, rc_) in STDIN.items():
    cli.append((name, ["check", "-", "--statements", statements], rc_, False if rc_ == 0 else None))
bad = 0
print(f"command-line cases: {len(cli)}")
for name, args, want_rc, want_pin in cli:
    got = {}
    for who in ("python", "rust"):
        st, rc, v, stdout = run(who, args, stdin=STDIN[name][0] if name in STDIN else None)
        ok = rc == want_rc and ((want_rc == 3 and stdout == b"") or (want_rc != 3 and v is not None and v["statements_pinned"] is want_pin))
        got[who] = "ok" if ok else f"NOT AS SPECIFIED (exit {rc}, {len(stdout)} bytes on standard output)"
        bad += not ok
    print(f"    {name}: expected exit {want_rc}; python {got['python']}; rust {got['rust']}")
print(f"command-line cases not as specified: {bad}")
# make on one side, check on the other
cross = 0
for kind, inp in [("lattice-envelope", {"d": 2, "t": "7/2"}), ("lattice-population", {"n": 3, "t": "1.16"}), ("bessel-j", {"n": -5, "x": "12.5"}), ("vdc-hypothesis", base)]:
    for maker, checker in (("python", "rust"), ("rust", "python")):
        _, rc, c, stdout = run(maker, ["make", kind, "--inputs", json.dumps(inp), "--statements", statements])
        cp = os.path.join(out, f"cross-{maker}-{kind}.json")
        open(cp, "wb").write(stdout)
        st, rc2, v, _ = run(checker, ["check", cp, "--statements", statements])
        cross += st != "CERTIFIED"
        print(f"    made by {maker}, checked by {checker}, {kind}: {st}")
print(f"cross make/check not CERTIFIED: {cross}")
# hop-entry: made by one implementation, checked by the other, against a list where HOP-E has no proof (rule 5) and one
# where it has (the gate): UNRESOLVED in every case, never CERTIFIED (contract 0.2 section 8)
def hop_list(proved_by, name):
    data = json.loads(open(statements, "rb").read())
    for e in data["statements"]:
        if e["label"] == "HOP-E":
            e["proved_by"] = proved_by
    path = os.path.join(out, name)
    open(path, "w").write(json.dumps(data))
    return path


gl = hop_list("OscInt.API.hopEntry", "list-hop-e-proved.json")
ul = hop_list(None, "list-hop-e-unproved.json")
hop_bad = 0
for tag, inp in HOP:
    for maker, checker in (("python", "rust"), ("rust", "python")):
        _, rc, c, stdout = run(maker, ["make", "hop-entry", "--inputs", json.dumps(inp), "--statements", statements])
        cp = os.path.join(out, f"cross-hop-{maker}-{tag}.json")
        open(cp, "wb").write(stdout)
        for lst, why in ((ul, "rule 5"), (gl, "gate")):
            st, rc2, v, _ = run(checker, ["check", cp, "--statements", lst])
            ok = rc == 0 and st == "UNRESOLVED" and v is not None and v["kind"] == "hop-entry"
            if why == "gate":
                ok = ok and any("gated" in r for r in v["reasons"])
            else:
                ok = ok and not any("gated" in r for r in v["reasons"])
            hop_bad += not ok
            print(f"    hop-entry {tag}: made by {maker}, checked by {checker} ({why}): {st}{'' if ok else '  NOT AS SPECIFIED'}")
print(f"hop-entry cross cases not as specified: {hop_bad}")
json.dump(rows, open(os.path.join(out, "results.json"), "w"))
# The exit code is the verdict (session 18): before, the script printed its counts and exited 0 whatever they were.
# Contract 0.2 (section 7): a status different from the expected one fails the run, whether or not the two agree.
sys.exit(1 if (dis or defects or bad or cross or wrong or hop_bad) else 0)
