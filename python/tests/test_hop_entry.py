# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of the certificate kind `hop-entry` (contract 0.2, section 8; statement HOP-E, frozen and proved in
Lean; the kind stays gated).

The oracle below is written in this file from the Lean definitions (hopApply applied k times to the unit datum on a
dense box of sites, then hopTaylor = sum (i t)^k / k! (H^k delta_y)(x), in exact complex rationals); it does not use
the recurrence of the code under test.

Run from the python/ directory:  python3 -m unittest -v tests.test_hop_entry
"""
import contextlib
import copy
import io
import itertools
import json
import os
import random
import tempfile
import time
import unittest
from fractions import Fraction as F
from math import factorial
from unittest import mock

from oscint_cert import api, hop
from oscint_cert import cert as C
from oscint_cert import rational as R
from oscint_cert.__main__ import main

HERE = os.path.dirname(os.path.abspath(__file__))
STATEMENTS_PATH = os.path.join(HERE, "..", "..", "stamps", "statements.json")
with open(STATEMENTS_PATH, "rb") as _f:
    STATEMENTS_RAW = _f.read()
STATEMENTS, SHA = C.parse_statements(STATEMENTS_RAW)
GATE = "hop-entry is gated (contract 0.2, section 8): the owner has not lifted the gate"


def _proved_list():
    """A test-made statement list in which HOP-E has a proof: then rules 1 to 5 can reach CERTIFIED, and only the
    gate stands in the way. Never a claim that HOP-E is proved."""
    data = json.loads(STATEMENTS_RAW)
    for s in data["statements"]:
        if s["label"] == "HOP-E":
            s["proved_by"] = "TEST.ONLY.not.a.proof"
    raw = json.dumps(data).encode()
    st, sha = C.parse_statements(raw)
    return raw, st, sha


PROVED_RAW, PROVED, PROVED_SHA = _proved_list()


def _unproved_list():
    """A test-made list in which HOP-E has no proof (proved_by null), whatever the shipped list says: there rule 5
    decides before the gate (revision 2, item 2). Integration note (lead, 2026-11-29): the shipped list gained a
    proved_by for HOP-E when the proof was committed (before its replay), so the tests no longer read it for this."""
    data = json.loads(STATEMENTS_RAW)
    for s in data["statements"]:
        if s["label"] == "HOP-E":
            s["proved_by"] = None
    raw = json.dumps(data).encode()
    st, sha = C.parse_statements(raw)
    return raw, st, sha


UNPROVED_RAW, UNPROVED, UNPROVED_SHA = _unproved_list()


def tmpfile(data):
    f = tempfile.NamedTemporaryFile(suffix=".json", delete=False)
    f.write(data)
    f.close()
    return f.name


PROVED_PATH = tmpfile(PROVED_RAW)


def cli(argv):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = main(argv)
        except SystemExit as e:
            rc = e.code
    return rc, out.getvalue(), err.getvalue()


def hop_json(z, re, im):
    return {"z": list(z), "re": re, "im": im}


ALPHA = ("1/2", "1/3")  # h(1) = 1/2 + i/3, h(-1) = 1/2 - i/3


def inputs_1d(t="-3/4", N=1, target=(1,), digits=20, source=(0,)):
    return {"d": 1, "hops": [hop_json((1,), "1/2", "1/3"), hop_json((-1,), "1/2", "-1/3")], "t": t, "degree": N,
            "source": list(source), "target": list(target), "domain": {"type": "infinite"}, "digits": digits}


def cert_for(inputs, statements=STATEMENTS):
    return C.make("hop-entry", inputs, statements)


def status(c, statements=STATEMENTS, sha=SHA):
    return C._check(c, statements, sha)["status"]


def v_of(inputs):
    return C._hop_values(inputs)


# ---- the oracle, from the definitions ----

def cmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def oracle(hops, t, N, y, x):
    """p_N(x) = sum_{k<=N} (i t)^k / k! (H^k delta_y)(x), (H g)(s) = sum_z h(z) g(s - z), on the box of radius
    N * max|z| around y (exact: H^k delta_y vanishes outside radius k * max|z|). hops: list of (z, re, im)."""
    d = len(y)
    rad = N * max([max((abs(c) for c in z), default=0) for z, _, _ in hops], default=0)
    box = list(itertools.product(*[range(y[j] - rad, y[j] + rad + 1) for j in range(d)]))
    zero = (F(0), F(0))
    g = {s: ((F(1), F(0)) if s == tuple(y) else zero) for s in box}
    x = tuple(x)
    p = g.get(x, zero)
    for k in range(1, N + 1):
        g = {s: _sum([cmul((re, im), g.get(tuple(a - b for a, b in zip(s, z)), zero)) for z, re, im in hops])
             for s in box}
        coef = cmul(_ipow((F(0), t), k), (F(1, factorial(k)), F(0)))
        q = cmul(coef, g.get(x, zero))
        p = (p[0] + q[0], p[1] + q[1])
    return p


def _sum(vals):
    return (sum((v[0] for v in vals), F(0)), sum((v[1] for v in vals), F(0)))


def _ipow(p, k):
    r = (F(1), F(0))
    for _ in range(k):
        r = cmul(r, p)
    return r


def oracle_radius(hops, t, N):
    Mp = sum((abs(re) + abs(im) for _, re, im in hops), F(0))
    return (abs(t) * Mp) ** (N + 1) / factorial(N + 1)


def code_P(hops, t, N, y, x):
    pr, pi, r = hop.centre_and_radius({"hops": hops, "t": t, "degree": N, "source": tuple(y), "target": tuple(x)})
    return (pr, pi), r


A1 = [((1,), F(1, 2), F(1, 3)), ((-1,), F(1, 2), F(-1, 3))]


# ---- hand-computed exact values ----

class HandComputed(unittest.TestCase):
    def test_d0_one_on_site_hop(self):
        """d = 0, H = multiplication by 2: p_3 = sum_{k<=3} (i t 2)^k / k! at t = 1/2: 1 + i - 1/2 - i/6."""
        hops = [((), F(2), F(0))]
        self.assertEqual(code_P(hops, F(1, 2), 3, (), ()), ((F(1, 2), F(5, 6)), F(1, 24)))
        self.assertEqual(oracle(hops, F(1, 2), 3, (), ()), (F(1, 2), F(5, 6)))
        inp = {"d": 0, "hops": [hop_json((), "2", "0")], "t": "1/2", "degree": 3, "source": [], "target": [],
               "domain": {"type": "infinite"}, "digits": 10}
        c = cert_for(inp)  # revision 2, item 5: rounded outward to 10 decimal places
        self.assertEqual(c["claim"]["re"], {"lo": "0.4583333333", "hi": "0.5416666667"})   # 11/24, 13/24
        self.assertEqual(c["claim"]["im"], {"lo": "0.7916666666", "hi": "0.875"})          # 19/24, 7/8

    def test_no_hops(self):
        """S empty: p_N = delta_y and r = 0 (M' = 0): point enclosures, a zero-width claim that is the point."""
        for N in (0, 1, 5):
            for x, val in [((0, 0), F(1)), ((1, 0), F(0))]:
                self.assertEqual(code_P([], F(7, 3), N, (0, 0), x), ((val, F(0)), F(0)))
        inp = {"d": 2, "hops": [], "t": "7/3", "degree": 5, "source": [0, 0], "target": [0, 0],
               "domain": {"type": "infinite"}, "digits": 1}
        c = cert_for(inp)
        self.assertEqual(c["claim"], {"re": {"lo": "1", "hi": "1"}, "im": {"lo": "0", "hi": "0"},
                                      "amplitude": {"lo": "1", "hi": "1"}, "probability": {"lo": "1", "hi": "1"}})
        v = C._check(c, PROVED, PROVED_SHA)
        self.assertEqual((v["status"], v["reasons"]), ("UNRESOLVED", [GATE]))  # rule 4 passed: only the gate
        c2 = copy.deepcopy(c)
        c2["claim"]["re"] = {"lo": "2", "hi": "2"}
        self.assertEqual(status(c2, PROVED, PROVED_SHA), "REJECTED")

    def test_one_dimensional_complex_hop(self):
        """h(1) = a = 1/2 + i/3, h(-1) = conj a, |a|^2 = 13/36, M' = 5/3. H d0 = a d1 + conj(a) d-1, (H^2 d0)(0) =
        2|a|^2, (H^2 d0)(1) = 0. So p(1) = 0 (N = 0), i t a (N = 1, 2); p(0) = 1 (N = 0, 1), 1 - t^2 |a|^2 (N = 2)."""
        a = (F(1, 2), F(1, 3))
        cases = []
        for t in (F(-3, 4), F(1, 2), F(0)):
            ita = cmul((F(0), t), a)
            cases += [(t, 0, (1,), (F(0), F(0))), (t, 1, (1,), ita), (t, 2, (1,), ita),
                      (t, 0, (0,), (F(1), F(0))), (t, 1, (0,), (F(1), F(0))),
                      (t, 2, (0,), (1 - t * t * F(13, 36), F(0)))]
        self.assertEqual(cmul((F(0), F(-3, 4)), a), (F(1, 4), F(-3, 8)))      # by hand: 1/4 - 3i/8
        self.assertEqual(cmul((F(0), F(1, 2)), a), (F(-1, 6), F(1, 4)))       # by hand: -1/6 + i/4
        for t, N, x, want in cases:
            (P, r) = code_P(A1, t, N, (0,), x)
            self.assertEqual(P, want, (t, N, x))
            self.assertEqual(oracle(A1, t, N, (0,), x), want, (t, N, x))
            self.assertEqual(r, (abs(t) * F(5, 3)) ** (N + 1) / factorial(N + 1))
        self.assertEqual(code_P(A1, F(-3, 4), 2, (0,), (0,)), ((F(51, 64), F(0)), F(125, 384)))
        self.assertEqual(code_P(A1, F(1, 2), 1, (0,), (1,)), ((F(-1, 6), F(1, 4)), F(25, 72)))
        self.assertEqual(code_P(A1, F(0), 3, (0,), (0,)), ((F(1), F(0)), F(0)))

    def test_two_dimensional_laplacian(self):
        """H = Delta on Z^2 (h(+-e_j) = 1, h(0) = -4): (H d0)(e1) = 1, (H^2 d0)(e1) = -8, so p_2(e1) = i t + 4 t^2;
        at t = 1/3: 4/9 + i/3, r = (8/3)^3 / 3! = 256/81."""
        hops = [((0, 0), F(-4), F(0))] + [(z, F(1), F(0)) for z in [(1, 0), (-1, 0), (0, 1), (0, -1)]]
        self.assertEqual(code_P(hops, F(1, 3), 2, (0, 0), (1, 0)), ((F(4, 9), F(1, 3)), F(256, 81)))
        self.assertEqual(oracle(hops, F(1, 3), 2, (0, 0), (1, 0)), (F(4, 9), F(1, 3)))

    def test_modulus_enclosure(self):
        P = (F(1, 4), F(-3, 8))  # |P| = sqrt(13)/8
        for digits in (1, 5, 20, 100, 210):
            L, U = hop.modulus(*P, digits)
            self.assertTrue(L * L <= F(13, 64) <= U * U, digits)
            self.assertLessEqual(U - L, F(2, 10**digits))
            self.assertTrue(L >= 0)
        self.assertEqual(hop.modulus(F(3, 5), F(4, 5), 7), (F(1), F(1)))  # exact when |P| is a decimal
        self.assertEqual(hop.modulus(F(0), F(0), 3), (F(0), F(0)))

    def test_the_four_enclosures(self):
        P, r = (F(1, 4), F(-3, 8)), F(25, 32)
        enc = hop.enclosures(*P, r, 20)
        L, U = hop.modulus(*P, 20)
        self.assertEqual(enc["re"], (F(1, 4) - r, F(1, 4) + r))
        self.assertEqual(enc["im"], (F(-3, 8) - r, F(-3, 8) + r))
        self.assertEqual(enc["amplitude"], (max(F(0), L - r), min(F(1), U + r)))
        self.assertEqual(enc["probability"], (max(F(0), L - r) ** 2, min(F(1), U + r) ** 2))
        c = cert_for(inputs_1d(t="-3/4", N=1, target=(1,), digits=20))
        for k in ("re", "im", "amplitude", "probability"):  # the claim: the enclosure rounded outward (rev. 2, item 5)
            lo, hi = hop.round_outward(enc[k], 20)
            self.assertEqual(c["claim"][k], {"lo": hop.decimal_numeral(lo, 20), "hi": hop.decimal_numeral(hi, 20)})
            self.assertTrue(lo <= enc[k][0] and enc[k][1] <= hi)
            self.assertTrue(enc[k][0] - lo < F(1, 10**20) and hi - enc[k][1] < F(1, 10**20))


# ---- the oracle on random small Hermitian stencils ----

def random_stencil(rng, d, rad):
    hops = {}
    offsets = list(itertools.product(range(-rad, rad + 1), repeat=d))
    for z in rng.sample(offsets, rng.randint(0, min(len(offsets), 5))):
        mz = tuple(-c for c in z)
        if z == mz:
            hops[z] = (F(rng.randint(-5, 5), rng.randint(1, 4)), F(0))
        elif z not in hops:
            re, im = F(rng.randint(-5, 5), rng.randint(1, 6)), F(rng.randint(-5, 5), rng.randint(1, 6))
            if rng.random() < 0.15:
                re, im = F(0), F(0)  # coefficient 0 is allowed
            hops[z], hops[mz] = (re, im), (re, -im)
    items = [(z, re, im) for z, (re, im) in hops.items()]
    rng.shuffle(items)  # the order of entries is free
    return items


class Oracle(unittest.TestCase):
    def test_random_hermitian_stencils(self):
        rng = random.Random(20261129)
        nonzero = 0
        for _ in range(80):
            d = rng.choice([0, 1, 1, 2, 2, 3])
            rad = 2 if d <= 2 else 1
            hops = random_stencil(rng, d, rad)
            N = rng.randint(0, 5 if d <= 2 else 3)
            t = rng.choice([F(0), F(rng.randint(-9, 9), rng.randint(1, 7)), F(-1, 3)])
            y = tuple(rng.randint(-2, 2) for _ in range(d))
            x = tuple(c + rng.randint(-2, 2) for c in y)
            P, r = code_P(hops, t, N, y, x)
            self.assertEqual(P, oracle(hops, t, N, y, x), (d, hops, t, N, y, x))
            self.assertEqual(r, oracle_radius(hops, t, N))
            nonzero += P != (F(0), F(0))
            inp = {"d": d, "hops": [hop_json(z, R.fmt(re), R.fmt(im)) for z, re, im in hops], "t": R.fmt(t),
                   "degree": N, "source": list(y), "target": list(x), "domain": {"type": "infinite"},
                   "digits": rng.randint(1, 30)}
            c = cert_for(inp)
            v = C._check(c, PROVED, PROVED_SHA)
            self.assertEqual((v["status"], v["reasons"]), ("UNRESOLVED", [GATE]), inp)
            self.assertNotEqual(status(c), "CERTIFIED")
        self.assertGreater(nonzero, 30)


# ---- orientation and sign controls ----

ONE_WAY = [((1,), F(1, 2), F(1, 3))]  # complex, one-directional (not Hermitian: PROP-R needs no Hermitian h)


class Controls(unittest.TestCase):
    def setUp(self):
        self.args = (ONE_WAY, F(5, 7), 3, (0,), (3,))  # x = 3: only W_3 contributes, an odd power of (i a)
        self.truth = oracle(*self.args)
        self.assertNotEqual(self.truth, (F(0), F(0)))

    def test_the_code_agrees_with_the_oracle(self):
        self.assertEqual(code_P(*self.args)[0], self.truth)
        for x in [(0,), (1,), (3,), (-1,), (-2,)]:
            self.assertEqual(code_P(ONE_WAY, F(5, 7), 3, (0,), x)[0], oracle(ONE_WAY, F(5, 7), 3, (0,), x), x)

    def test_mutant_x_plus_z_disagrees(self):
        """W_k(x) = sum c(z) W_{k-1}(x + z): the orientation mutant (the push goes to s - z)."""
        with mock.patch.object(hop, "_shift", lambda s, z: tuple(a - b for a, b in zip(s, z))):
            self.assertNotEqual(code_P(*self.args)[0], self.truth)

    def test_mutant_minus_i_a_disagrees(self):
        """A_k = (b D k) A_{k-1} + (-i a)^k W_k: the sign mutant of the time (0.4.1: the powers of i a are formed
        incrementally from hop._time_unit, so the mutant replaces i a by -i a there)."""
        with mock.patch.object(hop, "_time_unit", lambda a: (0, -a)):
            self.assertNotEqual(code_P(*self.args)[0], self.truth)

    def test_one_way_input_is_not_a_valid_certificate(self):
        inp = inputs_1d()
        inp["hops"] = [hop_json((1,), "1/2", "1/3")]
        with self.assertRaises(C.CertError):
            cert_for(inp)


# ---- the gate ----

class Gate(unittest.TestCase):
    def test_a_correct_claim_is_never_certified(self):
        c = cert_for(inputs_1d())
        v = C._check(c, PROVED, PROVED_SHA)
        self.assertEqual((v["status"], v["reasons"]), ("UNRESOLVED", [GATE]))
        self.assertEqual(v["statement"]["rung"].split()[0], "L4")  # rules 1 to 5 passed with the test-made list
        v = C._check(c, UNPROVED, UNPROVED_SHA)  # HOP-E without a proof: rule 5 decides before the gate (item 2)
        self.assertEqual(v["status"], "UNRESOLVED")
        self.assertEqual(v["reasons"], ["statement HOP-E has no machine-checked proof in this statement list"])
        self.assertEqual(v["statement"]["rung"], "stated, not proved")
        self.assertIsNone(v["statement"]["proved_by"])
        raw = json.dumps(c).encode()
        for argv, gate in ((["check", tmpfile(raw), "--statements", PROVED_PATH], True),
                           (["check", tmpfile(raw), "--statements", tmpfile(UNPROVED_RAW), "--expect-statements-sha256",
                             UNPROVED_SHA], False)):
            rc, out, err = cli(argv)
            self.assertEqual((rc, json.loads(out)["status"]), (2, "UNRESOLVED"))
            self.assertEqual(GATE in json.loads(out)["reasons"], gate)
        reg = api.PinnedRegistry.from_bytes(PROVED_RAW, PROVED_SHA)
        res = api.verify_bytes(raw, reg)
        self.assertEqual((res.status, res.reasons), ("UNRESOLVED", (GATE,)))

    def test_the_gate_is_a_constant(self):
        self.assertEqual(hop.GATE, GATE)
        self.assertEqual(C.GATED, {"hop-entry": GATE})
        c = cert_for(inputs_1d())
        v = C._verdict("CERTIFIED", c, [])  # the second guard: no CERTIFIED verdict can be built for the kind
        self.assertEqual((v["status"], v["reasons"]), ("UNRESOLVED", [GATE]))
        self.assertEqual(C._verdict("CERTIFIED", {"kind": "bessel-j"}, [])["status"], "CERTIFIED")
        for flag in ("--lift-gate", "--no-gate", "--ungated"):
            rc, out, err = cli(["check", tmpfile(json.dumps(c).encode()), "--statements", PROVED_PATH, flag])
            self.assertEqual((rc, out), (3, ""))

    def test_make_writes_and_says_so(self):
        rc, out, err = cli(["make", "hop-entry", "--inputs", json.dumps(inputs_1d()), "--statements",
                            STATEMENTS_PATH])
        self.assertEqual(rc, 0)
        self.assertIn(GATE, err)
        made = json.loads(out)
        self.assertEqual(made, cert_for(inputs_1d()))
        self.assertEqual(made["format"], "oscint-certificate/0.2")
        self.assertEqual(made["assumptions"], ["single-site-datum-zd", "sign-convention"])
        self.assertEqual(made["statement"], {k: STATEMENTS["HOP-E"][k] for k in ("label", "name", "commitment")})
        reg = api.PinnedRegistry.from_bytes(STATEMENTS_RAW, None)
        self.assertEqual(api.make_certificate("hop-entry", inputs_1d(), reg), out.encode())
        self.assertIn("hop-entry", api.kinds())
        self.assertEqual(api.kinds()["hop-entry"]["statement"], "HOP-E")
        self.assertEqual([a["key"] for a in api.kinds()["hop-entry"]["assumptions"]],
                         ["single-site-datum-zd", "sign-convention"])
        with self.assertRaises(api.FloatInputError):
            api.make_certificate("hop-entry", dict(inputs_1d(), t=0.5), reg)


# ---- rule 4 ----

class Rule4(unittest.TestCase):
    def setUp(self):
        self.c = cert_for(inputs_1d(t="1/2", N=2, target=(0,), digits=8))

    def test_a_disjoint_claim_in_each_key_is_rejected(self):
        for k in ("re", "im", "amplitude", "probability"):
            hi = R.parse_rational(self.c["claim"][k]["hi"])
            m = copy.deepcopy(self.c)
            m["claim"][k] = {"lo": R.fmt(hi + 1), "hi": R.fmt(hi + 2)}
            for st, sha in ((STATEMENTS, SHA), (PROVED, PROVED_SHA)):
                v = C._check(m, st, sha)
                self.assertEqual(v["status"], "REJECTED", k)
                self.assertIn(k, v["reasons"][0])
            m["claim"][k] = {"lo": "-5", "hi": "-4"}
            self.assertEqual(status(m), "REJECTED", k)

    def test_recomputation_at_2_digits_plus_10(self):
        v = v_of(self.c["inputs"])
        pr, pi, r = hop.centre_and_radius(v)
        fine = hop.enclosures(pr, pi, r, 2 * 8 + 10)
        coarse = hop.enclosures(pr, pi, r, 8)
        self.assertNotEqual(fine["amplitude"], coarse["amplitude"])
        m = copy.deepcopy(self.c)
        m["claim"]["amplitude"] = {"lo": R.fmt(fine["amplitude"][0]), "hi": R.fmt(fine["amplitude"][1])}
        self.assertEqual(C._check(m, PROVED, PROVED_SHA)["reasons"], [GATE])  # passed at the second precision
        finer = hop.enclosures(pr, pi, r, 2 * 8 + 11)
        m["claim"]["amplitude"] = {"lo": R.fmt(finer["amplitude"][0]), "hi": R.fmt(finer["amplitude"][1])}
        v = C._check(m, PROVED, PROVED_SHA)
        self.assertEqual(v["status"], "UNRESOLVED")
        self.assertIn("neither contains nor is disjoint", v["reasons"][0])
        self.assertEqual(hop.recompute_digits(100), 210)
        self.assertEqual(hop.recompute_digits(5), 20)

    def test_the_recomputed_key_holds_the_four_enclosures(self):
        v = C._check(self.c, STATEMENTS, SHA)
        self.assertEqual(set(v["recomputed"]), {"re", "im", "amplitude", "probability"})
        self.assertIsNone(v["hypothesis"])


# ---- the REJECTED column, format, statement ----

def mutate(base, path, value):
    c = copy.deepcopy(base)
    obj = c
    for p in path[:-1]:
        obj = obj[p]
    if value is DELETE:
        del obj[path[-1]]
    else:
        obj[path[-1]] = value
    return c


DELETE = object()


class Rejected(unittest.TestCase):
    def setUp(self):
        self.c = cert_for(inputs_1d())

    def rows(self):
        I = ("inputs",)
        hermitian_0 = [hop_json((0,), "1", "1/2")]
        return {
            "d < 0": (I + ("d",), -1), "d not an integer": (I + ("d",), "1"), "d boolean": (I + ("d",), True),
            "z of the wrong length": (I + ("hops", 0, "z"), [1, 0]),
            "z not integers": (I + ("hops", 0, "z"), ["1"]),
            "two entries with one z": (I + ("hops",), self.c["inputs"]["hops"] + [hop_json((1,), "1/2", "1/3")]),
            "no -z": (I + ("hops",), [hop_json((1,), "1/2", "1/3")]),
            "re not conjugate": (I + ("hops", 1, "re"), "1/3"),
            "im not conjugate": (I + ("hops", 1, "im"), "1/3"),
            "on-site im nonzero": (I + ("hops",), hermitian_0),
            "hops not an array": (I + ("hops",), {"z": [1]}), "hop extra key": (I + ("hops", 0, "x"), 1),
            "hop missing im": (I + ("hops", 0, "im"), DELETE), "re malformed": (I + ("hops", 0, "re"), "1/0"),
            "t malformed": (I + ("t",), "0.5e1"), "t a number": (I + ("t",), 1),
            "N < 0": (I + ("degree",), -1), "N not an integer": (I + ("degree",), "2"),
            "source wrong length": (I + ("source",), [0, 0]), "target wrong length": (I + ("target",), []),
            "target not integers": (I + ("target",), [None]),
            "domain periodic": (I + ("domain",), {"type": "periodic"}),
            "domain open": (I + ("domain",), {"type": "open", "size": [4]}),
            "domain extra key": (I + ("domain",), {"type": "infinite", "n": 1}),
            "domain a string": (I + ("domain",), "infinite"), "domain case": (I + ("domain",), {"type": "Infinite"}),
            "domain null": (I + ("domain",), None),
            "digits 0": (I + ("digits",), 0), "digits 101": (I + ("digits",), 101),
            "digits -1": (I + ("digits",), -1), "digits a string": (I + ("digits",), "10"),
            "extra input": (I + ("extra",), 1), "missing input": (I + ("domain",), DELETE),
            "format 0.1": (("format",), "oscint-certificate/0.1"),
            "wrong commitment": (("statement", "commitment"), "0" * 64),
            "wrong name": (("statement", "name"), "OscInt.Statements.Other"),
            "wrong label": (("statement", "label"), "PROP-R"), "no statement": (("statement",), None),
            "assumptions reversed": (("assumptions",), ["sign-convention", "single-site-datum-zd"]),
            "assumptions of another kind": (("assumptions",), ["single-site-datum"]),
            "claim missing key": (("claim", "probability"), DELETE),
            "claim extra key": (("claim", "modulus"), {"lo": "0", "hi": "1"}),
            "claim lo > hi": (("claim", "re"), {"lo": "1", "hi": "0"}),
            "claim malformed": (("claim", "im", "lo"), "x"),
        }

    def test_every_rejected_row(self):
        for name, (path, value) in self.rows().items():
            m = mutate(self.c, path, value)
            for st, sha in ((STATEMENTS, SHA), (PROVED, PROVED_SHA)):
                v = C._check(m, st, sha)
                self.assertEqual((v["status"], v["kind"]), ("REJECTED", "hop-entry"), (name, v["reasons"]))
            rc, out, err = cli(["check", tmpfile(json.dumps(m).encode()), "--statements", STATEMENTS_PATH])
            self.assertEqual(rc, 1, name)
            if path[0] == "inputs":
                rc, out, err = cli(["make", "hop-entry", "--inputs", json.dumps(m["inputs"]), "--statements",
                                    STATEMENTS_PATH])
                self.assertEqual((rc, out), (3, ""), name)

    def test_digits_a_float_token(self):
        raw = json.dumps(self.c).replace('"digits": 20', '"digits": 20.0').encode()
        self.assertEqual(C._check_bytes(raw, STATEMENTS, SHA)["status"], "REJECTED")

    def test_rejected_wins_over_unresolved(self):
        many = [hop_json((0,), "1", "0")] + [hop_json((s * k,), "1", "0") for k in range(1, 33) for s in (1, -1)]
        self.assertEqual(len(many), 65)
        base = mutate(self.c, ("inputs", "hops"), many)
        self.assertEqual(status(base), "UNRESOLVED")                                 # 65 entries
        self.assertEqual(status(mutate(base, ("inputs", "hops", 1, "im"), "1")), "REJECTED")  # and not Hermitian
        self.assertEqual(status(mutate(base, ("inputs", "digits"), 0)), "REJECTED")
        far = mutate(self.c, ("inputs", "degree"), 257)
        self.assertEqual(status(far), "UNRESOLVED")
        self.assertEqual(status(mutate(far, ("inputs", "domain"), {"type": "periodic"})), "REJECTED")

    def test_hermitian_check_with_long_numerals(self):
        long_one = "1." + "0" * 5000
        h = self.c["inputs"]["hops"]
        c = mutate(self.c, ("inputs", "hops"), [dict(h[0], re=long_one), dict(h[1], re="1")])
        self.assertEqual(status(c), "UNRESOLVED")          # Hermitian (decided from the text), then too long
        c = mutate(self.c, ("inputs", "hops"), [dict(h[0], re="2" + "0" * 5000), dict(h[1], re="1" + "0" * 5000)])
        self.assertEqual(status(c), "REJECTED")            # decided from the text: not Hermitian
        c = mutate(self.c, ("inputs", "hops"), [dict(h[0], im="1/" + "3" * 5000), dict(h[1], im="-1/" + "7" * 5000)])
        self.assertEqual(status(c), "UNRESOLVED")          # undecided (long fractions): the length limit
        c = mutate(self.c, ("inputs", "hops"), [dict(h[0], im="1/" + "3" * 5000), dict(h[1], im="1/" + "3" * 5000)])
        self.assertEqual(status(c), "REJECTED")            # same sign, not negated: decided by the signs


# ---- the UNRESOLVED column and the budget ----

class Unresolved(unittest.TestCase):
    def setUp(self):
        self.c = cert_for(inputs_1d())

    def test_every_unresolved_row(self):
        I = ("inputs",)
        d5 = {"d": 5, "hops": [], "t": "1", "degree": 1, "source": [0] * 5, "target": [0] * 5,
              "domain": {"type": "infinite"}, "digits": 5}
        many = [hop_json((0,), "1", "0")] + [hop_json((s * k,), "1", "0") for k in range(1, 33) for s in (1, -1)]
        rows = {
            "d > 4": mutate(self.c, I, d5),
            "more than 64 entries": mutate(self.c, I + ("hops",), many),
            "a z coordinate above 1000": mutate(self.c, I + ("hops",), [hop_json((1001,), "1", "0"),
                                                                        hop_json((-1001,), "1", "0")]),
            "N > 256": mutate(self.c, I + ("degree",), 257),
            "a source coordinate above 10^6": mutate(self.c, I + ("source",), [10**6 + 1]),
            "a target coordinate above 10^6": mutate(self.c, I + ("target",), [-(10**6) - 1]),
            "t longer than 100 characters": mutate(self.c, I + ("t",), "1." + "0" * 99),
            "re longer than 100 characters": mutate(self.c, I + ("hops",), [
                hop_json((1,), "1." + "0" * 99, "0"), hop_json((-1,), "1", "0")]),
            "a claim numeral longer than 4000": mutate(self.c, ("claim", "re", "lo"), "-1" + "0" * 4000),
        }
        for name, m in rows.items():
            for st, sha in ((STATEMENTS, SHA), (PROVED, PROVED_SHA)):
                v = C._check(m, st, sha)
                self.assertEqual(v["status"], "UNRESOLVED", (name, v["reasons"]))
                self.assertNotIn(GATE, v["reasons"], name)
            if name != "a claim numeral longer than 4000":
                rc, out, err = cli(["make", "hop-entry", "--inputs", json.dumps(m["inputs"]), "--statements",
                                    STATEMENTS_PATH])
                self.assertEqual((rc, out), (3, ""), name)
        self.assertEqual(status(mutate(self.c, I + ("degree",), 256)), "UNRESOLVED")  # decided: gated (rule 5)

    def test_beyond_the_budget(self):
        nn4 = [hop_json((0,) * 4, "-8", "0")] + [hop_json(tuple(s if i == j else 0 for i in range(4)), "1", "0")
                                                 for j in range(4) for s in (1, -1)]
        inp = {"d": 4, "hops": nn4, "t": "1/3", "degree": 256, "source": [0] * 4, "target": [1, 0, 0, 0],
               "domain": {"type": "infinite"}, "digits": 10}
        c = cert_for(dict(inp, degree=2))
        c["inputs"]["degree"] = 256
        v = C._check(c, PROVED, PROVED_SHA)
        self.assertEqual(v["status"], "UNRESOLVED")
        self.assertIn("budget", v["reasons"][0])
        rc, out, err = cli(["make", "hop-entry", "--inputs", json.dumps(inp), "--statements", STATEMENTS_PATH])
        self.assertEqual((rc, out), (3, ""))
        self.assertIn("budget", err)

    def test_huge_coefficients_are_limited(self):
        """Beyond the envelope (D far above 10^6): the budget applies, UNRESOLVED."""
        primes = [p for p in range(10**30, 10**30 + 4000) if all(p % q for q in range(2, 1000))][:31]
        hops = [hop_json((0,), "1", "0")]
        for k in range(1, 32):
            q = f"1/{primes[k - 1] ** 3}"
            hops += [hop_json((k,), q, "0"), hop_json((-k,), q, "0")]
        inp = {"d": 1, "hops": hops, "t": "1/3", "degree": 64, "source": [0], "target": [3],
               "domain": {"type": "infinite"}, "digits": 10}
        self.assertFalse(hop.in_envelope(v_of(inp)))
        with self.assertRaises(C.R.Unresolved):
            hop.centre_and_radius(v_of(inp))
        c = mutate(cert_for(dict(inp, degree=1)), ("inputs", "degree"), 64)
        v = C._check(c, PROVED, PROVED_SHA)
        self.assertEqual(v["status"], "UNRESOLVED")
        self.assertIn("budget", v["reasons"][0])

    def test_beyond_the_envelope_within_the_budget_is_decided(self):
        """N = 64 on Z^2 with nearest neighbours (8321 reachable sites, beyond the envelope): within the budget,
        decided (gated)."""
        nn2 = [hop_json((0, 0), "-4", "0")] + [hop_json(z, "1", "0") for z in [(1, 0), (-1, 0), (0, 1), (0, -1)]]
        inp = {"d": 2, "hops": nn2, "t": "1/10", "degree": 64, "source": [0, 0], "target": [2, 1],
               "domain": {"type": "infinite"}, "digits": 30}
        pr, pi, r = hop.centre_and_radius(v_of(inp))
        enc = hop.enclosures(pr, pi, r, 30)
        c = {"format": "oscint-certificate/0.2", "kind": "hop-entry",
             "statement": {k: STATEMENTS["HOP-E"][k] for k in ("label", "name", "commitment")}, "inputs": inp,
             "claim": {k: {"lo": R.fmt(R.round_out(enc[k], 60)[0]), "hi": R.fmt(R.round_out(enc[k], 60)[1])}
                       for k in enc}, "assumptions": ["single-site-datum-zd", "sign-convention"], "producer": "t"}
        self.assertEqual(C._check(c, PROVED, PROVED_SHA)["reasons"], [GATE])

    def test_make_writes_a_claim_whose_exact_form_would_be_too_long(self):
        """Revision 1 refused here (the exact ends need about 5000 characters); revision 2, item 5: rounded outward
        to `digits` places, the claim is short, and it is accepted (gated)."""
        a, b = 10**96 + 7, 10**96 + 9
        hops = [hop_json((1,), f"1/{a}", f"1/{b}"), hop_json((-1,), f"1/{a}", f"-1/{b}")]
        inp = {"d": 1, "hops": hops, "t": "-3/7", "degree": 12, "source": [0], "target": [1],
               "domain": {"type": "infinite"}, "digits": 10}
        rc, out, err = cli(["make", "hop-entry", "--inputs", json.dumps(inp), "--statements", STATEMENTS_PATH])
        self.assertEqual(rc, 0, err)
        c = json.loads(out)
        self.assertLessEqual(max(len(x) for e in c["claim"].values() for x in e.values()), 14)
        self.assertEqual(C._check(c, PROVED, PROVED_SHA)["reasons"], [GATE])


# ---- revision 2 of section 8 (prp/contract-rev2-changes.md) ----

def herm(offsets, re, im, onsite=None):
    """Hermitian entries: re + i im at each offset z, re - i im at -z, and an on-site entry if given."""
    out = []
    for z in offsets:
        out += [hop_json(z, re, im), hop_json(tuple(-c for c in z), re, im[1:] if im.startswith("-")
                                              else "-" + im)]
    if onsite is not None:
        out.append(hop_json((0,) * len(offsets[0]), onsite, "0"))
    return out


def envelope_corners():
    """The corners of the conformance envelope: (d, hops, t, N, target, sites of R_N(0)). (0.4.1: moved here from
    test_item4_the_corners_are_decided_by_exact_arithmetic, unchanged, so that the hardening tests use them too.)"""
    P = 999983
    axis = lambda d: [tuple(1 if i == j else 0 for i in range(d)) for j in range(d)]  # noqa: E731
    one_d = [(k,) for k in (1, 2, 3, 4, 5, 6, 7, 31)]
    return [
        (1, herm(one_d, f"1000000/{P}", f"999999/{P}"), "-1000000/999999", 32, [3], 1921),
        (1, herm(one_d, "1000000", "-1000000"), "1000000", 32, [31], 1921),
        (2, herm(axis(2), f"1000000/{P}", f"-999999/{P}", onsite=f"-1000000/{P}"), "-1000000/999999", 31,
         [2, 1], 1985),
        (3, herm(axis(3), "1000000", "1000000", onsite="-1000000"), "1000000", 10, [1, 1, 0], 1561),
        (4, herm(axis(4), f"1000000/{P}", f"1/{P}", onsite=f"7/{P}"), "-999999/1000000", 6, [1, 1, 0, 0], 1289),
        (0, [hop_json((), "-1000000", "0")], "-1000000", 32, [], 1),
    ]


class Revision2(unittest.TestCase):
    def test_item1_the_kind_is_in_force_and_echoed(self):
        v = C._check(cert_for(inputs_1d()), STATEMENTS, SHA)
        self.assertEqual(v["kind"], "hop-entry")

    def test_item2_rule_5_before_the_gate(self):
        c = cert_for(inputs_1d())
        self.assertEqual(C._check(c, UNPROVED, UNPROVED_SHA)["reasons"],
                         ["statement HOP-E has no machine-checked proof in this statement list"])
        self.assertEqual(C._check(c, PROVED, PROVED_SHA)["reasons"], [GATE])

    def test_item4_the_envelope(self):
        """Item 4': at most 16 entries, N <= 32, D, the reduced time's numerator and denominator and every reduced
        coefficient numerator at most 10^6 in modulus (0.4.1: and at most 2000 sites in R_N(y), computed from the
        offsets by hop.reach; here R_N(0) has at most 2 * 8 * 32 + 1 = 513 sites)."""
        def v_for(n_entries=2, N=2, re="1/3", im="1/7", t="1/2"):
            hops = []
            for k in range(1, n_entries // 2 + 1):
                hops += [((k,), R.parse_rational(re), R.parse_rational(im)),
                         ((-k,), R.parse_rational(re), -R.parse_rational(im))]
            if n_entries % 2:
                hops.append(((0,), F(1), F(0)))
            return {"hops": hops, "t": R.parse_rational(t), "degree": N, "source": (0,)}
        P = 999983
        inside = [v_for(), v_for(n_entries=16), v_for(N=32), v_for(re=f"1/{P}", im=f"-5/{P}"), v_for(re="1000000"),
                  v_for(re="2000000/2"), v_for(im="-1000000/3"), v_for(t="1000000"), v_for(t="-1000000/999999"),
                  v_for(t="0"), v_for(re="1/720720", im="1/16")]
        outside = [v_for(n_entries=17), v_for(N=33), v_for(re=f"1/{P}", im="1/2"), v_for(re="1000001"),
                   v_for(im="-1000001/7"), v_for(t="1000001"), v_for(t="1/1000001"), v_for(t="-1000001/2")]
        for v in inside:
            self.assertTrue(hop.in_envelope(v), v)
        for v in outside:
            self.assertFalse(hop.in_envelope(v), v)

    def test_item4_no_approximate_path(self):
        for name in ("_fixed_point", "fixed_point_centre", "Computation", "choose_exact", "_TooCostly"):
            self.assertFalse(hasattr(hop, name), name)

    def test_item4_the_corners_are_decided_by_exact_arithmetic(self):
        corners = envelope_corners()
        for d, hops, t, N, target, sites in corners:
            inp = {"d": d, "hops": hops, "t": t, "degree": N, "source": [0] * d, "target": target,
                   "domain": {"type": "infinite"}, "digits": 100}
            v = v_of(inp)
            self.assertTrue(hop.in_envelope(v))
            reach = {(0,) * d}
            for _ in range(N):
                reach |= {tuple(a + b for a, b in zip(r, tuple(h["z"]))) for r in reach for h in hops}
            self.assertEqual(len(reach), sites)
            self.assertLessEqual(len(reach), hop.ENVELOPE_SITES)
            self.assertEqual(hop.reach([tuple(h["z"]) for h in hops], (0,) * d, N, hop.ENVELOPE_SITES), sites)
            t0 = time.time()
            c = cert_for(inp)
            self.assertEqual(C._check(c, PROVED, PROVED_SHA)["reasons"], [GATE], (d, N))
            self.assertLess(time.time() - t0, 30)
            self.assertLess(max(len(x) for e in c["claim"].values() for x in e.values()), 4000)

    def test_item4_beyond_the_envelope_the_budget_applies(self):
        """2D with 16 offsets of a 5 x 5 block, N = 32: R_N(0) has far more than 2000 sites, so the input is outside
        the envelope (0.4.1: decided from R_N(y) itself, before the recurrence), the budget applies, and the
        recurrence either finishes within it or stops at it (UNRESOLVED) instead of running for minutes."""
        offs = [(a, b) for a in range(-2, 3) for b in range(-2, 3) if (a, b) > (0, 0)][:8]
        hops = []
        for z in offs:
            hops += [hop_json(z, "1/3", "1/5"), hop_json(tuple(-c for c in z), "1/3", "-1/5")]
        inp = {"d": 2, "hops": hops, "t": "1/2", "degree": 32, "source": [0, 0], "target": [1, 1],
               "domain": {"type": "infinite"}, "digits": 10}
        self.assertFalse(hop.in_envelope(v_of(inp)))  # the textual conditions hold; the sites of R_N(y) do not
        self.assertEqual(hop.reach([tuple(h["z"]) for h in hops], (0, 0), 32, hop.ENVELOPE_SITES),
                         hop.ENVELOPE_SITES + 1)
        t0 = time.time()
        c = mutate(cert_for(dict(inp, degree=2)), ("inputs", "degree"), 32)
        v = C._check(c, PROVED, PROVED_SHA)
        self.assertLess(time.time() - t0, 60)
        self.assertIn(v["status"], ("UNRESOLVED",))
        self.assertTrue(v["reasons"] == [GATE] or "budget" in v["reasons"][0], v["reasons"])

    def test_item4_the_budget_stops_outside_and_never_inside(self):
        """With a small budget: an input beyond the envelope stops (UNRESOLVED) as soon as the work exceeds it; the
        same input counted as inside the envelope is computed in full."""
        nn2 = [((0, 0), F(-4), F(0))] + [(z, F(1), F(0)) for z in [(1, 0), (-1, 0), (0, 1), (0, -1)]]
        v = {"hops": nn2, "t": F(1, 3), "degree": 12, "source": (0, 0), "target": (1, 0)}
        with mock.patch.object(hop, "OUTSIDE_WORK", 1000):
            with self.assertRaises(C.R.Unresolved):
                hop.centre_and_radius(v, envelope=False)
            self.assertEqual(hop.centre_and_radius(v, envelope=True), hop.centre_and_radius(v))
        with mock.patch.object(hop, "OUTSIDE_BITS", 10):
            with self.assertRaises(C.R.Unresolved):
                hop.centre_and_radius(v, envelope=False)

    def test_item5_claims_in_the_envelope_fit_the_numeral_limit(self):
        """The largest magnitudes of the envelope: |t| = 10^6, coefficients 10^6, 16 entries, N = 32: the radius
        has about 410 digits, so a claim at 100 decimal places has at most about 512 characters."""
        Mp = 16 * 2 * F(10**6)
        r = (F(10**6) * Mp) ** 33 / factorial(33)
        self.assertLess(len(str(int(r))) + 1 + 1 + 100, 600)

    def test_item5_claims_are_rounded_outward_to_digits_places(self):
        rng = random.Random(6)
        for _ in range(30):
            d = rng.choice([0, 1, 2])
            hops = random_stencil(rng, d, 1)
            digits = rng.randint(1, 25)
            inp = {"d": d, "hops": [hop_json(z, R.fmt(re), R.fmt(im)) for z, re, im in hops],
                   "t": R.fmt(F(rng.randint(-9, 9), rng.randint(1, 5))), "degree": rng.randint(0, 4),
                   "source": [0] * d, "target": [rng.randint(-1, 1) for _ in range(d)],
                   "domain": {"type": "infinite"}, "digits": digits}
            v = v_of(inp)
            pr, pi, r = hop.centre_and_radius(v)
            enc = hop.enclosures(pr, pi, r, digits)
            claim = cert_for(inp)["claim"]
            for k, e in enc.items():
                lo, hi = (R.parse_rational(claim[k]["lo"]), R.parse_rational(claim[k]["hi"]))
                self.assertEqual((lo, hi), hop.round_outward(e, digits))
                for text in claim[k].values():
                    self.assertNotIn("/", text)
                    self.assertLessEqual(len(text.partition(".")[2]), digits)
                self.assertEqual(lo == hi, e[0] == e[1] and e[0] * 10**digits == int(e[0] * 10**digits), (k, e))

    def test_item5_zero_width_only_for_a_point(self):
        c = cert_for({"d": 1, "hops": [], "t": "5", "degree": 3, "source": [0], "target": [0],
                      "domain": {"type": "infinite"}, "digits": 4})
        self.assertEqual(c["claim"]["re"], {"lo": "1", "hi": "1"})
        self.assertEqual(c["claim"]["im"], {"lo": "0", "hi": "0"})
        c = cert_for({"d": 0, "hops": [hop_json((), "1/3", "0")], "t": "0", "degree": 2, "source": [], "target": [],
                      "domain": {"type": "infinite"}, "digits": 3})
        self.assertEqual(c["claim"]["re"], {"lo": "1", "hi": "1"})  # t = 0: P = 1, r = 0
        c = cert_for(inputs_1d(digits=3))
        self.assertTrue(all(c["claim"][k]["lo"] != c["claim"][k]["hi"] for k in c["claim"]))

    def test_item5_decimal_numerals(self):
        for q, dg, text in [(F(0), 3, "0"), (F(-1, 1000), 3, "-0.001"), (F(5, 2), 4, "2.5"), (F(-7), 2, "-7"),
                            (F(123456, 1000), 3, "123.456"), (F(1, 10), 1, "0.1")]:
            self.assertEqual(hop.decimal_numeral(q, dg), text)
            self.assertEqual(R.parse_rational(text), q)
        with self.assertRaises(ValueError):
            hop.decimal_numeral(F(1, 3), 5)

    def test_item6_re_and_im_claims_that_cut_are_unresolved(self):
        c = cert_for(inputs_1d(t="1/2", N=1, target=(1,), digits=8))
        pr, pi, r = hop.centre_and_radius(v_of(c["inputs"]))
        for k, centre in (("re", pr), ("im", pi)):
            m = copy.deepcopy(c)
            m["claim"][k] = {"lo": R.fmt(centre - r / 2), "hi": R.fmt(centre + r / 2)}  # inside, narrower
            v = C._check(m, PROVED, PROVED_SHA)
            self.assertEqual(v["status"], "UNRESOLVED", k)
            self.assertIn(f"claimed {k} enclosure neither contains", v["reasons"][0])
            m["claim"][k] = {"lo": R.fmt(centre - r), "hi": R.fmt(centre + r)}         # exactly the enclosure
            self.assertEqual(C._check(m, PROVED, PROVED_SHA)["reasons"], [GATE], k)

    def test_item8_any_common_denominator_gives_the_same_centre(self):
        v = {"hops": A1, "t": F(-3, 4), "degree": 4, "source": (0,), "target": (0,)}
        want = hop.centre_and_radius(v)
        real = hop.common_denominator
        for factor in (2, 7, 10**20):
            with mock.patch.object(hop, "common_denominator", lambda hops, f=factor: real(hops) * f):
                self.assertEqual(hop.centre_and_radius(v), want)
        self.assertEqual(real([((1,), F(1, 6), F(1, 4))]), 12)  # the lcm of the reduced denominators



# ---- hardening HARDEN (0.4.1): incremental powers, the formal reach before allocation, the envelope's boundary ----

def old_gmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def old_gpow(p, k):
    r = (1, 0)
    for _ in range(k):
        r = old_gmul(r, p)
    return r


def old_taylor_numerator(c, D, a, b, y, x, N):
    """The formula of 0.4.0, kept here as the oracle of item 1: A_k(x) = (b D k) A_{k-1}(x) + gpow(i a, k) W_k(x),
    the power formed from scratch at every step, W_k pushed on its support by plain Gaussian products; no budget."""
    y, x = tuple(y), tuple(x)
    W = {y: (1, 0)}
    A = (1, 0) if x == y else (0, 0)
    for k in range(1, N + 1):
        nxt = {}
        for s, w in W.items():
            for z, cz in c:
                t = tuple(p + q for p, q in zip(s, z))
                pr = old_gmul(cz, w)
                q0 = nxt.get(t, (0, 0))
                nxt[t] = (q0[0] + pr[0], q0[1] + pr[1])
        W = {s: w for s, w in nxt.items() if w != (0, 0)}
        p = old_gmul(old_gpow((0, a), k), W.get(x, (0, 0)))
        f = b * D * k
        A = (f * A[0] + p[0], f * A[1] + p[1])
    return A


def numerator_args(v):
    """(c, D, a, b, y, x, N) of hop.taylor_numerator for validated values v."""
    D = hop.common_denominator(v["hops"])
    return (hop.numerators(v["hops"], D), D, v["t"].numerator, v["t"].denominator, tuple(v["source"]),
            tuple(v["target"]), v["degree"])


def naive_reach(offsets, y, N):
    """R_N(y) from the definition (hopReach): R_0 = {y}, R_{k+1} = R_k | (R_k + S), every offset of S."""
    r = {tuple(y)}
    for _ in range(N):
        r = r | {tuple(a + b for a, b in zip(s, z)) for s in r for z in offsets}
    return r


def golden_inputs():
    """Every fixed hop-entry input of these tests, of the differential corpus and of python/README.md."""
    hp = lambda z, re, im="0": {"z": z, "re": re, "im": im}  # noqa: E731
    base = {"domain": {"type": "infinite"}, "digits": 10}
    out = [dict(base, d=0, hops=[hop_json((), "2", "0")], t="1/2", degree=3, source=[], target=[]),
           dict(base, d=2, hops=[], t="7/3", degree=5, source=[0, 0], target=[0, 0]),
           dict(base, d=2, hops=[hop_json((0, 0), "-4", "0")] + [hop_json(z, "1", "0") for z in
                                                               [(1, 0), (-1, 0), (0, 1), (0, -1)]],
                t="1/3", degree=2, source=[0, 0], target=[1, 0]),
           inputs_1d(t="-3/4", N=12, target=(1,), digits=20)]                    # python/README.md
    for t in ("-3/4", "1/2", "0"):
        for N in (0, 1, 2):
            for x in ((1,), (0,)):
                out.append(inputs_1d(t=t, N=N, target=x))
    out += [  # the five hop-entry inputs of tests/differential.py
        {"d": 1, "hops": [hp([1], "1/2", "1/3"), hp([-1], "1/2", "-1/3"), hp([0], "-2/5")], "t": "-3/4",
         "degree": 6, "source": [2], "target": [3], "domain": {"type": "infinite"}, "digits": 20},
        {"d": 0, "hops": [hp([], "3/4")], "t": "5/2", "degree": 4, "source": [], "target": [],
         "domain": {"type": "infinite"}, "digits": 12},
        {"d": 2, "hops": [], "t": "7", "degree": 3, "source": [0, 0], "target": [0, 0],
         "domain": {"type": "infinite"}, "digits": 10},
        {"d": 2, "hops": [hp([1, 0], "1/2"), hp([-1, 0], "1/2"), hp([0, 1], "1/2"), hp([0, -1], "1/2"),
                          hp([1, 1], "7/40"), hp([-1, -1], "7/40")], "t": "3/2", "degree": 10,
         "source": [0, 0], "target": [1, -1], "domain": {"type": "infinite"}, "digits": 30},
        {"d": 1, "hops": [hp([1], "0", "1"), hp([-1], "0", "-1")], "t": "0", "degree": 2, "source": [0],
         "target": [0], "domain": {"type": "infinite"}, "digits": 5}]
    for d, hops, t, N, target, _ in envelope_corners():
        out.append(dict(base, d=d, hops=hops, t=t, degree=N, source=[0] * d, target=target))
    nn2 = [hop_json((0, 0), "-4", "0")] + [hop_json(z, "1", "0") for z in [(1, 0), (-1, 0), (0, 1), (0, -1)]]
    out.append(dict(base, d=2, hops=nn2, t="1/10", degree=64, source=[0, 0], target=[2, 1]))
    return out


class IncrementalPower(unittest.TestCase):
    """Item 1: (i a)^k is formed as p_0 = 1, p_k = (i a) p_{k-1}: exactly the same Gaussian integers as gpow."""

    def test_the_goldens_against_the_old_formula(self):
        n = 0
        for inp in golden_inputs():
            v = v_of(inp)
            args = numerator_args(v)
            self.assertEqual(hop.taylor_numerator(*args, envelope=hop.in_envelope(v)), old_taylor_numerator(*args),
                             inp)
            n += 1
        self.assertGreater(n, 30)
        for args in [(ONE_WAY, F(5, 7), 3, (0,), (3,)), (A1, F(-3, 4), 4, (0,), (0,))]:
            v = {"hops": args[0], "t": args[1], "degree": args[2], "source": args[3], "target": args[4]}
            self.assertEqual(hop.taylor_numerator(*numerator_args(v)), old_taylor_numerator(*numerator_args(v)))

    def test_random_small_inputs_against_the_old_formula(self):
        rng = random.Random(20261130)
        signs = {-1: 0, 0: 0, 1: 0}
        for i in range(90):
            d = rng.choice([0, 1, 1, 2])
            hops = random_stencil(rng, d, rng.choice([1, 2]))
            N = rng.choice([0, 1, 2, 5, 13, 64]) if d < 2 else rng.choice([0, 1, 3, 9, 16])
            a = [-1, 0, 1][i % 3] * rng.randint(1, 10**6)
            t = F(a, rng.randint(1, 10**6))
            y = tuple(rng.randint(-10**6, 10**6) for _ in range(d))
            x = tuple(c + rng.randint(-3, 3) for c in y)
            v = {"hops": hops, "t": t, "degree": N, "source": y, "target": x}
            args = numerator_args(v)
            signs[(args[2] > 0) - (args[2] < 0)] += 1
            self.assertEqual(hop.taylor_numerator(*args), old_taylor_numerator(*args), v)
        self.assertTrue(all(n >= 25 for n in signs.values()), signs)          # a < 0, a = 0 and a > 0
        for t in (F(-7, 3), F(0), F(10**6, 999999)):                            # k up to 64 on every target
            for x in [(0,), (1,), (31,), (63,), (64,), (-64,), (65,)]:
                v = {"hops": A1, "t": t, "degree": 64, "source": (0,), "target": x}
                self.assertEqual(hop.taylor_numerator(*numerator_args(v)),
                                 old_taylor_numerator(*numerator_args(v)), (t, x))

    def test_one_multiplication_by_i_a_per_step(self):
        """0.4.0 formed (i a)^k by k products at every step (N (N + 1) / 2 in all); 0.4.1 by one."""
        args = numerator_args(v_of(inputs_1d(t="-3/4", N=64)))
        with mock.patch.object(hop, "gmul", wraps=hop.gmul) as g:
            A = hop.taylor_numerator(*args)
        self.assertEqual(A, old_taylor_numerator(*args))
        self.assertEqual(g.call_count, 2 * 64)  # p_k = (i a) p_{k-1} and p_k W_k(x), once per step each


class Reach(unittest.TestCase):
    """Item 2: hop.reach(offsets, y, N, cap) is min(|R_N(y)|, cap + 1), by a frontier search that stops as soon as
    the set exceeds cap."""

    def test_against_the_definition(self):
        rng = random.Random(1130)
        for _ in range(260):
            d = rng.randint(0, 4)
            big = rng.choice([1, 3, 1000])
            offsets = [tuple(rng.randint(-big, big) for _ in range(d)) for _ in range(rng.randint(0, 5))]
            if rng.random() < 0.5:
                offsets += [tuple(-c for c in z) for z in offsets]               # symmetric, as in a certificate
            if rng.random() < 0.2 and offsets:
                offsets.append(offsets[0])                                       # a repeated offset adds nothing
            if rng.random() < 0.2:
                offsets.append((0,) * d)                                         # z = 0
            y = tuple(rng.choice([0, rng.randint(-10**6, 10**6), 10**6, -10**6]) for _ in range(d))
            N = rng.randint(0, 5 if d >= 3 else 12)
            n = len(naive_reach(offsets, y, N))
            for cap in {0, 1, n - 1, n, n + 1, rng.randint(0, 2 * n + 2), 2000}:
                if cap >= 0:
                    self.assertEqual(hop.reach(offsets, y, N, cap), min(n, cap + 1), (offsets, y, N, cap))

    def test_degenerate_stencils(self):
        for N in (0, 1, 32, 256):
            self.assertEqual(hop.reach([()], (), N, 2000), 1)                   # d = 0: R_N = {y}
            self.assertEqual(hop.reach([], (), N, 2000), 1)
            self.assertEqual(hop.reach([], (5, -7), N, 2000), 1)                 # S empty
            self.assertEqual(hop.reach([(0, 0, 0)], (1, 2, 3), N, 2000), 1)      # S = {0}
            self.assertEqual(hop.reach([()], (), N, 0), 1)                      # cap 0: 1 = cap + 1
        self.assertEqual(hop.reach([(1,), (-1,)], (0,), 0, 5), 1)               # N = 0
        self.assertEqual(hop.reach([(1,), (-1,)], (0,), 32, 64), 65)
        self.assertEqual(hop.reach([(1,), (-1,)], (0,), 32, 65), 65)
        self.assertEqual(hop.reach([(1,), (-1,)], (0,), 32, 66), 65)

    def test_the_cost_is_bounded_by_the_cap(self):
        """A dense 4D stencil (64 of the nonzero offsets of {-1, 0, 1}^4) at N = 256: R_N(y) fills most of a box of
        side 513, far beyond either cap; the search stops after cap + 1 sites, so its time follows the cap, not N or
        |R_N|."""
        cube = [z for z in itertools.product((-1, 0, 1), repeat=4) if z != (0, 0, 0, 0)][:64]
        self.assertEqual(len(cube), 64)
        # generous wall-clock limits (a slow CI runner): without the cap the search would visit about 513^4 sites
        for cap, limit in ((2000, 10.0), (20000, 30.0)):
            t0 = time.time()
            self.assertEqual(hop.reach(cube, (10**6, -10**6, 0, 7), 256, cap), cap + 1)
            self.assertLess(time.time() - t0, limit, cap)
        t0 = time.time()
        self.assertEqual(hop.reach([(0, 0, 0, 0)], (0, 0, 0, 0), 256, 10**9), 1)  # stops when nothing is new
        self.assertEqual(hop.reach([(1,), (-1,)], (0,), 256, 10**9), 513)
        self.assertLess(time.time() - t0, 5.0)

    def test_every_key_of_the_recurrence_is_in_R_N(self):
        """The facts the envelope relies on: every site the recurrence writes (s + z, s in supp W_k) is in R_N(y), so
        |R_N(y)| bounds every dictionary of the recurrence."""
        rng = random.Random(77)
        for _ in range(40):
            d = rng.choice([1, 2])
            hops = random_stencil(rng, d, 2)
            N = rng.randint(0, 6)
            y = tuple(rng.randint(-3, 3) for _ in range(d))
            v = {"hops": hops, "t": F(rng.randint(-5, 5), 3), "degree": N, "source": y, "target": y}
            keys = []
            real = hop._shift
            with mock.patch.object(hop, "_shift", lambda s, z: keys.append(real(s, z)) or keys[-1]):
                hop.centre_and_radius(v)
            R_N = naive_reach([z for z, _, _ in hops], y, N)
            self.assertLessEqual(set(keys), R_N)


def hop_inputs(d, hops, t="1/2", N=32, target=None):
    return {"d": d, "hops": hops, "t": t, "degree": N, "source": [0] * d,
            "target": list(target) if target is not None else [0] * d, "domain": {"type": "infinite"},
            "digits": 10}


def herm_1d(live, zero, re="1/2", im="1/3"):
    """Hermitian entries re +- i im at +-k for k in `live`, and coefficient 0 at +-k for k in `zero`."""
    return herm([(k,) for k in live], re, im) + herm([(k,) for k in zero], "0", "0")


NO_BUDGET = dict(OUTSIDE_WORK=0, OUTSIDE_BITS=0, OUTSIDE_SITE_WORK=0)  # every budget of the checker at 0


class EnvelopeBoundary(unittest.TestCase):
    """Item 3: the boundary of item 4' in each of its conditions. A certificate's offsets are symmetric (S = -S), so
    R_N(y) is symmetric about y and |R_N(y)| is odd: 1999 and 2001 are the certificate cases next to 2000, and
    exactly 2000 is tested on one-way offsets (hop.reach and hop.in_envelope do not need a Hermitian list)."""

    def zero_budgets(self):
        with contextlib.ExitStack() as stack:  # if one patch fails, the ones already applied are undone
            for name, value in NO_BUDGET.items():
                stack.enter_context(mock.patch.object(hop, name, value))
            return stack.pop_all()

    def assert_inside(self, inp):
        v = v_of(inp)
        self.assertTrue(hop.in_envelope(v), inp)
        c = cert_for(inp)
        with self.zero_budgets():                       # inside, no budget applies: decided (the gate)
            self.assertEqual(C._check(c, PROVED, PROVED_SHA)["reasons"], [GATE], inp)
            self.assertEqual(cert_for(inp), c)

    def assert_outside(self, inp):
        v = v_of(inp)
        self.assertFalse(hop.in_envelope(v), inp)
        c = cert_for(inp)                               # within the real budget: decided (the gate)
        self.assertEqual(C._check(c, PROVED, PROVED_SHA)["reasons"], [GATE], inp)
        with self.zero_budgets():                       # outside, the budget applies: UNRESOLVED, never REJECTED
            v2 = C._check(c, PROVED, PROVED_SHA)
            self.assertEqual(v2["status"], "UNRESOLVED", inp)
            self.assertIn("budget", v2["reasons"][0])
            with self.assertRaises(R.Unresolved):
                hop.centre_and_radius(v)

    def test_2001_sites_with_a_small_live_support_is_outside(self):
        """Live hops +-1, coefficient 0 at +-50: R_32(0) = {n + 50 m : |n| + |m| <= 32} has 2001 sites while every
        W_k lives on [-32, 32]. 0.4.0 counted the live support and called this input inside the envelope."""
        inp = hop_inputs(1, herm_1d([1], [50]), N=32, target=[3])
        self.assertEqual(len(naive_reach([(1,), (-1,), (50,), (-50,)], (0,), 32)), 2001)
        self.assertEqual(len(naive_reach([(1,), (-1,)], (0,), 32)), 65)
        self.assertEqual(hop.reach([(z,) for z in (1, -1, 50, -50)], (0,), 32, hop.ENVELOPE_SITES), 2001)
        self.assertEqual(sorted(h["z"][0] for h in inp["hops"]), [-50, -1, 1, 50])
        self.assert_outside(inp)
        without = hop_inputs(1, herm_1d([1], []), N=32, target=[3])          # the zero entries change no value
        self.assertEqual(hop.centre_and_radius(v_of(inp))[:2], hop.centre_and_radius(v_of(without))[:2])

    def test_1999_sites_is_inside(self):
        """Live hops +-1, coefficient 0 at +-2 and +-36: |R_32(0)| = 1999."""
        inp = hop_inputs(1, herm_1d([1], [2, 36]), N=32, target=[-5])
        self.assertEqual(len(naive_reach([(1,), (-1,), (2,), (-2,), (36,), (-36,)], (0,), 32)), 1999)
        self.assert_inside(inp)

    def test_exactly_2000_and_2001_sites_on_one_way_offsets(self):
        for offs, sites, inside in (((1, 5, 88), 2000, True), ((1, 6, 83), 2001, False)):
            self.assertEqual(len(naive_reach([(z,) for z in offs], (0,), 32)), sites)
            hops = [((z,), F(1, 2), F(1, 3)) for z in offs[:1]] + [((z,), F(0), F(0)) for z in offs[1:]]
            v = {"hops": hops, "t": F(1, 2), "degree": 32, "source": (0,), "target": (3,)}
            self.assertEqual(hop.in_envelope(v), inside, offs)
            want = hop.centre_and_radius(v, envelope=True)
            with self.zero_budgets():
                if inside:
                    self.assertEqual(hop.centre_and_radius(v), want)
                else:
                    with self.assertRaises(R.Unresolved):
                        hop.centre_and_radius(v)

    def test_degree_32_and_33(self):
        self.assert_inside(hop_inputs(1, herm_1d([1], []), N=32, target=[5]))
        self.assert_outside(hop_inputs(1, herm_1d([1], []), N=33, target=[5]))

    def test_16_and_17_entries(self):
        sixteen = herm_1d(range(1, 9), [])
        self.assertEqual(len(sixteen), 16)
        self.assert_inside(hop_inputs(1, sixteen, N=4, target=[3]))
        self.assert_outside(hop_inputs(1, sixteen + [hop_json((0,), "0", "0")], N=4, target=[3]))

    def test_magnitudes_10_6_and_10_6_plus_1(self):
        m, m1 = 10**6, 10**6 + 1
        for inside, outside in [
                (herm_1d([1], [], re=f"1/{m}", im="0"), herm_1d([1], [], re=f"1/{m1}", im="0")),        # D
                (herm_1d([1], [], re=f"{m}", im="0"), herm_1d([1], [], re=f"{m1}", im="0")),            # re
                (herm_1d([1], [], re="0", im=f"-{m}/7"), herm_1d([1], [], re="0", im=f"-{m1}/7")),      # im
                (herm_1d([1], [], re=f"{2 * m}/2", im="0"), herm_1d([1], [], re=f"{2 * m1}/2", im="0"))]:  # reduced
            self.assert_inside(hop_inputs(1, inside, N=3, target=[1]))
            self.assert_outside(hop_inputs(1, outside, N=3, target=[1]))
        for t_in, t_out in ((f"{m}", f"{m1}"), (f"-{m}", f"-{m1}"), (f"1/{m}", f"1/{m1}"), (f"-7/{m}", f"7/{m1}")):
            self.assert_inside(hop_inputs(1, herm_1d([1], []), t=t_in, N=3, target=[1]))
            self.assert_outside(hop_inputs(1, herm_1d([1], []), t=t_out, N=3, target=[1]))

    def test_d0_empty_stencil_and_the_zero_offset(self):
        for N, inside in ((32, True), (33, False), (256, False)):
            for inp in (hop_inputs(0, [hop_json((), "-3", "0")], N=N), hop_inputs(0, [], N=N),
                        hop_inputs(2, [], N=N, target=[0, 0]), hop_inputs(1, [hop_json((0,), "5/7", "0")], N=N)):
                v = v_of(inp)
                self.assertEqual(hop.reach([z for z, _, _ in v["hops"]], v["source"], N, hop.ENVELOPE_SITES), 1)
                (self.assert_inside if inside else self.assert_outside)(inp)

    def test_in_the_envelope_no_budget_applies(self):
        """Every corner of the envelope (and every golden input inside it) is decided with every budget at 0."""
        n = 0
        with self.zero_budgets():
            for inp in golden_inputs():
                v = v_of(inp)
                if hop.in_envelope(v):
                    self.assertEqual(C._check(cert_for(inp), PROVED, PROVED_SHA)["reasons"], [GATE], inp)
                    n += 1
        self.assertGreater(n, 30)

    def test_an_envelope_input_never_reaches_more_than_2000_sites(self):
        """In the envelope (envelope=True) the recurrence applies no budget; a support above 2000 sites there would
        contradict supp W_k inside R_N(y), and is reported as an internal failure, never as a budget."""
        nn2 = [((0, 0), F(-4), F(0))] + [(z, F(1), F(0)) for z in [(1, 0), (-1, 0), (0, 1), (0, -1)]]
        v = {"hops": nn2, "t": F(1, 3), "degree": 40, "source": (0, 0), "target": (1, 0)}  # |R_40| = 3281
        self.assertFalse(hop.in_envelope(v))
        with self.assertRaises(R.Unresolved) as e:
            hop.taylor_numerator(*numerator_args(v), envelope=True)
        self.assertIn("internal failure", str(e.exception))
        self.assertNotIn("budget", str(e.exception))
        self.assertEqual(hop.taylor_numerator(*numerator_args(v), envelope=False), old_taylor_numerator(
            *numerator_args(v)))


class OutsideAdmission(unittest.TestCase):
    """Item 2b: outside the envelope, the site-work product above OUTSIDE_SITE_WORK is UNRESOLVED before any step of
    the recurrence (no dictionary of it is built). 0.4.1: |R_N(y)| * max(1, |S|) * max(1, N); the ADOPT-R22 proposal:
    rho_{floor(N/2)} * max(1, |S|) * max(1, N), rho the live reach from the target (tests/test_hop_cone.py)."""

    def test_the_budget_constant(self):
        self.assertEqual(hop.OUTSIDE_SITE_WORK, 5 * hop.OUTSIDE_WORK)
        self.assertGreaterEqual(hop.OUTSIDE_SITE_WORK, hop.ENVELOPE_SITES * hop.ENVELOPE_ENTRIES * hop.ENVELOPE_DEGREE)

    def test_exactly_at_the_budget(self):
        """1D, live +-1, coefficient 0 at +-50, N = 33 (outside by N): |R_33(0)| = 2101, |S| = 4. 0.4.1 refused it
        below 2101 * 4 * 33; the proposal counts the live reach of depth floor(33/2) = 16 from the target, 33 sites:
        decided at 33 * 4 * 33 = 4356 (and at 0.4.1's last refused budget), UNRESOLVED at 4355."""
        inp = hop_inputs(1, herm_1d([1], [50]), N=33, target=[2])
        v = v_of(inp)
        self.assertEqual(len(naive_reach([z for z, _, _ in v["hops"]], (0,), 33)), 2101)
        self.assertEqual(len(naive_reach([(1,), (-1,)], (2,), 16)), 33)
        work = 33 * 4 * 33
        c = cert_for(inp)
        for budget, decided in ((2101 * 4 * 33 - 1, True), (work, True), (work - 1, False)):
            with mock.patch.object(hop, "OUTSIDE_SITE_WORK", budget), \
                    mock.patch.object(hop, "taylor_numerator_cone", wraps=hop.taylor_numerator_cone) as tn:
                verdict = C._check(c, PROVED, PROVED_SHA)
            if decided:
                self.assertEqual((verdict["reasons"], tn.call_count), ([GATE], 1))
            else:
                self.assertEqual((verdict["status"], tn.call_count), ("UNRESOLVED", 0))
                self.assertIn(f"site-work budget of {budget}", verdict["reasons"][0])
                self.assertIn("more than 32 sites in R*_16(x)", verdict["reasons"][0])
                self.assertLessEqual(len(verdict["reasons"][0]), 511)  # not cut (contract 0.2, section 5)

    def test_a_dense_4d_stencil_at_large_N_is_unresolved_at_once(self):
        cube = [z for z in itertools.product((-1, 0, 1), repeat=4) if z > (0, 0, 0, 0)][:32]
        hops = herm(cube, "1/3", "1/5")
        self.assertEqual(len(hops), 64)
        inp = hop_inputs(4, hops, t="1/2", N=256, target=[1, 0, 0, 0])
        c = mutate(cert_for(dict(inp, degree=1)), ("inputs", "degree"), 256)
        bad = mutate(c, ("claim", "probability"), {"lo": "2", "hi": "3"})  # a false claim: still not REJECTED
        for cert in (c, bad):
            with mock.patch.object(hop, "taylor_numerator", wraps=hop.taylor_numerator) as tn, \
                    mock.patch.object(hop, "taylor_numerator_cone", wraps=hop.taylor_numerator_cone) as tc:
                t0 = time.time()
                v = C._check(cert, PROVED, PROVED_SHA)
                elapsed = time.time() - t0
            self.assertEqual((v["status"], tn.call_count, tc.call_count), ("UNRESOLVED", 0, 0))
            self.assertIn("site-work budget", v["reasons"][0])
            self.assertLess(elapsed, 3.0)
        t0 = time.time()
        rc, out, err = cli(["make", "hop-entry", "--inputs", json.dumps(inp), "--statements", STATEMENTS_PATH])
        self.assertEqual((rc, out), (3, ""))
        self.assertIn("site-work budget", err)
        self.assertLess(time.time() - t0, 3.0)

    def test_the_budget_applies_only_outside(self):
        inp = hop_inputs(1, herm_1d(range(1, 9), []), N=32, target=[3])   # 16 entries, N = 32, 513 sites: inside
        with mock.patch.object(hop, "OUTSIDE_SITE_WORK", 0):
            self.assertEqual(C._check(cert_for(inp), PROVED, PROVED_SHA)["reasons"], [GATE])
            v = v_of(inp)
            with self.assertRaises(R.Unresolved):
                hop.centre_and_radius(v, envelope=False)


if __name__ == "__main__":
    unittest.main()
