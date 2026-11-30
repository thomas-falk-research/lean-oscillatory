# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of the target-cone recurrence and its admission (ADOPT-R22 proposal; outside the conformance envelope only):
`hop.cone_distances`, `hop.admit_cone`, `hop.taylor_numerator_cone` and their use in `hop.centre_and_radius`.

Every value comparison is exact and three-way: the cone recurrence, the checker's direct recurrence (its budgets set
out of reach) and a naive reference written here (plain Gaussian products on dictionaries, no zero dropping, powers of
i a formed from scratch). The 22 inputs that checker 0.4.1 left UNRESOLVED are rebuilt from the generator of the
HARDEN sweep (the list's SHA-256 is checked) and compared with digests of the centres computed by checker 0.4.0.
No floating point; every check is a unittest assertion (the same under `python3 -O`).

Run from the python/ directory:  python3 -m unittest -v tests.test_hop_cone
"""
import hashlib
import itertools
import json
import random
import time
import unittest
from fractions import Fraction as F
from unittest import mock

from oscint_cert import hop
from oscint_cert import rational as R


def gmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def naive(c, D, a, b, y, x, N):
    """A_N(x) from the definitions: W_k(t) = sum_z c(z) W_{k-1}(t - z) on dictionaries (zeros kept), A_k = (b D k)
    A_{k-1} + (i a)^k W_k(x), the power formed from scratch."""
    W = {tuple(y): (1, 0)}
    A = (1, 0) if tuple(x) == tuple(y) else (0, 0)
    for k in range(1, N + 1):
        nxt = {}
        for s, w in W.items():
            for z, cz in c:
                t = tuple(p + q for p, q in zip(s, z))
                pr = gmul(cz, w)
                q0 = nxt.get(t, (0, 0))
                nxt[t] = (q0[0] + pr[0], q0[1] + pr[1])
        W = nxt
        pw = (1, 0)
        for _ in range(k):
            pw = gmul(pw, (0, a))
        p = gmul(pw, W.get(tuple(x), (0, 0)))
        A = (b * D * k * A[0] + p[0], b * D * k * A[1] + p[1])
    return A


def naive_live_reach(c, y, j):
    """R*_j(y): hopReach of the offsets with c(z) != 0, from the definition."""
    S = [tuple(z) for z, cz in c if cz != (0, 0)]
    r = {tuple(y)}
    for _ in range(j):
        r = r | {tuple(a + b for a, b in zip(s, z)) for s in r for z in S}
    return r


def no_budgets():
    return mock.patch.multiple(hop, OUTSIDE_WORK=10**30, OUTSIDE_BITS=10**30, OUTSIDE_SITE_WORK=10**30)


def cone_value(c, D, a, b, y, x, N):
    with no_budgets():
        return hop.taylor_numerator_cone(c, D, a, b, y, x, N, hop.admit_cone(c, x, N))


def direct_value(c, D, a, b, y, x, N):
    with no_budgets():
        return hop.taylor_numerator(c, D, a, b, y, x, N, envelope=False)


def random_case(rng):
    """(c, D, a, b, y, x, N): d in 0..4; Hermitian or not; coefficient-0 entries, repeated offsets, z = 0, large
    offsets; a target in R_N(y) most of the time, otherwise near or far (unreachable)."""
    d = rng.choice([0, 1, 1, 2, 2, 3, 4])
    c = []
    for _ in range(rng.randint(0, 5)):
        z = tuple(rng.choice([-3, -2, -1, 0, 1, 2, 3, rng.randint(-1000, 1000)]) for _ in range(d))
        cz = (0, 0) if rng.random() < 0.15 else (rng.randint(-9, 9), rng.randint(-9, 9))
        if rng.random() < 0.05:
            cz = (rng.randint(-10**30, 10**30), rng.randint(-10**30, 10**30))
        c.append((z, cz))
        if rng.random() < 0.6:
            c.append((tuple(-e for e in z), (cz[0], -cz[1])))
    N = rng.randint(0, 24 if d <= 1 else (12 if d <= 2 else 7))
    y = tuple(rng.randint(-5, 5) for _ in range(d))
    u = rng.random()
    if u < 0.6 and c:
        x = y
        for _ in range(rng.randint(0, N)):
            x = tuple(p + q for p, q in zip(x, rng.choice(c)[0]))
    elif u < 0.9:
        x = tuple(e + rng.randint(-(N + 3), N + 3) for e in y)
    else:
        x = tuple(e + rng.randint(-2000, 2000) for e in y)
    D = rng.choice([1, 2, 15, 10**6 + 3])
    a, b = rng.choice([-1, 0, 1]) * rng.randint(1, 10**6), rng.randint(1, 10**6)
    return c, D, a, b, y, x, N


class SameNumbers(unittest.TestCase):
    """The cone recurrence gives the Gaussian integer of the direct recurrence and of the naive reference."""

    def test_random_stencils(self):
        rng = random.Random(2211)
        kinds = {"nontrivial": 0, "hermitian": 0, "not_hermitian": 0}
        for _ in range(900):
            args = random_case(rng)
            want = naive(*args)
            self.assertEqual(direct_value(*args), want, args)
            self.assertEqual(cone_value(*args), want, args)
            kinds["hermitian" if hop.stencil_is_hermitian(args[0]) else "not_hermitian"] += 1
            kinds["nontrivial"] += want not in ((0, 0), (1, 0))
        self.assertTrue(all(n >= 150 for n in kinds.values()), kinds)

    def test_every_N_and_target_on_a_complex_stencil(self):
        c = [((1,), (5, 3)), ((-1,), (5, -3)), ((0,), (-15, 0)), ((2,), (0, 0)), ((-2,), (0, 0))]
        for N in range(0, 41):
            for x in [(0,), (1,), (-1,), (N // 2,), (N,), (-N,), (N + 1,), (N - 1,), (7,)]:
                args = (c, 15, -3, 4, (0,), x, N)
                self.assertEqual(cone_value(*args), naive(*args), (N, x))

    def test_one_way_and_unreachable(self):
        """No Hermitian condition is needed (one-way stencil), and an unreachable target gives delta_y(x) times the
        product of (b D k): the cone empties at the first pruned step."""
        c = [((1, 0), (2, 1)), ((0, 1), (1, -3))]
        for N in range(0, 13):
            for x in [(0, 0), (N, 0), (1, N - 1), (-1, 0), (N + 1, 0)]:
                args = (c, 1, 1, 1, (0, 0), x, N)
                self.assertEqual(cone_value(*args), naive(*args), (N, x))


class Sizes(unittest.TestCase):
    """The bounds the admission relies on: the search holds rho_{floor(N/2)} = |R*_{floor(N/2)}| sites, every W_k
    the recurrence holds has at most that many keys, and the site-hop products are at most N rho |S*|."""

    def test_search_is_the_live_reach_from_the_target(self):
        rng = random.Random(77)
        for _ in range(120):
            c, D, a, b, y, x, N = random_case(rng)
            dist = hop.cone_distances(c, x, N // 2, 10**9)
            want = naive_live_reach([(tuple(-e for e in z), cz) for z, cz in c], x, N // 2)
            self.assertEqual(set(dist), want)
            for t, j in dist.items():
                self.assertEqual(j, min(i for i in range(N // 2 + 1)
                                        if t in naive_live_reach([(tuple(-e for e in z), cz) for z, cz in c], x, i)))
            self.assertEqual(len(dist), len(naive_live_reach(c, y, N // 2)))   # the same size from y
            self.assertIsNone(hop.cone_distances(c, x, N // 2, len(dist) - 1))
            self.assertEqual(hop.cone_distances(c, x, N // 2, len(dist)), dist)

    def test_dictionaries_and_products_within_rho(self):
        rng = random.Random(78)
        for _ in range(150):
            c, D, a, b, y, x, N = random_case(rng)
            dist = hop.cone_distances(c, x, N // 2, 10**9)
            rho = len(dist)
            live = len([1 for _, cz in c if cz != (0, 0)])
            events = []
            real_shift, real_gmul = hop._shift, hop.gmul
            with no_budgets(), mock.patch.object(hop, "_shift", lambda s, z: events.append("s") or real_shift(s, z)), \
                    mock.patch.object(hop, "gmul", lambda p, q: events.append("g") or real_gmul(p, q)):
                hop.taylor_numerator_cone(c, D, a, b, y, x, N, dist)
            steps = "".join(events).split("gg")[:-1] if N else []
            self.assertEqual(len(steps), N)
            for k, st in enumerate(steps, 1):              # len(W_{k-1}) * live site additions at step k
                if live:
                    self.assertEqual(len(st) % live, 0)
                    self.assertLessEqual(len(st) // live, rho, (k, N))
            self.assertLessEqual(events.count("s"), N * rho * live)


class Admission(unittest.TestCase):

    def test_admits_every_input_the_0_4_1_rule_admits(self):
        """rho_{floor(N/2)} <= |R*_N(y)| <= |R_N(y)|: whenever 0.4.1's admit_outside admits, admit_cone admits."""
        rng = random.Random(79)
        both = only_cone = 0
        for _ in range(300):
            c, D, a, b, y, x, N = random_case(rng)
            N = rng.choice([N, 33, 64, 128])
            for budget in (10**3, 10**4, 10**5):
                with mock.patch.object(hop, "OUTSIDE_SITE_WORK", budget):
                    try:
                        hop.admit_outside([z for z, _ in c], y, N)
                        old = True
                    except R.Unresolved:
                        old = False
                    try:
                        hop.admit_cone(c, x, N)
                        new = True
                    except R.Unresolved:
                        new = False
                self.assertTrue(new or not old, (c, y, x, N, budget))
                both += old and new
                only_cone += new and not old
        self.assertGreater(both, 50)
        self.assertGreater(only_cone, 50)

    def test_refused_before_any_dictionary_of_the_recurrence(self):
        cube = [z for z in itertools.product((-1, 0, 1), repeat=4) if z > (0, 0, 0, 0)][:32]
        hops = [(z, F(1, 3), F(1, 5)) for z in cube] + [(tuple(-e for e in z), F(1, 3), F(-1, 5)) for z in cube]
        v = {"hops": hops, "t": F(1, 2), "degree": 256, "source": (0,) * 4, "target": (1, 0, 0, 0)}
        with mock.patch.object(hop, "taylor_numerator_cone", wraps=hop.taylor_numerator_cone) as tc, \
                mock.patch.object(hop, "taylor_numerator", wraps=hop.taylor_numerator) as td:
            t0 = time.time()
            with self.assertRaises(R.Unresolved) as e:
                hop.centre_and_radius(v)
            self.assertLess(time.time() - t0, 3.0)
        self.assertEqual((tc.call_count, td.call_count), (0, 0))
        self.assertIn("site-work budget", str(e.exception))
        self.assertIn(f"more than {hop.OUTSIDE_SITE_WORK // (64 * 256)} sites in R*_128(x)", str(e.exception))

    def test_the_envelope_never_uses_the_cone(self):
        """Inside the envelope centre_and_radius calls taylor_numerator with envelope=True exactly as 0.4.1 did."""
        rng = random.Random(80)
        n = 0
        for _ in range(200):
            d = rng.choice([0, 1, 2, 3])
            offs = [tuple(rng.randint(-2, 2) for _ in range(d)) for _ in range(rng.randint(0, 3))]
            hops = {}
            for z in offs:
                re, im = F(rng.randint(-9, 9), rng.randint(1, 9)), F(rng.randint(-9, 9), rng.randint(1, 9))
                hops[z] = (re, im if any(z) else F(0))
                hops[tuple(-e for e in z)] = (re, -im if any(z) else F(0))
            v = {"hops": [(z, re, im) for z, (re, im) in hops.items()], "t": F(rng.randint(-9, 9), 7),
                 "degree": rng.randint(0, 12 if d < 2 else 5), "source": (0,) * d,
                 "target": tuple(rng.randint(-2, 2) for _ in range(d))}
            if not hop.in_envelope(v):
                continue
            n += 1
            with mock.patch.object(hop, "admit_cone", side_effect=AssertionError("cone inside the envelope")), \
                    mock.patch.object(hop, "taylor_numerator", wraps=hop.taylor_numerator) as td:
                got = hop.centre_and_radius(v)
            self.assertEqual(td.call_count, 1)
            self.assertIs(td.call_args.args[7], True)
            self.assertEqual(got[:2], hop.centre_and_radius(v, envelope=False)[:2])   # and the cone agrees
        self.assertGreater(n, 100)


# ---- the 22 inputs of the HARDEN sweep that 0.4.0 decided and 0.4.1 left UNRESOLVED ----

def harden_sweep_cases():
    """The 218 value sets of the HARDEN sweep (tools/sweep_gen.py of the HARDEN lane, 2026-11-30, seed 5), rebuilt
    here line for line; t = 1/2, source 0, target e_1 (tools/sweep_run.py)."""
    rng = random.Random(5)
    cases = []

    def herm(offs, re="1/3", im="1/5", onsite=None, zero=()):
        out = []
        for z in offs:
            out += [[list(z), re, im], [[-c for c in z], re, "-" + im if not im.startswith("-") else im[1:]]]
        for z in zero:
            out += [[list(z), "0", "0"], [[-c for c in z], "0", "0"]]
        if onsite is not None:
            out.append([[0] * len(offs[0]), onsite, "0"])
        return out
    axis = lambda d: [tuple(1 if i == j else 0 for i in range(d)) for j in range(d)]  # noqa: E731
    for d in (1, 2, 3, 4):
        for N in (33, 48, 64, 96, 128, 192, 256):
            cases.append(("nn%dd" % d, d, herm(axis(d), onsite="-1"), N))
    for m in (2, 4, 8, 16, 32):
        for N in (33, 64, 128, 256):
            cases.append(("interval1d-m%d" % m, 1, herm([(k,) for k in range(1, m + 1)]), N))
    for N in (33, 40, 48, 64, 80, 100, 128):
        cases.append(("nnn2d", 2, herm([(1, 0), (0, 1), (1, 1), (1, -1)], onsite="1"), N))
        cases.append(("nnn3d", 3, herm([(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]), N))
    for d in (2, 3, 4):
        for g in (8, 16, 24, 32):
            offs = []
            while len(offs) < g:
                z = tuple(rng.randint(-1000, 1000) for _ in range(d))
                if z > (0,) * d and z not in offs:
                    offs.append(z)
            for N in (2, 3, 4, 5, 6, 8, 12, 16, 33):
                cases.append((f"generic{d}d-g{g}", d, herm(offs), N))
    for N in (33, 64, 100, 128, 200, 256):
        cases.append(("live1d+zero500", 1, herm([(1,)], zero=[(500,)]), N))
        cases.append(("live1d+zero2x", 1, herm([(1,)], zero=[(300,), (700,)]), N))
        cases.append(("live2d+zero", 2, herm(axis(2), zero=[(400, 0), (0, 400)]), N))
    for i in range(30):
        d = rng.choice([1, 2, 3, 4]); rad = rng.choice([1, 2, 3])  # noqa: E702
        offs = [z for z in itertools.product(range(-rad, rad + 1), repeat=d) if z > (0,) * d]
        rng.shuffle(offs); offs = offs[:rng.randint(1, 32)]  # noqa: E702
        N = rng.choice([33, 40, 64, 128, 256] + ([8, 12, 16] if d >= 3 else []))
        cases.append((f"dense{d}d-r{rad}-{len(offs)}", d, herm(offs), N))
    return cases


SWEEP_SHA256 = "eaebbc9e00a53c997e6fdfb97ced3c55ccc31d2e50fe19909bb57b1b4128ae6f"  # json.dump of the list, as written
# sha256 of f"{Re P}|{Im P}|{r}" computed by checker 0.4.0 (dd717d3) on each input; P = 0 for the 12 generic ones (the
# target e_1 is not reachable from 0 with at most N of those offsets)
GOLDEN_040 = {
    67: "fbf8221908805a4c0620ac3dc1c99be438daea907e89237a63c642c6ffa0ae01",  # generic2d-g8
    74: "fc4a6d9866a993cd514bef175c59e211b1cbda58d0a7367a13a5eed1f7dcbac4",  # generic2d-g16
    82: "b576dd7c2589026201e3de7f9c04a0c831f095d5c792cb263c7b72a555711824",  # generic2d-g24
    91: "c6f95fcc1afd9c7eebdec3602192a4c17ac7ae56b8c0b2cfb2ec5521082577fb",  # generic2d-g32
    103: "fbf8221908805a4c0620ac3dc1c99be438daea907e89237a63c642c6ffa0ae01",  # generic3d-g8
    110: "fc4a6d9866a993cd514bef175c59e211b1cbda58d0a7367a13a5eed1f7dcbac4",  # generic3d-g16
    118: "b576dd7c2589026201e3de7f9c04a0c831f095d5c792cb263c7b72a555711824",  # generic3d-g24
    127: "c6f95fcc1afd9c7eebdec3602192a4c17ac7ae56b8c0b2cfb2ec5521082577fb",  # generic3d-g32
    139: "fbf8221908805a4c0620ac3dc1c99be438daea907e89237a63c642c6ffa0ae01",  # generic4d-g8
    146: "fc4a6d9866a993cd514bef175c59e211b1cbda58d0a7367a13a5eed1f7dcbac4",  # generic4d-g16
    154: "b576dd7c2589026201e3de7f9c04a0c831f095d5c792cb263c7b72a555711824",  # generic4d-g24
    163: "c6f95fcc1afd9c7eebdec3602192a4c17ac7ae56b8c0b2cfb2ec5521082577fb",  # generic4d-g32
    172: "6c316c13cc07aa692c3b41561f7bf2a906b1cdc791a1156da35eb1aa19957d83",  # live2d+zero
    174: "59135bb7b04e14a3c7ddcd1d6980c7a4598e6209ce91233c41914964aa35809b",  # live1d+zero2x
    175: "304df3d2ea6855a2d7b32f023e4fc1a715c8ddaf58bab65ad9cedd42305a32c7",  # live2d+zero
    177: "b74aaef98320acddefd33c9ad909b848a3d01bab703cf1d3e0deff241d62c0d2",  # live1d+zero2x
    178: "11f779120f9114eb201aded30000eb5c7b11bc9e0cc5bc601643f2e291823916",  # live2d+zero
    180: "f0cc969516e275852de5f01a4248d7c1bd87ce9e5002bc9934a1ea63c49a187a",  # live1d+zero2x
    182: "c522af80450813257d80c7cfc21505fad2d427b902f31c9906a08337792d23f5",  # live1d+zero500
    183: "c522af80450813257d80c7cfc21505fad2d427b902f31c9906a08337792d23f5",  # live1d+zero2x
    185: "c16cf45ac7d2c1c4521998ae108bac1d0dc52f4b9f062558a3c4807a3b1d6844",  # live1d+zero500
    186: "c16cf45ac7d2c1c4521998ae108bac1d0dc52f4b9f062558a3c4807a3b1d6844",  # live1d+zero2x
}


def values(case):
    name, d, hops, N = case
    return {"hops": [(tuple(z), F(re), F(im)) for z, re, im in hops], "t": F(1, 2), "degree": N, "source": (0,) * d,
            "target": (1,) + (0,) * (d - 1) if d else ()}


class TheTwentyTwo(unittest.TestCase):

    def test_the_sweep_is_rebuilt_exactly(self):
        self.assertEqual(hashlib.sha256(json.dumps(harden_sweep_cases()).encode()).hexdigest(), SWEEP_SHA256)

    def test_decided_with_the_centres_of_0_4_0(self):
        cases = harden_sweep_cases()
        for i, want in GOLDEN_040.items():
            v = values(cases[i])
            self.assertFalse(hop.in_envelope(v))
            with self.assertRaises(R.Unresolved):                   # the rule of 0.4.1 refuses it
                hop.admit_outside([z for z, _, _ in v["hops"]], v["source"], v["degree"])
            t0 = time.time()
            pr, pi, r = hop.centre_and_radius(v)                    # the proposal decides it
            self.assertLess(time.time() - t0, 10.0, i)
            self.assertEqual(hashlib.sha256(f"{pr}|{pi}|{r}".encode()).hexdigest(), want, i)
            self.assertEqual(pr == 0 and pi == 0, cases[i][0].startswith("generic"), i)


if __name__ == "__main__":
    unittest.main()
