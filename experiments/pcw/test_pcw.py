#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of experiments/pcw (development only): the packet's five chain examples reproduced by independent code,
controls (zero slack, transpose), n = 0, seeded random exact systems against exact elimination, an exact
counterexample for every dropped hypothesis of L1-L4 (README), tight-versus-loose identities, input validation.

Run from this directory:  python3 -m unittest -v test_pcw
"""
import random
import unittest
from fractions import Fraction as F

import chains
import pcw

SEED = 20261204  # fixed seed of every random test; recorded in README

# Expected values copied from the external packet's fixture fixtures/pcw-repair.json
# (SHA-256 e5d690d26581f8718f0a361ed4d6eb1d0b9b6175ae3636d18158924f97e75ca4, as listed in its MANIFEST.sha256).
# Every field is compared as an exact string; global_inf_contracts (false) and nnz (n - 1) are checked separately.
PACKET = {
    4: dict(actual_corrected_error="1/640", alpha="7/640", beta="1/2", exact_comparison_first="1/32",
            exact_error="-1/320", positive_dual="37/640", primal_first="7/160", signed_dual_center="127/640",
            signed_dual_radius="7/640"),
    8: dict(actual_corrected_error="1/768", alpha="7/576", beta="1/2", exact_comparison_first="41/1536",
            exact_error="1/576", positive_dual="5/64", primal_first="7/144", signed_dual_center="253/2304",
            signed_dual_radius="7/576"),
    32: dict(actual_corrected_error="-1/1408", alpha="31/2112", beta="1/2",
             exact_comparison_first="71087787/4294967296", exact_error="-1/1056", positive_dual="171/704",
             primal_first="31/528", signed_dual_center="131/4224", signed_dual_radius="31/2112"),
    128: dict(actual_corrected_error="21/11008", alpha="503/33024", beta="1/2",
              exact_comparison_first="4196834897113440591251228327656469211775/"
                                     "351171402662408494294202594869584794222592",
              exact_error="1/129", positive_dual="7389/11008", primal_first="503/8256",
              signed_dual_center="193/33024", signed_dual_radius="503/33024"),
    512: dict(actual_corrected_error="1/684", alpha="1855/131328", beta="1/2",
              exact_comparison_first="101216114253325140563706359895672723116809952697600493241732906630085040518730"
                                     "712437225217509104242672849940565732081908885024644109549373881642240696396235/"
                                     "343910273403027615604073741203979953169845733298194890138609351031463247371386"
                                     "4799549680757479810729202493171624833672043987870941264295191260230970060570624",
              exact_error="1/513", positive_dual="57937/16416", primal_first="1855/32832",
              signed_dual_center="1/2052", signed_dual_radius="1855/131328"),
}


def I_minus(B, transpose=False):
    return pcw.i_minus(B, transpose)


def _transpose(B):
    n = len(B)
    T = [dict() for _ in range(n)]
    for i, row in enumerate(B):
        for j, v in row.items():
            T[j][i] = v
    return T


class ChainFixture(unittest.TestCase):
    def test_five_chains_match_packet(self):
        for n, exp in PACKET.items():
            got = chains.run_chain(n)
            self.assertEqual(got["n"], n)
            self.assertEqual(got["nnz"], n - 1)
            self.assertIs(got["global_inf_contracts"], False)
            for k, v in exp.items():
                self.assertEqual(str(got[k]), v, f"n={n} key={k}")

    def test_chain_structure(self):
        for n in (4, 8, 32):
            B = chains.chain(n)
            ok, a = pcw.spectral_radius_below_one(B)  # nilpotent: rho = 0
            self.assertTrue(ok)
            # primal weight has theta <= 1/2 for B but is NOT a strict weight for B^T (transpose control)
            w = [F(4) if i % 2 == 0 else F(1) for i in range(n)]
            Bw = pcw.matvec(B, w)
            self.assertTrue(all(2 * bw <= wi for bw, wi in zip(Bw, w)))
            with self.assertRaises(pcw.HypothesisFailed):
                pcw.repair(B, w, [0] * n, [0] * n, transpose=True)
            wd = [F(1) if i % 2 == 0 else F(4) for i in range(n)]
            with self.assertRaises(pcw.HypothesisFailed):
                pcw.repair(B, wd, [0] * n, [0] * n)

    def test_dual_bound_from_a_wrong_orientation_fails(self):
        # the dual y of the chain satisfies (I - B^T) y >= c but not (I - B) y >= c
        res = chains.run_chain(8)
        B = chains.chain(8)
        y = res["_dual_y"]
        c = [1] + [0] * 7
        lhs = pcw.matvec(I_minus(B), y)
        self.assertTrue(any(l < ci for l, ci in zip(lhs, c)))
        self.assertEqual(pcw.check_comparison(B, [0] * 8, c, y)["bound"], 0)  # right orientation: accepted
        with self.assertRaises(pcw.HypothesisFailed):
            pcw.check_comparison(_transpose(B), [0] * 8, c, y)  # transposed orientation: rejected


class PacketWorkedExample(unittest.TestCase):
    def test_research01_worked_sparse_example(self):
        # research/01 "Worked sparse example": B_01 = 2, B_12 = B_23 = 1/8, b = e_3, w = (8, 2, 1, 1), q = 1/2.
        B = [{1: F(2)}, {2: F(1, 8)}, {3: F(1, 8)}, {}]
        b = [F(0), F(0), F(0), F(1)]
        w = [F(8), F(2), F(1), F(1)]
        q = max(bw / wi for bw, wi in zip(pcw.matvec(B, w), w))
        self.assertEqual(q, F(1, 2))
        x = pcw.solve(pcw.i_minus(B), b)
        self.assertEqual(x, [F(1, 32), F(1, 64), F(1, 8), F(1)])
        y = [F(1), F(2), F(1, 4), F(1, 32)]
        out = pcw.check_comparison(B, b, [1, 0, 0, 0], y, e=x)
        self.assertEqual((out["bound"], out["gap"]), (F(1, 32), 0))
        glob = max(abs(bi) / wi for bi, wi in zip(b, w)) / (1 - q) * w[0]
        self.assertEqual((glob, glob / out["bound"]), (16, 512))


class SpectralDecision(unittest.TestCase):
    def test_2x2_against_characteristic_polynomial(self):
        # For B >= 0 of size 2 the eigenvalues are real; rho(B) < 1 iff p(1) = det(I - B) > 0 and tr(B) < 2.
        rng = random.Random(SEED + 1)
        seen = {True: 0, False: 0}
        for _ in range(2000):
            e = [F(rng.randint(0, 12), rng.choice((4, 6, 8))) for _ in range(4)]
            B = [{0: e[0], 1: e[1]}, {0: e[2], 1: e[3]}]
            tr, det = e[0] + e[3], e[0] * e[3] - e[1] * e[2]
            truth = (1 - tr + det > 0) and tr < 2
            got = pcw.spectral_radius_below_one(B)[0]
            self.assertEqual(got, truth, B)
            seen[truth] += 1
        self.assertGreater(min(seen.values()), 100)


class Controls(unittest.TestCase):
    def test_zero_slack_rejected(self):
        with self.assertRaises(pcw.HypothesisFailed):
            pcw.repair([{0: 1}], [1], [0], [0])
        # zero slack in one coordinate only
        with self.assertRaises(pcw.HypothesisFailed):
            pcw.repair([{}, {1: 1}], [1, 1], [0, 0], [0, 0])

    def test_zero_slack_admits_no_repair_at_all(self):
        # L2 needs strict slack: with B = [1], (I - B) Y = 0 < 1 = g for every Y, so no direction repairs.
        for Y in (F(0), F(1), F(10**6)):
            self.assertLess(pcw.matvec(pcw.i_minus([{0: F(1)}]), [Y])[0], 1)

    def test_n_zero(self):
        self.assertEqual(pcw.check_comparison([], [], [], [])["bound"], 0)
        self.assertEqual(pcw.check_comparison([], [], [], [], e=[])["gap"], 0)
        R = pcw.repair([], [], [], [])
        self.assertEqual((R["Y"], R["alpha"]), ([], 0))
        G = pcw.goal_correction([], [], [], [], [], [])
        self.assertEqual((G["C"], G["R"]), (0, 0))
        self.assertEqual(pcw.spectral_radius_below_one([]), (True, []))
        self.assertEqual(pcw.solve([], []), [])
        # rectangular corner cases: 0 x 2 and 2 x 0
        G = pcw.goal_correction([], [], [1, 2], [3, 4], [], [5, 6])
        self.assertEqual((G["C"], G["R"]), (11, 3 * 5 + 4 * 6))
        G = pcw.goal_correction([{}, {}], [1, 2], [], [], [7, 8], [])
        self.assertEqual((G["C"], G["R"]), (23, 0))


class Validation(unittest.TestCase):
    def test_rejects(self):
        bad = [
            lambda: pcw.repair([{0: 0.5}], [1], [0], [0]),             # float entry
            lambda: pcw.repair([{0: True}], [1], [0], [0]),            # bool entry
            lambda: pcw.repair([{0: "1/2"}], [1], [0], [0]),           # string entry
            lambda: pcw.repair([{0: F(-1, 2)}], [1], [0], [0]),        # negative B
            lambda: pcw.repair([{}], [-1], [0], [0]),                  # negative a
            lambda: pcw.repair([{}], [1], [-1], [0]),                  # negative g
            lambda: pcw.repair([{}], [1], [0], [F(-1, 3)]),            # negative seed y
            lambda: pcw.repair([{1: 1}], [1], [0], [0]),               # column out of range
            lambda: pcw.repair([{True: 1}, {}], [1, 1], [0, 0], [0, 0]),  # bool index
            lambda: pcw.repair([{}], [1, 1], [0], [0]),                # shape
            lambda: pcw.repair(({},), [1], [0], [0]),                  # tuple, not list
            lambda: pcw.check_comparison([{}], [1], [1], [-1]),        # negative y
            lambda: pcw.check_comparison([{}], [1], [1], [1, 2]),      # shape
            lambda: pcw.goal_correction([{0: 1}], [1], [0], [1], [1], [-1]),  # negative w
            lambda: pcw.goal_correction([{0: 1}], [1, 2], [0], [1], [1], [1]),  # shape
            lambda: pcw.goal_correction([{0: 1.0}], [1], [0], [1], [1], [1]),  # float A
        ]
        for k, f in enumerate(bad):
            with self.subTest(case=k), self.assertRaises(pcw.InputError):
                f()

    def test_false_witness_is_hypothesis_failure(self):
        with self.assertRaises(pcw.HypothesisFailed):
            pcw.check_comparison([{0: F(1, 2)}], [1], [1], [1])  # 1 + 1/2 > 1
        with self.assertRaises(pcw.HypothesisFailed):
            pcw.check_comparison([{}], [0], [0], [0], e=[1])     # e <= r + B e fails


class Counterexamples(unittest.TestCase):
    """One exact counterexample per dropped hypothesis (README, sections L1-L4)."""

    @staticmethod
    def l1_holds(B, r, c, y, e):
        n = len(e)
        hyp = all(ei <= ri + be for ei, ri, be in zip(e, r, pcw.matvec(B, e))) and \
            all(ci + bt <= yi for ci, bt, yi in zip(c, pcw.matvec_t(B, y, n), y))
        return hyp, pcw.dot(c, e) <= pcw.dot(y, r)

    def test_l1(self):
        cases = {
            # name: (B, r, c, y, e), hypotheses of e <= r + Be and c + B^T y <= y hold, conclusion fails
            "drop e>=0 in L1a (B,y>=0, c<0)": ([{}], [0], [-1], [0], [-1]),
            "drop y>=0 in L1a (e>=0)": ([{}], [1], [-1], [-1], [0]),
            "drop r>=0 in L1b (B,c,y>=0)": ([{}], [-1], [0], [1], [-1]),
            "drop c>=0 in L1b (B,r,y>=0)": ([{}], [0], [-1], [0], [-1]),
            "drop B>=0 in L1b (r,c,y>=0)": ([{1: -1}, {}], [0, 0], [1, 0], [1, 0], [1, -1]),
            # with B >= 0, c >= 0 and rho(B) < 1 the dual hypothesis forces y >= 0, so the counterexample has rho = 2
            "drop y>=0 in L1b (B,r,c>=0)": ([{0: 2}], [1], [0], [-1], [0]),
        }
        for name, (B, r, c, y, e) in cases.items():
            with self.subTest(name):
                B = [{j: F(v) for j, v in row.items()} for row in B]
                hyp, concl = self.l1_holds(B, [F(t) for t in r], [F(t) for t in c], [F(t) for t in y],
                                           [F(t) for t in e])
                self.assertTrue(hyp)
                self.assertFalse(concl)

    def test_l1_no_contraction_needed(self):
        # B = [[0, 2], [2, 0]] has rho(B) = 2. y = (0, 1), c = (-3, 1): c + B^T y = (-1, 1) <= y. e = (1, 1) >= 0,
        # r = (-1, -1): e <= r + B e = (1, 1). L1a: c.e = -2 <= y.r = -1.
        B = [{1: F(2)}, {0: F(2)}]
        self.assertFalse(pcw.spectral_radius_below_one(B)[0])
        out = pcw.check_comparison(B, [F(-1), F(-1)], [F(-3), F(1)], [F(0), F(1)], e=[F(1), F(1)])
        self.assertEqual((out["value"], out["bound"]), (-2, -1))
        self.assertFalse(out["L1b_any_e"])
        # tight case on a nilpotent B with ||B||_inf = 2: e solves e = r + Be and y solves y = c + B^T y
        B = [{1: F(2)}, {}]
        out = pcw.check_comparison(B, [F(1), F(1)], [F(1), F(0)], [F(1), F(2)], e=[F(3), F(1)])
        self.assertEqual((out["value"], out["bound"], out["gap"]), (3, 3, 0))
        # the dual hypothesis carries the information: B = [2], c = 1 admits no y >= 0
        with self.assertRaises(pcw.HypothesisFailed):
            pcw.check_comparison([{0: F(2)}], [F(0)], [F(1)], [F(10)])

    def test_l2_alpha_least_nonnegative_but_not_least_real(self):
        # B = 0, a = 1, g = 0, y = 1: alpha = 0, but t = -1 also gives Y = 0 >= 0 with (I - B)Y >= g.
        R = pcw.repair([{}], [1], [0], [1])
        self.assertEqual(R["alpha"], 0)
        Y = F(1) + F(-1) * 1
        self.assertTrue(Y >= 0 and Y - 0 * Y >= 0)

    def test_l3_complex_transpose_fails(self):
        # n = 1, A = i, x = 1, v = 0, b = i, w = 1; functional x -> conj(c) x with c = 1.
        one, zero, i_ = (F(1), F(0)), (F(0), F(0)), (F(0), F(1))
        A = [{0: i_}]
        b = [i_]
        # adjoint-consistent dual: A^* z = c -> -i z = 1 -> z = i; eta = 0, C must equal c.x = 1 exactly.
        G = pcw.goal_correction_gaussian(A, b, [zero], [one], [i_], [F(1)])
        self.assertEqual(G["eta"], [zero])
        self.assertEqual(G["C"], one)
        # naive transpose: A^T z = c -> i z = 1 -> z = -i; then eta_T = c - A^T z = 0 claims radius 0,
        # but the centre computed with the conjugate pairing is <c,v> + <z,r> = conj(-i) * i = -1 != 1.
        z = (F(0), F(-1))
        eta_T = (one[0] - (i_[0] * z[0] - i_[1] * z[1]), one[1] - (i_[0] * z[1] + i_[1] * z[0]))
        self.assertEqual(eta_T, zero)
        G2 = pcw.goal_correction_gaussian(A, b, [zero], [one], [z], [F(1)])
        self.assertEqual(G2["C"], (F(-1), F(0)))
        err = abs(1 - G2["C"][0])  # true value 1 (real), centre -1
        self.assertEqual(err, 2)
        self.assertNotEqual(G2["eta"], [zero])  # the checker computes the adjoint residual, so it is safe
        self.assertGreaterEqual(G2["R"], err)

    def test_l4_nonstrict_slack(self):
        # B = [1], r = 0, Y = 1: (I-B)Y = 0 >= r, Y >= 0, slack zero. Solutions of e = r + Be: every real e,
        # e.g. e = 2 > Y: no uniqueness and no bound on all solutions.
        e = F(2)
        self.assertEqual(e, 0 + 1 * e)
        self.assertGreater(e, 1)
        self.assertEqual(pcw.spectral_radius_below_one([{0: F(1)}]), (False, None))
        # reducible, slack nonzero somewhere but not everywhere: B = diag(1, 0), a = (1, 1): Ba <= a, Ba != a,
        # rho(B) = 1.
        self.assertFalse(pcw.spectral_radius_below_one([{0: F(1)}, {}])[0])
        # nonstrict, r with a negative entry: B = [1], r = -1, Y = 0 >= r + BY; e = -1 + e has no solution
        self.assertTrue(F(0) >= -1 + F(0))
        # Y >= 0 needed in L4(a): B = [2], r = 0, Y = -1 >= r + BY = -2, but no e with 0 <= e <= -1.
        self.assertTrue(F(-1) >= 2 * F(-1))

    def test_l4_minimal_solution_without_strict_slack(self):
        # L4(a): B >= 0, r >= 0, Y >= 0, Y >= r + BY, rho(B) = 1: the monotone iterates converge to the least
        # nonnegative solution, below Y. B = [[1, 0], [1/2, 0]], r = (0, 1), Y = (1, 2): solutions (t, 1 + t/2).
        B = [{0: F(1)}, {0: F(1, 2)}]
        r = [F(0), F(1)]
        Y = [F(1), F(2)]
        self.assertTrue(all(yi >= ri + by for yi, ri, by in zip(Y, r, pcw.matvec(B, Y))))
        e = [F(0), F(0)]
        for _ in range(50):
            e = [ri + be for ri, be in zip(r, pcw.matvec(B, e))]
        self.assertEqual(e, [0, 1])
        self.assertTrue(all(0 <= ei <= yi for ei, yi in zip(e, Y)))
        self.assertFalse(pcw.spectral_radius_below_one(B)[0])


class Random(unittest.TestCase):
    """Seeded random small exact systems; brute force by exact Gaussian elimination."""

    def setUp(self):
        self.rng = random.Random(SEED)

    def q(self, lo=-8, hi=8, den=(1, 2, 3, 4, 5, 7, 8)):
        return F(self.rng.randint(lo, hi), self.rng.choice(den))

    def nonneg_matrix(self, n, density=0.5):
        return [{j: F(self.rng.randint(1, 6), self.rng.choice((2, 3, 4, 8, 16)))
                 for j in range(n) if self.rng.random() < density} for _ in range(n)]

    def test_l1a_identity_signed_B(self):
        for _ in range(300):
            n = self.rng.randint(0, 6)
            B = [{j: self.q() for j in range(n) if self.rng.random() < 0.5} for _ in range(n)]
            e = [abs(self.q()) for _ in range(n)]
            y = [abs(self.q()) for _ in range(n)]
            r = [ei - be + abs(self.q()) for ei, be in zip(e, pcw.matvec(B, e))]
            c = [yi - bt - abs(self.q()) for yi, bt in zip(y, pcw.matvec_t(B, y, n))]
            gap = pcw.dot(y, [ri + be - ei for ri, be, ei in zip(r, pcw.matvec(B, e), e)]) + \
                pcw.dot([yi - bt - ci for yi, bt, ci in zip(y, pcw.matvec_t(B, y, n), c)], e)
            self.assertEqual(pcw.dot(y, r) - pcw.dot(c, e), gap)
            self.assertLessEqual(pcw.dot(c, e), pcw.dot(y, r))

    def test_l1b_any_sign_e(self):
        done = 0
        for _ in range(400):
            n = self.rng.randint(1, 5)
            B = self.nonneg_matrix(n)
            e = [self.q() for _ in range(n)]
            r0 = [ei - be for ei, be in zip(e, pcw.matvec(B, e))]
            if any(t < 0 for t in r0):
                r = [max(t, F(0)) + abs(self.q()) for t in r0]
            else:
                r = [t + abs(self.q()) for t in r0]
            y = [abs(self.q()) for _ in range(n)]
            c = [max(F(0), yi - bt - abs(self.q())) for yi, bt in zip(y, pcw.matvec_t(B, y, n))]
            if any(yi - bt - ci < 0 for yi, bt, ci in zip(y, pcw.matvec_t(B, y, n), c)):
                continue
            out = pcw.check_comparison(B, r, c, y, e=e)
            self.assertTrue(out["L1b_any_e"])
            self.assertLessEqual(out["value"], out["bound"])
            done += 1
        self.assertGreater(done, 100)

    def test_l2_l4_against_elimination(self):
        checked = 0
        for _ in range(300):
            n = self.rng.randint(1, 6)
            B = self.nonneg_matrix(n, density=0.4)
            ok, a = pcw.spectral_radius_below_one(B)
            exact_inv_ones = pcw.solve(I_minus(B), [1] * n)
            if not ok:
                # completeness of the witness: no a >= 0 with a - Ba > 0 can exist; spot-check a = 1 and a few
                for _t in range(5):
                    cand = [F(self.rng.randint(1, 9)) for _ in range(n)]
                    with self.assertRaises(pcw.HypothesisFailed):
                        pcw.repair(B, cand, [0] * n, [0] * n)
                continue
            self.assertEqual(a, exact_inv_ones)
            g = [abs(self.q()) for _ in range(n)]
            y0 = [abs(self.q()) for _ in range(n)]
            R = pcw.repair(B, a, g, y0)
            e = pcw.solve(I_minus(B), g)
            # L4(b): unique solution, 0 <= e <= Y, and the exact primal gap identity
            self.assertTrue(all(0 <= ei <= Yi for ei, Yi in zip(e, R["Y"])))
            gap = pcw.solve(I_minus(B), [l - gi for l, gi in zip(pcw.matvec(I_minus(B), R["Y"]), g)])
            self.assertEqual([Yi - ei for Yi, ei in zip(R["Y"], e)], gap)
            # L2 minimality among t >= 0
            if R["alpha"] > 0:
                t = R["alpha"] * F(999, 1000)
                Yt = [yi + t * ai for yi, ai in zip(y0, a)]
                lhs = pcw.matvec(I_minus(B), Yt)
                self.assertTrue(any(l < gi for l, gi in zip(lhs, g)))
            # dual: exact dual solution gives equality; repaired rounded dual gives a bound with the gap identity
            c = [abs(self.q()) for _ in range(n)]
            ad = pcw.solve(I_minus(B, True), [1] * n)
            self.assertTrue(all(x > 0 for x in ad))  # rho(B^T) = rho(B) < 1
            ystar = pcw.solve(I_minus(B, True), c)
            self.assertEqual(pcw.check_comparison(B, g, c, ystar, e=e)["gap"], 0)
            yr = [max(F(0), F(round(t * 16), 16)) for t in ystar]
            D = pcw.repair(B, ad, c, yr, transpose=True)
            out = pcw.check_comparison(B, g, c, D["Y"], e=e)
            self.assertEqual(out["gap"], pcw.dot(out["dual_slack"], e))  # e solves e = g + Be exactly
            checked += 1
        self.assertGreater(checked, 100)

    def test_l3_rectangular(self):
        for _ in range(300):
            m, n = self.rng.randint(0, 5), self.rng.randint(0, 5)
            A = [{j: self.q() for j in range(n) if self.rng.random() < 0.6} for _ in range(m)]
            x = [self.q() for _ in range(n)]
            v = [xi + self.q(-2, 2, (8, 16)) for xi in x]
            w = [abs(xi - vi) + abs(self.q(0, 1, (4,))) for xi, vi in zip(x, v)]
            b = pcw.matvec(A, x)
            c = [self.q() for _ in range(n)]
            z = [self.q() for _ in range(m)]
            G = pcw.goal_correction(A, b, v, c, z, w)
            err = pcw.dot(c, x) - G["C"]
            self.assertEqual(err, pcw.dot(G["eta"], [xi - vi for xi, vi in zip(x, v)]))  # exact identity
            self.assertLessEqual(abs(err), G["R"])

    def test_l3_gaussian(self):
        for _ in range(200):
            m, n = self.rng.randint(0, 4), self.rng.randint(0, 4)
            g = lambda: (self.q(), self.q())  # noqa: E731
            A = [{j: g() for j in range(n) if self.rng.random() < 0.6} for _ in range(m)]
            x, c = [g() for _ in range(n)], [g() for _ in range(n)]
            v = [(xi[0] + self.q(-1, 1, (8,)), xi[1] + self.q(-1, 1, (8,))) for xi in x]
            z = [g() for _ in range(m)]
            b = []
            for row in A:
                s = (F(0), F(0))
                for j, aij in row.items():
                    s = (s[0] + aij[0] * x[j][0] - aij[1] * x[j][1], s[1] + aij[0] * x[j][1] + aij[1] * x[j][0])
                b.append(s)
            # w_j >= |x_j - v_j| (exact rational upper bound: |re| + |im|)
            w = [abs(xi[0] - vi[0]) + abs(xi[1] - vi[1]) for xi, vi in zip(x, v)]
            G = pcw.goal_correction_gaussian(A, b, v, c, z, w)
            val = (sum((ci[0] * xi[0] + ci[1] * xi[1] for ci, xi in zip(c, x)), F(0)),
                   sum((ci[0] * xi[1] - ci[1] * xi[0] for ci, xi in zip(c, x)), F(0)))
            d = (val[0] - G["C"][0], val[1] - G["C"][1])
            # |d| <= R  <=>  |d|^2 <= R^2 (exact)
            self.assertLessEqual(d[0] ** 2 + d[1] ** 2, G["R"] ** 2)


if __name__ == "__main__":
    unittest.main()
