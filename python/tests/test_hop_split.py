# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of the half-depth ("split") backend of the hop-entry centre, `hop.taylor_numerator_split`: an
identical-result alternative to `hop.taylor_numerator` that no verdict uses.

Every comparison is three-way and exact: the split backend, the direct recurrence of the checker and a naive reference
written here from the definitions (H applied k times to delta_y on a dense dictionary over a box, then
P_N = sum_{k<=N} (i t)^k / k! (H^k delta_y)(x), in exact complex rationals). The reference uses no helper of
`oscint_cert.hop` and no helper of the other test modules. No floating point; every check is a unittest assertion,
so the tests are the same under `python3 -O`.

Run from the python/ directory:  python3 -I -m unittest -v tests.test_hop_split
"""
import itertools
import random
import unittest
from fractions import Fraction as F
from math import factorial

from oscint_cert import hop


# ---- the naive exact reference (shares nothing with either fast path) ----

def _cmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def ref_entries(hops, N, y, x):
    """[(H^k delta_y)(x) for k = 0..N] as pairs of Fractions, (H g)(s) = sum_{(z, re, im) in hops} (re + i im) g(s - z),
    straight from the definition. g_k = H^k delta_y is held densely (every site, zeros included) on the box
    B_k = prod_i [y_i - k m_i, y_i + k m_i], m_i = max |z_i|: g_k vanishes outside B_k, because g_k(s) != 0 needs
    s - z in B_{k-1} for some z, and B_{k-1} + z is inside B_k. Every entry of `hops` is used, also a zero one."""
    y, x = tuple(y), tuple(x)
    d = len(y)
    m = [max((abs(z[i]) for z, _, _ in hops), default=0) for i in range(d)]
    zero = (F(0), F(0))
    g = {y: (F(1), F(0))}
    out = [g.get(x, zero)]
    for k in range(1, N + 1):
        box = itertools.product(*[range(y[i] - k * m[i], y[i] + k * m[i] + 1) for i in range(d)])
        new = {}
        for s in box:
            acc_re, acc_im = F(0), F(0)
            for z, re, im in hops:
                u = g.get(tuple(si - zi for si, zi in zip(s, z)))
                if u is not None:
                    acc_re += re * u[0] - im * u[1]
                    acc_im += re * u[1] + im * u[0]
            new[s] = (acc_re, acc_im)
        g = new
        out.append(g.get(x, zero))
    return out


def ref_centre(hops, t, N, y, x, entries=None):
    """P_N(t)(x) = sum_{k=0}^{N} (i t)^k / k! (H^k delta_y)(x), exactly, as (Re, Im)."""
    e = ref_entries(hops, N, y, x) if entries is None else entries
    pr, pi = F(0), F(0)
    it_k = (F(1), F(0))                           # (i t)^0
    for k in range(N + 1):
        if k:
            it_k = _cmul(it_k, (F(0), t))
        term = _cmul(it_k, e[k])
        pr += term[0] / factorial(k)
        pi += term[1] / factorial(k)
    return pr, pi


# ---- the two fast paths ----

def fast_args(hops, t, N, y, x):
    """(c, D, a, b, y, x, N) as `hop.centre_and_radius` prepares them."""
    D = hop.common_denominator(hops)
    return hop.numerators(hops, D), D, t.numerator, t.denominator, tuple(y), tuple(x), N


def direct_entries(c, D, y, x, N):
    """[W_0(x), ..., W_N(x)] read off the direct recurrence: with a = b = 1, A_k = (D k) A_{k-1} + i^k W_k(x), so
    W_k(x) = (-i)^k (A_k - D k A_{k-1})."""
    out, prev = [], None
    for k in range(N + 1):
        A = hop.taylor_numerator(c, D, 1, 1, y, x, k)
        w = A if k == 0 else (A[0] - D * k * prev[0], A[1] - D * k * prev[1])
        for _ in range(k % 4):                    # multiply by (-i)^k: (re, im) -> (im, -re) per factor
            w = (w[1], -w[0])
        out.append(w)
        prev = A
    return out


def gconj(g):
    return (g[0], -g[1])


def is_gaussian_integer(g):
    return isinstance(g, tuple) and len(g) == 2 and all(type(n) is int for n in g)


def mismatch(A, hops, t, N, y, x):
    """True when A differs from the direct recurrence or from the reference (scaled by (b D)^N N!)."""
    args = fast_args(hops, t, N, y, x)
    if A != hop.taylor_numerator(*args):
        return True
    den = (args[3] * args[1]) ** N * factorial(N)
    return (F(A[0], den), F(A[1], den)) != ref_centre(hops, t, N, y, x)


def hermitian(*pairs, centre=None, d=None):
    """A Hermitian hop list from (z, re, im) for one offset of each pair (the entry at -z gets the conjugate) and an
    optional real coefficient at z = 0."""
    out = []
    if centre is not None:
        out.append((tuple([0] * d) if d is not None else tuple([0] * len(pairs[0][0])), F(centre), F(0)))
    for z, re, im in pairs:
        out.append((tuple(z), F(re), F(im)))
        out.append((tuple(-e for e in z), F(re), -F(im)))
    return out


# complex Hermitian stencils with non-real coefficients
C1 = hermitian(((1,), "1/2", "1/3"))                                        # h(1) = 1/2 + i/3
C1Z = hermitian(((1,), "1/2", "1/3"), ((2,), "-1/5", "2/7"), centre="3/4")  # unequal denominators, z = 0
C2 = hermitian(((1, 0), "1/2", "-1/3"), ((0, 1), "2/5", "1/4"), ((1, 1), "-1/7", "1/6"), centre="-1/2")
C3 = hermitian(((1, 0, 0), "1/2", "1/3"), ((0, 1, 0), "0", "1"), ((0, 0, 1), "-2/3", "1/5"))
REAL1 = hermitian(((1,), "1", "0"), centre="-2")                            # the 1-d Laplacian, real
REAL2 = hermitian(((1, 0), "1", "0"), ((0, 1), "1/2", "0"), centre="-3")

# the complex controls of the mutation tests: (hops, t, N, y, x), N >= 3, non-real entries, x != y and x = y
COMPLEX_CONTROLS = [
    (C1, F(-3, 4), 7, (0,), (1,)),
    (C1, F(5, 2), 8, (3,), (3,)),
    (C1Z, F(-3, 4), 9, (2,), (-3,)),
    (C1Z, F(7, 3), 6, (-11,), (-11,)),
    (C2, F(3, 2), 6, (1, -2), (2, 0)),
    (C2, F(-1, 3), 5, (0, 0), (0, 0)),
    (C3, F(2, 5), 5, (4, 1, -1), (5, 1, 0)),
]


class ThreeWay(unittest.TestCase):
    """The common assertion: the split backend, the direct recurrence and the reference agree exactly."""

    def check(self, hops, t, N, y, x, per_k=False):
        args = fast_args(hops, t, N, y, x)
        c, D, a, b = args[:4]
        A_direct = hop.taylor_numerator(*args)
        A_split = hop.taylor_numerator_split(*args)
        ctx = (hops, t, N, y, x)
        self.assertTrue(is_gaussian_integer(A_split), ctx)
        self.assertEqual(A_split, A_direct, ctx)
        e = ref_entries(hops, N, y, x)
        den = (b * D) ** N * factorial(N)
        P = (F(A_split[0], den), F(A_split[1], den))
        self.assertEqual(P, ref_centre(hops, t, N, y, x, entries=e), ctx)
        pr, pi, _ = hop.centre_and_radius({"hops": hops, "t": t, "degree": N, "source": tuple(y), "target": tuple(x)})
        self.assertEqual(P, (pr, pi), ctx)                     # the centre fractions of the checker
        w = hop.walk_entries_split(c, y, x, N)
        self.assertEqual(len(w), N + 1)
        for k in range(N + 1):                                  # W_k(x) = D^k (H^k delta_y)(x), every k
            self.assertTrue(is_gaussian_integer(w[k]), (ctx, k))
            self.assertEqual((F(w[k][0]), F(w[k][1])), (e[k][0] * D**k, e[k][1] * D**k), (ctx, k))
        if per_k:
            self.assertEqual(w, direct_entries(c, D, y, x, N), ctx)
        return A_split, w, e


# ---- the identity itself ----

class Identity(ThreeWay):
    def test_every_split_point(self):
        """sum_s conj(V_p(s)) U_{k-p}(s) = W_k(x) for every p in 0..k, not only p = floor(k/2)."""
        for hops, _, _, y, x in COMPLEX_CONTROLS:
            D = hop.common_denominator(hops)
            c = hop.numerators(hops, D)
            live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
            K = 6 if len(y) < 3 else 4
            e = ref_entries(hops, K, y, x)
            Vs, Us = [{tuple(x): (1, 0)}], [{tuple(y): (1, 0)}]
            for _ in range(K):
                Vs.append(hop._walk_step(Vs[-1], live3))
                Us.append(hop._walk_step(Us[-1], live3))
            for k in range(K + 1):
                want = (e[k][0] * D**k, e[k][1] * D**k)
                for p in range(k + 1):
                    got = hop._conj_inner(Vs[p], Us[k - p])
                    self.assertEqual((F(got[0]), F(got[1])), want, (hops, y, x, k, p))

    def test_the_conjugate_belongs_on_the_walk_from_the_target(self):
        """On a non-real entry, conjugating the walk from the source gives conj W_k(x), and no conjugation gives a
        third value: only the conjugate on V (the walk from x) is right."""
        hops, y, x = C1Z, (0,), (3,)
        D = hop.common_denominator(hops)
        c = hop.numerators(hops, D)
        live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
        e = ref_entries(hops, 4, y, x)
        want = (e[4][0] * D**4, e[4][1] * D**4)
        self.assertNotEqual(want[1], 0)                          # a non-real entry
        V, U = {x: (1, 0)}, {y: (1, 0)}
        for _ in range(2):
            V, U = hop._walk_step(V, live3), hop._walk_step(U, live3)
        right = hop._conj_inner(V, U)
        on_source = hop._conj_inner(U, V)                        # sum_s conj(U(s)) V(s)
        plain = (sum(v[0] * U[s][0] - v[1] * U[s][1] for s, v in V.items() if s in U),
                 sum(v[0] * U[s][1] + v[1] * U[s][0] for s, v in V.items() if s in U))
        self.assertEqual(right, want)
        self.assertEqual(on_source, gconj(want))
        self.assertNotEqual(on_source, want)
        self.assertNotEqual(plain, want)
        self.assertNotEqual(plain, gconj(want))

    def test_a_non_hermitian_stencil_is_refused(self):
        """The identity needs H self-adjoint. On a one-way stencil (valid nowhere in the checker) the conjugated
        inner product is wrong, and the backend refuses the input instead of answering."""
        one_way = [((1,), F(1, 2), F(1, 3)), ((-1,), F(0), F(0))]
        args = fast_args(one_way, F(1, 2), 4, (0,), (2,))
        c, D = args[0], args[1]
        live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
        V, U = {(2,): (1, 0)}, {(0,): (1, 0)}
        V, U = hop._walk_step(V, live3), hop._walk_step(U, live3)
        self.assertNotEqual(hop._conj_inner(V, U), direct_entries(c, D, (0,), (2,), 2)[2])
        self.assertFalse(hop.stencil_is_hermitian(c))
        with self.assertRaises(ValueError):
            hop.taylor_numerator_split(*args)
        with self.assertRaises(ValueError):
            hop.walk_entries_split(c, (0,), (2,), 4)
        for bad in ([((0,), (1, 1))],                            # z = 0 with a non-real coefficient
                    [((1,), (1, 2)), ((-1,), (1, 2))],           # c(-1) = c(1), not its conjugate
                    [((1, 1), (3, 0))]):                         # no entry at -z
            self.assertFalse(hop.stencil_is_hermitian(bad), bad)
        for good in ([], [((), (5, 0))], [((1,), (0, 0))], [((1,), (1, 2)), ((-1,), (1, -2))],
                     [((1,), (1, 2)), ((-1,), (1, -2)), ((1,), (0, 0)), ((-1,), (0, 0))]):
            self.assertTrue(hop.stencil_is_hermitian(good), good)

    def test_the_split_is_not_used_by_the_checker(self):
        """`centre_and_radius` still calls the direct recurrence and never the split backend."""
        from unittest import mock
        v = {"hops": C1Z, "t": F(-3, 4), "degree": 6, "source": (0,), "target": (2,)}
        with mock.patch.object(hop, "taylor_numerator_split", side_effect=AssertionError("called")) as s, \
                mock.patch.object(hop, "walk_entries_split", side_effect=AssertionError("called")) as w, \
                mock.patch.object(hop, "taylor_numerator", wraps=hop.taylor_numerator) as t:
            hop.centre_and_radius(v)
        self.assertEqual(s.call_count, 0)
        self.assertEqual(w.call_count, 0)
        self.assertEqual(t.call_count, 1)


# ---- the controls of the brief ----

class Controls(ThreeWay):
    def test_complex_hermitian_non_real_coefficients(self):
        for hops, t, N, y, x in COMPLEX_CONTROLS:
            self.assertTrue(any(im != 0 for _, _, im in hops))
            A, w, _ = self.check(hops, t, N, y, x, per_k=True)
            if x != y:
                self.assertTrue(any(g[1] != 0 for g in w), (y, x))  # some W_k(x) is not real
            else:                                    # <delta_y, H^k delta_y> is real for H self-adjoint
                self.assertTrue(all(g[1] == 0 for g in w), (y, x))
            self.assertNotEqual(A, (0, 0))

    def test_time_negative_zero_positive(self):
        for t in (F(-3, 4), F(-7), F(0), F(1, 9), F(5, 2)):
            for x in ((1,), (0,), (-2,)):
                A, _, _ = self.check(C1Z, t, 6, (0,), x)
                if t == 0:                                       # A_N = (b D)^N N! delta_y(x), b = 1
                    D = hop.common_denominator(C1Z)
                    self.assertEqual(A, (D**6 * factorial(6), 0) if x == (0,) else (0, 0))

    def test_d0_the_single_site(self):
        for hops in ([((), F(3, 4), F(0))], [((), F(-2, 7), F(0))], [((), F(0), F(0))], []):
            for t in (F(5, 2), F(0), F(-1, 3)):
                for N in (0, 1, 2, 7, 24):
                    A, w, _ = self.check(hops, t, N, (), (), per_k=N <= 7)
        # P = sum (i t h)^k / k! for H = h: here h = 3/4, t = 2, N = 2: 1 + 3i/2 - 9/8
        self.assertEqual(ref_centre([((), F(3, 4), F(0))], F(2), 2, (), ()), (F(-1, 8), F(3, 2)))

    def test_degree_0_1_odd_and_even(self):
        for N in list(range(0, 10)) + [24, 25]:
            for hops, y, x in ((C1, (0,), (1,)), (C1Z, (2,), (2,)), (C2, (0, 0), (1, 1))):
                if len(y) == 2 and N > 10:
                    continue
                A, _, _ = self.check(hops, F(-3, 4), N, y, x, per_k=N <= 9)
                if N == 0:
                    self.assertEqual(A, (1, 0) if x == y else (0, 0))
        self.check(C2, F(2, 3), 13, (0, 0), (1, 1))

    def test_parity_target_off_the_sublattice_is_exactly_zero(self):
        """Diagonal hops in d = 2 keep every walk on s_1 - s_2 = y_1 - y_2 mod 2; hops of length 2 in d = 1 keep
        it on y + 2Z. A target off the sublattice: the entry is exactly 0 for every k, and the split's two walks
        have disjoint supports at every step."""
        diag = hermitian(((1, 1), "1/2", "1/3"), ((1, -1), "1/5", "-1/7"), centre="2/3")
        two = hermitian(((2,), "1/2", "-1/3"), ((4,), "1/4", "1/9"))
        for hops, y, off, on in ((diag, (3, -1), (4, -1), (5, 1)), (two, (-5,), (-2,), (1,))):
            for N in (0, 1, 2, 5, 8):
                A, w, e = self.check(hops, F(-3, 4), N, y, off, per_k=True)
                self.assertEqual(A, (0, 0))
                self.assertTrue(all(g == (0, 0) for g in w))
                self.assertTrue(all(v == (F(0), F(0)) for v in e))
            A, w, _ = self.check(hops, F(-3, 4), 8, y, on)
            self.assertNotEqual(A, (0, 0))                       # on the sublattice the entry is not 0

    def test_cancellation_to_zero_at_some_depth(self):
        """h(+-1) = (1 +- i)/3, h(0) = 1/3, h(+-2) = -+i/3: W_2(y + 2) = 2 c(0) c(2) + c(1)^2 = -2i + 2i = 0, and
        the split's inner product at k = 2 is a sum of three nonzero terms that cancel."""
        hops = hermitian(((1,), "1/3", "1/3"), ((2,), "0", "-1/3"), centre="1/3")
        y, x = (5,), (7,)
        A, w, e = self.check(hops, F(2, 5), 6, y, x, per_k=True)
        self.assertEqual(w[2], (0, 0))
        self.assertEqual(e[2], (F(0), F(0)))
        self.assertNotEqual(w[1], (0, 0))
        self.assertNotEqual(w[3], (0, 0))
        D = hop.common_denominator(hops)
        c = hop.numerators(hops, D)
        live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
        V1, U1 = hop._walk_step({x: (1, 0)}, live3), hop._walk_step({y: (1, 0)}, live3)
        terms = [hop.gmul(gconj(V1[s]), U1[s]) for s in V1 if s in U1]
        self.assertEqual(len(terms), 3)
        self.assertTrue(all(g != (0, 0) for g in terms))
        self.assertEqual((sum(g[0] for g in terms), sum(g[1] for g in terms)), (0, 0))
        W2 = hop._walk_step(U1, live3)
        self.assertNotIn(x, W2)                                  # the walk dropped the cancelled entry
        for t in (F(-1), F(0), F(3, 7)):
            self.check(hops, t, 9, y, x)

    def test_colliding_paths(self):
        """Offsets with z1 + z2 = z3 (1 + 2 = 3; (1,0) + (0,1) = (1,1)): many paths reach the same site, at one
        depth and across depths."""
        h1 = hermitian(((1,), "1/2", "1/3"), ((2,), "1/4", "-1/5"), ((3,), "-1/6", "1/7"))
        h2 = hermitian(((1, 0), "1/2", "1/3"), ((0, 1), "-1/4", "1/5"), ((1, 1), "1/6", "-1/7"))
        for hops, y, xs, N in ((h1, (0,), [(0,), (3,), (5,), (-7,)], 8), (h2, (1, 1), [(2, 2), (1, 1), (-1, 3)], 6)):
            D = hop.common_denominator(hops)
            c = hop.numerators(hops, D)
            live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
            W2 = hop._walk_step(hop._walk_step({y: (1, 0)}, live3), live3)
            self.assertLess(len(W2), len(live3) ** 2)            # collisions at depth 2
            for x in xs:
                self.check(hops, F(-5, 4), N, y, x, per_k=True)

    def test_zero_coefficients_in_S(self):
        """Entries with coefficient 0 change nothing, in either fast path or the reference."""
        base = hermitian(((1,), "1/2", "1/3"), centre="1/4")
        padded = base + hermitian(((2,), "0", "0"), ((5,), "0", "0"))
        for N in (0, 3, 8):
            for x in ((0,), (1,), (4,), (9,)):
                A0, _, _ = self.check(base, F(-2, 3), N, (1,), x)
                A1, _, _ = self.check(padded, F(-2, 3), N, (1,), x)
                self.assertEqual(A0, A1)
        allzero = hermitian(((1,), "0", "0"), centre="0")
        for N in (0, 1, 4):
            A, w, _ = self.check(allzero, F(3), N, (0,), (0,))
            self.assertEqual(w[1:], [(0, 0)] * N)

    def test_unequal_denominators(self):
        hops = hermitian(((1,), "1/2", "1/3"), ((2,), "3/7", "-1/11"), ((3,), "-5/13", "2/9"), centre="-2/5")
        self.assertEqual(hop.common_denominator(hops), 2 * 3 * 5 * 7 * 9 * 11 * 13 // 3)
        for N in (1, 4, 7):
            for x in ((0,), (2,), (-6,)):
                self.check(hops, F(-11, 6), N, (0,), x, per_k=N <= 4)

    def test_source_equal_to_target(self):
        """x = y: the backend uses one walk for both factors (V_{k/2} is U_{k/2})."""
        for hops, y in ((C1Z, (7,)), (C2, (-3, 4)), (C3, (1, 2, 3)), (REAL2, (0, 0))):
            for N in (0, 1, 2, 3, 6):
                A, w, _ = self.check(hops, F(-3, 4), N, y, y, per_k=True)
                for k in range(0, N + 1, 2):                      # W_{2m}(y) = |U_m|^2 summed: real, >= 0
                    self.assertEqual(w[k][1], 0)
                    self.assertGreaterEqual(w[k][0], 0)

    def test_distant_targets_and_outside_the_reach(self):
        """With max |z| = 2 and N steps the reach is |x - y| <= 2N: at the boundary only the extreme path counts
        (W_N(y + 2N) = c(2)^N), one step beyond the entry is exactly 0."""
        hops = C1Z
        D = hop.common_denominator(hops)
        c2 = dict(hop.numerators(hops, D))[(2,)]
        y = (-4,)
        for N in (1, 2, 5, 8):
            edge = (y[0] + 2 * N,)
            A, w, _ = self.check(hops, F(-3, 4), N, y, edge)
            g = (1, 0)
            for _ in range(N):
                g = hop.gmul(g, c2)
            self.assertEqual(w[N], g)
            self.assertNotEqual(A, (0, 0))
            for far in ((y[0] + 2 * N + 1,), (y[0] - 2 * N - 1,), (y[0] + 1000,)):
                A, w, _ = self.check(hops, F(-3, 4), N, y, far)
                self.assertEqual(A, (0, 0))
        self.check(C2, F(1, 2), 6, (0, 0), (6, 5))               # a far corner of the reach in d = 2
        self.check(C2, F(1, 2), 6, (0, 0), (7, 0))               # just outside along an axis
        self.check(C3, F(1, 2), 4, (0, 0, 0), (4, 0, 0))

    def test_arbitrary_source_and_target(self):
        for hops, y, x, N in ((C1Z, (123,), (118,), 7), (C2, (17, -4), (13, -1), 7), (C2, (-6, 9), (-6, 11), 4),
                              (C3, (-2, 5, 7), (-1, 4, 8), 5), (REAL1, (40,), (37,), 9)):
            self.check(hops, F(7, 3), N, y, x, per_k=True)
            self.check(hops, F(7, 3), N, x, y)                   # source and target exchanged


# ---- mutation controls ----

def split_copy(c, D, a, b, y, x, N, mutation=None):
    """A test-local copy of hop.taylor_numerator_split (with walk_entries_split inlined) carrying one deliberate
    error, chosen by `mutation`: "no-conjugate" (sum V U), "conjugate-on-source" (sum V conj U), "p=q for odd k"
    (p = q = floor(k/2): U is not advanced for odd k), "both-walks-from-source" (V starts at y)."""
    y, x = tuple(y), tuple(x)
    live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
    U = {y: (1, 0)}
    V = {(y if mutation == "both-walks-from-source" else x): (1, 0)}
    Uprev = U
    A = (1, 0) if x == y else (0, 0)
    ia, p = (0, a), (1, 0)
    for k in range(1, N + 1):
        if k % 2:
            Uprev, U = U, hop._walk_step(U, live3)
        elif x == y:
            V = U
        else:
            V = hop._walk_step(V, live3)
        Uk = Uprev if (mutation == "p=q for odd k" and k % 2) else U
        sr = si = 0
        for s, (vr, vi) in V.items():
            u = Uk.get(s)
            if u is None:
                continue
            ur, ui = u
            if mutation == "no-conjugate":
                sr += vr * ur - vi * ui
                si += vr * ui + vi * ur
            elif mutation == "conjugate-on-source":
                sr += vr * ur + vi * ui
                si += vi * ur - vr * ui
            else:
                sr += vr * ur + vi * ui
                si += vr * ui - vi * ur
        f = b * D * k
        p = hop.gmul(ia, p)
        term = hop.gmul(p, (sr, si))
        A = (f * A[0] + term[0], f * A[1] + term[1])
    return A


MUTATIONS = ("no-conjugate", "conjugate-on-source", "p=q for odd k", "both-walks-from-source")


class Mutations(unittest.TestCase):
    def test_the_unmutated_copy_is_faithful(self):
        for hops, t, N, y, x in COMPLEX_CONTROLS + [(REAL1, F(1, 2), 5, (0,), (2,))]:
            args = fast_args(hops, t, N, y, x)
            A = split_copy(*args)
            self.assertEqual(A, hop.taylor_numerator_split(*args))
            self.assertFalse(mismatch(A, hops, t, N, y, x))

    def test_every_mutant_is_detected_on_the_complex_controls(self):
        for mutation in MUTATIONS:
            caught = [mismatch(split_copy(*fast_args(*ctl), mutation=mutation), *ctl) for ctl in COMPLEX_CONTROLS]
            if mutation in ("no-conjugate", "p=q for odd k"):     # sum U_p U_q != sum conj(U_p) U_q also at x = y
                want = [True] * len(COMPLEX_CONTROLS)
            else:   # x = y: the two walks coincide and every W_k(y) is real, so these two are invisible there
                want = [ctl[3] != ctl[4] for ctl in COMPLEX_CONTROLS]
            self.assertEqual(caught, want, mutation)
            self.assertGreaterEqual(sum(caught), 4, mutation)

    def test_the_conjugation_mutants_are_invisible_on_real_stencils(self):
        """Why the complex controls are needed: with real coefficients every walk is real and conj changes
        nothing, so a real control cannot detect a misplaced or missing conjugate (the other mutants it can)."""
        for hops, t, N, y, x in ((REAL1, F(-3, 4), 7, (0,), (3,)), (REAL2, F(1, 2), 6, (1, 1), (0, 3))):
            args = fast_args(hops, t, N, y, x)
            for mutation in ("no-conjugate", "conjugate-on-source"):
                self.assertFalse(mismatch(split_copy(*args, mutation=mutation), hops, t, N, y, x), mutation)
            for mutation in ("p=q for odd k", "both-walks-from-source"):
                self.assertTrue(mismatch(split_copy(*args, mutation=mutation), hops, t, N, y, x), mutation)


# ---- randomised comparison ----

SEED = 20261130
COUNTS = {0: 40, 1: 130, 2: 110, 3: 60}          # 340 inputs
REF_COST_CAP = 150000                              # reference site-hop products per input (keeps the run short)


def random_hermitian(rng, d):
    """A random Hermitian stencil in dimension d: offsets in [-2, 2]^d, coefficient numerators in [-9, 9] over
    denominators in 1..12 (re and im drawn separately), some entries exactly 0, sometimes a real entry at z = 0,
    entries in random order."""
    dens = list(range(1, 13))
    hops = {}
    if d == 0 or rng.random() < 0.5:
        hops[tuple([0] * d)] = (F(rng.randint(-9, 9), rng.choice(dens)), F(0))
    if d == 0 and rng.random() < 0.1:
        hops = {}
    for _ in range(rng.randint(1, 4) if d else 0):
        z = tuple(rng.randint(-2, 2) for _ in range(d))
        mz = tuple(-e for e in z)
        if z in hops or mz in hops:
            continue
        if rng.random() < 0.15:
            re, im = F(0), F(0)
        else:
            re = F(rng.randint(-9, 9), rng.choice(dens))
            im = F(rng.randint(-9, 9), rng.choice(dens)) if z != mz else F(0)   # z = 0: real
        hops[z], hops[mz] = (re, im), (re, -im)
    out = [(z, re, im) for z, (re, im) in hops.items()]
    rng.shuffle(out)
    return out


def ref_cost(hops, N, d):
    m = [max((abs(z[i]) for z, _, _ in hops), default=0) for i in range(d)]
    total = 0
    for k in range(1, N + 1):
        n = 1
        for mi in m:
            n *= 2 * k * mi + 1
        total += n * max(1, len(hops))
    return total


def random_inputs():
    """The fixed-seed corpus: COUNTS[d] inputs in each dimension d, N drawn in 0..24 and lowered until the
    reference costs at most REF_COST_CAP, t of every sign (0 about one time in ten). Targets: equal to the source;
    a sum of up to N offsets of the stencil away (reachable); a random point near the source; y + N z for an offset
    z of largest size (the edge of the reach in that direction); beyond the box of the reach."""
    rng = random.Random(SEED)
    out = []
    for d, n in COUNTS.items():
        for _ in range(n):
            hops = random_hermitian(rng, d)
            N = rng.randint(0, 24)
            while N > 0 and ref_cost(hops, N, d) > REF_COST_CAP:
                N -= 1
            sign = 0 if rng.random() < 0.1 else rng.choice([-1, 1])
            t = F(sign * rng.randint(1, 20), rng.randint(1, 12))
            y = tuple(rng.randint(-30, 30) for _ in range(d))
            offs = [z for z, _, _ in hops]
            m = max((abs(e) for z in offs for e in z), default=0)
            kind = rng.choice(["equal", "walk", "walk", "walk", "near", "edge", "beyond"])
            if kind == "equal" or d == 0 or not offs:
                x = y
            elif kind == "walk":
                x = y
                for _ in range(rng.randint(1, max(1, N))):
                    x = tuple(a + b for a, b in zip(x, rng.choice(offs)))
            elif kind == "near":
                x = tuple(e + rng.randint(-3, 3) for e in y)
            elif kind == "edge":
                z = max(offs, key=lambda z: (max(map(abs, z)), z))
                x = tuple(a + N * b for a, b in zip(y, z))
            else:
                x = tuple(e + rng.choice([-1, 1]) * (N * m + rng.randint(1, 3)) for e in y)
            out.append((hops, t, N, y, x))
    return out


class Randomised(ThreeWay):
    def test_fixed_seed_corpus(self):
        corpus = random_inputs()
        seen = {"d": {0: 0, 1: 0, 2: 0, 3: 0}, "t<0": 0, "t=0": 0, "t>0": 0, "x=y": 0, "zero entry": 0,
                "non-real": 0, "zero result": 0, "nonzero, x != y": 0, "N>=20": 0, "odd N": 0, "even N": 0}
        maxN = {0: 0, 1: 0, 2: 0, 3: 0}
        for hops, t, N, y, x in corpus:
            A, _, _ = self.check(hops, t, N, y, x)
            d = len(y)
            seen["d"][d] += 1
            maxN[d] = max(maxN[d], N)
            seen["t<0" if t < 0 else "t=0" if t == 0 else "t>0"] += 1
            seen["x=y"] += x == y
            seen["zero entry"] += any(re == 0 and im == 0 for _, re, im in hops)
            seen["non-real"] += any(im != 0 for _, _, im in hops)
            seen["zero result"] += A == (0, 0)
            seen["nonzero, x != y"] += A != (0, 0) and x != y
            seen["N>=20"] += N >= 20
            seen["odd N" if N % 2 else "even N"] += 1
        self.assertEqual(len(corpus), sum(COUNTS.values()))
        self.assertEqual(seen["d"], COUNTS)
        for key in ("t<0", "t=0", "t>0", "x=y", "zero entry", "non-real", "zero result", "N>=20", "odd N", "even N"):
            self.assertGreaterEqual(seen[key], 20, (key, seen))
        self.assertGreaterEqual(seen["nonzero, x != y"], 120, seen)
        self.assertEqual(maxN[0], 24)
        self.assertEqual(maxN[1], 24)
        self.assertGreaterEqual(maxN[2], 20)
        self.assertGreaterEqual(maxN[3], 10)


if __name__ == "__main__":
    unittest.main()
