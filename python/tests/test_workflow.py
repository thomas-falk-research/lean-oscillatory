# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Tests of the experimental workflow facade `oscint_cert.workflow` and its exact model `oscint_cert.model` (packet
ADOPT, milestone M1, first slice, with the review round 2 decisions K1 to K8 and the round 3 decisions N1 to N8).
Every invariant has a negative control; the suite is run normally and under -O (the facade's invariants are explicit
tests, not `assert` statements). The worker's limits are exercised with REAL limits where a limit is the subject
(memory at start-up and during a check, the deadline); mocks only stand in for a worker output that the real checker
cannot print."""
import ast
import copy
import dataclasses
import errno
import hashlib
import json
import os
import pickle
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from collections.abc import Mapping, Sequence
from decimal import Decimal
from fractions import Fraction
from unittest import mock

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import oscint_cert                          # noqa: E402
from oscint_cert import api as A            # noqa: E402
from oscint_cert import hop as H            # noqa: E402
from oscint_cert import model as M          # noqa: E402
from oscint_cert import worker as WK        # noqa: E402
from oscint_cert import workflow as W       # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
PACKAGE = os.path.join(HERE, "..", "oscint_cert")
STATEMENTS = os.path.join(HERE, "..", "..", "stamps", "statements.json")
FIXTURES = os.path.join(HERE, "..", "..", "docs", "contract", "fixtures-v0.3")
POSIX = os.name == "posix"


def _read(p):
    with open(p, "rb") as f:
        return f.read()


def sha(b):
    return hashlib.sha256(b).hexdigest()


RAW = _read(STATEMENTS)
PIN = sha(RAW)
LAP1 = M.lattice_laplacian(1)
INF = M.Infinite()
GATE = "hop-entry is gated"


def trust():
    return W.TrustContext.from_bytes(RAW, PIN)


def le_request(t="2", d=1, **kw):
    return W.prepare_entry(M.lattice_laplacian(d), [0] * d, [3] + [0] * (d - 1), t,
                           algorithm=W.ALGORITHM_LATTICE_ENVELOPE, degree=None, boundary=INF, **kw)


def hop_request(t="1/2", degree=12, model=LAP1, **kw):
    return W.prepare_entry(model, [0] * model.d, [1] + [0] * (model.d - 1), t, algorithm=W.ALGORITHM_HOP_ENTRY,
                           degree=degree, digits=20, boundary=INF, **kw)


def complex_stencil():
    return M.InfiniteStencil.of(2, [([1, 0], "1/2", "1/3"), ([-1, 0], "1/2", "-1/3"), ([0, 1], "1/4", "0"),
                                    ([0, -1], "1/4", "0"), ([0, 0], "-1", "0")])


def binding(req=None, tr=None):
    return W._binding(le_request() if req is None else req, trust() if tr is None else tr)


def fifo_for_certificate(select=lambda n: True):
    """Reuses test_worker's technique: the certificate the worker is asked to read is a FIFO with no writer, so the
    worker blocks until its deadline. `select(n)` chooses which (1-based) certificate file becomes a FIFO."""
    real = W._materialize
    count = {"n": 0}

    def fake(path, data):
        if os.path.basename(path) == "certificate.json":
            count["n"] += 1
            if select(count["n"]):
                os.mkfifo(path, 0o600)
                return path
        return real(path, data)
    return mock.patch.object(W, "_materialize", fake)


# ---------------------------------------------------------------------------------------------- the exact model


class ExactRationalTest(unittest.TestCase):
    def test_canonical_form(self):
        for v, nd, text in (("7/2", (7, 2), "7/2"), ("0.25", (1, 4), "1/4"), ("-6/4", (-3, 2), "-3/2"),
                            ("-0", (0, 1), "0"), ("003", (3, 1), "3"), (5, (5, 1), "5"), (-12, (-12, 1), "-12"),
                            (Fraction(3, 6), (1, 2), "1/2"), ("10/5", (2, 1), "2")):
            q = M.ExactRational.of(v)
            self.assertEqual((q.numerator, q.denominator), nd, v)
            self.assertEqual(q.text, text)
            self.assertEqual(q.to_fraction(), Fraction(*nd))
        q = M.ExactRational.of("1/3")
        self.assertIs(M.ExactRational.of(q), q)

    def test_inexact_types_are_refused(self):
        for v in (0.5, 2.0, float("nan"), float("inf"), True, False, Decimal("0.5"), 1j, None, b"1", [1], (1, 2)):
            with self.assertRaises(M.InexactNumberError, msg=repr(v)) as cm:
                M.ExactRational.of(v)
            self.assertIsInstance(cm.exception, M.ModelError)
            self.assertIsInstance(cm.exception, TypeError)

    def test_str_and_int_subclasses_are_refused(self):
        class S(str):
            pass

        class I(int):
            pass
        for v in (S("1/2"), I(3)):
            with self.assertRaises(M.InexactNumberError):
                M.ExactRational.of(v)

    def test_malformed_numerals_are_refused(self):
        for s in ("1e3", "+1", " 1", "1 ", "1/0", "1/-2", "-1/-2", ".5", "5.", "1_000", "١", "0x10", "", "1/2/3",
                  "--1", "1/00", "inf", "NaN", "1.5/2"):
            with self.assertRaises(M.ModelError, msg=repr(s)):
                M.ExactRational.parse(s)

    def test_caps_are_checked_before_any_integer_is_built(self):
        with mock.patch.object(M._R, "parse_rational", side_effect=AssertionError("converted")), \
                mock.patch.object(M._R, "numeral_error", side_effect=AssertionError("scanned")):
            t0 = time.monotonic()
            with self.assertRaisesRegex(M.ModelError, "exceeds the cap"):
                M.ExactRational.parse("7" * 1_000_000)
            self.assertLess(time.monotonic() - t0, 5)
        self.assertEqual(M.ExactRational.parse("9" * 100).numerator, int("9" * 100))  # the cap itself is allowed
        with self.assertRaisesRegex(M.ModelError, "exceeds the cap"):
            M.ExactRational.parse("9" * 101)
        # an integer beyond the cap is refused by comparison, never converted to text (str(10**5000) would raise
        # ValueError under the interpreter's integer-string limit)
        for v in (10 ** 5000, -(10 ** 100), Fraction(10 ** 200, 3), Fraction(1, 10 ** 100)):
            with self.assertRaisesRegex(M.ModelError, "cap"):
                M.ExactRational.of(v)
        # canonical text of at most 100 characters (the contract's input budget): within every cap
        for v in (10 ** 100 - 1, -(10 ** 99 - 1), Fraction(1, 10 ** 98 - 1), Fraction(-(10 ** 47), 10 ** 49 + 1)):
            q = M.ExactRational.of(v)
            self.assertEqual(q.to_fraction(), v)
            self.assertLessEqual(len(q.text), 100)

    def test_canonical_text_within_the_contract_budget(self):
        """K7 / MINOR-3: a value whose canonical numeral exceeds the contract's 100-character input budget is refused
        by the model with a message (the producer would refuse it), whatever form it was given in."""
        cases = ["0." + "1" * 98,                                   # 100 characters given, 198 canonical
                 Fraction(10 ** 100 - 1, 10 ** 100 - 3),            # 100-digit numerator and denominator: 201
                 -(10 ** 100 - 1),                                  # 101 characters with the sign
                 Fraction(1, 10 ** 100 - 1)]                        # 102 characters
        for v in cases:
            with self.assertRaisesRegex(M.ModelError, "canonical numeral has .* characters, more than 100", msg=v):
                M.ExactRational.of(v)
        with self.assertRaisesRegex(M.ModelError, "canonical numeral"):
            M.ExactRational(10 ** 99, 10 ** 99 + 1)  # direct construction too
        # the negation of a positive 100-character value has 101: the conversion refuses it with the same message
        with self.assertRaisesRegex(M.ModelError, "101 characters"):
            M.from_physical_hamiltonian(1, [([0], "9" * 100, "0")])
        # the refusal comes before the producer: a request cannot even be built
        with mock.patch.object(A, "make_certificate", side_effect=AssertionError("producer reached")):
            with self.assertRaises(M.ModelError):
                W.prepare_entry(LAP1, [0], [0], cases[1], algorithm=W.ALGORITHM_LATTICE_ENVELOPE, degree=None,
                                boundary=INF)

    def test_direct_construction_is_validated(self):
        self.assertEqual(M.ExactRational(1, 2).text, "1/2")
        for args, exc in (((2, 4), M.ModelError), ((1, -2), M.ModelError), ((1, 0), M.ModelError),
                          ((0, 5), M.ModelError), ((True, 1), M.InexactNumberError),
                          ((1.0, 1), M.InexactNumberError), ((1, 2.0), M.InexactNumberError)):
            with self.assertRaises(exc, msg=args):
                M.ExactRational(*args)
        with self.assertRaises(M.ModelError):
            dataclasses.replace(M.ExactRational(1, 2), numerator=2)  # replace re-validates: 2/2 is not canonical

    def test_immutable(self):
        q = M.ExactRational.of("1/2")
        with self.assertRaises(dataclasses.FrozenInstanceError):
            q.numerator = 3
        self.assertEqual(-q, M.ExactRational(-1, 2))


class SiteTest(unittest.TestCase):
    def test_site(self):
        coords = [1, -2]
        s = M.Site.of(coords)
        coords[0] = 99  # snapshotted once
        self.assertEqual(s.coords, (1, -2))
        self.assertEqual(s.d, 2)
        self.assertEqual(M.Site.of((10 ** 6,)).coords, (10 ** 6,))
        self.assertIs(type(M.Site.of(s).coords), tuple)

    def test_refused(self):
        for v in ([1.0], [True], [], [1, 2, 3, 4, 5], [10 ** 6 + 1], "12", (x for x in [1]), {1: 2}, [Fraction(1)]):
            with self.assertRaises(M.ModelError, msg=repr(v)):
                M.Site.of(v)
        with self.assertRaises(M.ModelError):
            M.Site([1, 2])  # a list is not stored: the field must be a tuple
        with self.assertRaises(M.ModelError):
            M.Site.of([1], d=2)


class FloatMap(Mapping):
    """A custom Mapping that hides a float behind the exact-looking keys."""

    def __init__(self, data):
        self._d = data

    def __getitem__(self, k):
        return self._d[k]

    def __iter__(self):
        return iter(self._d)

    def __len__(self):
        return len(self._d)


class InfiniteStencilTest(unittest.TestCase):
    def test_hermitian_complex_stencil(self):
        s = complex_stencil()
        self.assertEqual(s.d, 2)
        self.assertEqual(len(s.hops), 5)
        self.assertEqual(s.sign, M.SIGN_CHECKER)
        self.assertEqual(s.m_prime(), Fraction(1, 2) + Fraction(1, 3) + Fraction(1, 2) + Fraction(1, 3) +
                         Fraction(1, 4) + Fraction(1, 4) + 1)

    def test_missing_opposite_is_refused_not_completed(self):
        with self.assertRaisesRegex(M.ModelError, r"no entry with the offset \[-1\].*never completed"):
            M.InfiniteStencil.of(1, [([1], "1/2", "0")])

    def test_non_conjugate_opposite_is_refused(self):
        with self.assertRaisesRegex(M.ModelError, "not the conjugate"):
            M.InfiniteStencil.of(1, [([1], "1/2", "1/3"), ([-1], "1/2", "1/3")])  # im must change sign
        with self.assertRaisesRegex(M.ModelError, "not the conjugate"):
            M.InfiniteStencil.of(1, [([1], "1/2", "0"), ([-1], "1/3", "0")])

    def test_onsite_entry_must_be_real(self):
        with self.assertRaisesRegex(M.ModelError, "not the conjugate"):
            M.InfiniteStencil.of(1, [([0], "1", "1")])

    def test_zero_entries_are_validated_and_kept(self):
        with self.assertRaisesRegex(M.ModelError, r"no entry with the offset \[-2\]"):
            M.InfiniteStencil.of(1, [([1], 1, 0), ([-1], 1, 0), ([2], 0, 0)])  # a zero entry still needs -z
        s = M.InfiniteStencil.of(1, [([2], 0, 0), ([1], 1, 0), ([-2], 0, 0), ([-1], 1, 0)])
        self.assertEqual([h.offset for h in s.hops], [(2,), (1,), (-2,), (-1,)])  # nothing pruned, order kept
        self.assertEqual(set(s.operator()), {(1,), (-1,)})
        p = hop_request(model=s).producer_inputs()
        self.assertEqual(len(p["hops"]), 4)  # the zero entries reach the producer (they change R_N(y))

    def test_structural_defects_are_refused(self):
        cases = [
            (1, [([1], 1, 0), ([1], 1, 0), ([-1], 1, 0)]),  # duplicate offset
            (2, [([1], 1, 0), ([-1], 1, 0)]),                # offset of the wrong length
            (1, [([1001], 1, 0), ([-1001], 1, 0)]),          # offset beyond 1000
            (1, [([1.0], 1, 0), ([-1.0], 1, 0)]),            # a float coordinate
            (1, (e for e in [])),                            # a generator is not snapshotted
            (1, [{"z": [1], "re": 1, "im": 0, "x": 1}]),     # an extra key
            (1, [([1], 1)]),                                 # not a triple
            (1, ["([1], 1, 0)"]),                            # not an entry
            (1, [([[1]], 1, 0), ([[-1]], 1, 0)]),            # malformed nesting of an offset
        ]
        for d, entries in cases:
            with self.assertRaises(M.ModelError, msg=repr(entries)):
                M.InfiniteStencil.of(d, entries)
        for d in (0, 5, True, 1.0, "1"):
            with self.assertRaises(M.ModelError, msg=repr(d)):
                M.InfiniteStencil.of(d, [])

    def test_more_than_64_entries_refused_before_reading_them(self):
        with self.assertRaisesRegex(M.ModelError, "more than 64"):
            M.InfiniteStencil.of(1, [None] * 65)

    def test_inexact_coefficients_are_refused(self):
        for re in (0.5, True, Decimal("0.5")):
            with self.assertRaises(M.InexactNumberError, msg=repr(re)):
                M.InfiniteStencil.of(1, [([1], re, 0), ([-1], re, 0)])
        with self.assertRaises(M.InexactNumberError):  # a custom Mapping with a float inside
            M.InfiniteStencil.of(1, [FloatMap({"z": [1], "re": 0.5, "im": "0"}),
                                     FloatMap({"z": [-1], "re": "1/2", "im": "0"})])

    def test_snapshot_and_immutability(self):
        entries = [[[1], "1/2", "0"], [[-1], "1/2", "0"]]
        s = M.InfiniteStencil.of(1, entries)
        entries[0][1] = "7"
        entries[0][0][0] = 5
        self.assertEqual(s.hops[0].offset, (1,))
        self.assertEqual(s.hops[0].re.text, "1/2")
        with self.assertRaises(dataclasses.FrozenInstanceError):
            s.d = 2
        with self.assertRaises(M.ModelError):
            M.InfiniteStencil(1, list(s.hops))  # a list of hops is not stored
        with self.assertRaises(M.ModelError):
            dataclasses.replace(s, hops=s.hops[:1])  # replace re-validates: the opposite is missing
        self.assertEqual(hash(s), hash(M.InfiniteStencil.of(1, [([1], "1/2", "0"), ([-1], "1/2", "0")])))


class SignConventionTest(unittest.TestCase):
    PHYS = [([1], "1/2", "1/3"), ([-1], "1/2", "-1/3"), ([0], "2", "0")]

    def test_explicit_conversion_negates_every_coefficient(self):
        s = M.from_physical_hamiltonian(1, self.PHYS)
        self.assertEqual(s.sign, M.SIGN_NEGATED_PHYSICAL)
        self.assertEqual([(h.offset, h.re.text, h.im.text) for h in s.hops],
                         [((1,), "-1/2", "-1/3"), ((-1,), "-1/2", "1/3"), ((0,), "-2", "0")])
        back = M.to_physical_hamiltonian(s)
        self.assertEqual([(h.offset, h.re.text, h.im.text) for h in back],
                         [((1,), "1/2", "1/3"), ((-1,), "1/2", "-1/3"), ((0,), "2", "0")])
        p = hop_request(model=s).producer_inputs()
        self.assertEqual(p["hops"][0], {"z": [1], "re": "-1/2", "im": "-1/3"})

    def test_no_implicit_conversion(self):
        s = M.InfiniteStencil.of(1, self.PHYS)
        self.assertEqual(s.sign, M.SIGN_CHECKER)
        self.assertEqual(s.hops[0].re.text, "1/2")
        self.assertEqual(hop_request(model=s).producer_inputs()["hops"][0], {"z": [1], "re": "1/2", "im": "1/3"})

    def test_the_sign_label_cannot_be_forged(self):
        """K7 / MINOR-2: only from_physical_hamiltonian records "negated-physical"; the constructor and
        dataclasses.replace take the coefficients as given."""
        h = M.InfiniteStencil.of(1, [([1], "1", "0"), ([-1], "1", "0"), ([0], "-2", "0")])
        for label in (M.SIGN_NEGATED_PHYSICAL, M.SIGN_CHECKER, object()):
            with self.assertRaisesRegex(M.ModelError, "sign label is not an argument"):
                M.InfiniteStencil(h.d, h.hops, label)
        with self.assertRaises(TypeError):
            M.InfiniteStencil(h.d, h.hops, sign=M.SIGN_NEGATED_PHYSICAL)
        with self.assertRaises((TypeError, ValueError)):  # init=False: replace refuses the field
            dataclasses.replace(h, sign=M.SIGN_NEGATED_PHYSICAL)
        self.assertEqual(M.InfiniteStencil(h.d, h.hops).sign, M.SIGN_CHECKER)
        conv = M.from_physical_hamiltonian(1, [([1], "-1", "0"), ([-1], "-1", "0"), ([0], "2", "0")])
        self.assertEqual(conv.sign, M.SIGN_NEGATED_PHYSICAL)
        self.assertEqual(conv.hops, h.hops)
        self.assertEqual(dataclasses.replace(conv).sign, M.SIGN_CHECKER)  # a replaced stencil is "as given"
        self.assertEqual(dataclasses.replace(conv, hops=h.hops).sign, M.SIGN_CHECKER)
        # what a capsule says follows the label: only the converted stencil is described as converted
        for model, converted in ((h, False), (conv, True)):
            notes = W._model_notes(W.prepare_entry(model, [0], [0], "2", algorithm=W.ALGORITHM_LATTICE_ENVELOPE,
                                                   degree=None, boundary=INF))
            self.assertEqual("from_physical_hamiltonian" in notes[1], converted)

    def test_wrong_sign_is_caught_for_lattice_envelope(self):
        # H_phys = -Delta: through the conversion it is the Laplacian of LS-D; given as h unconverted it is not
        phys = [([1], "-1", "0"), ([-1], "-1", "0"), ([0], "2", "0")]
        conv = M.from_physical_hamiltonian(1, phys)
        self.assertTrue(conv.is_lattice_laplacian())
        W.prepare_entry(conv, [0], [1], "2", algorithm=W.ALGORITHM_LATTICE_ENVELOPE, degree=None, boundary=INF)
        with self.assertRaisesRegex(M.ModelError, "not the lattice Laplacian"):
            W.prepare_entry(M.InfiniteStencil.of(1, phys), [0], [1], "2", algorithm=W.ALGORITHM_LATTICE_ENVELOPE,
                            degree=None, boundary=INF)


class BoundaryTest(unittest.TestCase):
    def test_only_infinite_reaches_the_producer(self):
        self.assertEqual(M.domain_of(INF), {"type": "infinite"})
        with mock.patch.object(A, "make_certificate", side_effect=AssertionError("producer reached")):
            for b in (M.Periodic((4,)), M.OpenBox((0,), (9,))):
                with self.assertRaises(M.UnsupportedBoundary, msg=repr(b)):
                    W.prepare_entry(LAP1, [0], [1], "1/2", algorithm=W.ALGORITHM_HOP_ENTRY, degree=4, boundary=b)
                with self.assertRaises(M.UnsupportedBoundary):
                    dataclasses.replace(hop_request(), boundary=b)

    def test_variants_are_distinct_and_validated(self):
        self.assertNotEqual(M.Periodic((4,)), M.OpenBox((0,), (3,)))
        with self.assertRaises(TypeError):
            M.Boundary()
        for make in (lambda: M.Periodic((0,)), lambda: M.Periodic([4]), lambda: M.Periodic(()),
                     lambda: M.OpenBox((1,), (0,)), lambda: M.OpenBox((0, 0), (1,)), lambda: M.Periodic((1.5,))):
            with self.assertRaises(M.ModelError):
                make()
        for v in ("infinite", {"type": "infinite"}, None):
            with self.assertRaises(M.ModelError):
                M.domain_of(v)

    def test_boundary_has_no_default(self):
        with self.assertRaises(TypeError):
            W.prepare_entry(LAP1, [0], [1], "1/2", algorithm=W.ALGORITHM_HOP_ENTRY, degree=4)


# ---------------------------------------------------------------------------------------------- the request


class RequestTest(unittest.TestCase):
    def test_hop_entry_inputs(self):
        r = hop_request(model=complex_stencil(), t="-3/4", tolerance="1/1000")
        self.assertEqual(r.kind, "hop-entry")
        self.assertEqual(r.check_digits, 30)
        self.assertEqual(r.producer_inputs(), {
            "d": 2, "t": "-3/4", "degree": 12, "source": [0, 0], "target": [1, 0], "domain": {"type": "infinite"},
            "digits": 20, "hops": [{"z": [1, 0], "re": "1/2", "im": "1/3"}, {"z": [-1, 0], "re": "1/2", "im": "-1/3"},
                                   {"z": [0, 1], "re": "1/4", "im": "0"}, {"z": [0, -1], "re": "1/4", "im": "0"},
                                   {"z": [0, 0], "re": "-1", "im": "0"}]})
        self.assertEqual(le_request(t="0.5").producer_inputs(), {"d": 1, "t": "1/2"})

    def test_tolerance_never_reaches_producer_or_checker(self):
        reg = A.PinnedRegistry.from_bytes(RAW, PIN)
        a, b = hop_request(), hop_request(tolerance="1/1000000")
        self.assertNotIn("tolerance", json.dumps(b.producer_inputs()))
        self.assertEqual(A.make_certificate("hop-entry", a.producer_inputs(), reg),
                         A.make_certificate("hop-entry", b.producer_inputs(), reg))
        oa, ob = W.execute_entry(a, trust()), W.execute_entry(b, trust())
        self.assertEqual((oa.certificate, oa.verdict_bytes), (ob.certificate, ob.verdict_bytes))

    def test_explicit_arguments(self):
        with self.assertRaises(TypeError):  # algorithm and degree have no default
            W.prepare_entry(LAP1, [0], [1], "1/2", degree=4, boundary=INF)
        with self.assertRaises(TypeError):
            W.prepare_entry(LAP1, [0], [1], "1/2", algorithm=W.ALGORITHM_HOP_ENTRY, boundary=INF)

    def test_refusals(self):
        H_ = W.ALGORITHM_HOP_ENTRY
        L_ = W.ALGORITHM_LATTICE_ENVELOPE
        cases = [
            dict(algorithm="hop-entry", degree=4),  # the kind is not an algorithm tag
            dict(algorithm=H_, degree=257), dict(algorithm=H_, degree=-1), dict(algorithm=H_, degree=True),
            dict(algorithm=H_, degree=None), dict(algorithm=H_, degree=4, digits=0),
            dict(algorithm=H_, degree=4, digits=101), dict(algorithm=L_, degree=4), dict(algorithm=L_, degree=None,
                                                                                         digits=5),
            dict(algorithm=H_, degree=4, tolerance="0"), dict(algorithm=H_, degree=4, tolerance="-1/2"),
            dict(algorithm=H_, degree=4, unit_metadata="x" * 300), dict(algorithm=H_, degree=4, unit_metadata="a\nb"),
        ]
        for kw in cases:
            with self.assertRaises(M.ModelError, msg=repr(kw)):
                W.prepare_entry(LAP1, [0], [1], "1/2", boundary=INF, **kw)
        with self.assertRaises(M.ModelError):  # source of the wrong dimension
            W.prepare_entry(LAP1, [0, 0], [1], "1/2", algorithm=H_, degree=4, boundary=INF)
        with self.assertRaises(M.InexactNumberError):
            W.prepare_entry(LAP1, [0], [1], 0.5, algorithm=H_, degree=4, boundary=INF)
        with self.assertRaises(M.ModelError):  # lattice-envelope needs the Laplacian of LS-D
            W.prepare_entry(complex_stencil(), [0, 0], [1, 0], "2", algorithm=L_, degree=None, boundary=INF)
        with self.assertRaises(M.ModelError):
            W.prepare_entry({"d": 1}, [0], [1], "2", algorithm=L_, degree=None, boundary=INF)

    def test_negative_time_is_a_valid_input(self):
        self.assertEqual(hop_request(t="-1/2").producer_inputs()["t"], "-1/2")
        self.assertEqual(le_request(t="-2").time.text, "-2")

    def test_request_json_is_canonical(self):
        r = hop_request(tolerance="1/1000")
        b = r.to_json_bytes()
        self.assertEqual(b, hop_request(tolerance="0.001").to_json_bytes())
        obj = json.loads(b)
        self.assertEqual(obj["producer_inputs"], r.producer_inputs())
        self.assertEqual(obj["tolerance"], "1/1000")
        self.assertIn("never given to the producer or the checker", obj["tolerance_role"])
        self.assertTrue(r.model_id().startswith("sha256:"))


# ---------------------------------------------------------------------------------------------- trust


def fixture_trust(acceptance=True):
    reg = _read(os.path.join(FIXTURES, "statements.json"))
    if not acceptance:
        return W.TrustContext.from_bytes(reg, sha(reg))
    acc = _read(os.path.join(FIXTURES, "m-lsd.json"))
    return W.TrustContext.from_bytes(reg, sha(reg), acceptance_raw=acc, expected_acceptance_sha256=sha(acc))


class TrustContextTest(unittest.TestCase):
    def test_pinned_from_raw_bytes_and_an_expected_hash(self):
        t = W.TrustContext.from_bytes(bytearray(RAW), PIN.upper())
        self.assertTrue(t.registry.pinned)
        self.assertEqual((t.registry_sha256, t.expected_registry_sha256, t.pin_origin),
                         (PIN, PIN, W.PIN_EXPECTED_GIVEN))
        self.assertEqual(t.registry_bytes, RAW)
        self.assertIsNone(t.acceptance)
        self.assertEqual(W.TrustContext.local_self_pin(RAW).pin_origin, W.PIN_LOCAL_SELF)

    def test_mismatched_registry_hash_is_refused(self):
        wrong = ("0" if PIN[0] != "0" else "1") + PIN[1:]
        with self.assertRaises(A.RegistryError):
            W.TrustContext.from_bytes(RAW, wrong)
        with self.assertRaises(A.RegistryError):
            W.TrustContext.from_bytes(RAW + b" ", PIN)

    def test_no_unpinned_registry_and_no_digest_map(self):
        with self.assertRaises(A.UsageError):
            W.TrustContext.from_bytes(RAW, None)
        with self.assertRaises(A.UsageError):
            W.TrustContext.from_bytes({"LS-D": "c7b1f69b"}, PIN)
        with self.assertRaises(A.UsageError):
            W.TrustContext.from_bytes(RAW, {"statements": PIN})
        with self.assertRaises(A.UsageError):
            W.TrustContext.from_bytes(RAW, PIN, acceptance_raw=b"{}")  # the acceptance pin is missing

    def test_guarded_like_a_registry(self):
        t = trust()
        with self.assertRaises(TypeError):
            W.TrustContext()
        with self.assertRaises(TypeError):
            type("Sub", (W.TrustContext,), {})
        with self.assertRaises(dataclasses.FrozenInstanceError):
            t._registry = None
        with self.assertRaises(TypeError):
            pickle.dumps(t)

    def test_acceptance(self):
        t = fixture_trust()
        self.assertIsNotNone(t.acceptance)
        acc = _read(os.path.join(FIXTURES, "m-lsd.json"))
        self.assertEqual(t.acceptance_sha256, sha(acc))
        reg = _read(os.path.join(FIXTURES, "statements.json"))
        with self.assertRaises(A.AcceptanceError):
            W.TrustContext.from_bytes(reg, sha(reg), acceptance_raw=acc, expected_acceptance_sha256="0" * 64)
        with self.assertRaises(A.AcceptanceError):  # a manifest that names another statement list
            W.TrustContext.from_bytes(RAW, PIN, acceptance_raw=acc, expected_acceptance_sha256=sha(acc))
        with self.assertRaises(A.AcceptanceError):  # an expected SHA-256 that is not 64 hexadecimal characters
            W.TrustContext.from_bytes(reg, sha(reg), acceptance_raw=acc, expected_acceptance_sha256=sha(acc)[:10])


# ---------------------------------------------------------------------------------------------- outcomes


class OutcomeTest(unittest.TestCase):
    def outcomes(self):
        b = binding()
        v = W.execute_entry(le_request(), trust())
        lim = W.WorkerLimits(1.0)
        return [v, W.TransportFailure(binding=b, diagnostic="x"),
                W.WorkerLimit(binding=b, kind="timeout", diagnostic="", exit_code=None, certificate=b"{}", limits=lim),
                W.ProducerFailure(binding=b, error="ProducerError", diagnostic="x"),
                W.NotRun(binding=b, reason="budget", detail="x"), W.FacadeError(binding=b, kind="os-error",
                                                                                 diagnostic="x")]

    def test_no_outcome_is_truthy_and_only_a_verdict_has_a_status(self):
        tags = set()
        self.assertIn(W.FacadeError, W._OUTCOMES)
        for o in self.outcomes():
            with self.assertRaises(TypeError, msg=type(o).__name__):
                bool(o)
            with self.assertRaises(TypeError):
                if o:
                    pass
            tags.add(o.tag)
            self.assertEqual(hasattr(o, "status"), type(o) is W.Verdict, type(o).__name__)
        self.assertEqual(len(tags), 6)  # disjoint variants
        self.assertEqual(tags, set(W.OUTCOME_TAGS))

    def test_no_facade_object_has_a_truth_value(self):
        """K8: requests, bindings, batch items and trust contexts raise on bool() as outcomes, plans and reports do."""
        r = le_request()
        item = W.BatchItem(0, r, W.NotRun(binding=binding(), reason="budget", detail="x"))
        for obj in (r, binding(), item, trust(), fixture_trust()):
            with self.assertRaises(TypeError, msg=type(obj).__name__):
                bool(obj)
        with self.assertRaises(TypeError):
            [i for i in (item,) if i]

    def test_the_base_is_abstract(self):
        with self.assertRaises(TypeError):
            W.RunOutcome(binding=binding())

    def test_a_verdict_cannot_be_fabricated(self):
        """K1: the public constructor and dataclasses.replace raise TypeError (a module-private token); behind the
        token (the facade's own path) the consistency checks still hold."""
        v = W.execute_entry(le_request(), trust())
        fields = dict(binding=v.binding, route="in-process", result=v.result, certificate=v.certificate,
                      verdict_bytes=v.verdict_bytes)
        with self.assertRaisesRegex(TypeError, "made only by oscint_cert.workflow"):
            W.Verdict(**fields)  # even with every field genuine
        with self.assertRaises(TypeError):
            W.Verdict(_token=object(), **fields)
        for change in (dict(elapsed_ms=1), dict(binding=binding(le_request(t="3"))), dict()):
            with self.assertRaises(TypeError, msg=change):
                dataclasses.replace(v, **change)
        self.assertIs(copy.copy(v), v)
        self.assertIs(copy.deepcopy(v), v)
        with self.assertRaises(TypeError):
            pickle.dumps(v)
        fake = type("FakeResult", (), {"status": v.status, "certificate_sha256": v.result.certificate_sha256})()
        common = dict(binding=v.binding, route="in-process", _token=W._TOKEN)
        with self.assertRaises(A.UsageError):
            W.Verdict(result=fake, certificate=v.certificate, verdict_bytes=v.verdict_bytes, **common)
        with self.assertRaises(A.UsageError):  # other certificate bytes
            W.Verdict(result=v.result, certificate=v.certificate + b" ", verdict_bytes=v.verdict_bytes, **common)
        with self.assertRaises(A.UsageError):  # other verdict bytes
            W.Verdict(result=v.result, certificate=v.certificate,
                      verdict_bytes=v.verdict_bytes.replace(b"CERTIFIED", b"REJECTED"), **common)
        with self.assertRaises(A.UsageError):  # route "worker" without limits
            W.Verdict(binding=v.binding, route="worker", result=v.result, certificate=v.certificate,
                      verdict_bytes=v.verdict_bytes, _token=W._TOKEN)
        with self.assertRaises(A.UsageError):  # a verdict against another statement list than the binding's
            W.Verdict(binding=binding(tr=fixture_trust(False)), route="in-process", result=v.result,
                      certificate=v.certificate, verdict_bytes=v.verdict_bytes, _token=W._TOKEN)
        with self.assertRaises(A.UsageError):  # a 0.2 verdict under a binding of contract 0.3
            W.Verdict(binding=binding(tr=fixture_trust()), route="in-process", result=W.execute_entry(
                le_request(), fixture_trust(False)).result, certificate=W.execute_entry(
                le_request(), fixture_trust(False)).certificate, verdict_bytes=W.execute_entry(
                le_request(), fixture_trust(False)).verdict_bytes, _token=W._TOKEN)

    def test_a_binding_is_derived_never_supplied(self):
        """K1 / K5: RunBinding cannot be called or replaced; the facade derives it from the request, the trust
        context and the CheckResult, and a CheckResult that disagrees with the trust context raises."""
        b = binding()
        args = (b.request_sha256, b.registry_sha256, b.expected_registry_sha256, b.acceptance_sha256,
                b.expected_acceptance_sha256, b.pin_origin, b.contract, b.check_digits)
        with self.assertRaisesRegex(TypeError, "derived"):
            W.RunBinding(*args)
        with self.assertRaises(TypeError):
            W.RunBinding(*args, _token=object())
        for change in (dict(contract="0.3"), dict()):
            with self.assertRaises(TypeError):
                dataclasses.replace(b, **change)
        with self.assertRaises(TypeError):
            pickle.dumps(b)
        self.assertIs(copy.copy(b), b)
        self.assertEqual(b, W._binding(le_request(), trust()))
        # a result of the context without acceptance (format 0.2) under the context with one: refused at derivation
        r02 = W.execute_entry(le_request(d=2, t="-5/2"), fixture_trust(False)).result
        with self.assertRaisesRegex(W.WorkflowDefect, "disagrees with the trust context"):
            W._binding(le_request(d=2, t="-5/2"), fixture_trust(), r02)
        r03 = W.execute_entry(le_request(d=2, t="-5/2"), fixture_trust()).result
        with self.assertRaisesRegex(W.WorkflowDefect, "disagrees with the trust context"):
            W._binding(le_request(d=2, t="-5/2"), fixture_trust(False), r03)
        with self.assertRaisesRegex(W.WorkflowDefect, "disagrees with the trust context"):  # another statement list
            W._binding(le_request(d=2, t="-5/2"), trust(), W.execute_entry(le_request(d=2, t="-5/2"),
                                                                         fixture_trust(False)).result)
        self.assertEqual(W._binding(le_request(d=2, t="-5/2"), fixture_trust(), r03),
                         W._binding(le_request(d=2, t="-5/2"), fixture_trust()))
        # in execute_entry: a checker result of another trust context is a defect, never a Verdict
        real = A.verify_bytes
        with mock.patch.object(A, "verify_bytes", lambda raw, registry, **kw: real(raw, registry, digits=kw["digits"])):
            with self.assertRaisesRegex(W.WorkflowDefect, "disagrees with the trust context"):
                W.execute_entry(le_request(d=2, t="-5/2"), fixture_trust())

    def test_variants_validate_their_fields(self):
        b = binding()
        lim = W.WorkerLimits(1.0)
        for make in (lambda: W.WorkerLimit(binding=b, kind="slow", diagnostic="", exit_code=None, certificate=b"",
                                           limits=lim),
                     lambda: W.NotRun(binding=b, reason="rejected", detail=""),
                     lambda: W.TransportFailure(binding=b, code=1, diagnostic=""),
                     lambda: W.ProducerFailure(binding=b, error="E", diagnostic="x" * 5000),
                     lambda: W.NotRun(binding=b, reason="budget", detail="", elapsed_ms=-1),
                     lambda: W.NotRun(binding="b", reason="budget", detail=""),
                     lambda: W.FacadeError(binding=b, kind="other", diagnostic=""),
                     lambda: W.FacadeError(binding=b, kind="defect", diagnostic="x" * 5000)):
            with self.assertRaises(A.UsageError):
                make()
        for t in (0, -1, float("nan"), float("inf"), True, "1"):
            with self.assertRaises(A.UsageError, msg=repr(t)):
                W.WorkerLimits(t)
        for m in (0, W.WORKER_MIN_MEMORY - 1, True, float(1 << 30), 1 << 63, (1 << 64) - 1, 1 << 64):
            with self.assertRaises(A.UsageError, msg=repr(m)):
                W.WorkerLimits(1.0, m)
        # round 3, NIT: 2^63 - 1 is the largest limit (from 2^63 on, setrlimit overflows or, at 2^64 - 1, means none)
        self.assertEqual(W.WORKER_MAX_MEMORY, (1 << 63) - 1)
        self.assertEqual(W.WorkerLimits(1.0, W.WORKER_MAX_MEMORY).to_json()["memory_bytes"], (1 << 63) - 1)

    def test_no_outcome_type_and_no_binding_can_be_subclassed(self):
        """Round 3, N3 (attack a12, cases 3a and 3b): a subclass of Verdict (or of any outcome type, or of
        RunBinding) could skip the checks of __post_init__ and still pass isinstance; every such class statement
        raises TypeError."""
        for base in (W.RunOutcome,) + W._OUTCOMES:
            with self.assertRaisesRegex(TypeError, "cannot be subclassed", msg=base.__name__):
                type("Sub", (base,), {})
        with self.assertRaisesRegex(TypeError, "cannot be subclassed"):
            class EvilVerdict(W.Verdict):  # noqa: F841 -- a12 case 3a
                def __post_init__(self, _token):
                    pass
        with self.assertRaisesRegex(TypeError, "cannot be subclassed"):
            class EvilBinding(W.RunBinding):  # noqa: F841 -- a12 case 3b
                def __post_init__(self, _token):
                    pass
        with self.assertRaisesRegex(TypeError, "cannot be subclassed"):
            type("Sub", (W.RunBinding,), {})
        self.assertEqual(W.OUTCOME_TAGS, ("verdict", "transport-failure", "worker-limit", "producer-failure",
                                          "not-run", "facade-error"))

    def test_the_facade_writes_no_status(self):
        """No string in the facade's code (docstrings aside) names a status: CERTIFIED, REJECTED or UNRESOLVED
        reaches an outcome or a capsule only inside the bytes the checker returned."""
        for name in ("workflow.py", "model.py"):
            with open(os.path.join(PACKAGE, name), encoding="utf-8") as f:
                tree = ast.parse(f.read())
            docs = set()
            for node in ast.walk(tree):
                if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef)) and node.body and \
                        isinstance(node.body[0], ast.Expr) and isinstance(node.body[0].value, ast.Constant):
                    docs.add(id(node.body[0].value))
            for status in ("CERTIFIED", "REJECTED", "UNRESOLVED"):
                found = [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and
                         isinstance(n.value, str) and status in n.value and id(n) not in docs]
                self.assertEqual(found, [], (name, status))


# ---------------------------------------------------------------------------------------------- execute_entry


class ExecuteEntryTest(unittest.TestCase):
    def test_lattice_envelope_is_certified_on_identical_bytes(self):
        r = le_request()
        o = W.execute_entry(r, trust())
        self.assertIs(type(o), W.Verdict)
        self.assertEqual(o.status, "CERTIFIED")
        self.assertEqual(o.exit_code, 0)
        self.assertEqual(o.route, "in-process")
        self.assertEqual(o.result.certificate_sha256, sha(o.certificate))
        self.assertEqual(o.verdict_bytes, o.result.verdict_json.encode())
        self.assertEqual(o.result.verdict["statement"]["label"], "LS-D")
        self.assertEqual(json.loads(o.certificate)["inputs"], r.producer_inputs())
        self.assertEqual(o.binding, W._binding(r, trust()))
        # the checker run independently on the same bytes gives the same verdict text
        self.assertEqual(A.verify_bytes(o.certificate, A.PinnedRegistry.from_bytes(RAW, PIN)).verdict_json,
                         o.result.verdict_json)

    def test_negative_time(self):
        self.assertEqual(W.execute_entry(le_request(t="-2", d=3), trust()).status, "CERTIFIED")
        self.assertEqual(W.execute_entry(hop_request(t="-1/2"), trust()).status, "UNRESOLVED")

    def test_hop_entry_is_unresolved_by_the_gate(self):
        o = W.execute_entry(hop_request(model=complex_stencil()), trust())
        self.assertIs(type(o), W.Verdict)
        self.assertEqual(o.status, "UNRESOLVED")
        self.assertTrue(any(GATE in x for x in o.result.reasons), o.result.reasons)

    def test_identical_bytes_are_enforced(self):
        real = A.verify_bytes

        def other_bytes(raw, registry, **kw):
            return real(raw + b"\n", registry, **kw)
        with mock.patch.object(A, "verify_bytes", other_bytes):
            with self.assertRaisesRegex(W.WorkflowDefect, "not the bytes the producer wrote"):
                W.execute_entry(le_request(), trust())

    def test_producer_failure(self):
        o = W.execute_entry(le_request(t="0"), trust())  # LS-D excludes t = 0: the producer writes nothing
        self.assertIs(type(o), W.ProducerFailure)
        self.assertEqual(o.error, "ProducerError")
        self.assertIn("t = 0", o.diagnostic)
        self.assertFalse(hasattr(o, "status"))

    def test_transport_failure_is_not_a_verdict(self):
        big = b" " * (A.CERT_LIMIT + 1)
        with mock.patch.object(A, "make_certificate", return_value=big):
            o = W.execute_entry(le_request(), trust())
        self.assertIs(type(o), W.TransportFailure)
        self.assertEqual(o.code, 3)
        self.assertEqual(o.certificate, big)
        self.assertFalse(hasattr(o, "status"))

    def test_contract_03_with_acceptance(self):
        o = W.execute_entry(le_request(t="-5/2", d=2), fixture_trust())
        self.assertEqual((o.status, o.binding.contract), ("CERTIFIED", "0.3"))
        self.assertEqual(json.loads(o.certificate)["format"], "oscint-certificate/0.3")
        self.assertEqual((o.result.verdict["format"], o.result.verdict["accepted"]), ("oscint-verdict/0.3", True))
        o = W.execute_entry(le_request(), fixture_trust(acceptance=False))  # no acceptance: format 0.2
        self.assertEqual((o.status, o.binding.contract), ("CERTIFIED", "0.2"))
        o = W.execute_entry(hop_request(), fixture_trust())  # HOP-E is not in the manifest: rule 7
        self.assertEqual(o.status, "UNRESOLVED")

    def test_wrong_argument_types(self):
        for args in (({"algorithm": "x"}, trust()), (le_request(), {"registry": PIN}), (le_request(), None)):
            with self.assertRaises(A.UsageError):
                W.execute_entry(*args)
        with self.assertRaises(A.UsageError):
            W.execute_entry(le_request(), trust(), worker_limits={"timeout_s": 1})


@unittest.skipUnless(POSIX, "the worker uses POSIX resource limits")
class WorkerRouteTest(unittest.TestCase):
    def test_verdict_through_the_worker(self):
        o = W.execute_entry(le_request(), trust(), worker_limits=W.WorkerLimits(60.0))
        self.assertIs(type(o), W.Verdict)
        self.assertEqual((o.status, o.route), ("CERTIFIED", "worker"))
        self.assertEqual(o.verdict_bytes, W.execute_entry(le_request(), trust()).verdict_bytes)
        o = W.execute_entry(le_request(d=2, t="-5/2"), fixture_trust(), worker_limits=W.WorkerLimits(60.0))
        self.assertEqual((o.status, o.route, o.binding.contract), ("CERTIFIED", "worker", "0.3"))
        o = W.execute_entry(hop_request(), trust(), worker_limits=W.WorkerLimits(60.0))
        self.assertEqual((o.status, o.route), ("UNRESOLVED", "worker"))

    def test_worker_outcomes_map_to_non_verdicts(self):
        cases = {"transport": W.TransportFailure, "timeout": W.WorkerLimit, "memory": W.WorkerLimit,
                 "crash": W.WorkerLimit}
        for kind, cls in cases.items():
            wo = WK.WorkerOutcome(kind, 3 if kind == "transport" else None, None, "diagnostic")
            with mock.patch.object(WK, "check_in_worker", return_value=wo):
                o = W.execute_entry(le_request(), trust(), worker_limits=W.WorkerLimits(5.0))
            self.assertIs(type(o), cls, kind)
            self.assertFalse(hasattr(o, "status"))
            if cls is W.WorkerLimit:
                self.assertEqual(o.kind, kind)
        with mock.patch.object(WK, "check_in_worker", return_value=WK.WorkerOutcome("other", None, None, "")):
            with self.assertRaises(W.WorkflowDefect):
                W.execute_entry(le_request(), trust(), worker_limits=W.WorkerLimits(5.0))

    def worker_says(self, v, exit_code=0, raw=None, req=None, tr=None):
        """execute_entry with the worker replaced by one that printed the verdict object `v` (in the checker's
        format, unless `raw` gives other bytes) with `exit_code`."""
        out = raw if raw is not None else (json.dumps(v, indent=1, sort_keys=True) + "\n").encode()
        wo = WK.WorkerOutcome("verdict", exit_code, v, "", out)
        with mock.patch.object(WK, "check_in_worker", return_value=wo):
            return W.execute_entry(le_request() if req is None else req, trust() if tr is None else tr,
                                   worker_limits=W.WorkerLimits(5.0))

    def test_the_worker_route_builds_the_verdict_from_the_workers_bytes(self):
        """K3: with worker_limits verify_bytes never runs in this process; the CheckResult is the checker's own
        constructor on the worker's printed bytes, which are exactly the verdict's bytes."""
        good = W.execute_entry(le_request(), trust())
        with mock.patch.object(A, "verify_bytes", side_effect=AssertionError("verify_bytes ran in the parent")):
            o = W.execute_entry(le_request(), trust(), worker_limits=W.WorkerLimits(60.0))
            self.assertIs(type(o), W.Verdict)
            self.assertEqual((o.status, o.route, o.verdict_bytes), ("CERTIFIED", "worker", good.verdict_bytes))
            o = self.worker_says(json.loads(good.verdict_bytes))
            self.assertEqual((o.status, o.route), ("CERTIFIED", "worker"))

    def test_the_worker_byte_check_alone(self):
        """K8 / MINOR-7: an isolated control of the worker-route byte check: a verdict in the checker's format,
        consistent in every other respect, about other bytes."""
        v = json.loads(W.execute_entry(le_request(t="3"), trust()).verdict_bytes)  # a genuine verdict, other bytes
        with self.assertRaisesRegex(W.WorkflowDefect, "not about the bytes the producer wrote"):
            self.worker_says(v)

    def test_the_worker_verdict_must_name_the_requests_kind(self):
        """Round 3, N7 (attack a13): a verdict in the checker's format, about these bytes, of this trust context,
        with the right exit code, but naming another kind (or none) is a defect, never a Verdict."""
        v = json.loads(W.execute_entry(le_request(), trust()).verdict_bytes)
        for kind in ("hop-entry", None):
            with self.assertRaisesRegex(W.WorkflowDefect, "not about the request's kind", msg=kind):
                self.worker_says(dict(v, kind=kind))  # printed exactly as the checker prints a verdict
        o = self.worker_says(v)  # the genuine verdict (the control)
        self.assertEqual((type(o), o.status, o.result.verdict["kind"]), (W.Verdict, "CERTIFIED", "lattice-envelope"))

    def test_under_contract_03_accepted_must_be_coherent_with_the_status(self):
        """Round 3, N7 (attack a13): under contract 0.3, `accepted` is null, true or false, and a CERTIFIED verdict
        (exit code 0) has `accepted` true (rule 7); otherwise the worker's verdict is a defect."""
        req, tr = le_request(d=2, t="-5/2"), fixture_trust()
        v3 = json.loads(W.execute_entry(req, tr).verdict_bytes)
        self.assertEqual((v3["status"], v3["accepted"]), ("CERTIFIED", True))
        cases = [(dict(v3, accepted=False), 0), (dict(v3, accepted=None), 0), (dict(v3, accepted=1), 0),
                 (dict(v3, status="REJECTED", reasons=["x"], accepted="yes"), 1)]
        for obj, code in cases:
            with self.assertRaisesRegex(W.WorkflowDefect, "accepted", msg=(obj["status"], obj["accepted"])):
                self.worker_says(obj, code, req=req, tr=tr)
        # coherent: REJECTED with accepted false or null, UNRESOLVED with accepted true, and the genuine verdict
        for obj, code, status in ((dict(v3, status="REJECTED", reasons=["x"], accepted=False), 1, "REJECTED"),
                                  (dict(v3, status="REJECTED", reasons=["x"], accepted=None), 1, "REJECTED"),
                                  (dict(v3, status="UNRESOLVED", reasons=["x"]), 2, "UNRESOLVED"),
                                  (v3, 0, "CERTIFIED")):
            o = self.worker_says(obj, code, req=req, tr=tr)
            self.assertEqual((type(o), o.status), (W.Verdict, status))

    def test_a_memory_error_reported_as_a_transport_error_is_a_worker_limit(self):
        """Round 3, N1 (attack a18), with REAL limits under a contract 0.3 trust: the heavy certificate of attack a4
        makes the worker's checker run out of memory while it chooses the verdict format; with acceptance pins the
        checker reports that as a transport error (exit 3, "internal failure of the checker: MemoryError"), which is
        a WorkerLimit "memory", never a TransportFailure. Limits are swept: the window in which the format choice
        fails depends on the platform (52 to 64 MiB on CPython 3.13, Linux x86-64, observed)."""
        tr = fixture_trust()
        req = le_request(d=2, t="-5/2")
        o = W.execute_entry(req, tr)
        cert = json.loads(o.certificate)
        cert["producer"] = [{} for _ in range(((1 << 20) - len(json.dumps(cert)) - 64) // 3)]
        heavy = json.dumps(cert, separators=(",", ":")).encode()
        self.assertIsNone(W._certificate_problem(heavy, req, tr))  # a certificate of the request
        seen = {}
        with mock.patch.object(A, "make_certificate", return_value=heavy):
            for mib in (48, 52, 56, 60, 64, 72, 80):
                r = W.execute_entry(req, tr, worker_limits=W.WorkerLimits(60.0, mib << 20))
                self.assertIsNot(type(r), W.TransportFailure, (mib, getattr(r, "diagnostic", "")[-200:]))
                self.assertFalse(hasattr(r, "status") and r.status == "CERTIFIED", mib)
                seen[mib] = (type(r).__name__, getattr(r, "kind", None), getattr(r, "exit_code", None))
        exit3 = [m for m, (name, kind, code) in seen.items() if code == 3]
        if not exit3:
            self.skipTest(f"no limit reached the format choice on this platform: {seen}")
        for m in exit3:
            self.assertEqual(seen[m][:2], ("WorkerLimit", "memory"), seen)

    def test_a_worker_verdict_that_is_not_the_checkers_is_a_defect(self):
        good = W.execute_entry(le_request(), trust())
        v = json.loads(good.verdict_bytes)
        text = good.verdict_bytes
        cases = [
            ("exit code", dict(v), 1, None),                                       # exit 1 for CERTIFIED
            ("format", dict(v), 0, text.replace(b"\n", b"\r\n")),                # not as the checker prints it
            ("format", dict(v), 0, text + b" "),
            ("format", dict(v), 0, text.replace(b'{', b'{"format": "x", ', 1)),    # a duplicate key
            ("format", dict(v, extra=1), 0, None),                                  # not the key set
            ("format", dict(v, status="VALID"), 0, None),
            ("format", dict(v, format="oscint-verdict/9"), 0, None),
            ("trust context", dict(v, statements_sha256="0" * 64), 0, None),
            ("trust context", dict(v, statements_pinned=False), 0, None),
        ]
        for why, obj, code, raw in cases:
            with self.assertRaisesRegex(W.WorkflowDefect, why, msg=(why, raw is None)):
                self.worker_says(obj, code, raw)
        with self.assertRaisesRegex(W.WorkflowDefect, "format"):  # no bytes at all
            with mock.patch.object(WK, "check_in_worker", return_value=WK.WorkerOutcome("verdict", 0, v, "")):
                W.execute_entry(le_request(), trust(), worker_limits=W.WorkerLimits(5.0))

    def test_an_exception_inside_the_workers_checker_is_a_worker_limit(self):
        """K3: an UNRESOLVED verdict whose reason is an internal failure (MemoryError: "memory"; any other
        exception: "crash"), or a computation stopped by a MemoryError ("memory"), is never a Verdict."""
        v = json.loads(W.execute_entry(le_request(), trust()).verdict_bytes)
        cases = [(A._C._internal(MemoryError()), "memory"), (A._C._internal(KeyError("x")), "crash"),
                 (A._C._failed(MemoryError()), "memory")]
        for reason, kind in cases:
            u = dict(v, status="UNRESOLVED", reasons=[reason], recomputed=None)
            o = self.worker_says(u, 2)
            self.assertIs(type(o), W.WorkerLimit, reason)
            self.assertEqual(o.kind, kind)
            self.assertFalse(hasattr(o, "status"))
        # a computation that stopped for another reason is the checker's verdict (deterministic, as in process)
        o = self.worker_says(dict(v, status="UNRESOLVED", reasons=[A._C._failed(ValueError("x"))]), 2)
        self.assertEqual((type(o), o.status), (W.Verdict, "UNRESOLVED"))

    def test_real_memory_limit_at_start_up(self):
        """K3: a MemoryError while the worker imports the checker under its address-space limit (REAL limit)."""
        o = W.execute_entry(le_request(), trust(), worker_limits=W.WorkerLimits(60.0, 4 << 20))
        self.assertIs(type(o), W.WorkerLimit)
        self.assertEqual(o.kind, "memory")
        self.assertFalse(hasattr(o, "status"))
        wo = WK.check_in_worker(os.devnull, STATEMENTS, memory_bytes=W.WORKER_MIN_MEMORY)  # 1 MiB
        self.assertEqual((wo.kind, wo.verdict), ("memory", None))
        self.assertIn("MemoryError", wo.stderr)
        # 72 when the bootstrap's handler catches the MemoryError; 1 when it escapes the handler and the interpreter
        # exits on it (seen on GitHub's ubuntu-24.04 runner, ci run 46552605148): both are "memory", neither a verdict
        self.assertIn(wo.exit_code, (WK.BOOT_MEMORY_EXIT, 1))

    def test_a_stalled_worker_times_out_and_gives_no_verdict(self):
        t0 = time.monotonic()
        with fifo_for_certificate():
            o = W.execute_entry(le_request(), trust(), worker_limits=W.WorkerLimits(1.0))
        self.assertIs(type(o), W.WorkerLimit)
        self.assertEqual(o.kind, "timeout")
        self.assertIsNone(o.exit_code)
        self.assertFalse(hasattr(o, "status"))
        self.assertLess(time.monotonic() - t0, 20.0)


# ---------------------------------------------------------------------------------------------- execute_many


@unittest.skipUnless(POSIX, "execute_many runs every check in a worker")
class ExecuteManyTest(unittest.TestCase):
    KW = dict(max_items=100, per_item_deadline=60.0, total_deadline=600.0, total_output_cap=1 << 30)

    def batch(self):
        return [le_request(), le_request(t="0"), hop_request(), le_request(t="-3", d=2)]

    def test_order_index_and_failed_items_are_kept(self):
        items = W.execute_many(self.batch(), trust(), **self.KW)
        self.assertEqual([i.index for i in items], [0, 1, 2, 3])
        self.assertEqual([type(i.outcome) for i in items], [W.Verdict, W.ProducerFailure, W.Verdict, W.Verdict])
        self.assertEqual([getattr(i.outcome, "status", None) for i in items],
                         ["CERTIFIED", None, "UNRESOLVED", "CERTIFIED"])
        self.assertEqual([i.request for i in items], self.batch())

    def test_max_items_stops_scheduling(self):
        items = W.execute_many(self.batch(), trust(), **dict(self.KW, max_items=2))
        self.assertEqual([type(i.outcome) for i in items], [W.Verdict, W.ProducerFailure, W.NotRun, W.NotRun])
        self.assertEqual({i.outcome.reason for i in items[2:]}, {"budget"})
        items = W.execute_many(self.batch(), trust(), **dict(self.KW, max_items=0))
        self.assertTrue(all(type(i.outcome) is W.NotRun for i in items))

    def test_total_output_cap_stops_scheduling(self):
        items = W.execute_many(self.batch(), trust(), **dict(self.KW, total_output_cap=1))
        self.assertIs(type(items[0].outcome), W.Verdict)  # the item that crosses the cap is kept
        self.assertTrue(all(type(i.outcome) is W.NotRun and "total_output_cap" in i.outcome.detail
                            for i in items[1:]))

    def test_total_deadline_stops_scheduling(self):
        now = {"t": 1000.0}
        real = W.execute_entry

        def slow(req, trust_, **kw):  # every item "takes" 10 s of the fake clock
            o = real(req, trust_, **kw)
            now["t"] += 10.0
            return o
        with mock.patch.object(W, "_clock", lambda: now["t"]), mock.patch.object(W, "execute_entry", slow):
            items = W.execute_many(self.batch(), trust(), **dict(self.KW, total_deadline=15.0))
        self.assertEqual([type(i.outcome) for i in items], [W.Verdict, W.ProducerFailure, W.NotRun, W.NotRun])
        self.assertTrue(all("total_deadline" in i.outcome.detail for i in items[2:]))
        self.assertEqual(items[0].outcome.limits.timeout_s, 15.0)  # min(per_item_deadline, time left)

    def test_cancellation_is_not_a_rejection(self):
        calls = {"n": 0}

        def cancel():
            calls["n"] += 1
            return calls["n"] > 1
        items = W.execute_many(self.batch(), trust(), cancel=cancel, **self.KW)
        self.assertIs(type(items[0].outcome), W.Verdict)
        self.assertEqual([i.outcome.reason for i in items[1:]], ["cancelled"] * 3)
        self.assertFalse(any(hasattr(i.outcome, "status") for i in items[1:]))

    def test_cancel_returning_any_truthy_value_cancels(self):
        """K4 / NIT: cancel() returning 1 (truthy, not True) cancels."""
        items = W.execute_many(self.batch(), trust(), cancel=lambda: 1, **self.KW)
        self.assertEqual([i.outcome.tag for i in items], ["not-run"] * 4)
        self.assertEqual({i.outcome.reason for i in items}, {"cancelled"})

    def test_a_raising_cancel_cancels_and_is_recorded(self):
        """K4: an exception from cancel() cancels the rest of the batch and is named in the NotRun detail; the
        items already run are kept."""
        calls = {"n": 0}

        def cancel():
            calls["n"] += 1
            if calls["n"] == 2:
                raise RuntimeError("the operator's cancel hook failed")
            return False
        items = W.execute_many(self.batch(), trust(), cancel=cancel, **self.KW)
        self.assertEqual([i.index for i in items], [0, 1, 2, 3])
        self.assertEqual((items[0].outcome.tag, items[0].outcome.status), ("verdict", "CERTIFIED"))
        self.assertEqual([i.outcome.reason for i in items[1:]], ["cancelled"] * 3)
        self.assertIn("cancel() raised RuntimeError: the operator's cancel hook failed", items[1].outcome.detail)

        class NoTruth:
            def __bool__(self):
                raise TypeError("no truth value")
        items = W.execute_many(self.batch(), trust(), cancel=NoTruth, **self.KW)
        self.assertEqual({i.outcome.reason for i in items}, {"cancelled"})
        self.assertIn("TypeError", items[0].outcome.detail)

    def leftovers(self):
        tmp = tempfile.gettempdir()
        return {n for n in os.listdir(tmp) if n.startswith("oscint-run-")}

    def test_an_exception_in_an_item_is_recorded_at_its_index(self):
        """K4 / MAJOR-3: an exception while an item runs (here no file descriptor left when the worker's files are
        written, and a WorkflowDefect) becomes a FacadeError at its index; nothing is lost and no temporary file
        stays behind."""
        before = self.leftovers()
        real = W._materialize
        count = {"n": 0}

        def emfile_on_item_1(path, data):
            if os.path.basename(path) == "certificate.json":
                count["n"] += 1
                if count["n"] == 2:
                    raise OSError(errno.EMFILE, "Too many open files", path)
            return real(path, data)
        with mock.patch.object(W, "_materialize", emfile_on_item_1):
            items = W.execute_many([le_request(), le_request(t="3"), le_request(t="4")], trust(), **self.KW)
        self.assertEqual([i.outcome.tag for i in items], ["verdict", "facade-error", "verdict"])
        self.assertEqual(items[1].outcome.kind, "os-error")
        self.assertIn("Too many open files", items[1].outcome.diagnostic)
        self.assertFalse(hasattr(items[1].outcome, "status"))
        self.assertEqual(self.leftovers(), before)
        with mock.patch.object(W, "_check_bound", side_effect=W.WorkflowDefect("planted")):
            items = W.execute_many([le_request(), le_request(t="0")], trust(), **self.KW)
        self.assertEqual([(i.outcome.tag, getattr(i.outcome, "kind", None)) for i in items],
                         [("facade-error", "defect"), ("producer-failure", None)])

    @unittest.skipUnless(os.path.isdir("/proc/self/fd"), "counts the open descriptors in /proc/self/fd")
    def test_real_descriptor_exhaustion_loses_nothing(self):
        """K4, as attack a5 does it: the process's file-descriptor limit lowered to the number open after item 0
        (REAL limit); item 0's verdict is kept, items 1 and 2 are FacadeErrors, no temporary directory remains."""
        import resource
        before = self.leftovers()
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        calls = {"n": 0}

        def exhaust():
            calls["n"] += 1
            if calls["n"] == 2:
                resource.setrlimit(resource.RLIMIT_NOFILE, (len(os.listdir("/proc/self/fd")) - 1, hard))
            return False
        try:
            items = W.execute_many([le_request(), le_request(t="3"), le_request(t="4")], trust(), cancel=exhaust,
                                   **self.KW)
        finally:
            resource.setrlimit(resource.RLIMIT_NOFILE, (soft, hard))
        self.assertEqual([i.outcome.tag for i in items], ["verdict", "facade-error", "facade-error"])
        self.assertEqual(items[0].outcome.status, "CERTIFIED")
        self.assertEqual({i.outcome.kind for i in items[1:]}, {"os-error"})
        self.assertEqual(self.leftovers(), before)

    def test_an_item_whose_worker_times_out_is_kept(self):
        with fifo_for_certificate(lambda n: n == 2):
            items = W.execute_many([le_request(), le_request(t="3"), le_request(t="4")], trust(),
                                   **dict(self.KW, per_item_deadline=1.0))
        self.assertEqual([type(i.outcome) for i in items], [W.Verdict, W.WorkerLimit, W.Verdict])
        self.assertEqual(items[1].outcome.kind, "timeout")

    def test_real_memory_limit_in_a_batch(self):
        """K3 with a REAL limit in a batch: a worker that cannot start the checker is a WorkerLimit("memory") at its
        index; the batch goes on."""
        items = W.execute_many([le_request(), le_request(t="3")], trust(),
                               **dict(self.KW, per_item_memory_bytes=4 << 20))
        self.assertEqual([(i.outcome.tag, i.outcome.kind) for i in items], [("worker-limit", "memory")] * 2)

    def test_inputs_are_checked_before_anything_runs(self):
        with mock.patch.object(A, "make_certificate", side_effect=AssertionError("producer reached")):
            for reqs in ([le_request(), "not a request"], (r for r in [le_request()]), le_request()):
                with self.assertRaises(A.UsageError):
                    W.execute_many(reqs, trust(), **self.KW)
            for bad in (dict(max_items=-1), dict(max_items=True), dict(per_item_deadline=0),
                        dict(per_item_deadline=float("nan")), dict(total_deadline=float("inf")),
                        dict(total_output_cap=-1), dict(per_item_memory_bytes=0), dict(cancel=True)):
                with self.assertRaises(A.UsageError, msg=repr(bad)):
                    W.execute_many([le_request()], trust(), **dict(self.KW, **bad))


# ---------------------------------------------------------------------------------------------- the planner


def radius(req, n):
    """The contract's radius, by the checker's own function (an independent exact computation)."""
    v = {"hops": [(h.offset, h.re.to_fraction(), h.im.to_fraction()) for h in req.model.hops],
         "t": req.time.to_fraction(), "degree": n}
    return H.radius(v)


class PlanTest(unittest.TestCase):
    def test_smallest_degree_meeting_the_tolerance(self):
        cases = [(hop_request(), "1/1000000"), (hop_request(model=complex_stencil(), t="-3/4"), "1/10000000000"),
                 (hop_request(t="4"), "1/1000000"), (hop_request(t="1/1000"), "1/2"), (hop_request(t="0"), "1/10")]
        for req, tol in cases:
            p = W.plan_entry(req, tol, 256)
            self.assertIs(type(p), W.Plan, (req.time, tol))
            q = Fraction(tol)
            self.assertLessEqual(radius(req, p.degree), q)
            self.assertEqual(p.radius, radius(req, p.degree))
            for n in range(p.degree):
                self.assertGreater(radius(req, n), q, (req.time, tol, n))
            self.assertEqual(p.request.degree, p.degree)
            self.assertEqual(p.request.tolerance, M.ExactRational.of(tol))
        self.assertEqual(W.plan_entry(hop_request(), "1/1000000", 256).degree, 13)  # 2^14/14! <= 10^-6 < 2^13/13!
        self.assertTrue(W.plan_entry(hop_request(), "1/1000000", 256).in_envelope)
        self.assertFalse(W.plan_entry(hop_request(t="4"), "1/1000000", 256).in_envelope)  # N > 32

    def test_tolerance_from_the_request(self):
        p = W.plan_entry(hop_request(tolerance="1/1000000"), None, 64)
        self.assertEqual(p.degree, 13)
        with self.assertRaises(M.ModelError):
            W.plan_entry(hop_request(), None, 64)

    def test_no_feasible_plan(self):
        p = W.plan_entry(hop_request(), "1/1000000", 5)
        self.assertIs(type(p), W.NoFeasiblePlan)
        self.assertIn("between 0 and 5", p.reason)
        p = W.plan_entry(hop_request(t="1" + "0" * 99), "1/1000000", 256)  # the arithmetic budget, quickly
        self.assertIs(type(p), W.NoFeasiblePlan)
        self.assertIn("arithmetic budget", p.reason)
        p = W.plan_entry(le_request(), "1/1000", 64)
        self.assertIs(type(p), W.NoFeasiblePlan)
        for plan in (p, W.plan_entry(hop_request(), "1/1000000", 64)):
            with self.assertRaises(TypeError):
                bool(plan)

    def test_refusals(self):
        with self.assertRaises(M.InexactNumberError):
            W.plan_entry(hop_request(), 1e-6, 64)
        with self.assertRaises(M.ModelError):
            W.plan_entry(hop_request(), "0", 64)
        for b in (257, -1, True, 3.0):
            with self.assertRaises(A.UsageError):
                W.plan_entry(hop_request(), "1/1000", b)

    def test_the_plan_is_advice_only(self):
        """execute_entry runs the request as given: the planned degree is used only if the caller takes it."""
        r = hop_request(degree=2, tolerance="1/1000000")
        o = W.execute_entry(r, trust())
        self.assertEqual(json.loads(o.certificate)["inputs"]["degree"], 2)


# ---------------------------------------------------------------------------------------------- the capsule


class CapsuleTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def path(self, name="capsule"):
        return os.path.join(self.tmp.name, name)

    def write(self, req=None, tr=None, name="capsule", outcome=None):
        req = le_request() if req is None else req   # `req or ...` would raise: no truth value
        tr = trust() if tr is None else tr
        o = outcome if outcome is not None else W.execute_entry(req, tr)  # `or` would raise: no truth value
        return W.write_capsule(self.path(name), o, req, tr), o

    def test_write_and_verify(self):
        p, o = self.write()
        self.assertEqual(sorted(os.listdir(p)), sorted(W.CAPSULE_FILES))
        self.assertEqual(_read(os.path.join(p, "certificate.json")), o.certificate)
        self.assertEqual(_read(os.path.join(p, "verdict.json")), o.verdict_bytes)
        run = json.loads(_read(os.path.join(p, "run.json")))
        wp_keys = {"format", "model_id", "request_sha256", "certificate_sha256", "verdict_sha256", "registry_sha256",
                   "expected_registry_sha256", "acceptance_sha256", "expected_acceptance_sha256", "checker_name",
                   "checker_version", "contract", "exit_code", "outcome", "elapsed_ms", "assumptions",
                   "unit_metadata", "toolchain_or_release", "algorithm", "limits"}
        self.assertLessEqual(wp_keys, set(run))
        self.assertEqual(run["format"], "oscint-run/1")
        self.assertEqual(run["certificate_sha256"], sha(o.certificate))
        self.assertEqual(run["verdict_sha256"], sha(o.verdict_bytes))
        self.assertEqual(run["request_sha256"], sha(_read(os.path.join(p, "request.json"))))
        self.assertEqual((run["outcome"], run["exit_code"], run["contract"]), ("verdict", 0, "0.2"))
        self.assertIn("not evidence", run["labels"]["elapsed_ms"])
        self.assertIsInstance(run["elapsed_ms"], int)
        for name in ("run.json", "request.json"):  # the capsule writes no status of its own
            self.assertNotIn(b"CERTIFIED", _read(os.path.join(p, name)))
        self.assertEqual(set(run), set(W._RUN_KEYS))
        rep = W.verify_capsule(p, trust())
        self.assertTrue(rep.consistent, rep.problems)
        self.assertEqual((rep.recorded_outcome, rep.pin_origin), ("verdict", W.PIN_EXPECTED_GIVEN))
        self.assertEqual((rep.replay.status, rep.replay.verdict_bytes), ("CERTIFIED", o.verdict_bytes))
        self.assertEqual(rep.replay.binding, o.binding)
        with self.assertRaises(TypeError):
            bool(rep)

    def test_refuses_to_overwrite(self):
        p, o = self.write()
        with self.assertRaises(W.CapsuleError):
            W.write_capsule(p, o, le_request(), trust())
        os.mkdir(self.path("empty"))
        with self.assertRaises(W.CapsuleError):
            W.write_capsule(self.path("empty"), o, le_request(), trust())
        self.assertEqual(os.listdir(self.path("empty")), [])
        with self.assertRaises(W.CapsuleError):
            W.write_capsule(os.path.join(self.tmp.name, "no", "parent"), o, le_request(), trust())

    def test_outcome_of_another_request_or_trust_is_refused(self):
        o = W.execute_entry(le_request(), trust())
        with self.assertRaises(W.CapsuleError):
            W.write_capsule(self.path(), o, le_request(t="3"), trust())
        with self.assertRaises(W.CapsuleError):
            W.write_capsule(self.path(), o, le_request(), W.TrustContext.local_self_pin(RAW))
        self.assertFalse(os.path.exists(self.path()))

    def tamper(self, p, name, old, new, fix_hash=False):
        f = os.path.join(p, name)
        data = _read(f)
        self.assertIn(old, data)
        data = data.replace(old, new, 1)
        os.chmod(f, 0o600)
        with open(f, "wb") as fh:
            fh.write(data)
        if fix_hash:
            key = {"certificate.json": "certificate_sha256", "verdict.json": "verdict_sha256"}[name]
            run = json.loads(_read(os.path.join(p, "run.json")))
            run[key] = sha(data)
            with open(os.path.join(p, "run.json"), "wb") as fh:
                fh.write(json.dumps(run).encode())

    def test_tampered_certificate(self):
        """A certificate whose claim was edited is replayed (its inputs are still the request's) and its verdict
        differs; one whose inputs were edited is not bound to the request and is not replayed (K1)."""
        for fix in (False, True):
            p, o = self.write(name=f"c{fix}")
            hi = json.loads(o.certificate)["claim"]["hi"].encode()
            self.tamper(p, "certificate.json", b'"hi": "' + hi, b'"hi": "' + hi[:-3], fix_hash=fix)
            rep = W.verify_capsule(p, trust())
            self.assertFalse(rep.consistent)
            self.assertIn("verdict.json differs from the replayed verdict (byte comparison)", rep.problems)
            self.assertEqual(any("certificate.json has SHA-256" in x for x in rep.problems), not fix)
            self.assertIsNone(rep.recorded_outcome)
            p, _o = self.write(name=f"i{fix}")
            self.tamper(p, "certificate.json", b'"t": "2"', b'"t": "3"', fix_hash=fix)
            rep = W.verify_capsule(p, trust())
            self.assertFalse(rep.consistent)
            self.assertIsNone(rep.replay)
            self.assertTrue(any("certificate.json is not bound to request.json: its inputs are not the request's" in x
                                for x in rep.problems), rep.problems)

    def test_tampered_verdict(self):
        for fix in (False, True):
            p, _o = self.write(req=hop_request(), name=f"v{fix}")  # an UNRESOLVED verdict made to read CERTIFIED
            self.tamper(p, "verdict.json", b'"status": "UNRESOLVED"', b'"status": "CERTIFIED"', fix_hash=fix)
            rep = W.verify_capsule(p, trust())
            self.assertFalse(rep.consistent)
            self.assertEqual(rep.replay.status, "UNRESOLVED")
            self.assertIn("verdict.json differs from the replayed verdict (byte comparison)", rep.problems)
            self.assertEqual(any("verdict.json has SHA-256" in x for x in rep.problems), not fix)

    def test_truncated_capsule(self):
        p, o = self.write(name="a")
        os.remove(os.path.join(p, "run.json"))
        rep = W.verify_capsule(p, trust())
        self.assertFalse(rep.consistent)
        self.assertIsNone(rep.replay)
        self.assertTrue(any("incomplete" in x for x in rep.problems))
        p, o = self.write(name="b")
        f = os.path.join(p, "certificate.json")
        with open(f, "r+b") as fh:
            fh.truncate(len(o.certificate) // 2)
        rep = W.verify_capsule(p, trust())
        self.assertTrue(any("certificate.json has SHA-256" in x for x in rep.problems))
        self.assertTrue(any("certificate.json is not bound to request.json: it is not strict JSON" in x
                            for x in rep.problems), rep.problems)
        self.assertIsNone(rep.replay)  # a truncated certificate is not bound to the request: not replayed (K1)
        p, o = self.write(name="c")
        os.remove(os.path.join(p, "verdict.json"))
        rep = W.verify_capsule(p, trust())
        self.assertTrue(any("verdict.json is missing" in x for x in rep.problems))

    def test_gated_capsule_stays_unresolved(self):
        p, o = self.write(req=hop_request(model=complex_stencil()))
        self.assertEqual(o.status, "UNRESOLVED")
        rep = W.verify_capsule(p, trust())
        self.assertTrue(rep.consistent, rep.problems)
        self.assertEqual(rep.replay.status, "UNRESOLVED")
        self.assertTrue(any(GATE in x for x in rep.replay.result.reasons))

    def test_capsule_without_a_certificate(self):
        p, o = self.write(req=le_request(t="0"))
        self.assertIs(type(o), W.ProducerFailure)
        self.assertEqual(sorted(os.listdir(p)), ["request.json", "run.json"])
        run = json.loads(_read(os.path.join(p, "run.json")))
        self.assertEqual((run["outcome"], run["certificate_sha256"], run["exit_code"]),
                         ("producer-failure", None, None))
        rep = W.verify_capsule(p, trust())
        self.assertTrue(rep.consistent, rep.problems)
        self.assertIsNone(rep.replay)
        with open(os.path.join(p, "certificate.json"), "wb") as fh:  # a certificate the record does not name
            fh.write(b"{}")
        self.assertTrue(any("present, but run.json records no" in x for x in W.verify_capsule(p, trust()).problems))

    @unittest.skipUnless(POSIX, "the worker uses POSIX resource limits")
    def test_capsule_of_a_timeout_replays_separately(self):
        req = le_request()
        with fifo_for_certificate():
            o = W.execute_entry(req, trust(), worker_limits=W.WorkerLimits(1.0))
        self.assertIs(type(o), W.WorkerLimit)
        p, _ = self.write(req=req, outcome=o)
        run = json.loads(_read(os.path.join(p, "run.json")))
        self.assertEqual((run["outcome"], run["verdict_sha256"], run["outcome_detail"]["kind"]),
                         ("worker-limit", None, "timeout"))
        self.assertEqual(run["limits"], {"timeout_ms": 1000, "memory_bytes": 1 << 30})
        self.assertFalse(os.path.exists(os.path.join(p, "verdict.json")))
        rep = W.verify_capsule(p, trust())
        self.assertTrue(rep.consistent, rep.problems)
        self.assertEqual(rep.recorded_outcome, "worker-limit")  # as recorded
        self.assertEqual(rep.replay.status, "CERTIFIED")       # the independent result of this replay, separately
        rep = W.verify_capsule(p, trust(), worker_limits=W.WorkerLimits(60.0))
        self.assertTrue(rep.consistent, rep.problems)
        self.assertEqual((rep.replay.status, rep.replay.route), ("CERTIFIED", "worker"))

    def test_the_replay_uses_its_own_pins(self):
        p, _o = self.write()
        rep = W.verify_capsule(p, fixture_trust(acceptance=False))
        self.assertFalse(rep.consistent)
        self.assertTrue(any("this replay pins" in x for x in rep.problems))
        self.assertTrue(any("verdict.json differs" in x for x in rep.problems))
        p, _o = self.write(req=le_request(d=2, t="-5/2"), tr=fixture_trust(), name="acc")
        self.assertTrue(W.verify_capsule(p, fixture_trust()).consistent)
        rep = W.verify_capsule(p, fixture_trust(acceptance=False))
        self.assertTrue(any("acceptance manifest" in x for x in rep.problems))
        self.assertTrue(any("contract '0.3' is not 0.2" in x for x in rep.problems), rep.problems)
        # a certificate of format 0.3 is not one of a context without acceptance: not replayed, no defect raised
        self.assertTrue(any("its format 'oscint-certificate/0.3' is not oscint-certificate/0.2" in x
                            for x in rep.problems), rep.problems)
        self.assertIsNone(rep.replay)
        rep = W.verify_capsule(p, fixture_trust(acceptance=False), worker_limits=W.WorkerLimits(60.0))
        self.assertIsNone(rep.replay)

    def test_only_regular_files_with_fixed_names(self):
        p, o = self.write(name="x")
        with open(os.path.join(p, "extra.txt"), "wb") as fh:
            fh.write(b"x")
        self.assertTrue(any("unexpected entry 'extra.txt'" in x for x in W.verify_capsule(p, trust()).problems))
        p, o = self.write(name="y")
        cert = os.path.join(p, "certificate.json")
        os.rename(cert, os.path.join(self.tmp.name, "elsewhere.json"))
        os.symlink(os.path.join(self.tmp.name, "elsewhere.json"), cert)
        self.assertTrue(any(x.startswith("certificate.json: ") for x in W.verify_capsule(p, trust()).problems))
        if POSIX:
            p, o = self.write(name="z")
            fifo = os.path.join(p, "verdict.json")
            os.remove(fifo)
            os.mkfifo(fifo)

            def unblock():  # K8: a regression (a blocking open) fails within seconds instead of hanging
                try:
                    os.close(os.open(fifo, os.O_WRONLY | os.O_NONBLOCK))  # ENXIO unless a reader waits in open()
                except OSError:
                    pass
            timer = threading.Timer(3.0, unblock)
            timer.start()
            t0 = time.monotonic()
            try:
                rep = W.verify_capsule(p, trust())  # a FIFO is refused without blocking
            finally:
                timer.cancel()
            self.assertLess(time.monotonic() - t0, 2.5)
            self.assertIn("verdict.json: not a regular file", rep.problems)
        os.symlink(p, self.path("link"))
        with self.assertRaises(W.CapsuleError):
            W.verify_capsule(self.path("link"), trust())
        with self.assertRaises(W.CapsuleError):
            W.verify_capsule(os.path.join(p, "run.json"), trust())

    def test_run_json_must_be_strict(self):
        p, o = self.write()
        f = os.path.join(p, "run.json")
        text = _read(f).decode()
        with open(f, "w") as fh:
            fh.write(text.replace('"format": "oscint-run/1"', '"format": "oscint-run/1", "format": "x"', 1))
        self.assertTrue(any("not strict JSON" in x for x in W.verify_capsule(p, trust()).problems))
        with open(f, "w") as fh:
            fh.write(text.replace('"elapsed_ms": ', '"elapsed_ms": 0.5, "x": ', 1))
        self.assertTrue(any("not strict JSON" in x for x in W.verify_capsule(p, trust()).problems))
        with open(f, "w") as fh:
            fh.write(text.replace('"oscint-run/1"', '"oscint-run/2"', 1))
        self.assertTrue(any("not of format" in x for x in W.verify_capsule(p, trust()).problems))

    def test_a_failed_write_names_the_partial_directory(self):
        """K8: a write that fails after the directory was made raises CapsuleWriteError naming it; it is kept."""
        o = W.execute_entry(le_request(), trust())
        real = W._write_new

        def disk_full_on_the_certificate(dfd, name, data):
            if name == "certificate.json":
                raise OSError(errno.ENOSPC, "No space left on device")
            return real(dfd, name, data)
        with mock.patch.object(W, "_write_new", disk_full_on_the_certificate):
            with self.assertRaises(W.CapsuleWriteError) as cm:
                W.write_capsule(self.path("partial"), o, le_request(), trust())
        self.assertIsInstance(cm.exception, W.CapsuleError)
        self.assertEqual(cm.exception.directory, self.path("partial"))
        self.assertIn(repr(self.path("partial")), str(cm.exception))
        self.assertEqual(os.listdir(self.path("partial")), ["request.json"])  # left in place, not deleted
        rep = W.verify_capsule(self.path("partial"), trust())
        self.assertTrue(any("incomplete" in x for x in rep.problems))

    def test_source_commit(self):
        o = W.execute_entry(le_request(), trust())
        with self.assertRaises(A.UsageError):
            W.write_capsule(self.path("a"), o, le_request(), trust(), source_commit="HEAD")
        p = W.write_capsule(self.path("b"), o, le_request(), trust(), source_commit="f" * 40)
        run = json.loads(_read(os.path.join(p, "run.json")))
        self.assertEqual(run["toolchain_or_release"]["source_commit"], "f" * 40)


# ------------------------------------------------------------------- review round 2: capsule binding and validation


def copy_capsule(src, dst, edit_run=None, files=None):
    """A copy of the capsule `src` at `dst`, with run.json edited by `edit_run(run)` and files replaced from the
    mapping `files` {name: bytes}; run.json is written as write_capsule writes it."""
    shutil.copytree(src, dst)
    for name, data in (files or {}).items():
        os.chmod(os.path.join(dst, name), 0o600)
        with open(os.path.join(dst, name), "wb") as fh:
            fh.write(data)
    if edit_run is not None:
        f = os.path.join(dst, "run.json")
        run = json.loads(_read(f))
        edit_run(run)
        os.chmod(f, 0o600)
        with open(f, "wb") as fh:
            fh.write(W._json_bytes(run))
    return dst


class CapsuleBindingTest(unittest.TestCase):
    """K1 (BLOCKER-1): a capsule's request is bound to its certificate; a replay is bound to a request only then."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.A, self.B = le_request(t="1/2", d=1), le_request(t="1000", d=1)
        self.oA, self.oB = W.execute_entry(self.A, trust()), W.execute_entry(self.B, trust())
        self.pA = W.write_capsule(self.path("A"), self.oA, self.A, trust())
        self.pB = W.write_capsule(self.path("B"), self.oB, self.B, trust())

    def path(self, name):
        return os.path.join(self.tmp.name, name)

    def test_a_mixed_capsule_is_inconsistent_and_not_replayed(self):
        """Attack a1: request.json of run A, certificate.json and verdict.json of run B, run.json edited to A's
        request hash and model id."""
        reqA = _read(os.path.join(self.pA, "request.json"))

        def edit(run):
            run["request_sha256"] = sha(reqA)
            run["model_id"] = self.A.model_id()
        mixed = copy_capsule(self.pB, self.path("mixed"), edit, {"request.json": reqA})
        for limits in (None, W.WorkerLimits(60.0)):
            rep = W.verify_capsule(mixed, trust(), worker_limits=limits)
            self.assertFalse(rep.consistent)
            self.assertIsNone(rep.replay)
            self.assertIsNone(rep.recorded_outcome)
            self.assertIn("certificate.json is not bound to request.json: its inputs are not the request's producer "
                          "inputs; it was not replayed", rep.problems)

    def test_write_capsule_rechecks_the_certificate(self):
        """Laundering: even an outcome made through the facade's private path, holding B's certificate and result
        under A's binding, is refused by write_capsule (its certificate is not one of request A)."""
        forged = W.Verdict(binding=self.oA.binding, result=self.oB.result, certificate=self.oB.certificate,
                           verdict_bytes=self.oB.verdict_bytes, route="in-process", _token=W._TOKEN)
        with self.assertRaisesRegex(W.CapsuleError, "not a certificate of this request: its inputs"):
            W.write_capsule(self.path("laundered"), forged, self.A, trust())
        self.assertFalse(os.path.exists(self.path("laundered")))
        tf = W.TransportFailure(binding=self.oA.binding, diagnostic="x", certificate=self.oB.certificate)
        with self.assertRaisesRegex(W.CapsuleError, "not a certificate of this request"):
            W.write_capsule(self.path("tf"), tf, self.A, trust())
        with self.assertRaisesRegex(W.CapsuleError, "longer than"):
            W.write_capsule(self.path("big"), W.TransportFailure(binding=self.oA.binding, diagnostic="x",
                                                                 certificate=b" " * (A.CERT_LIMIT + 1)),
                            self.A, trust())
        with self.assertRaisesRegex(TypeError, "made only by"):  # and the public constructor refuses at once
            W.Verdict(binding=self.oA.binding, result=self.oB.result, certificate=self.oB.certificate,
                      verdict_bytes=self.oB.verdict_bytes, route="in-process")

    def forged_verdict(self, **fields):
        """A Verdict made without its constructor (object.__new__ and object.__setattr__: an in-process bypass,
        outside the documented trust boundary), with A's genuine fields except `fields`."""
        v = object.__new__(W.Verdict)
        values = dict(binding=self.oA.binding, result=self.oA.result, certificate=self.oA.certificate,
                      verdict_bytes=self.oA.verdict_bytes, route="in-process", limits=None, elapsed_ms=None)
        values.update(fields)
        for k, x in values.items():
            object.__setattr__(v, k, x)
        return v

    def refused(self, name, outcome, why):
        with self.assertRaisesRegex(W.CapsuleError, why, msg=name):
            W.write_capsule(self.path(name), outcome, self.A, trust())
        self.assertFalse(os.path.exists(self.path(name)), name)

    def test_write_capsule_rederives_a_verdict_from_its_result(self):
        """Round 3, N2 (attack a12, cases 4a and 5b): write_capsule re-derives the binding from the request, the trust
        context and the Verdict's own CheckResult, and checks the Verdict's certificate digest and verdict bytes
        against that result, before anything is written. Each forged Verdict below differs from a genuine one in one
        respect, and every other check passes for it."""
        self.assertEqual(os.path.basename(W.write_capsule(self.path("genuine"), self.forged_verdict(), self.A,
                                                          trust())), "genuine")  # the control: A's own fields
        # 5b: A's binding and certificate, B's result and verdict bytes (the certificate digest is not the result's)
        self.refused("5b", self.forged_verdict(result=self.oB.result, verdict_bytes=self.oB.verdict_bytes),
                     r"certificate is not the bytes its result is about \(SHA-256\)")
        # 4a: the same fields given to a plain object whose __class__ was then set to Verdict
        plain = type("Plain", (), {})()
        plain.__dict__.update(binding=self.oA.binding, result=self.oB.result, certificate=self.oA.certificate,
                              verdict_bytes=self.oB.verdict_bytes, route="in-process", limits=None, elapsed_ms=None)
        plain.__class__ = W.Verdict
        self.refused("4a", plain, r"\(SHA-256\)")
        # A's result and certificate, B's verdict bytes (written as verdict.json, the checker's raw output)
        self.refused("bytes", self.forged_verdict(verdict_bytes=self.oB.verdict_bytes),
                     "verdict bytes are not its result's verdict text")
        # a genuine certificate, result and verdict bytes of another trust context (another statement list), under
        # the binding of this one: the binding derived from the result disagrees with this trust context
        other = W.execute_entry(self.A, fixture_trust(acceptance=False))
        self.assertIsNone(W._certificate_problem(other.certificate, self.A, trust()))
        self.refused("trust", self.forged_verdict(result=other.result, certificate=other.certificate,
                                                  verdict_bytes=other.verdict_bytes),
                     "result disagrees with this trust context")
        self.refused("result", self.forged_verdict(result=json.loads(self.oA.verdict_bytes)), "not a CheckResult")
        self.refused("no certificate", self.forged_verdict(certificate=None), "certificate is not bytes")

    def certificate_of_kind(self, kind):
        """A's certificate with only its kind changed (its inputs and format are still those of request A)."""
        c = json.loads(self.oA.certificate)
        c["kind"] = kind
        return (json.dumps(c, indent=1, sort_keys=True) + "\n").encode()

    def test_the_certificates_kind_must_be_the_requests(self):
        """Round 3, N5: an isolated control of the comparison of the certificate's kind with the request's (review
        round 2, mutation M02): a certificate that differs from one of the request only in its kind."""
        other = self.certificate_of_kind("hop-entry")
        self.assertEqual(W._certificate_problem(other, self.A, trust()),
                         "its kind 'hop-entry' is not the request's (lattice-envelope)")
        self.assertIsNone(W._certificate_problem(self.certificate_of_kind("lattice-envelope"), self.A, trust()))
        with mock.patch.object(A, "make_certificate", return_value=other):  # at the source: a defect
            with self.assertRaisesRegex(W.WorkflowDefect, "its kind 'hop-entry' is not the request's"):
                W.execute_entry(self.A, trust())
        self.refused("kind", W.TransportFailure(binding=self.oA.binding, diagnostic="x", certificate=other),
                     "its kind 'hop-entry' is not the request's")
        p = copy_capsule(self.pA, self.path("kind-capsule"), lambda run: run.update(certificate_sha256=sha(other)),
                         {"certificate.json": other})
        rep = W.verify_capsule(p, trust())
        self.assertIsNone(rep.replay)
        self.assertEqual(rep.problems, ("certificate.json is not bound to request.json: its kind 'hop-entry' is not "
                                        "the request's (lattice-envelope); it was not replayed",))

    def test_request_json_is_parsed_strictly(self):
        """Round 3, N5: an isolated control of the strict parse of request.json (review round 2, attack a22 and
        mutation M36): nesting deeper than 32 levels, an integer of 5000 digits and a duplicate key are each a named
        problem (a plain json.loads raises RecursionError or ValueError on the first two and accepts the third)."""
        canon = _read(os.path.join(self.pA, "request.json"))
        cases = {"deep": (b"[" * 100000 + b"]" * 100000, "JSON nested deeper than 32 levels"),
                 "big int": (b"1" * 5000, "a number of more than 300 digits"),
                 "duplicate key": (canon.replace(b'{\n "algorithm"', b'{\n "algorithm": "x",\n "algorithm"', 1),
                                   "duplicate key 'algorithm'")}
        for name, (data, why) in cases.items():
            self.assertLessEqual(len(data), 1 << 20)
            p = copy_capsule(self.pA, self.path("strict-" + name), lambda run, d=data: run.update(
                request_sha256=sha(d)), {"request.json": data})
            rep = W.verify_capsule(p, trust())  # a report, never an exception
            self.assertIsNone(rep.replay, name)
            self.assertIn(f"request.json is not strict JSON: {why}", rep.problems, name)

    def test_a_recorded_transport_failure_contradicted_by_the_in_process_replay(self):
        """Round 3, N4 as corrected by the lead (attacks a17 and a12, cases 2b and 2c): a capsule that records a
        transport-failure (resource-independent: the checker did not examine the certificate) whose certificate
        replays in process, under the same pins, to a verdict is inconsistent; the replay is reported. A recorded
        worker-limit depends on the worker's resources and is not compared with the unbounded replay: it stays a
        claim checked for form (also when it hides a certifiable certificate, a17 and a12 2c)."""
        def relabel(tag, detail, code):
            def edit(run):
                run.update(outcome=tag, outcome_detail=detail, exit_code=code, verdict_sha256=None,
                           limits={"timeout_ms": 1000, "memory_bytes": 1 << 30} if tag == "worker-limit" else None)
            p = copy_capsule(self.pA, self.path("relabel-" + tag), edit)
            os.remove(os.path.join(p, "verdict.json"))
            return p
        c = json.loads(self.oA.certificate)
        c["claim"] = {"lo": "1/2", "hi": "1/2"}  # a certificate of A with another claim (the true bound is 1)
        forged = (json.dumps(c, indent=1, sort_keys=True) + "\n").encode()
        self.assertIsNone(W._certificate_problem(forged, self.A, trust()))
        tf_forged = W.write_capsule(self.path("2b"), W.TransportFailure(binding=self.oA.binding, diagnostic="forged",
                                                                        certificate=forged), self.A, trust())
        tf_certifiable = W.write_capsule(self.path("tf"), W.TransportFailure(
            binding=self.oA.binding, diagnostic="forged", certificate=self.oA.certificate), self.A, trust())
        for p, status in ((relabel("transport-failure", {"code": 3, "diagnostic": "x"}, 3), "CERTIFIED"),
                          (tf_certifiable, "CERTIFIED"), (tf_forged, "REJECTED")):
            rep = W.verify_capsule(p, trust())
            self.assertEqual(rep.replay.status, status, p)
            self.assertIsNone(rep.recorded_outcome, p)
            self.assertEqual(rep.problems, ("run.json records the outcome transport-failure (the checker did not "
                                            "examine the certificate), but certificate.json replays in process, under "
                                            "the same pins, to a verdict (exit code "
                                            f"{rep.replay.exit_code}): the recorded outcome contradicts the replay",),
                             p)
        # recorded worker-limits over a certifiable certificate: claims checked for form, consistent, replay reported
        wl = W.write_capsule(self.path("2c"), W.WorkerLimit(binding=self.oA.binding, kind="timeout", diagnostic="",
                                                           exit_code=None, certificate=self.oA.certificate,
                                                           limits=W.WorkerLimits(1.0)), self.A, trust())
        for p in (relabel("worker-limit", {"kind": "timeout", "diagnostic": "x"}, None), wl):
            for limits in (None, W.WorkerLimits(60.0)):
                rep = W.verify_capsule(p, trust(), worker_limits=limits)
                self.assertTrue(rep.consistent, (p, rep.problems))
                self.assertEqual((rep.recorded_outcome, rep.replay.status), ("worker-limit", "CERTIFIED"), p)
        # a transport-failure replayed in a worker is not compared either (only the in-process replay is)
        rep = W.verify_capsule(tf_certifiable, trust(), worker_limits=W.WorkerLimits(60.0))
        self.assertTrue(rep.consistent, rep.problems)

    def test_the_producers_bytes_must_be_a_certificate_of_the_request(self):
        """The same binding at the source: a producer that writes a certificate of other inputs is a defect."""
        other = W.execute_entry(self.B, trust()).certificate
        with mock.patch.object(A, "make_certificate", return_value=other):
            with self.assertRaisesRegex(W.WorkflowDefect, "not a certificate of the request: its inputs"):
                W.execute_entry(self.A, trust())
            with self.assertRaisesRegex(W.WorkflowDefect, "not a certificate of the request"):
                W.execute_entry(self.A, trust(), worker_limits=W.WorkerLimits(60.0))
        extra = other.replace(b'"inputs": {', b'"inputs": {"x": 1,')
        with mock.patch.object(A, "make_certificate", return_value=extra):
            with self.assertRaisesRegex(W.WorkflowDefect, "inputs"):
                W.execute_entry(self.B, trust())
        c = json.loads(other)
        c["inputs"]["d"] = True  # `true == 1` in Python: compared as canonical JSON, it is not the request's 1
        with mock.patch.object(A, "make_certificate", return_value=json.dumps(c).encode()):
            with self.assertRaisesRegex(W.WorkflowDefect, "inputs"):
                W.execute_entry(self.B, trust())

    def test_request_json_must_rebuild_canonically(self):
        req = _read(os.path.join(self.pA, "request.json"))
        obj = json.loads(req)
        variants = {
            "not canonical": json.dumps(obj, sort_keys=True).encode(),                 # same content, other bytes
            "not canonical (time)": W._json_bytes(dict(obj, time="0.5")),
            "kind": W._json_bytes(dict(obj, kind="hop-entry")),                        # a derived field forged
            "producer_inputs": W._json_bytes(dict(obj, producer_inputs={"d": 1, "t": "1000"})),
            "boundary": W._json_bytes(dict(obj, boundary={"type": "periodic"})),
            "float": req.replace(b'"digits": 30', b'"digits": 30.0'),
            "keys": W._json_bytes(dict(obj, extra=1)),
            "algorithm": W._json_bytes(dict(obj, algorithm="x" * 100000)),
        }
        for name, data in variants.items():
            p = copy_capsule(self.pA, self.path("r-" + name), lambda run, d=data: run.update(request_sha256=sha(d)),
                             {"request.json": data})
            rep = W.verify_capsule(p, trust())
            self.assertFalse(rep.consistent, name)
            self.assertIsNone(rep.replay, name)
            self.assertTrue(any(x.startswith("request.json") for x in rep.problems), (name, rep.problems))
            self.assertLess(sum(map(len, rep.problems)), 4000, name)  # no raw value interpolated
        # the sign label of a capsule's request is a description anyone can write: a relabelled request.json that
        # is canonical rebuilds (through from_physical_hamiltonian) and is replayed, but run.json's model_id and
        # assumptions, derived from the request, no longer match (unless rewritten too; see the README)
        data = W._json_bytes(dict(obj, model=dict(obj["model"], sign="negated-physical")))
        p = copy_capsule(self.pA, self.path("r-sign"), lambda run: run.update(request_sha256=sha(data)),
                         {"request.json": data})
        rep = W.verify_capsule(p, trust())
        self.assertFalse(rep.consistent)
        self.assertTrue(any(x.startswith("run.json: model_id") for x in rep.problems), rep.problems)
        # a converted model rebuilds with its label: the capsule of a from_physical_hamiltonian model is consistent
        conv = M.from_physical_hamiltonian(1, [([1], "-1", "0"), ([-1], "-1", "0"), ([0], "2", "0")])
        r = W.prepare_entry(conv, [0], [0], "2", algorithm=W.ALGORITHM_LATTICE_ENVELOPE, degree=None, boundary=INF)
        p = W.write_capsule(self.path("conv"), W.execute_entry(r, trust()), r, trust())
        self.assertTrue(W.verify_capsule(p, trust()).consistent)
        h = hop_request(model=complex_stencil(), tolerance="1/1000", t="-3/4")
        p = W.write_capsule(self.path("hop"), W.execute_entry(h, trust()), h, trust())
        self.assertTrue(W.verify_capsule(p, trust()).consistent)
        self.assertEqual(W._request_from_json(json.loads(h.to_json_bytes())), h)


class RunJsonTest(unittest.TestCase):
    """K2 (MAJOR-1): run.json is validated completely; the nine cases of attack a2, each editing run.json only."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        tr = trust()
        cls.hop = hop_request()
        cls.pf_req = le_request(t="0")
        cls.base_hop = W.write_capsule(os.path.join(cls.tmp.name, "hop"), W.execute_entry(cls.hop, tr), cls.hop, tr)
        cls.base_pf = W.write_capsule(os.path.join(cls.tmp.name, "pf"), W.execute_entry(cls.pf_req, tr), cls.pf_req,
                                      tr)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def variant(self, base, name, edit):
        p = copy_capsule(base, os.path.join(self.tmp.name, name), edit)
        return W.verify_capsule(p, trust())

    def test_the_genuine_capsules_are_consistent(self):
        for base, outcome in ((self.base_hop, "verdict"), (self.base_pf, "producer-failure")):
            rep = W.verify_capsule(base, trust())
            self.assertTrue(rep.consistent, rep.problems)
            self.assertEqual((rep.recorded_outcome, rep.pin_origin), (outcome, W.PIN_EXPECTED_GIVEN))

    def test_the_nine_cases_of_attack_a2(self):
        cases = [
            (self.base_pf, "outcome-CERTIFIED-no-certificate", lambda r: r.update(outcome="CERTIFIED"),
             "is not one of the facade's outcome tags"),
            (self.base_hop, "outcome-CERTIFIED-with-gated-verdict", lambda r: r.update(outcome="CERTIFIED",
                                                                                        exit_code=0),
             "is not one of the facade's outcome tags"),
            (self.base_hop, "exit_code-0-for-UNRESOLVED", lambda r: r.update(exit_code=0),
             "is not the replayed verdict's exit code (2)"),
            (self.base_hop, "outcome-transport-failure-with-verdict", lambda r: r.update(outcome="transport-failure"),
             "with a verdict"),
            (self.base_hop, "pin_origin-relabelled", lambda r: r.update(pin_origin="expected-hash-given",
                                                                         expected_registry_sha256="0" * 64),
             "expected_registry_sha256 is not registry_sha256"),
            (self.base_hop, "contract-0.3-without-acceptance", lambda r: r.update(contract="0.3"),
             "contract '0.3' is not 0.2"),
            (self.base_hop, "algorithm/model_id/assumptions-forged",
             lambda r: r.update(algorithm="lattice-envelope/ls-d", model_id="sha256:" + "0" * 64,
                                assumptions={"kind": [], "model": ["boundary: a finite device (validated)"]}),
             "is not the one derived from request.json"),
            (self.base_hop, "limits-forged-worker-1ms", lambda r: r.update(limits={"timeout_ms": 1, "memory_bytes": 1},
                                                                            outcome_detail={"route": "worker"}),
             "is not null or the JSON form of WorkerLimits"),
            (self.base_hop, "check.digits-changed-30-to-10",
             lambda r: r.update(check={"digits": 10, "require_format": None}), "run.json: check"),
        ]
        for base, name, edit, expected in cases:
            rep = self.variant(base, name.replace("/", "-"), edit)
            self.assertFalse(rep.consistent, name)
            self.assertTrue(any(expected in x for x in rep.problems), (name, rep.problems))
            self.assertIsNone(rep.recorded_outcome, name)  # never an unvalidated recorded outcome
            self.assertIsNone(rep.pin_origin, name)
        rep = self.variant(self.base_hop, "algo-each", lambda r: r.update(algorithm="lattice-envelope/ls-d"))
        self.assertTrue(any(x.startswith("run.json: algorithm") for x in rep.problems))
        rep = self.variant(self.base_hop, "model-id", lambda r: r.update(model_id="sha256:" + "0" * 64))
        self.assertTrue(any(x.startswith("run.json: model_id") for x in rep.problems))

    def test_further_fields(self):
        cases = {
            "keys": lambda r: r.pop("labels"),
            "extra key": lambda r: r.update(x=1),
            "labels": lambda r: r.update(labels=dict(r["labels"], capsule="a capsule certifies everything")),
            "checker_name": lambda r: r.update(checker_name="another checker"),
            "elapsed": lambda r: r.update(elapsed_ms=-1),
            "detail": lambda r: r.update(outcome_detail={"route": "elsewhere"}),
            "toolchain": lambda r: r.update(toolchain_or_release=dict(r["toolchain_or_release"], oscint_cert="9")),
            "unit_metadata": lambda r: r.update(unit_metadata="metres"),
            "huge value": lambda r: r.update(checker_version="v" * 500000),
            "exit bool": lambda r: r.update(exit_code=True),
            # round 3, NITs: the limits' memory below 2^63, the interpreter's version and implementation non-empty
            "memory 2^63": lambda r: r.update(limits={"timeout_ms": 1000, "memory_bytes": 1 << 63},
                                              outcome_detail={"route": "worker"}),
            "python empty": lambda r: r.update(toolchain_or_release=dict(r["toolchain_or_release"], python="")),
            "implementation empty": lambda r: r.update(toolchain_or_release=dict(r["toolchain_or_release"],
                                                                                implementation="")),
        }
        for name, edit in cases.items():
            rep = self.variant(self.base_hop, "f-" + name, edit)
            self.assertFalse(rep.consistent, name)
            self.assertIsNone(rep.recorded_outcome, name)
            self.assertLess(sum(map(len, rep.problems)), 4000, name)
        rep = self.variant(self.base_pf, "pf-limits", lambda r: r.update(limits={"timeout_ms": 1000,
                                                                                  "memory_bytes": 1 << 30}))
        self.assertTrue(any("limits for a run without a worker" in x for x in rep.problems))
        rep = self.variant(self.base_pf, "pf-exit", lambda r: r.update(exit_code=1))
        self.assertTrue(any("exit_code 1 is not null" in x for x in rep.problems))
        rep = self.variant(self.base_hop, "f-memory 2^63 again", cases["memory 2^63"])
        self.assertTrue(any("is not null or the JSON form of WorkerLimits" in x for x in rep.problems), rep.problems)
        for name in ("python empty", "implementation empty"):
            rep = self.variant(self.base_hop, "f-" + name + " again", cases[name])
            self.assertEqual(rep.problems, ("run.json: toolchain_or_release is not an object with exactly python and "
                                            "implementation (each a non-empty short printable text), oscint_cert (the "
                                            "checker_version) and source_commit (null or a hexadecimal commit)",), name)
        # the controls: the largest limit, and a forged but well-formed toolchain, are recorded claims of valid form
        rep = self.variant(self.base_hop, "f-memory max", lambda r: r.update(
            limits={"timeout_ms": 1000, "memory_bytes": (1 << 63) - 1}, outcome_detail={"route": "worker"}))
        self.assertTrue(rep.consistent, rep.problems)
        rep = self.variant(self.base_hop, "f-toolchain other", lambda r: r.update(toolchain_or_release=dict(
            r["toolchain_or_release"], python="3.99.0", implementation="PyPy")))
        self.assertTrue(rep.consistent, rep.problems)

    def test_the_toolchain_is_never_empty(self):
        """Round 3, NIT: run.json's toolchain_or_release.python (and implementation) is never empty, also where the
        platform module reports none."""
        with mock.patch.object(W.platform, "python_version", return_value=""), \
                mock.patch.object(W.platform, "python_implementation", return_value=""):
            p = W.write_capsule(os.path.join(self.tmp.name, "toolchain"), W.execute_entry(self.hop, trust()),
                                self.hop, trust())
        tr = json.loads(_read(os.path.join(p, "run.json")))["toolchain_or_release"]
        self.assertEqual((tr["python"], tr["implementation"]),
                         ("{}.{}.{}".format(*sys.version_info[:3]), sys.implementation.name))
        rep = W.verify_capsule(p, trust())
        self.assertTrue(rep.consistent, rep.problems)

    def test_the_pin_origin_of_a_local_self_pin_is_reported(self):
        """K7 / MINOR-5: a local self-pin's verdict says statements_pinned true (it cannot show the origin); the
        capsule's validated pin_origin does."""
        reg = _read(os.path.join(FIXTURES, "statements.json"))
        acc = _read(os.path.join(FIXTURES, "m-lsd.json"))
        self_pin = W.TrustContext.local_self_pin(reg, acceptance_raw=acc, expected_acceptance_sha256=sha(acc))
        req = le_request(t="-5/2", d=2)
        o = W.execute_entry(req, self_pin)
        self.assertEqual((o.status, o.result.statements_pinned), ("CERTIFIED", True))
        p = W.write_capsule(os.path.join(self.tmp.name, "selfpin"), o, req, self_pin)
        rep = W.verify_capsule(p, fixture_trust())
        self.assertTrue(rep.consistent, rep.problems)
        self.assertEqual(rep.pin_origin, W.PIN_LOCAL_SELF)
        rep = self.variant(p, "selfpin-relabelled", lambda r: r.update(pin_origin="trusted"))
        self.assertTrue(any("pin_origin 'trusted' is not" in x for x in rep.problems))


@unittest.skipUnless(POSIX, "the worker uses POSIX resource limits")
class CapsuleMemoryTest(unittest.TestCase):
    """K3 (MAJOR-2) with a REAL limit: attack a4's capsule, whose certificate (strict JSON, under 1 MiB) makes the
    worker's checker run out of memory at 64 MiB, gives WorkerLimit("memory"), never WorkflowDefect, and the parent
    does not re-run the check. Round 3, N6: the control also requires that the worker's checker itself reported the
    exception (exit code 2), so it fails when the worker never got as far as the certificate."""

    def test_heavy_capsule_under_a_worker_limit(self):
        with tempfile.TemporaryDirectory() as d:
            req = le_request(t="2", d=1)
            o = W.execute_entry(req, trust())
            p = W.write_capsule(os.path.join(d, "capsule"), o, req, trust())
            cert = json.loads(o.certificate)
            cert["producer"] = [{} for _ in range(((1 << 20) - len(json.dumps(cert)) - 64) // 3)]
            heavy = json.dumps(cert, separators=(",", ":")).encode()
            self.assertLessEqual(len(heavy), A.CERT_LIMIT)
            parent = A.verify_bytes(heavy, A.PinnedRegistry.from_bytes(RAW, PIN))
            self.assertEqual(parent.status, "REJECTED")
            heavy_capsule = copy_capsule(p, os.path.join(d, "heavy"), lambda run: run.update(
                certificate_sha256=sha(heavy), verdict_sha256=sha(parent.verdict_json.encode()), exit_code=1),
                {"certificate.json": heavy, "verdict.json": parent.verdict_json.encode()})
            rep = W.verify_capsule(heavy_capsule, trust())  # in process, unbounded: the genuine REJECTED
            self.assertTrue(rep.consistent, rep.problems)
            with mock.patch.object(A, "verify_bytes", side_effect=AssertionError("verify_bytes ran in the parent")):
                rep = W.verify_capsule(heavy_capsule, trust(), worker_limits=W.WorkerLimits(60.0, 64 << 20))
            self.assertIs(type(rep.replay), W.WorkerLimit)
            self.assertEqual(rep.replay.kind, "memory")
            self.assertIn("MemoryError", rep.replay.diagnostic)
            # round 3, N6: the worker's checker started and reported the exception in its own verdict (exit code 2,
            # UNRESOLVED), so the limit was hit while the certificate was examined, not while the interpreter started
            # (a worker that never started, BOOT_MEMORY_EXIT, also gives "memory" and "MemoryError": attack a23)
            self.assertEqual(rep.replay.exit_code, 2)
            self.assertIn("the worker's checker reported an exception under the limits", rep.replay.diagnostic)
            self.assertFalse(rep.consistent)
            self.assertIn("the replay gave no verdict (worker-limit); the capsule records one", rep.problems)


class CapsuleDirectoryTest(unittest.TestCase):
    """K6 (MINOR-1, MINOR-6): the directory is opened once without following a link; listing is bounded."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def capsule(self, t, name):
        r = le_request(t=t, d=1)
        return W.write_capsule(os.path.join(self.tmp.name, name), W.execute_entry(r, trust()), r, trust())

    def test_a_directory_swapped_for_a_link_after_it_was_opened(self):
        """Attack a6, at the one moment left: the path is replaced by a link to another capsule right after the
        directory was opened. Every read goes through the descriptor: the report is the original capsule's."""
        X, Y = self.capsule("2", "X"), self.capsule("1000", "Y")
        target = os.path.join(self.tmp.name, "T")
        shutil.copytree(X, target)
        real_open = os.open

        def racer(path, flags, *a, **k):
            fd = real_open(path, flags, *a, **k)
            if path == target and not os.path.islink(target):
                os.rename(target, target + ".orig")
                os.symlink(Y, target)
            return fd
        with mock.patch.object(W.os, "open", racer):
            rep = W.verify_capsule(target, trust())
        self.assertTrue(os.path.islink(target))
        self.assertTrue(rep.consistent, rep.problems)
        self.assertEqual(rep.replay.verdict_bytes, _read(os.path.join(X, "verdict.json")))
        with self.assertRaisesRegex(W.CapsuleError, "symbolic link"):
            W.verify_capsule(target, trust())  # the link itself is refused

    def test_listing_is_bounded(self):
        p = self.capsule("2", "many")
        for i in range(2000):
            with open(os.path.join(p, f"{i:06d}" + "x" * 200), "wb"):
                pass
        t0 = time.monotonic()
        rep = W.verify_capsule(p, trust())
        self.assertLess(time.monotonic() - t0, 30)
        self.assertLessEqual(len(rep.problems), W.CAPSULE_LISTING_LIMIT + 1)
        self.assertIn(f"the directory holds more than {W.CAPSULE_LISTING_LIMIT} entries; it was not listed further "
                      "(a capsule holds four files)", rep.problems)
        self.assertIsNotNone(rep.replay)  # the four files are opened by name, whatever the listing saw
        self.assertLess(sum(map(len, rep.problems)), 6000)


class RejectFloatsTest(unittest.TestCase):
    """F1: `api._reject_floats` descends into every Mapping and every non-string Sequence."""

    class Seq(Sequence):
        def __init__(self, items):
            self._items = list(items)

        def __getitem__(self, i):
            return self._items[i]

        def __len__(self):
            return len(self._items)

    def test_a_float_in_a_custom_mapping_or_sequence_is_a_float_input_error(self):
        reg = A.PinnedRegistry.from_bytes(RAW, PIN)
        for inputs in (FloatMap({"d": 1, "t": 0.5}), {"d": 1, "t": FloatMap({"x": 2.5})},
                       {"d": 1, "t": self.Seq(["1", 0.25])}, {"d": 1, "t": [FloatMap({"y": (1, 0.5)})]}):
            with self.assertRaises(A.FloatInputError, msg=repr(inputs)):
                A.make_certificate("lattice-envelope", inputs, reg)
        self.assertTrue(A.make_certificate("lattice-envelope", FloatMap({"d": 1, "t": "2"}), reg))  # still works
        for inputs in ({"d": 1, "t": "2", "s": "0.5"}, {"d": 1, "t": b"0.5"}):  # strings and bytes are not descended
            with self.assertRaises(A.ProducerError) as cm:
                A.make_certificate("lattice-envelope", inputs, reg)
            self.assertNotIsInstance(cm.exception, A.FloatInputError)
        cyclic = {"d": 1}
        cyclic["t"] = [cyclic, 0.5]
        with self.assertRaises(A.FloatInputError):
            A.make_certificate("lattice-envelope", cyclic, reg)

    class Raising(Mapping):
        """A Mapping whose iteration raises `exc` (it has one key by its length)."""
        def __init__(self, exc):
            self.exc = exc

        def __getitem__(self, k):
            raise self.exc

        def __iter__(self):
            raise self.exc

        def __len__(self):
            return 1

    class BadRepr:
        def __repr__(self):
            raise RuntimeError("repr")

    class BadClass:
        @property
        def __class__(self):
            raise RuntimeError("__class__")

    def test_an_exception_while_traversing_an_input_is_a_producer_error(self):
        """Round 3, N8 (attack a19): whatever a custom Mapping or Sequence (or a key's repr, or an object's
        __class__) raises while make_certificate looks for floats becomes a ProducerError naming the exception's
        type, never a raw exception (MemoryError included: the decision says any exception)."""
        reg = A.PinnedRegistry.from_bytes(RAW, PIN)

        class BadSeq(self.Seq):
            def __getitem__(self, i):
                raise KeyError(i)
        cases = [({"d": 1, "t": "2", "x": self.Raising(RuntimeError("iter"))}, "RuntimeError"),
                 (self.Raising(ValueError("top")), "ValueError"),
                 ({"d": 1, "t": BadSeq(["2"])}, "KeyError"),
                 ({"d": 1, "t": "2", "x": {self.BadRepr(): 1}}, "RuntimeError"),
                 ({"d": 1, "t": "2", "x": [self.BadClass()]}, "RuntimeError"),
                 ({"d": 1, "t": "2", "x": self.Raising(MemoryError())}, "MemoryError")]
        for inputs, name in cases:
            with self.assertRaises(A.ProducerError, msg=name) as cm:
                A.make_certificate("lattice-envelope", inputs, reg)
            self.assertNotIsInstance(cm.exception, A.FloatInputError)
            self.assertIn(f"could not be traversed ({name} raised by an input)", str(cm.exception))
        with self.assertRaises(A.FloatInputError):  # a float found before the failing container is still reported
            A.make_certificate("lattice-envelope", {"d": 1, "t": [self.Raising(RuntimeError("x")), 0.5]}, reg)
        with self.assertRaisesRegex(A.ProducerError, "budget"):  # and the budget is still the budget
            A.make_certificate("lattice-envelope", {"d": 1, "t": "2", "x": [0] * (1 << 21)}, reg)


# ---------------------------------------------------------------------------------------------- packaging


class PackagingTest(unittest.TestCase):
    def test_not_reexported(self):
        for name in ("workflow", "model", "EntryRequest", "execute_entry", "ExactRational", "TrustContext"):
            self.assertNotIn(name, oscint_cert.__all__)
        code = ("import sys; sys.path.insert(0, sys.argv[1]); import oscint_cert; "
                "print(sorted(m for m in sys.modules if m.startswith('oscint_cert.')))")
        out = subprocess.run([sys.executable, "-I", "-c", code, os.path.join(HERE, "..")], capture_output=True,
                             text=True, check=True).stdout
        self.assertNotIn("oscint_cert.workflow", out)
        self.assertNotIn("oscint_cert.model", out)

    def test_standard_library_only(self):
        for name in ("workflow.py", "model.py"):
            with open(os.path.join(PACKAGE, name), encoding="utf-8") as f:
                tree = ast.parse(f.read())
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    roots = [a.name.split(".")[0] for a in node.names]
                elif isinstance(node, ast.ImportFrom) and node.level == 0:
                    roots = [node.module.split(".")[0]]
                else:
                    continue
                for r in roots:
                    self.assertIn(r, sys.stdlib_module_names | {"__future__"}, f"{name}: {r}")


if __name__ == "__main__":
    unittest.main()
