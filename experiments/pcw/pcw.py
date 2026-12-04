#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Positive-comparison witnesses (PCW): an exact reference checker. Development only; standard library only.

Not a certificate kind, not wired into oscint_cert, and not backed by any Lean statement: the statements it checks
are the PROPOSED lemmas L1-L4 of experiments/pcw/README.md (paper proofs there; nothing frozen or stamped).

Conventions.
  * Scalars are exact rationals: `int` (not `bool`) or `fractions.Fraction`. Floats, Decimals, strings, bools and
    complex numbers are refused (`InputError`); nothing is rounded.
  * A vector is a `list` of scalars. A matrix is a `list` of rows; row i is a `dict` {column index: scalar} (sparse;
    a missing entry is 0). Column indices are `int` in range(columns). The empty list is the 0 x 0 matrix.
  * All inequalities between vectors are componentwise.
  * A false hypothesis raises `HypothesisFailed` (the witness is not valid; this says nothing about the model);
    malformed input raises `InputError`. Both derive from `PCWError` (a ValueError).

Functions.
  check_comparison(B, r, c, y, e=None)   L1: dual conditional comparison  c.e <= y.r
  repair(B, a, g, y, transpose=False)     L2: strict-slack repair  Y = y + alpha a  with (I - B)Y >= g
  goal_correction(A, b, v, c, z, w)       L3: signed goal correction  |c.x - C| <= |eta|.w  (real)
  goal_correction_gaussian(...)           L3 over Gaussian rationals with the conjugate (adjoint) pairing
  spectral_radius_below_one(B)            exact decision of rho(B) < 1 for B >= 0 (L4, via the equivalence)
  solve(A, b)                             exact dense Gaussian elimination (oracle for tests)
"""
from fractions import Fraction

__all__ = [
    "PCWError", "InputError", "HypothesisFailed",
    "check_comparison", "repair", "goal_correction", "goal_correction_gaussian",
    "spectral_radius_below_one", "solve", "matvec", "matvec_t", "dot",
]


class PCWError(ValueError):
    """Base class of every refusal."""


class InputError(PCWError):
    """Malformed input: wrong type, wrong shape, or a sign forbidden by the lemma's hypotheses."""


class HypothesisFailed(PCWError):
    """Well-formed input whose witness inequality is false."""


# ---------------------------------------------------------------- validation

def _scalar(x, what):
    if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
        raise InputError(f"{what}: {type(x).__name__} is not an exact rational (int or Fraction)")
    return Fraction(x)


def _vector(v, n, what, nonneg=False):
    if not isinstance(v, list):
        raise InputError(f"{what}: expected a list, got {type(v).__name__}")
    if n is not None and len(v) != n:
        raise InputError(f"{what}: length {len(v)}, expected {n}")
    out = [_scalar(x, f"{what}[{i}]") for i, x in enumerate(v)]
    if nonneg:
        for i, x in enumerate(out):
            if x < 0:
                raise InputError(f"{what}[{i}] = {x} < 0 (must be nonnegative)")
    return out


def _matrix(M, rows, cols, what, nonneg=False):
    """Validate a sparse matrix; rows=None takes len(M); cols=None means square (cols = rows)."""
    if not isinstance(M, list):
        raise InputError(f"{what}: expected a list of rows, got {type(M).__name__}")
    if rows is not None and len(M) != rows:
        raise InputError(f"{what}: {len(M)} rows, expected {rows}")
    rows = len(M)
    cols = rows if cols is None else cols
    out = []
    for i, row in enumerate(M):
        if not isinstance(row, dict):
            raise InputError(f"{what}[{i}]: expected a dict, got {type(row).__name__}")
        new = {}
        for j, x in row.items():
            if isinstance(j, bool) or not isinstance(j, int) or not 0 <= j < cols:
                raise InputError(f"{what}[{i}]: column index {j!r} not an int in range({cols})")
            x = _scalar(x, f"{what}[{i}][{j}]")
            if nonneg and x < 0:
                raise InputError(f"{what}[{i}][{j}] = {x} < 0 (must be nonnegative)")
            if x != 0:
                new[j] = x
        out.append(new)
    return out


# ---------------------------------------------------------------- arithmetic

def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Fraction(0))


def matvec(M, x):
    return [sum((v * x[j] for j, v in row.items()), Fraction(0)) for row in M]


def matvec_t(M, x, cols):
    """M^T x for M with `cols` columns (scatter accumulation over the rows of M)."""
    out = [Fraction(0)] * cols
    for i, row in enumerate(M):
        xi = x[i]
        if xi:
            for j, v in row.items():
                out[j] += v * xi
    return out


# ---------------------------------------------------------------- L1

def check_comparison(B, r, c, y, e=None):
    """L1 (dual conditional comparison). Checks y >= 0 and c + B^T y <= y exactly; returns the bound y.r.

    The bound is valid for every vector e with e <= r + B e such that EITHER e >= 0 (variant L1a), OR B, r, c >= 0
    (variant L1b, any e). The result says which variants the inputs support. No contraction and no existence of e is
    asserted. If `e` is given, its hypothesis e <= r + B e is also checked and c.e is returned with the exact gap
    identity  y.r - c.e = y.(r + B e - e) + (y - B^T y - c).e .
    B must be square and nonnegative (the PCW setting; L1a itself does not need B >= 0).
    """
    B = _matrix(B, None, None, "B", nonneg=True)
    n = len(B)
    r = _vector(r, n, "r")
    c = _vector(c, n, "c")
    y = _vector(y, n, "y", nonneg=True)
    dual_slack = [yi - bt - ci for yi, bt, ci in zip(y, matvec_t(B, y, n), c)]
    bad = [i for i, s in enumerate(dual_slack) if s < 0]
    if bad:
        raise HypothesisFailed(f"c + B^T y <= y fails at rows {bad[:8]}")
    out = {
        "n": n,
        "bound": dot(y, r),
        "dual_slack": dual_slack,
        "L1a_requires_e_nonnegative": True,
        "L1b_any_e": all(x >= 0 for x in r) and all(x >= 0 for x in c),
    }
    if e is not None:
        e = _vector(e, n, "e")
        primal_slack = [ri + be - ei for ri, be, ei in zip(r, matvec(B, e), e)]
        bad = [i for i, s in enumerate(primal_slack) if s < 0]
        if bad:
            raise HypothesisFailed(f"e <= r + B e fails at rows {bad[:8]}")
        if not out["L1b_any_e"] and any(x < 0 for x in e):
            raise HypothesisFailed("e has a negative entry and (r, c) are not both nonnegative: neither L1a nor L1b")
        ce = dot(c, e)
        gap = dot(y, primal_slack) + dot(dual_slack, e)
        assert out["bound"] - ce == gap  # exact identity, independent of the sign hypotheses
        out.update(value=ce, gap=gap)
        if out["L1b_any_e"]:
            # L1b by reduction to e+ = max(e, 0), which satisfies e+ <= r + B e+.
            ep = [max(x, Fraction(0)) for x in e]
            assert all(a <= ri + be for a, ri, be in zip(ep, r, matvec(B, ep)))
        assert ce <= out["bound"]
    return out


# ---------------------------------------------------------------- L2

def repair(B, a, g, y, transpose=False):
    """L2 (strict-slack repair). Returns {"Y", "alpha", "slack"} with Y = y + alpha a >= 0 and (I - K)Y >= g, where
    K = B (or B^T if transpose). Requires B >= 0, a >= 0, g >= 0, y >= 0 and strict slack s = a - K a > 0.
    alpha = max(0, max_i (g - y + K y)_i / s_i) is the least t >= 0 with (I - K)(y + t a) >= g. For n = 0: alpha = 0,
    Y = [].
    """
    B = _matrix(B, None, None, "B", nonneg=True)
    n = len(B)
    a = _vector(a, n, "a", nonneg=True)
    g = _vector(g, n, "g", nonneg=True)
    y = _vector(y, n, "y", nonneg=True)
    K = (lambda x: matvec_t(B, x, n)) if transpose else (lambda x: matvec(B, x))
    s = [ai - ki for ai, ki in zip(a, K(a))]
    bad = [i for i, si in enumerate(s) if si <= 0]
    if bad:
        raise HypothesisFailed(f"slack a - {'B^T' if transpose else 'B'} a is not > 0 at rows {bad[:8]}")
    d = [gi - yi + ki for gi, yi, ki in zip(g, y, K(y))]
    alpha = max([Fraction(0)] + [di / si for di, si in zip(d, s)])
    Y = [yi + alpha * ai for yi, ai in zip(y, a)]
    # Recheck the conclusion exactly (the checker never trusts its own algebra).
    lhs = [Yi - ki for Yi, ki in zip(Y, K(Y))]
    assert all(Yi >= 0 for Yi in Y) and all(li >= gi for li, gi in zip(lhs, g))
    return {"Y": Y, "alpha": alpha, "slack": s}


# ---------------------------------------------------------------- L3

def goal_correction(A, b, v, c, z, w):
    """L3 (signed goal correction), real rational. A is m x n (m rows), b in Q^m, v, c, w in Q^n (w >= 0), z in Q^m.
    Returns r = b - A v, C = c.v + z.r, eta = c - A^T z and the radius R = |eta|.w. Conclusion (not checkable here:
    it is about the unknown x): every x with A x = b and |x - v| <= w has |c.x - C| <= R.
    """
    if not isinstance(A, list):
        raise InputError("A: expected a list of rows")
    m = len(A)
    v = _vector(v, None, "v")
    n = len(v)
    A = _matrix(A, m, n, "A")
    b = _vector(b, m, "b")
    c = _vector(c, n, "c")
    z = _vector(z, m, "z")
    w = _vector(w, n, "w", nonneg=True)
    r = [bi - ai for bi, ai in zip(b, matvec(A, v))]
    C = dot(c, v) + dot(z, r)
    eta = [ci - ai for ci, ai in zip(c, matvec_t(A, z, n))]
    R = sum((abs(ei) * wi for ei, wi in zip(eta, w)), Fraction(0))
    return {"r": r, "C": C, "eta": eta, "R": R}


def _gauss(x, what):
    """A Gaussian rational is a pair (re, im) of exact rationals."""
    if not isinstance(x, tuple) or len(x) != 2:
        raise InputError(f"{what}: expected a pair (re, im)")
    return (_scalar(x[0], f"{what}.re"), _scalar(x[1], f"{what}.im"))


def _gmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def _gconj(p):
    return (p[0], -p[1])


def goal_correction_gaussian(A, b, v, c, z, w):
    """L3 over Q(i) with the sesquilinear pairing <u, x> = sum conj(u_i) x_i (the functional is x -> <c, x>).
    eta = c - A^* z (adjoint, NOT transpose), C = <c, v> + <z, r>, and the returned radius
    R = sum (|Re eta_i| + |Im eta_i|) w_i is an exact rational upper bound of sum |eta_i| w_i.
    Entries are pairs (re, im); A is a list of dict rows of pairs.
    """
    m = len(A)
    v = [_gauss(x, f"v[{i}]") for i, x in enumerate(v)]
    n = len(v)
    if not isinstance(A, list) or any(not isinstance(row, dict) for row in A):
        raise InputError("A: expected a list of dict rows")
    A = [{j: _gauss(x, f"A[{i}][{j}]") for j, x in row.items()} for i, row in enumerate(A)]
    for i, row in enumerate(A):
        for j in row:
            if isinstance(j, bool) or not isinstance(j, int) or not 0 <= j < n:
                raise InputError(f"A[{i}]: column index {j!r} out of range")
    b = [_gauss(x, f"b[{i}]") for i, x in enumerate(b)]
    c = [_gauss(x, f"c[{i}]") for i, x in enumerate(c)]
    z = [_gauss(x, f"z[{i}]") for i, x in enumerate(z)]
    w = _vector(w, n, "w", nonneg=True)
    if len(b) != m or len(z) != m or len(c) != n:
        raise InputError("shape mismatch")
    zero = (Fraction(0), Fraction(0))

    def add(p, q):
        return (p[0] + q[0], p[1] + q[1])

    def sub(p, q):
        return (p[0] - q[0], p[1] - q[1])

    Av = []
    for row in A:
        s = zero
        for j, x in row.items():
            s = add(s, _gmul(x, v[j]))
        Av.append(s)
    r = [sub(bi, ai) for bi, ai in zip(b, Av)]
    C = zero
    for ci, vi in zip(c, v):
        C = add(C, _gmul(_gconj(ci), vi))
    for zi, ri in zip(z, r):
        C = add(C, _gmul(_gconj(zi), ri))
    Astar_z = [zero] * n  # (A^* z)_j = sum_i conj(A_ij) z_i
    for i, row in enumerate(A):
        for j, x in row.items():
            Astar_z[j] = add(Astar_z[j], _gmul(_gconj(x), z[i]))
    eta = [sub(ci, ai) for ci, ai in zip(c, Astar_z)]
    R = sum(((abs(e[0]) + abs(e[1])) * wi for e, wi in zip(eta, w)), Fraction(0))
    return {"r": r, "C": C, "eta": eta, "R": R}


# ---------------------------------------------------------------- L4 and the oracle

def solve(A, b):
    """Exact dense Gaussian elimination for a square system; returns None if A is singular. Oracle for tests."""
    n = len(A)
    M = [[Fraction(A[i].get(j, 0)) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for k in range(n):
        p = next((i for i in range(k, n) if M[i][k] != 0), None)
        if p is None:
            return None
        M[k], M[p] = M[p], M[k]
        piv = M[k][k]
        for i in range(k + 1, n):
            f = M[i][k] / piv
            if f:
                for j in range(k, n + 1):
                    M[i][j] -= f * M[k][j]
    x = [Fraction(0)] * n
    for i in reversed(range(n)):
        x[i] = (M[i][n] - sum((M[i][j] * x[j] for j in range(i + 1, n)), Fraction(0))) / M[i][i]
    return x


def i_minus(B, transpose=False):
    """I - B (or I - B^T) as a sparse matrix."""
    n = len(B)
    out = [dict() for _ in range(n)]
    for i, row in enumerate(B):
        for j, v in row.items():
            if transpose:
                out[j][i] = out[j].get(i, 0) - v
            else:
                out[i][j] = out[i].get(j, 0) - v
    for i in range(n):
        out[i][i] = out[i].get(i, 0) + 1
    return out


def spectral_radius_below_one(B):
    """Exact decision of rho(B) < 1 for square B >= 0: true iff I - B is nonsingular and (I - B)^{-1} 1 > 0
    (README, L4, part (c)). Returns (decision, a) with a = (I - B)^{-1} 1 when the decision is True."""
    B = _matrix(B, None, None, "B", nonneg=True)
    a = solve(i_minus(B), [1] * len(B))
    if a is None or any(x <= 0 for x in a):
        return False, None
    return True, a
