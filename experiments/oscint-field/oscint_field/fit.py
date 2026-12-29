# SPDX-License-Identifier: Apache-2.0
"""Floating proposals and holdout diagnostics. Proof decisions live elsewhere."""

from fractions import Fraction as Q
from itertools import product
from math import ceil, prod
import numpy as np
from scipy.optimize import least_squares
from .inputs import check


def arrays(rows, c):
    return tuple(
        np.asarray(z, dtype=float) for z in zip(*((float(t - c), y, s) for t, y, s, *_ in rows))
    )


def matrix(t, f):
    angle = 2 * np.pi * t[:, None] * np.asarray(f, dtype=float)
    a = np.ones((len(t), 1 + 2 * len(f)))
    a[:, 1::2] = np.cos(angle)
    a[:, 2::2] = np.sin(angle)
    return a


def solve(t, y, s, f):
    a = matrix(t, f)
    b, _, rank, _ = np.linalg.lstsq(a / s[:, None], y / s, rcond=None)
    return b, (y - a @ b) / s, rank


def suggest(p):
    t, y, s = arrays(p.train, p.center)
    span = float(p.span)
    fixed = list(map(float, p.fixed))
    lo, hi = np.asarray([[float(a * p.span), float(b * p.span)] for a, b in p.bands]).T
    denom = np.sum(((y - np.average(y, weights=1 / s**2)) / s) ** 2)
    check(denom > 0 and np.all(lo < hi), "insufficient floating precision for proposal")

    def residual(z):
        return solve(t, y, s, fixed + list(z / span))[1]

    def loss(z):
        d = residual(z)
        return float(d @ d / denom)

    def grid(q):
        axes = [np.linspace(left, r, max(1, ceil(q * (r - left))) + 1) for left, r in zip(lo, hi)]
        check(prod(map(len, axes)) <= 60000, "proposal grid too large")
        return sorted(((loss(np.array(z)), z) for z in product(*axes)))

    coarse = grid(1)
    fine = grid(6)
    starts = []
    for _, z in fine:
        if all(np.max(abs(np.array(z) - a)) > 0.75 for a in starts):
            starts.append(np.array(z))
            if len(starts) == 8:
                break
    sols = [(fine[0][0], np.array(fine[0][1]))]
    for a in starts:
        r = least_squares(
            residual, a, bounds=(lo, hi), xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=200
        )
        sols.append((loss(r.x), r.x))
    # Endpoints can win even when the constrained optimizer stops just inside.
    sols.extend((loss(np.array(z)), np.array(z)) for z in product(*zip(lo, hi)))
    sols.sort(key=lambda z: z[0])

    def coord(z):
        return tuple(max(a, min(b, Q(str(float(w))) / p.span)) for w, (a, b) in zip(z, p.bands))

    cand = coord(sols[0][1])
    other = next((x for x in sols if np.max(abs(x[1] - sols[0][1])) > 1), None)

    def row(pair):
        return {"periods": [str(1 / f) for f in coord(pair[1])], "relative_sse": pair[0]}

    return cand, {
        "coarse": row(coarse[0]),
        "fine": row(fine[0]),
        "other_trial": None if other is None else row(other),
        "refinements": len(starts),
    }


def evaluate(p, frequencies, values=None):
    rows = p.rows
    t, y, s = arrays(rows, p.center)
    if values is not None:
        y = np.array(values, dtype=float)
    train = np.array([r[3] == "train" for r in rows])
    beta, r, rank = solve(t[train], y[train], s[train], frequencies)
    check(rank == len(beta), "singular reported fit")
    pred = matrix(t, frequencies) @ beta
    score = {
        "coefficients": beta.tolist(),
        "weighted_sse": float(r @ r),
        "training_rows": int(train.sum()),
        "amplitudes": np.hypot(beta[1::2], beta[2::2]).tolist(),
        "test_rows": int((~train).sum()),
    }
    if (~train).any():
        score["test"] = metrics(y[~train], pred[~train])
    return score, pred


def metrics(y, p):
    d = np.array(p) - np.array(y)
    return dict(
        rmse=float(np.sqrt(np.mean(d * d))),
        mae=float(np.mean(abs(d))),
        worst=float(np.max(abs(d))),
        bias=float(np.mean(d)),
    )
