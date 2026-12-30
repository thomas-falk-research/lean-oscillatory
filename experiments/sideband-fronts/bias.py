# SPDX-License-Identifier: Apache-2.0
"""Exact uniform per-line tolerance for a necessary two-arm bias-scan identity."""
from fractions import Fraction as F


def differences(scan):
    return [(v, F(p)-F(m), F(q)-F(s)) for v, _, p, m, q, s in scan]


def lines(data, sign):
    # For |t| = |slope|/(1+|slope|), the two residuals are affine in t.
    return [(v, direction*y/2, -direction*(y + sign*x)/2)
            for v, x, y in data for direction in (1, -1)]


def fit(data, sign):
    curves = lines(data, sign)
    # At optimum, a boundary or a pair with opposite slopes supports the maximum.
    # Each pair supplies a lower bound (its intersection), even outside [0,1].
    # These and the single-line minima are sufficient by interval intersection.
    up = [(a, b) for _, a, b in curves if b > 0]
    down = [(a, b) for _, a, b in curves if b < 0]
    error = max(min(a, a+b) for _, a, b in curves)
    for a, b in up:
        for c, d in down:
            error = max(error, (b*c-a*d)/(b-d))
    t = max([F(0)] + [(error-c)/d for c, d in down])
    if t > 1 or any(a+b*t > error for _, a, b in curves):
        raise ArithmeticError('empty minimizer interval')
    active = sorted({v for v, a, b in curves if a+b*t == error})
    return error, t, active


def feasible(data, eps, sign):
    """Independent interval feasibility test by intersecting half spaces."""
    lo, hi = F(0), F(1)
    for _, x, y in data:
        d = y + sign*x
        if not d:
            if abs(y) > 2*eps:
                return False
            continue
        p, q = sorted(((y-2*eps)/d, (y+2*eps)/d))
        lo, hi = max(lo, p), min(hi, q)
    return lo <= hi


def audit(scan):
    data = differences(scan)
    if len(data) < 2:
        raise ValueError('at least two bias settings required')
    results = []
    for sign in (1, -1):
        err, t, active = fit(data, sign)
        if not feasible(data, err, sign) or (err and feasible(data, err*F(999999,1000000), sign)):
            raise ArithmeticError('minimax and interval intersection disagree')
        results.append(dict(sign=sign, epsilon=str(err), epsilon_pp=float(100*err),
                            slope=str(sign*t/(1-t)) if t != 1 else 'vertical', active_volts=active))
    return sorted(results, key=lambda x: F(x['epsilon']))
