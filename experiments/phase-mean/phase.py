# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Plan a phase average or bound it from a calibrated regular scan. See README.md."""

from fractions import Fraction as F
import hashlib
import json
import os
import re
import stat
import sys

CAP = 4096
MAX_BYTES = 400000
SCALE = 10**30
USAGE = ("plan Q error losses tolerance | "
         "read|ratio Q error losses successes file [--calibrated]")
EXIT = {"PLAN": 0, "OUTER_BOUND": 0, "CONFLICT": 1, "IMPOSSIBLE": 1,
        "INVALID": 2, "CAP": 3, "ABSTAIN": 3}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def number(s, *, fraction=True):
    require(type(s) is str and 1 <= len(s) <= 32
            and re.fullmatch(r"(?:0|[1-9][0-9]*)(?:[.][0-9]+|/[1-9][0-9]*)?", s)
            and (fraction or "/" not in s), "exact unsigned numeral required")
    return F(s)


def count(s):
    require(type(s) is str and re.fullmatch(r"0|[1-9][0-9]{0,3}", s), "attempt count")
    n = int(s)
    require(n <= CAP, "count beyond interface cap")
    return n


def parameters(Q, error, lost):
    q, d, k = number(Q), number(error), count(lost)
    require(q < 1 and d < 1, "need Q and error below one")
    return q, d, k


def schedule(Q, error, lost, successes):
    q, d, k = parameters(Q, error, lost)
    m = count(successes)
    require(m > 0 and m + k <= CAP, "schedule beyond interface cap")
    return q, d, k, m


# Positive denominators. Keep large powers unreduced and round only for display.
def display(pair, up=True):
    num, den = pair
    if num < 0 or den <= 0:
        raise ArithmeticError("invalid interval")
    scale, width = SCALE, 30
    while num and num * scale < den * SCALE and width < 110:
        scale *= 10
        width += 1
    ticks = -(-num * scale // den) if up else num * scale // den
    return (str(ticks // scale) + "." + str(ticks % scale).zfill(width)).rstrip("0").rstrip(".")


def factors(q, d, m):
    """Bounds L,H for the measured average divided by the unknown mass."""
    a, b = q.numerator**m, q.denominator**m
    v, w = d.numerator, d.denominator
    return ((w - v) * (b - a), w * (b + a)), ((w + v) * (b + a), w * (b - a))


def risk(low, high):
    a = high[0] * low[1]
    b = low[0] * high[1]
    return a - b, a + b


def less(x, y):
    return x[0] * y[1] < x[1] * y[0]


def larger(x, y):
    return y if less(x, y) else x


def minimum(q, d, tol, raw=False):
    """First sufficient success count within capacity, by exact comparisons."""
    a, b = q.numerator, q.denominator

    def enough(m):
        p, h = a**m, b**m
        if raw:
            return (1 + d) * (h + p) <= (1 + tol) * (h - p)
        return (1 - tol) * (1 + d) * (h + p)**2 <= (1 + tol) * (1 - d) * (h - p)**2

    if not enough(CAP):
        return None
    left, right = 0, CAP
    while right - left > 1:
        m = (left + right) // 2
        if enough(m):
            right = m
        else:
            left = m
    return right


def plan(Q, error, lost, target):
    """Arguments are exact strings. The target is a relative error below one."""
    q, d, k = parameters(Q, error, lost)
    tol = number(target)
    require(tol < 1, "tolerance must be less than one")
    model = dict(Q=Q, error=error, allowed=k, tolerance=target)
    if tol < d or (tol == d and q > 0):
        return dict(model, status="IMPOSSIBLE", reason="gain floor or positive finite alias")
    m = minimum(q, d, tol)
    if m is None or m + k > CAP:
        return dict(model, status="CAP", reason="attempts exceed 4096")
    low, high = factors(q, d, m)
    raw = minimum(q, d, tol, raw=True)
    result = dict(model, status="PLAN", successes=m, max_attempts=m + k,
                  error_up=display(risk(low, high)),
                  raw_error_up=display((high[0] - high[1], high[1])),
                  raw_min_attempts=raw + k if raw and raw + k <= CAP else ">4096")
    if m > 1:
        result["previous_error_down"] = display(risk(*factors(q, d, m - 1)), up=False)
    return result


def triple(q, d, values):
    """Exact compatibility on three equally spaced phases. See BOUND.md."""
    small, middle, large = sorted(values)
    # Multiply the three independent true-power intervals by 1 - d².
    a, c = small * (1 + d), large * (1 - d)
    if a >= c:
        return True
    if not q:
        return False
    k = q + 1 / q
    kk = k * k
    if kk * (c - a)**2 > 4 * (a*a + a*c + c*c):
        return False
    # Mean middle reading of the two boundary atoms with the prescribed ratio.
    pivot = a*c * (a + c) * (kk + 2) / (2 * (kk * (a*a - a*c + c*c) - (a + c)**2))
    lower = max(a, middle * (1 - d))
    upper = min(c, middle * (1 + d))
    b = min(upper, max(lower, pivot))

    # Coordinate x points towards the smallest reading. The upper hull is
    # parametrized by the larger solution of 2u² + ku - 1 = x.
    scale = (kk - 1) / (2 * (a + b + c))
    x = (2*a - b - c) * scale
    if 2*x >= -(k + 1):
        return True
    start = max(-1, -k / 4)
    if x < 2*start**2 + k*start - 1:
        return False
    y2 = 3 * ((c - b) * scale)**2
    disc = kk + 8*(x + 1)
    left = 2*(x*x + y2) + 6*kk*x + kk*kk + kk - 2
    return left <= 0 or left**2 <= kk * (kk + 2*x - 1)**2 * disc


def shape(q, d, values):
    """Additional necessary tests on the same scan, with independent errors."""
    m = len(values)
    if m % 3 == 0:
        for i in range(m // 3):
            if not triple(q, d, values[i::m // 3]):
                return dict(reason="incompatible triple", first_slot=i, stride=m // 3)
    if m < 2:
        return None
    exact = {2: F(1), 3: F(3, 4), 4: F(1, 2), 6: F(1, 4)}
    sine2 = exact.get(m, F(22, 7*m)**2)
    lhs, rhs = (1 - q*q)**2, 16*q*q*sine2
    for i, x in enumerate(values):
        y = values[(i + 1) % m]
        a, b = max(x, y) * (1 - d), min(x, y) * (1 + d)
        if a > b and (a - b)**2 * lhs > a*b * rhs:
            return dict(reason="adjacent contrast", first_slot=i, stride=1)
    return None


def masses(top, bottom, n, low, high):
    return (top * high[1], SCALE * n * high[0]), (bottom * low[1], SCALE * n * low[0])


def relative(estimate, endpoint):
    a = estimate.numerator * endpoint[1]
    b = estimate.denominator * endpoint[0]
    return abs(a - b), b


def read(Q, error, lost, successes, data, *, attest=False, exact=False):
    """Read raw bytes. Only the CLI checks the file type."""
    require(type(attest) is bool and type(exact) is bool, "boolean flags required")
    q, d, k, m = schedule(Q, error, lost, successes)
    require(type(data) is bytes and 0 < len(data) <= MAX_BYTES and data.isascii(),
            "ASCII data or size")
    lines = data.decode("ascii").split("\n")
    require(lines.pop() == "" and lines and lines.pop(0) == "attempt,slot,power_uW",
            "header or missing final LF")
    values = []
    erased = 0
    for i, line in enumerate(lines):
        parts = line.split(",")
        require(len(parts) == 3 and parts[:2] == [str(i), str(len(values))]
                and erased <= k and len(values) < m and i < m + k, "roster")
        if parts[-1] == "LOST":
            erased += 1
        else:
            y = number(parts[-1], fraction=False)
            require(y > 0, "nonpositive power")
            ticks, rem = divmod(y.numerator * SCALE, y.denominator)
            require(not rem, "power scale")
            values.append(ticks)
    base = dict(sha256=hashlib.sha256(data).hexdigest(), paid=len(lines),
                losses=erased, successes=len(values), grid=m, Q=Q, error=error, allowed=k)
    if not attest or erased > k or len(values) < m:
        reason = "missing calibration" if not attest else ("loss budget" if erased > k else "incomplete")
        return dict(base, status="ABSTAIN", reason=reason)
    low_factor, high_factor = factors(q, d, m)
    total = sum(values)
    low, high = masses(total, total, m, low_factor, high_factor)
    for n in range(1, m):
        stride, rem = divmod(m, n)
        if rem:
            continue
        limits = factors(q, d, n)
        sums = [sum(values[j::stride]) for j in range(stride)]
        u, v = masses(max(sums), min(sums), n, *limits)
        lo, hi = larger(low, u), v if less(v, high) else high
        if less(hi, lo):
            # Replay this divisor in slot order to localize the first conflict.
            for j, part in enumerate(sums):
                x, y = masses(part, part, n, *limits)
                low, high = larger(low, x), y if less(y, high) else high
                if less(high, low):
                    return dict(base, status="CONFLICT", reason="incompatible mass intervals",
                                subgrid_size=n, first_slot=j)
            raise ArithmeticError("conflict localization")
        low, high = lo, hi
    conflict = shape(q, d, values)
    if conflict:
        return dict(base, status="CONFLICT", **conflict)
    center = (2 * low[0] * high[0], low[0] * high[1] + low[1] * high[0])
    printed = display(center, up=False)
    radius = larger(relative(F(printed), low), relative(F(printed), high))
    if exact:
        base["estimate_ratio_hex"] = [hex(v) for v in center]
    return dict(base, status="OUTER_BOUND", low_uW=display(low, up=False), high_uW=display(high),
                estimate_uW=printed, printed_error_up=display(radius),
                ideal_error_up=display(risk(low_factor, high_factor)))


def load(name):
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_NOCTTY)
    with os.fdopen(fd, "rb") as stream:
        require(stat.S_ISREG(os.fstat(fd).st_mode), "need regular file")
        return stream.read(MAX_BYTES + 1)


def main(args):
    if len(args) == 5 and args[0] == "plan":
        return plan(*args[1:])
    if len(args) in (6, 7) and args[0] in ("read", "ratio"):
        require(len(args) == 6 or args[6] == "--calibrated", "unknown flag")
        schedule(*args[1:5])
        return read(*args[1:5], load(args[5]), attest=len(args) == 7, exact=args[0] == "ratio")
    raise ValueError(USAGE)


if __name__ == "__main__":
    try:
        answer = main(sys.argv[1:])
    except OSError as exc:
        answer = dict(status="INVALID", reason=f"file error (errno {exc.errno})")
    except ValueError as exc:
        answer = dict(status="INVALID", reason=str(exc))
    print(json.dumps(answer, sort_keys=True))
    sys.exit(EXIT[answer["status"]])
