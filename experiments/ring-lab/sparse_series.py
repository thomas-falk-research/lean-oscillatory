# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Research example for signed propagation on an infinite lattice.

Python 3.11+. Use 'solve REQUEST' and 'check REQUEST RESULT'.
All inputs are exact. No external dependencies, numerical integration or proof claims.
"""

import argparse
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
import json
from math import ceil, factorial, lcm
from pathlib import Path
import re
import sys


class Invalid(ValueError):
    """Malformed model or a result that does not match its request."""


class Limit(ArithmeticError):
    """No result within the scope or resource limits of this experiment."""


def require(ok, reason):
    if not ok:
        raise Invalid(reason)


def wire(obj):
    """Canonical encoding for comparing records, distinguishing booleans from integers."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def decode(raw):
    def pairs(items):
        d = dict(items)
        require(len(d) == len(items), "duplicate key")
        return d

    def integer(s):
        require(len(s) <= 64, "integer length")
        return int(s)

    def reject(_):
        raise Invalid("noninteger JSON number")

    require(type(raw) is bytes and len(raw) <= 65536, "byte limit")
    try:
        obj = json.loads(raw.decode("ascii"), object_pairs_hook=pairs, parse_float=reject,
                         parse_constant=reject, parse_int=integer)
    except RecursionError as exc:
        raise Invalid("JSON nesting") from exc
    except (UnicodeError, json.JSONDecodeError) as exc:
        raise Invalid("invalid JSON") from exc

    # A result nests one level deeper than a request. Reject deep payloads
    # before any comparison that re-serializes externally supplied fields.
    level = [obj]
    for _ in range(8):
        level = [child for x in level if isinstance(x, (list, dict))
                 for child in (x.values() if isinstance(x, dict) else x)]
        if not level:
            return obj
    raise Invalid("JSON nesting")


def scalar(x):
    if type(x) is str:
        require(re.fullmatch(r"-?(0|[1-9][0-9]{0,6})(/[1-9][0-9]{0,6})?", x), "rational")
    else:
        require(type(x) is int, "exact scalar")
    v = Q(x)
    require(abs(v.numerator) <= 10**6 and v.denominator <= 10**6, "scalar range")
    return v


@dataclass(frozen=True)
class Model:
    delta: tuple
    vectors: tuple
    rates: tuple
    phase: Q
    digits: int

    @property
    def scale(self):
        return 10 ** (self.digits + 14)


def model(q):
    keys = {"domain", "source", "detector", "time", "diagonal", "pairs", "convention", "digits"}
    require(type(q) is dict and set(q) == keys, "request shape")
    require(q["domain"] == "infinite-Z^d", "domain")
    require(q["convention"] in ("physical", "repository"), "convention")
    require(type(q["digits"]) is int and 1 <= q["digits"] <= 18, "precision")
    y = q["source"]
    require(type(y) is list and 1 <= len(y) <= 3, "dimension")

    def site(v, bound):
        require(type(v) is list and len(v) == len(y) and
                all(type(x) is int and abs(x) <= bound for x in v), "site")
        return tuple(v)

    delta = tuple(x - a for x, a in zip(site(q["detector"], 128), site(y, 128)))
    t = scalar(q["time"]) * (-1 if q["convention"] == "physical" else 1)
    phase = t * scalar(q["diagonal"])
    require(type(q["pairs"]) is list and len(q["pairs"]) <= 4, "hop count")
    vectors, rates = [], []
    for row in q["pairs"]:
        require(type(row) is list and len(row) == 3, "hop shape")
        z = site(row[0], 8)
        require(any(z), "diagonal belongs in diagonal")
        require(z not in vectors and tuple(-i for i in z) not in vectors, "duplicate pair")
        a, b = map(scalar, row[1:])
        require(a or b, "zero pair")
        # (u,v)/d = T h_z. Store one member. Its reverse is the conjugate.
        a, b = t * a, t * b
        d = lcm(a.denominator, b.denominator)
        vectors.append(z)
        rates.append((int(a * d), int(b * d), d))
    if abs(phase) > 16 or any(abs(u) + abs(v) > 16 * d for u, v, d in rates):
        raise Limit("scaled rate")
    if not t:
        vectors, rates = [], []
    return Model(delta, tuple(vectors), tuple(rates), phase, q["digits"])


def cutoff(m, free):
    """Producer uses a coordinate mass bound x >= |T h|."""
    if free is None:
        return 0, 0
    a, b, d = m.rates[free]
    x = abs(a) + abs(b)
    term, denom = 1, 1
    for n in range(97):
        term *= x
        denom *= d * (n + 1)
        h = (n + 2) * d
        if x < h:
            ticks = -((-2 * m.scale * term * h) // (denom * (h - x)))
            if ticks * 32 * 10**m.digits <= m.scale:
                return n, ticks
    raise Limit("tail order")


def plan(m):
    """Fraction-free elimination with large hopping columns pivoted first."""
    size = len(m.vectors)
    order = sorted(range(size), key=lambda j: Q(sum(map(abs, m.rates[j][:2])), m.rates[j][2]),
                   reverse=True)
    rows = [[v[i] for v in m.vectors] + [z] for i, z in enumerate(m.delta)]
    pivots, spare = [], []
    for col in order:
        r = len(pivots)
        pivot = next((k for k in range(r, len(rows)) if rows[k][col]), None)
        if pivot is None:
            spare.append(col)
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        head = rows[r]
        for i, row in enumerate(rows):
            if i != r and row[col]:
                rows[i] = [head[col] * a - row[col] * b for a, b in zip(row, head)]
        pivots.append(col)
    if len(spare) > 1:
        raise Limit("more than one free order")
    free = spare[0] if spare else None
    n, tail = cutoff(m, free)
    orders = []
    if not any(r[-1] for r in rows[len(pivots):]):
        for k in range(-n, n + 1):
            w = [0] * size
            if spare:
                w[free] = k
            for row, col in zip(rows, pivots):
                rhs = row[-1] - (k * row[free] if spare else 0)
                w[col], rem = divmod(rhs, row[col])
                if rem:
                    break
            else:
                orders.append(w)
    return dict(free=free, cutoff=n, tail_ticks=tail, orders=orders)


def det(a):
    if not a:
        return 1
    return sum((-1)**i * x * det([row[:i] + row[i + 1:] for row in a[1:]])
               for i, x in enumerate(a[0]))


def audit_plan(m, p):
    """Independent check by integer minors. Never call plan or cutoff here."""
    require(type(p) is dict and set(p) == {"free", "cutoff", "orders", "tail_ticks"}, "plan")
    f, n = p["free"], p["cutoff"]
    cols = m.vectors
    require(f is None or (type(f) is int and 0 <= f < len(cols)), "free order")
    require(type(n) is int and 0 <= n <= 96 and (f is not None or n == 0), "cutoff")
    need = 0
    if f is not None:
        a, b, d = m.rates[f]
        x = Q(abs(a) + abs(b), d)
        require(x < n + 2, "tail ratio")
        upper = 2 * x ** (n + 1) / factorial(n + 1) / (1 - x / (n + 2))
        need = ceil(upper * m.scale)
    require(type(p["tail_ticks"]) is int and p["tail_ticks"] == need and
            need * 32 * 10**m.digits <= m.scale, "tail")
    base = [j for j in range(len(cols)) if j != f]
    for minor in combinations(range(len(m.delta)), len(base)):
        matrix = [[cols[j][i] for j in base] for i in minor]
        divisor = det(matrix)
        if divisor:
            break
    else:
        raise Invalid("dependent basis")
    # Affine Cramer numerators for every integer k. Check rows outside the minor too.
    def numerators(v):
        return [det([row[:j] + [v[i]] + row[j+1:] for i, row in zip(minor, matrix)])
                for j in range(len(base))]

    origin = numerators(m.delta)
    slope = numerators(cols[f]) if f is not None else [0] * len(base)
    if f is not None:
        require(all(sum(s * cols[j][i] for j, s in zip(base, slope)) == divisor * v
                    for i, v in enumerate(cols[f])), "free order independent")
    expected = []
    for k in range(-n, n + 1):
        vals = [a - k * b for a, b in zip(origin, slope)]
        if any(u % divisor for u in vals):
            continue
        w = [0] * len(cols)
        if f is not None:
            w[f] = k
        for j, u in zip(base, vals):
            w[j] = u // divisor
        if all(sum(u * v[i] for u, v in zip(w, cols)) == x for i, x in enumerate(m.delta)):
            expected.append(w)
    require(wire(expected) == wire(p["orders"]), "incomplete or altered orders")


def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def factor(rate, order, scale, phase=False):
    """Return an integer pair with complex error at most 3/scale."""
    a, b, d = rate
    p = abs(order)
    if p > 256:
        raise Limit("coefficient order")
    power = (1, 0)
    for _ in range(p):
        power = mul(power, (b if order < 0 else -b, a))
    den = factorial(p) * d**p
    total = term = (1, 0)
    q = a*a + b*b
    # Keep the partial sum on a common exact denominator, round only once.
    for k in range(1, 193):
        if phase:
            step, nxt = d*k, mul(term, (0, a))
        else:
            step, nxt = d*d*k*(k+p), (-q*term[0], -q*term[1])
        u, v = mul(power, nxt)
        # Term k is the first omitted one. The scalar alternating series
        # decreases from here if |w|² <= (k+1)(k+p+1). For exp(iθ), real
        # θ, Taylor's integral remainder needs no decreasing-term test.
        if (phase or q <= d*d*(k+1)*(k+p+1)) and scale*(abs(u)+abs(v)) <= den*step:
            x, y = mul(power, total)
            return x * scale // den, y * scale // den
        total = (total[0]*step + nxt[0], total[1]*step + nxt[1])
        term, den = nxt, den * step
    raise Limit("series order")


def evaluate(m, p):
    g = m.scale
    orders = p["orders"]
    total = [0, 0]
    cache = {}
    for w in orders:
        z = (1, 0)
        for j, k in enumerate(w):
            if (j, k) not in cache:
                cache[j, k] = factor(m.rates[j], k, g)
            z = mul(z, cache[j, k])
        total[0] += z[0]
        total[1] += z[1]
    rot = factor((m.phase.numerator, 0, m.phase.denominator), 0, g, phase=True)
    center = mul(total, rot)
    count = len(m.vectors) + 1
    den = g**count
    # Every exact pair coefficient and the exact rotation have modulus <= 1.
    error = p["tail_ticks"] * (den // g) + len(orders) * ((g+3)**count - den)
    cells = [(max(-den, c-error), min(den, c+error)) for c in center]
    if any(l > h for l, h in cells):
        raise ArithmeticError("empty component")
    low = sum(0 if l <= 0 <= h else min(l*l, h*h) for l, h in cells)
    high = min(den*den, sum(max(l*l, h*h) for l, h in cells))
    if low > high:
        raise ArithmeticError("empty probability")
    units = 10**(m.digits+4)
    # With no active hops the source only rotates. On every other site
    # the order list is empty and the zero enclosure above is already exact.
    if not m.vectors and not any(m.delta):
        low = high = den * den
        if not m.phase:
            cells = [(den, den), (0, 0)]

    def ticks(l, h, d):
        return [l*units // d, -((-h*units) // d)]

    boxes = [ticks(l, h, den) for l, h in cells] + [ticks(low, high, den*den)]
    if any(h-l > 10000 for l, h in boxes):
        raise Limit("rounded width")
    return dict(scale=units, real=boxes[0], imag=boxes[1], probability=boxes[2])


def solve(q):
    m = model(q)
    p = plan(m)
    return dict(format="sparse-series-experiment/1", request=deepcopy(q), plan=p, output=evaluate(m, p))


def check(q, raw):
    m = model(q)
    claim = decode(raw)
    require(type(claim) is dict and set(claim) == {"format", "request", "plan", "output"}
            and claim["format"] == "sparse-series-experiment/1", "format")
    require(wire(q) == wire(claim["request"]), "request")
    audit_plan(m, claim["plan"])
    result = evaluate(m, claim["plan"])
    require(wire(result) == wire(claim["output"]), "output")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("solve", "check"))
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()
    if len(args.files) != (1 if args.action == "solve" else 2):
        parser.error("solve needs REQUEST, check needs REQUEST RESULT")

    def read(path):
        with path.open("rb") as f:
            return f.read(65537)

    try:
        q = decode(read(args.files[0]))
        if args.action == "solve":
            print(wire(solve(q)).decode())
        else:
            result = check(q, read(args.files[1]))
            print(wire(dict(status="REPLAY_MATCH", output=result)).decode())
    except OSError as exc:
        print(f"file error: {exc}", file=sys.stderr)
        return 1
    except Invalid as exc:
        print(wire(dict(status="INVALID", reason=str(exc))).decode(), file=sys.stderr)
        return 2
    except Limit as exc:
        print(wire(dict(status="UNRESOLVED", reason=str(exc))).decode(), file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
