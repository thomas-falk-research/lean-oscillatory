# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Enclose an infinite-line Hermitian hopping amplitude by sampling a ring."""

import argparse
from fractions import Fraction as Q
import json
import re
import sys

from flint import acb, arb, ctx


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def number(x):
    if type(x) is str:
        require(
            len(x) <= 64 and re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+|\.[0-9]+)?", x),
            "use an integer, fraction or decimal with leading digit",
        )
    else:
        require(type(x) in (int, Q), "exact rationals required")
    x = Q(x)
    require(abs(x) <= 10**6 and x.denominator <= 10**30, "input magnitude or denominator")
    return x


def stencil(hops):
    return [(z, arb(str(x)), arb(str(y))) for z, (x, y) in enumerate(hops, 1) if x or y]


def rotate(hops):
    """Check exact phase compatibility without dividing by irrational norms."""
    a, b = hops[0]
    # The unnormalized w is -i times the conjugate of h(1).
    x, y = (-b, -a) if a or b else (Q(1), Q(0))
    c, d = Q(1), Q(0)
    imag = []
    for real, im in hops:
        c, d = c * x - d * y, c * y + d * x
        if real * c - im * d:
            return None
        imag.append(im * c + real * d)
    w = acb(arb(str(x)), arb(str(y)))
    norm = abs(w)
    return w / norm, [(z, arb(0), arb(str(v)) / norm**z) for z, v in enumerate(imag, 1) if v]


def quadratic(a, b):
    # Upper bound on max_{-1 <= y <= 1} a*y + b*(2*y*y-1).
    if b < 0 and not abs(a) > -4 * b:
        return -b - a * a / (8 * b)
    return abs(a) + b


def nodes(h):
    # Imaginary symbol on the upper edge, before multiplication by sinh(z*s).
    for j in range(256):
        row = []
        for z, x, y in h:
            sn, cs = (arb(j * z) / 128).sin_cos_pi()
            row.append(2 * (y * cs - x * sn))
        yield row


def bounds(t, h, s, table):
    factors = [(z * s).sinh() for z, x, y in h]
    triangle = arb(0)
    curvature = arb(0)
    for (z, x, y), factor in zip(h, factors, strict=True):
        term = 2 * abs(t) * abs(acb(x, y)) * factor
        triangle += term
        curvature += term * z * z
    if table is None:
        return triangle, triangle
    if not table:
        terms = {z: -2 * t * y * f for (z, x, y), f in zip(h, factors, strict=True)}
        a, b = terms.get(1, arb(0)), terms.get(2, arb(0))
        return quadratic(a, b).min(triangle), quadratic(-a, -b).min(triangle)
    plus = minus = arb(0)
    for row in table:
        value = -t * sum((x * f for x, f in zip(row, factors, strict=True)), arb(0))
        plus = plus.max(value)
        minus = minus.max(-value)
    remainder = curvature * (arb.pi() / 128) ** 2 / 8
    return (plus + remainder).min(triangle), (minus + remainder).min(triangle)


def plan(t, n, h, digits, directional):
    table = None
    if directional:
        table = [] if all(z <= 2 and x.is_zero() for z, x, y in h) else list(nodes(h))
    scale = 10**digits
    best = None
    for m in (
        1,
        2,
        4,
        8,
        12,
        16,
        24,
        32,
        48,
        60,
        64,
        80,
        100,
        125,
        160,
        200,
        250,
        375,
        500,
        750,
        1000,
        1500,
        2000,
        3000,
    ):
        s = arb(m) / 1000
        plus, minus = bounds(t, h, s, table)
        if n:
            tail = ((plus - n * s) if n > 0 else (minus + n * s)).exp()
            if tail * 8 * scale < 1:
                return 0, m, tail
        # Infinite aliases n + l*K and n - l*K, l >= 1.
        c = (plus - n * s).exp() + (minus + n * s).exp()
        k = int(((1 + c * 8 * scale).log() / s).upper().ceil().unique_fmpz()) + 1
        if best is None or k < best[0]:
            best = k, m, c / (k * s).expm1()
    require(best[2] * 8 * scale < 1, "alias budget")
    return best


def ring(t, n, h0, h, k):
    total = acb(0)
    step = 2 * arb.pi() / k
    for j in range(k):
        x = j * step
        p = h0
        for z, a, b in h:
            sn, cs = (z * x).sin_cos()
            p += 2 * (a * cs + b * sn)
        sn, cs = (t * p + n * x).sin_cos()
        total += acb(cs, sn)
    return total / k


def paired_ring(t, n, h0, h, k, w):
    # The two unpaired nodes are exact. All remaining nodes have a conjugate.
    total = arb(1)
    if k % 2 == 0:
        total += (-1) ** n
    step = 2 * arb.pi() / k
    for j in range(1, (k + 1) // 2):
        x = j * step
        p = sum((2 * b * (z * x).sin() for z, _, b in h), arb(0))
        total += 2 * (t * p + n * x).cos()
    return acb(0, t * h0).exp() * w ** (-n) * (total / k)


def endpoints(ball, digits):
    # Check the emitted decimal width including outward display rounding.
    value = ball * 10 ** (digits + 4)
    lo = int(value.lower().floor().unique_fmpz())
    hi = int(value.upper().ceil().unique_fmpz())
    require(0 <= hi - lo <= 10000, "component width unresolved")
    return [lo, hi]


def enclose(time, site, hops, *, diagonal=0, digits=12, cap=1000000, directional=True):
    """hops[z-1] = (real, imaginary) at +z. Reverse hops are conjugates."""
    require(type(site) is int and abs(site) <= 10**7, "site")
    require(type(digits) is int and 1 <= digits <= 30, "precision")
    require(type(cap) is int and 0 <= cap <= 1000000, "sample cap")
    require(type(directional) is bool, "directional flag")
    require(type(hops) in (tuple, list) and len(hops) <= 8, "range")
    require(all(type(r) in (list, tuple) and len(r) == 2 for r in hops), "hop pairs")
    time, diagonal = number(time), number(diagonal)
    hops = [(number(x), number(y)) for x, y in hops]
    with ctx.workprec(176):
        t = arb(str(time))
        h0 = arb(str(diagonal))
        h = stencil(hops)
        paired = False
        samples = 0
        if not time or not h:
            k, m, err = 0, 0, arb(0)
            value = acb(0) if site else acb(0, t * h0).exp()
            method = "diagonal"
        else:
            rotation = rotate(hops)
            if rotation is not None:
                w, h = rotation
                paired = True
            k, m, err = plan(t, site, h, digits, directional)
            samples = k // 2 + 1 if paired and k else k
            if samples > cap:
                raise ArithmeticError(f"sample cap {cap}, plan requires {samples}")
            if not k:
                value = acb(0)
            elif paired:
                value = paired_ring(t, site, h0, h, k, w)
            else:
                value = ring(t, site, h0, h, k)
            method = "ring" if k else "tail"
        padding = arb(0, 1) * err
        return dict(
            time=str(time),
            site=site,
            diagonal=str(diagonal),
            hops=[[str(a), str(b)] for a, b in hops],
            directional=directional,
            method=method,
            paired=paired,
            grid=k,
            samples=samples,
            strip=str(Q(m, 1000)),
            digits=digits,
            unit=f"1/{10 ** (digits + 4)}",
            real=endpoints(value.real + padding, digits),
            imag=endpoints(value.imag + padding, digits),
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("time")
    parser.add_argument("site", type=int)
    parser.add_argument(
        "--hop",
        nargs=2,
        action="append",
        default=[],
        metavar=("RE", "IM"),
        help="repeat for +1,+2,... including intervening zeros",
    )
    parser.add_argument("--diagonal", default="0")
    parser.add_argument("--digits", type=int, default=12)
    parser.add_argument("--cap", type=int, default=1000000)
    parser.add_argument("--triangle", action="store_true", help="use symmetric strip bound")
    args = parser.parse_args()
    try:
        result = enclose(
            args.time,
            args.site,
            args.hop,
            diagonal=args.diagonal,
            digits=args.digits,
            cap=args.cap,
            directional=not args.triangle,
        )
    except (ValueError, TypeError, ArithmeticError) as exc:
        print("Invalid or unresolved:", exc, file=sys.stderr)
        return 3
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
