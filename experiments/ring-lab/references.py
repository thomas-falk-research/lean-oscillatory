# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
"""Independent reference calculations for the signed-time ring study."""

from flint import acb, arb, ctx

from ring import enclose
from sparse_series import factor


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def forward(x, n, *, inject=False):
    """Enclose J_n on a positive argument ball using local residuals."""
    check(type(n) is int and 0 <= n <= 1000000 and x.is_finite() and x > 0, "domain")
    if n < 2:
        return x.bessel_j(n)
    check(x >= n - 1, "past forward range")
    a, b = x.bessel_j(0), x.bessel_j(1)
    defect = a.rad().max(b.rad())
    a, b = a.mid(), b.mid()
    for k in range(1, n):
        prediction = (2 * k * b) / x - a
        c = prediction.mid()
        if inject and k == n - 1:
            c = (c + arb("1/1000")).mid()
        defect = defect.max(abs(c - prediction).upper())
        a, b = b, c
    factor = arb((n + 1) ** 2)
    if x > n - 1:
        gap = 1 - (n - 1) / x
        if gap > 0:
            factor = factor.min(2 * (n + 2) / gap.sqrt())
    check(defect.is_finite(), "indeterminate residual")
    return b + arb(0, 1) * factor * defect


def bessel(t, n):
    """Diagonal −1/3 and h(1)=1−i/2. Handle both signs of site and time."""
    check(type(t) in (arb, int) and type(n) is int, "reference inputs")
    t = arb(t)
    check(t.is_finite() and (t == 0 or t > 0 or t < 0), "ambiguous time")
    if t == 0:
        return acb(int(n == 0))
    p = acb(1, arb("-1/2"))
    x = abs(t) * arb(5).sqrt()
    m = abs(n)
    j = forward(x, m) if x >= m - 1 else x.bessel_j(m)
    if (t < 0) != (n < 0) and m % 2:
        j = -j
    return acb(0, -t / 3).exp() * (acb(0, 1) * p / abs(p)) ** n * j


def compare(result, ref):
    check(ref.is_finite() and ref.rad() < arb("1e-14"), "reference too wide")
    unit = arb(result["unit"])
    for key, v in (("real", ref.real), ("imag", ref.imag)):
        lo, hi = result[key]
        check(0 <= hi - lo <= 10000, "width")
        check(not (v < lo * unit or v > hi * unit), "disjoint " + key)


def long_times():
    for value in ("0", "1/5", "-1/5", "1", "-1", "20", "-20", "2000", "-2000", "200000", "-200000"):
        t = arb(value)
        sites = (
            {223607}
            if abs(t) == 200000
            else {-1, 0, 1, int(abs(float(t)) * 1.12), int(abs(float(t)) * 3.4) + 4}
        )
        for n in sorted(sites):
            result = enclose(value, n, [(1, "-1/2")], diagonal="-1/3")
            ref = bessel(t, n)
            compare(result, ref)
            print("line", value, n, result["samples"], result["method"], ref.str(19), flush=True)


def midpoint(t, n):
    """Independent midpoint grid, optical gauge and Taylor remainder."""
    check(type(t) is int and type(n) is int, "midpoint inputs")
    check(abs(t) <= 2000 and abs(n) <= 1001, "midpoint regime")
    k = 31000
    total = arb(0)
    # Opposite midpoints give conjugate contributions before gauge rotation.
    for j in range(k // 2):
        x = arb.pi() * (2 * j + 1) / k
        total += (2 * t * x.sin() + t * (2 * x).sin() / 2 - n * x).cos()
    remainder = 2 * (arb(11) / 12) ** 15000
    return acb(0, 1) ** n * (2 * total / k + arb(0, 1) * remainder)


def directional():
    for t in (2000, -2000):
        for n in (1000, -1000, 1001, -1001):
            ref = midpoint(t, n)
            samples = []
            for mode in (False, True):
                result = enclose(t, n, [(1, 0), (0, "1/4")], directional=mode)
                compare(result, ref)
                samples.append(result["samples"])
            print("directional", t, n, *samples, ref.str(20), flush=True)
            if t * n > 0:
                check(10 * samples[1] <= 9 * samples[0], "work reduction")


def controls():
    for n in (2, 3, 7, 100):
        for x in (arb(n - 1), arb(n - 1) + arb("0.001"), arb(n), 3 * (arb(2 * n) / 3)):
            ref = x.bessel_j(n)
            value = forward(x, n)
            check(value.overlaps(ref) and value.rad() < arb("1e-14"), "turning point")
            altered = forward(x, n, inject=True)
            check(altered.overlaps(ref) and altered.rad() > arb("1e-4"), "injected defect")
        try:
            forward(arb(n - 1) - arb("0.001"), n)
        except ArithmeticError as exc:
            check(str(exc) == "past forward range", "wrong refusal")
        else:
            raise ArithmeticError("missed range control")
    print("turning, defect and refusal controls passed")


def sparse_controls():
    """Compare integer recurrences to Arb, including cancellation near the rate limit."""
    rates = [(16, 0, 1), (-16, 0, 1), (0, 16, 1), (0, -16, 1), (-9, 7, 1),
             (3, -13, 1), (1, -2, 999983), (110, 2, 7)]
    orders = (0, 1, -1, 2, -3, 13, -21, 31, -45, 87, 99, 128, 191, -255, 256)
    count = 0
    for a, b, d in rates:
        w = acb(a, b) / d
        for digits in (1, 10, 18):
            g = 10**(digits + 14)
            for k in orders:
                v = w.conjugate() if k < 0 else w
                ref = (2 * abs(v)).bessel_j(abs(k)) * (acb(0, 1) * v / abs(v))**abs(k)
                got = acb(*factor((a, b, d), k, g))
                check(abs(g * ref - got) < 3, f"sparse coefficient {a, b, d, digits, k}")
                count += 1
            ref = acb(0, arb(a) / d).exp()
            got = acb(*factor((a, 0, d), 0, g, phase=True))
            check(abs(g * ref - got) < 3, f"sparse phase {a, d, digits}")
            count += 1
    print("sparse coefficient and phase comparisons passed", count)


if __name__ == "__main__":
    with ctx.workprec(220):
        controls()
        directional()
        long_times()
    with ctx.workprec(512):
        sparse_controls()
