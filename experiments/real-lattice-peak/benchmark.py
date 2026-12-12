# SPDX-License-Identifier: Apache-2.0
"""One-thread local comparisons. No result is accepted on timing alone."""
from fractions import Fraction as Q
from platform import python_version, machine
from random import Random
from statistics import median
from time import perf_counter_ns

import flint
from flint import acb, arb, ctx

from audit import alternate
from crosscheck import check, direct, gauss
from front import turning, endpoint, real, nodes, coefficient, check_airy
from spectrum import S, ERR, sample, cardinal, bessel, reduced


def challenger(t, x):
    # Reuse the endpoint algorithm, but give FLINT extra precision for cancellation.
    with ctx.workprec(176 + (5*t)//6):
        j = real(t).bessel_j(real(x))
    a, b = real(t), real(x)
    return acb(b/2).exp_pi_i()*j + b.sin_pi()*endpoint(a, b)[0]/arb.pi()


def timed(f):
    tic = perf_counter_ns()
    y = f()
    return (perf_counter_ns()-tic)/1.e6, y


def compare(methods, repeats, target, clear):
    rng = Random(134025)
    times = {key: [] for key in methods}
    widths = {}
    reference = None
    for _ in range(repeats):
        order = list(methods)
        rng.shuffle(order)
        for key in order:
            clear()
            ms, vals = timed(methods[key])
            if reference is None:
                reference = vals
            check(len(vals) == len(reference) > 0, "missing outputs")
            for z, w in zip(vals, reference):
                check(z.is_finite() and z.rad() < target and z.overlaps(w), key)
            widths[key] = max(float(z.rad()) for z in vals)
            times[key].append(ms)
    for k, runs in times.items():
        print(f"  {k:11s} median {median(runs):9.4f} ms  max-radius {widths[k]:.2e}",
              "trials", " ".join(f"{r:.4f}" for r in runs))


def compact():
    ts = [Q(j, 2) for j in range(41)]
    xs = [Q(2*j+1, 16) for j in range(192)]

    def integer():
        e = arb(0, real(ERR))
        out = []
        for t in ts:
            for x in xs:
                u, v = sample(t, x)
                out.append(acb(arb(u), arb(v))/(S*S)+acb(e, e))
        return out

    def matrices():
        return [v for row in gauss(list(map(real, ts)), list(map(real, xs)), 76) for v in row]

    def clear():
        for f in (cardinal, bessel, reduced):
            f.cache_clear()

    print("Compact, 7872 complex values, 1e-45 absolute radius")
    compare({"integer": integer, "Gauss": matrices}, 5, arb("1e-45"), clear)


def high(t, n):
    def clear():
        for f in (nodes, coefficient, check_airy):
            f.cache_clear()
    xs = [t+Q(2*j+1-n+(n % 2), 2) for j in range(n)]
    check(all(x.denominator == 2 for x in xs), "expected half-integers")
    print("Time", t, "batch", n, "1e-30 absolute radius")
    methods = {"auto": lambda: [turning(t, x)[0] for x in xs]}
    if t <= 1024 or t >= 10**7:
        methods["contour"] = lambda: [turning(t, x, "contour")[0] for x in xs]
    if t <= 8192:
        methods["raised-J"] = lambda: [challenger(t, x) for x in xs]
    if t <= 2048:
        methods["direct"] = lambda: [direct(real(t), real(x)) for x in xs]
    if t > 2048:
        methods["adaptive"] = lambda: [alternate(t, x) for x in xs]
    compare(methods, 5, arb("1e-30"), clear)
    print("  With cached constants")
    warm = {k: v for k, v in methods.items() if k in ("auto", "contour", "raised-J")}
    for f in warm.values():
        f()
    compare(warm, 5, arb("1e-30"), lambda: None)


if __name__ == "__main__":
    print("CPython", python_version(), machine(), "python-flint", flint.__version__,
          "FLINT", flint.__FLINT_VERSION__)
    with ctx.workprec(200):
        compact()
    with ctx.workprec(164):
        for time in (512, 2048, 8192, 10**6, 10**9, 10**12, 10**18):
            high(time, 6)
    print("PASS")
