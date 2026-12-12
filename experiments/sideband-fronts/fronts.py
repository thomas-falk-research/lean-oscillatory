# SPDX-License-Identifier: Apache-2.0
"""Paired work comparison. Timings are kept out of deterministic output."""
import argparse
from fractions import Fraction as F
import json
import math
import resource
import time
from pathlib import Path
import numpy as np
from flint import arb, ctx
from waves import coefficient, endpoints

SIZES = (128, 512, 2048, 8192, 32768, 131072)


def midpoint_reference(a, b, n):
    """Use a real midpoint grid. Every term below degree m integrates exactly.

    A real exponential has order-m Taylor error <= L^m/m! when |phase|<=L.
    After modulation, polynomial modes are bounded by 2*(m-1)+|n|.
    """
    with ctx.workprec(112):
        L = arb(a) + abs(arb(b))
        m = 3*(a + abs(b)) + 50
        err = 2 * (m*L.log() - arb(m+1).lgamma()).exp()
        if not err < arb('1e-18'):
            raise ArithmeticError('Taylor order')
        K = 2*m+abs(n)
        K += K % 2
        step, total = arb.pi()/K, arb(0)
        for j in range(1, K, 2):
            x = j*step
            total += (a*x.sin() + b*(2*x).sin() - n*x).cos()
        return 2*total/K + arb(0, 1)*err, K


def fft_value(a, b, n):
    k = 1 << (4*a + abs(n)).bit_length()
    x = np.arange(k)*((2*math.pi)/k)
    return np.fft.fft(np.exp(1j*(a*np.sin(x) + b*np.sin(2*x))))[n % k]/k


def compare(x, y):
    if not (x.overlaps(y) and 2*x.rad() < arb('1e-12') and 2*y.rad() < arb('1e-12')):
        raise ArithmeticError(f'unresolved interval comparison {x}, {y}')


def run(a, p, times, repeats):
    n, b = (a, 0) if p == 3 else (3*a//4, -a//8)
    fast = 'shift' if p == 3 else 'front'
    z, plans = {}, {}
    for trial in range(repeats):
        order = ['real', fast] if trial % 2 == 0 else [fast, 'real']
        for route in order:
            start = time.perf_counter_ns()
            z[route], plans[route] = coefficient(a, b, n, route=route)
            times.append(dict(a=a, p=p, trial=trial, route=route,
                              elapsed_ns=time.perf_counter_ns()-start))
        compare(z[fast], z['real'])
    estimate = z[fast]
    diff = abs(fft_value(a, b, n) - float(estimate))
    if diff > 5e-11:
        raise ArithmeticError(f'FFT discrepancy {a}, {p}, {diff}')
    ref = None
    if p == 5:
        check, k = midpoint_reference(a, b, n)
        compare(estimate, check)
        ref = dict(grid=k, value=endpoints(check))
        if plans[fast]['evaluations'] > 57:
            raise ArithmeticError('front work ceiling')
    factor = 6 if p == 3 else 40
    leading = math.gamma(1/p)*math.cos(math.pi/(2*p))*factor**(1/p)/(math.pi*p)
    return dict(a=a, b=b, n=n, p=p, plans=plans, result=endpoints(estimate),
                real=endpoints(z['real']), taylor_midpoint=ref, fft_abs_diff=float(diff),
                ratio=plans['real']['evaluations']/plans[fast]['evaluations'],
                scaled=float(estimate)*a**(1/p), leading=leading)


def challenge():
    records = []
    for a in (128, 513, 2048, 8195):
        for ratio in [F(-1, 8)+F(s, 100) for s in (-1, 1)]:
            b = a*ratio
            n = round(a + 2*b)
            u, meta = coefficient(a, b, n, route='shift')
            v, _ = coefficient(a, b, n, route='real')
            compare(u, v)
            records.append(dict(a=a, b=str(b), n=n, value=endpoints(u), **meta))
    for root in (2, 3, 5, 8):
        a = root**5
        for sign in (-1, 1):
            d = sign*F(root**3, 100)
            b = -F(a, 8)+d
            center = F(3*a, 4)+2*d
            for n in (math.ceil(center-root), math.floor(center+root)):
                u, meta = coefficient(a, b, n, route='front')
                v, _ = coefficient(a, b, n, route='real')
                compare(u, v)
                if meta['evaluations'] > 57:
                    raise ArithmeticError('detuned work ceiling')
                records.append(dict(a=a, b=str(b), n=n, value=endpoints(u), **meta))
    return records


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--times', type=Path)
    args = parser.parse_args()
    times = []
    results = [run(a, p, times, 3 if args.times else 1) for a in SIZES for p in (3, 5)]
    out = dict(comparisons=results, challenges=challenge())
    if args.times:
        args.times.write_text(json.dumps(dict(samples=times,
                peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss), indent=2)+'\n')
    print(json.dumps(out, indent=2))
