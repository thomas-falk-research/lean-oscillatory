# SPDX-License-Identifier: Apache-2.0
"""Exploratory balanced-pair design at the paper's fixed quadrature MZM."""
import json
from itertools import product
from math import pi, sqrt
from flint import acb, arb, ctx
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from waves import endpoints, optical


def search():
    # Exploratory floating-point proposals only. The reported designs are re-evaluated in Arb.
    x = np.arange(512)*(2*pi/512)
    envelope = np.cos(pi/4 - (0.98/sqrt(2))*np.cos(x))

    def power(a, b):
        wave = envelope*np.exp(1j*(a*np.sin(x)+b*np.sin(2*x)))
        return abs(np.fft.fft(wave)[:2]/len(x))**2

    def equalize(b):
        a = brentq(lambda a: np.subtract(*power(a, b)), 0, 1.9)
        return a, 4*min(power(a, b))

    result = minimize_scalar(lambda b: -equalize(b)[1], method='bounded', bounds=(-0.6, 0.6),
                             options={'xatol': 1e-12})
    if not result.success:
        raise ArithmeticError(result.message)
    return equalize(0)[0], equalize(result.x)[0], result.x


def single_bound(arm, threshold):
    """Cover BOTH quadratures of an arbitrary sinusoid with verified boxes.

    Evaluate each center using a one-tone Bessel reduction. The amplitude change
    on each box is <= radius/2 by Cauchy-Schwarz, with unit incident field.
    """
    cap = arb('1.1')*arb(2).sqrt()
    stack = [(arb(0), arb(0), arb(2), 0)]
    visited = pruned = depth = 0
    worst = arb(0)
    while stack:
        u, v, half, level = stack.pop()
        visited += 1
        radius = half * arb(2).sqrt()
        if (u*u+v*v).sqrt() > cap + radius:
            pruned += 1
            continue
        r = (u*u+(v-arm)**2).sqrt()
        s = (u*u+(v+arm)**2).sqrt()
        # Four times the line powers. Use the removable value of J1(x)/x at zero.
        upper0 = (r.bessel_j(0)**2 + s.bessel_j(0)**2).sqrt() + radius
        if upper0**2 < threshold:
            worst = worst.max(upper0**2)
            continue
        j, k = r.bessel_j(1), s.bessel_j(1)
        p = j*j+k*k + 4*u*arm*(j/r if r > 0 else arb(0, 1))*(k/s if s > 0 else arb(0, 1))
        upper1 = p.nonnegative_part().sqrt()+radius
        if upper1**2 < threshold:
            worst = worst.max(upper1**2)
            continue
        if level >= 18 or visited > 100000:
            raise ArithmeticError('single-tone cover unresolved')
        depth = max(depth, level+1)
        for dx in (-half/2, half/2):
            for dy in (-half/2, half/2):
                stack.append((u+dx, v+dy, half/2, level+1))
    return dict(boxes=visited, outside=pruned, depth=depth, upper=endpoints(worst)[1])


def design(a, b, stress=False):
    a, b = arb(a), arb(b)
    if not (a*a+b*b)/2 < arb('1.21'):
        raise ArithmeticError('RMS cap exceeded')
    err = arb(0, 1) if stress else arb(0)
    pm = a / (arb.pi()*arb(2).sqrt()) + err*arb('0.002')
    beta = arb('0.98') + err/100
    bias = arb.pi()/2 + err/100
    powers = optical(pm, beta, bias, b+err/100 if b != 0 else b, rf_error=err/100, harmonic_error=err/100)
    score = 4*powers[0].min(powers[1])
    return dict(pm_vpi=endpoints(pm), nominal_rms_rad=endpoints(((a*a+b*b)/2).sqrt()),
                score=endpoints(score), power=list(map(endpoints, powers)))


def stress_cover(a, b):
    """Split each error interval at zero. The same RF phase error need not apply to both tones."""
    scores = []
    center = arb(a)/(arb.pi()*arb(2).sqrt())
    for signs in product((-1, 1), repeat=6):
        # Independent fundamental, beta, bias, RF phase, second index, second phase.
        dv, db, dp, dr, dh, ds = [(s+arb(0, 1))/200 for s in signs]
        pm = center + dv/5
        second = arb(b)+dh
        if not ((pm*arb.pi())**2 + second**2/2).sqrt() < arb('1.1'):
            raise ArithmeticError('stressed RMS cap exceeded')
        p, q = optical(pm, arb('0.98')+db, arb.pi()/2+dp, second,
                       rf_error=dr, harmonic_error=ds, orders=(0, 1))
        scores.append(4*p.min(q))
    return dict(boxes=len(scores), lower=endpoints(min(scores, key=lambda x: x.lower()))[0])


def run():
    single, a, b = search()
    # Do not silently use different, machine-specific optimizations on replay.
    if max(abs(single-.943194), abs(a-.981137), abs(b+.310953)) > 1e-5:
        raise ArithmeticError('proposal changed')
    with ctx.workprec(160):
        arm = arb('0.98')/arb(2).sqrt()
        upper = single_bound(arm, arb('0.945'))
        # This integrand is entire. The half-ramp has a reset at +/- pi.
        w = acb.integral(lambda x, _: (arb.pi()/4-arm*x.cos()).cos()*(x/2).cos(),
                         0, arb.pi()).real / arb.pi()
        if not w.rad() < arb('1e-22'):
            raise ArithmeticError('unresolved ceiling')
        out = dict(single_bound=upper, phase_ceiling=endpoints(4*w**2))
        for name, first, second in [('one', '0.943194', '0'), ('two', '0.981137', '-0.310953')]:
            out[name] = dict(first=first, second=second, nominal=design(first, second),
                             stress=design(first, second, True))
        out['two']['cover'] = stress_cover('0.981137', '-0.310953')
        return out


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
