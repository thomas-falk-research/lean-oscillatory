# SPDX-License-Identifier: Apache-2.0
"""Frozen retrospective score and separate diagnostics, using the original workbook bytes."""
from fractions import Fraction as F
import json
from math import log10
from flint import arb, ctx
from bias import audit
from lab import plan
from observations import rows
from waves import ORDERS, endpoints


def interp(model, x):
    for (lo, *u), (hi, *v) in zip(model, model[1:]):
        if lo <= x <= hi:
            return [a + (b-a)*(x-lo)/(hi-lo) for a, b in zip(u, v)]
    return None


def score(x, observed, predicted):
    valid = [i for i, row in enumerate(predicted) if row is not None]
    errors = [[abs(q-p) for p, q in zip(observed[i], predicted[i])] for i in valid]
    chosen = max(valid, key=lambda i: predicted[i][1])
    y = [r[1] for r in observed]
    return dict(rows=len(errors), max_error=max(map(max, errors)),
                failures=sum(max(r) > .03 for r in errors),
                mae=sum(map(sum, errors))/(5*len(errors)), per_row_max=list(map(max, errors)),
                picked=x[chosen], regret=max(y)-y[chosen] if len(valid) == len(x) else None)


def numeric(figure, col, count):
    return [list(map(float, r)) for r in rows(figure, col, count)]


def run():
    data = list(rows('fig5a', 'A', 11))
    drives = [F(r[0]) for r in data]
    x = list(map(float, drives))
    obs = [list(map(float, r[1:6])) for r in data]
    models = numeric('fig5a', 'L', 6)
    report = plan(drives, F('0.98'), F('1/2'), 0, 0, 0, 0, 0, F('0.28'))
    prediction = [[float(v[0]) for v in r['nominal'].values()] for r in report['rows']]
    bessel, pure = [], []
    for v in drives:
        d = arb(str(v))*arb(2).sqrt()*arb.pi()
        m = arb('0.98')/arb(2).sqrt()
        r, angle = (d*d+m*m).sqrt(), (m/d).atan()
        bessel.append([(r.bessel_j(n)*(arb.pi()/4-n*angle).cos())**2 for n in ORDERS])
        pure.append([float(d.bessel_j(n)**2) for n in ORDERS])
    for result, ref in zip(report['rows'], bessel):
        for (lo, hi), value in zip(result['nominal'].values(), ref):
            if not (arb(lo) < value < arb(hi) and arb(hi)-arb(lo) < arb('1e-12')):
                raise ArithmeticError('Bessel vs quadrature')
    first = obs[0][1]
    near = min(range(len(x)), key=lambda i: abs(x[i]-.36))
    best = max(range(len(x)), key=lambda i: obs[i][1])
    summary = dict(ideal=score(x, obs, prediction), pure_pm=score(x, obs, pure),
                   supplied_voltage=score(x, obs, [interp(models, v) for v in x]),
                   supplied_radians=score(x, obs, [interp(models, v*float(arb.pi()*arb(2).sqrt())) for v in x]),
                   swapped=score(x, obs, [[r[i] for i in (0, 2, 1, 4, 3)] for r in prediction]),
                   best_observed=dict(vpi=x[best], plus1=obs[best][1]),
                   first_regret=obs[best][1]-first, paper_regret=obs[best][1]-obs[near][1])
    # Bias scan: compare supplied predictions at matching abscissae, no inferred phase calibration.
    bias = list(rows('fig3a', 'A', 6))
    vdc = [float(r[0]) for r in bias]
    tab = numeric('fig3a', 'G', 6)
    supplied = [interp(tab, v) for v in vdc]
    bias_result = dict(identity=audit(bias), supplied=score(vdc,
                       [list(map(float, r[1:])) for r in bias], supplied))
    # Independent trace diagnostic. Use peak-height ratios only, no renormalization to full input.
    trace = numeric('fig5b', 'A', 2)
    peaks = [max(((db, f) for f, db in trace if abs(f-.2*n) < .08)) for n in ORDERS]
    ratios = [10*log10(y/obs[near][1]) for y in obs[near]]
    # Fig. 4b inset is a comparison of fitted voltages. Keep the native labels and no unit conversion.
    inset = numeric('inset_fig4b', 'A', 5)
    delta = [r[1]-r[2] for r in inset]
    return dict(orders=ORDERS, fig5a=summary, observations=obs, grid_vpi=x,
                predicted=prediction, pure=pure, fig3a=bias_result, fig5b_peak_db_ghz=peaks,
                fig5a_relative_db=ratios, fig4b_PM_sbm_minus_rt_native=delta,
                bessel_checked=len(bessel)*5, nominal=report,
                stress=plan(drives, F('0.98'), F('1/2'), 0, F('.002'), F('.01'),
                            F('.01'), F('.01'), F('0.28')))


if __name__ == '__main__':
    with ctx.workprec(176):
        print(json.dumps(run(), indent=2))
