# SPDX-License-Identifier: Apache-2.0
"""Local drive selection and bias-scan diagnostics. No instrument control."""
import argparse
import csv
from fractions import Fraction as F
import json
from pathlib import Path
import re
from flint import arb, ctx
from bias import audit
from observations import rows
from waves import Budget, ball, coefficient, endpoints, optical

POWERS = ['carrier', 'plus1', 'minus1', 'plus2', 'minus2']


def exact(text):
    if type(text) is str and text.startswith(('.', '-.')):
        text = text.replace('.', '0.', 1)
    if type(text) is int:
        return F(text)
    if type(text) is not str or len(text) > 60 or not re.fullmatch(r'-?[0-9]+(?:[.][0-9]+|/[0-9]+)?', text):
        raise ValueError('use a signed integer, decimal or fraction')
    return F(text)


def read_scan(path, header):
    with open(path, newline='', encoding='utf-8-sig') as file:
        reader = csv.reader(file)
        if next(reader, []) != header:
            raise ValueError('expected ' + ','.join(header))
        scan = []
        seen = set()
        for row in reader:
            if len(scan) >= 128 or len(row) != len(header):
                raise ValueError('expected up to 128 complete rows')
            x, *y = map(exact, row)
            if x in seen or any(p < 0 or p > 1 for p in y):
                raise ValueError('need distinct settings and power fractions in [0,1]')
            seen.add(x)
            scan.append([row[0], *y])
        if not scan:
            raise ValueError('empty scan')
        return scan


def plan(voltages, beta, bias_pi, harmonic, pm_radius, beta_radius, bias_radius, rf_radius, minimum):
    if not (0 <= minimum <= 1 and 0 <= beta <= 10 and abs(bias_pi) <= 2 and abs(harmonic) <= 10
            and all(0 <= r <= 1 for r in (pm_radius, beta_radius, bias_radius, rf_radius))
            and all(pm_radius <= v <= 2 for v in voltages) and beta_radius <= beta):
        raise ValueError('invalid drive, threshold or uncertainty box')
    def interval(x, r):
        return ball(x) + arb(0, 1)*ball(r)
    results = []
    with ctx.workprec(160):
        for v in voltages:
            inputs = [ball(v), ball(beta), arb.pi()*ball(bias_pi), ball(harmonic)]
            nominal = optical(*inputs)
            robust = optical(interval(v, pm_radius), interval(beta, beta_radius),
                             inputs[2] + interval(0, bias_radius), inputs[3],
                             rf_error=interval(0, rf_radius), orders=(1,))[0]
            results.append(dict(pm_vpi=str(v), nominal=dict(zip(POWERS, map(endpoints, nominal))),
                                plus1_box=endpoints(robust)))
    pick = max(results, key=lambda row: F(row['plus1_box'][0]))
    lower = F(pick['plus1_box'][0])
    unique = all(r is pick or lower > F(r['plus1_box'][1]) for r in results)
    if lower >= minimum:
        decision = 'MODEL_THRESHOLD_MET'
    elif all(F(r['plus1_box'][1]) < minimum for r in results):
        decision = 'MODEL_BELOW_THRESHOLD'
    else:
        decision = 'UNRESOLVED'
    return dict(decision=decision, suggested_pm_vpi=float(F(pick['pm_vpi'])), separated=unique,
                selected_plus1_box=pick['plus1_box'], selected_exact_vpi=pick['pm_vpi'],
                normalization='input power corrected for insertion loss', rows=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='task', required=True)
    p = sub.add_parser('drive', help='rank a grid by lower bound for upper first sideband power')
    p.add_argument('--csv', type=Path, help='one column pm_vpi, default is published Fig. 5a grid')
    for flag, default in [('beta', '0.98'), ('bias-pi', '1/2'), ('harmonic', '0'), ('pm-radius', '0'),
                          ('beta-radius', '0'), ('bias-radius', '0'), ('rf-radius', '0'), ('minimum', '0.28')]:
        p.add_argument('--'+flag, default=default)
    p = sub.add_parser('bias', help='find minimum per-line error for a two-arm consistency check')
    p.add_argument('--csv', type=Path, help='default is published Fig. 3a scan')
    p.add_argument('--epsilon', required=True, help='hard absolute error per measured power fraction')
    p = sub.add_parser('walk', help='ideal infinite lattice with first and second sine harmonics')
    p.add_argument('a', help='first index, including time')
    p.add_argument('b', help='second index, including time')
    p.add_argument('n', type=int, help='target minus source')
    p.add_argument('--cap', type=int, default=250000)
    p.add_argument('--route', choices=['auto', 'shift', 'real'], default='auto')
    args = parser.parse_args()
    try:
        if args.task == 'drive':
            grid = ([exact(v) for v, in read_scan(args.csv, ['pm_vpi'])] if args.csv else
                    [F(v) for v, in rows('fig5a', 'A', 1)])
            result = plan(grid, **{k: exact(v) for k, v in vars(args).items() if k not in ('task','csv')})
        elif args.task == 'bias':
            scan = (read_scan(args.csv, ['bias_v', *POWERS]) if args.csv else list(rows('fig3a', 'A', 6)))
            epsilon = exact(args.epsilon)
            if not 0 <= epsilon <= 1:
                raise ValueError('epsilon must be in [0,1]')
            fits = audit(scan)
            result = dict(decision='MODEL_CONTRADICTION' if F(fits[0]['epsilon']) > epsilon
                          else 'INCONCLUSIVE', fits=fits)
        else:
            c, details = coefficient(exact(args.a), exact(args.b), args.n, cap=args.cap, route=args.route)
            with ctx.workprec(176):
                result = dict(decision='NUMERICAL_ENCLOSURE', amplitude=endpoints(c),
                              probability=endpoints((c*c).nonnegative_part()), **details)
        status = 0
    except Budget as error:
        result, status = dict(decision='RESOURCE_LIMIT', reason=str(error)), 2
    except (ValueError, ZeroDivisionError, OSError, csv.Error) as error:
        result, status = dict(decision='INVALID_INPUT', reason=str(error)), 3
    print(json.dumps(result, indent=2))
    return status


if __name__ == '__main__':
    raise SystemExit(main())
