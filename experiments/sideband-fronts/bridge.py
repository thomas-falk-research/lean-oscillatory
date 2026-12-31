# SPDX-License-Identifier: Apache-2.0
"""Cross-check on the public workflow without activating a certificate or changing its output."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
from flint import acb, arb, ctx
from waves import coefficient, endpoints

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'python'))
from oscint_cert import model as M, workflow as W

PIN = '1bc87ddf301e45b2d5c645f92b5c0201ce8b04eab47d23bfcb8b200add68771f'

# The SPARSE registry must reproduce the same gated outcomes as the study baseline.
CURRENT_PIN = '4597d2f4bdbde5fdf504008c0ec66523d335206819cf7aabca856e0394c941ff'


def check(model, source, n, t, degree, z, trust):
    req = W.prepare_entry(model, [source], [source+n], t, algorithm=W.ALGORITHM_HOP_ENTRY,
                          degree=degree, boundary=M.Infinite(), digits=20)
    outcome = W.execute_entry(req, trust)
    if type(outcome) is not W.Verdict:
        raise ArithmeticError(outcome.tag)
    verdict = outcome.result.verdict
    if outcome.status != 'UNRESOLVED' or 'gated' not in str(verdict['reasons']):
        raise ArithmeticError('unexpected public status')
    for key, x in [('re', z.real), ('im', z.imag), ('probability', abs(z)**2)]:
        bounds = verdict['recomputed'][key]
        lo, hi = arb(bounds['lo']), arb(bounds['hi'])
        if not (x.overlaps(lo.union(hi)) and hi-lo < arb('1e-12') and 2*x.rad() < arb('1e-12')):
            raise ArithmeticError(f'{key} comparison failed')
    return dict(request=json.loads(req.to_json_bytes()), status=outcome.status,
                reason=verdict['reasons'], numeric=verdict['recomputed'],
                real=endpoints(z.real), imag=endpoints(z.imag))


def records_for(trust):
    records = []
    # u' = i H u, symbol in the positive Fourier convention, h(+k) = -i index_k/2.
    for a, b, t, n in [(2, F(-1,4), 1, 1), (2, F(-1,4), -1, 1),
                       (2, F(-1,4), 1, -2), (1, 0, 1, 3)]:
        hops = [([s*k], 0, -s*F(v)/2) for k, v in enumerate([a,b], 1) for s in (-1,1)]
        z, _ = coefficient(t*a, t*b, n, digits=22)
        records.append(check(M.InfiniteStencil.of(1, hops), -2, n, t, 40, acb(z), trust))
    # USER-SIM-1 convention. Use additional Taylor steps for a narrow independent reference.
    model = M.from_physical_hamiltonian(1, [([0], '1/3', 0), ([1], -1, '1/2'), ([-1], -1, '-1/2')])
    for t in (F(1, 5), F(-1)):
        z = acb(0, -arb(str(t))/3).exp()*acb(1, 2)/arb(5).sqrt()*(arb(5).sqrt()*arb(str(t))).bessel_j(1)
        records.append(check(model, -2, 1, t, 40, z, trust))
    return records


def run():
    # Byte copy of stamps/statements.json at the PROTOCOL.md baseline, usable offline.
    baseline = Path(__file__).with_name('inputs') / 'registry-3090eb7.json'
    old = W.TrustContext.from_bytes(baseline.read_bytes(), PIN)
    current = W.TrustContext.from_bytes((ROOT/'stamps/statements.json').read_bytes(), CURRENT_PIN)
    records = records_for(old)
    if json.dumps(records_for(current), indent=2) != json.dumps(records, indent=2):
        raise ArithmeticError('registry transition changed the sideband evidence')
    return records


if __name__ == '__main__':
    with ctx.workprec(176):
        print(json.dumps(run(), indent=2))
