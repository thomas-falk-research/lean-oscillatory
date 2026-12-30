# SPDX-License-Identifier: Apache-2.0
"""Secondary checks. Does not import the numerical solver, optimizer or measurement reader."""
from fractions import Fraction as F
import json
from pathlib import Path
import math
import numpy as np
from flint import acb, arb, ctx
from scipy.special import jv
from scipy.optimize import linprog
from openpyxl import load_workbook

HERE = Path(__file__).resolve().parent


def read(key):
    return json.loads((HERE/'evidence'/(key+'.json')).read_text())


def sheet(key):
    [book] = (HERE/'inputs').glob(f'*_{key}_*.xlsx')
    return list(load_workbook(book, read_only=True, data_only=True)['Sheet1'].values)[1:]


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def direct(u, v, b=0, beta=.98, phi=np.pi/2, noise=0, sh_noise=0):
    # A sampled complex field in each arm, recombined before reading out powers.
    x = np.arange(4096)*(2*np.pi/4096)
    base = u*np.sin(x+noise) + v*np.cos(x) + b*np.sin(2*x+sh_noise)
    arm = phi/2 - beta/np.sqrt(2)*np.cos(x)
    wave = .5*(np.exp(1j*(base+arm))+np.exp(1j*(base-arm)))
    return np.abs(np.fft.fft(wave)[[0, 1, -1, 2, -2]]/len(x))**2


def measurements():
    fig = read('measured')
    scan = np.array([row[:6] for row in sheet('fig5a') if row[0] is not None])
    require(np.array_equal(scan[:, 1:], fig['observations']), 'workbook decode')
    prediction = np.array([direct(v*np.pi*np.sqrt(2), 0) for v in scan[:, 0]])
    delta = np.max(abs(prediction-np.array(fig['predicted'])))
    require(delta < 1e-14 and np.argmax(prediction[:, 1]) == np.argmax(scan[:, 2]) == 8,
            'maximum from direct optical field')
    require(np.sum(abs(scan[:, 1:]-prediction) > .03) == 1, 'miss count')
    bias = np.array([row[:6] for row in sheet('fig3a') if row[0] is not None])
    x, y = bias[:, 2]-bias[:, 3], bias[:, 4]-bias[:, 5]
    # Minimize max absolute residual under both L1-normalized orientations.
    errors = []
    for sign in (-1, 1):
        col = np.r_[x*sign+y, -x*sign-y]
        result = linprog([0, 1], A_ub=np.stack([col, -2*np.ones_like(col)], axis=1),
                         b_ub=np.r_[y, -y], bounds=[(0, 1), (0, None)], method='highs-ds')
        require(result.success, 'bias LP')
        errors.append(result.fun)
    require(abs(min(errors)-float(F(fig['fig3a']['identity'][0]['epsilon']))) < 1e-12, 'bias margin')
    trace = np.array([r[:2] for r in sheet('fig5b')])
    for n, (v, f) in zip([0,1,-1,2,-2], fig['fig5b_peak_db_ghz']):
        window = trace[np.abs(trace[:, 0]-.2*n) < .08]
        require(np.array_equal(window[np.argmax(window[:, 1])], [f,v]), 'spectrum')
    return dict(max_fft_delta=delta, bias_lp=errors, trace_bins=len(trace))


def design():
    report = read('design')
    # Evaluate a full disk on the positive-sine half (negative sine has no larger P1 here).
    m = .98/math.sqrt(2)
    u, v = np.meshgrid(np.linspace(0, 1.56, 321), np.linspace(0, 1.56, 321))
    r, t = np.hypot(u, v-m), np.hypot(u, v+m)
    p = jv(0, r)**2+jv(0, t)**2
    q = jv(1, r)**2+jv(1, t)**2+4*u*m*jv(1, r)*jv(1, t)/(r*t)
    mask = u**2+v**2 <= 2*1.1**2
    peak = np.where(mask, np.minimum(p, q), 0).max()
    require(peak <= float(report['single_bound']['upper']), 'one-tone search')
    rng = np.random.default_rng(20261211)
    disagreement = 0.
    for i, j in rng.integers(0, len(r), size=(64, 2)):
        powers = direct(u[i,j], v[i,j])
        disagreement = max(disagreement, abs(4*powers[0]-p[i,j]), abs(4*powers[1]-q[i,j]))
    require(disagreement < 1e-13, 'Bessel quadrature formula')
    for key in ('one', 'two'):
        d = report[key]
        a, b = float(d['first']), float(d['second'])
        sim = direct(a, 0, b)
        require(np.max(abs(sim-np.array(d['nominal']['power'], float)[:,0])) < 1e-14, 'design')
    limits = []
    from itertools import product
    for dv, db, dp, dr, dh, ds in product([-.01, .01], repeat=6):
        powers = direct(a+dv*np.pi*np.sqrt(2)/5, 0, b+dh, .98+db, np.pi/2+dp, dr, ds)
        limits.append(4*min(powers[:2]))
    require(min(limits) >= float(report['two']['cover']['lower']) > float(report['single_bound']['upper']),
            'calibration box corners')
    from scipy.integrate import quad
    value = quad(lambda x: math.cos(math.pi/4-m*math.cos(x))*math.cos(x/2), 0, math.pi)[0]
    require(abs(4*(value/math.pi)**2-float(report['phase_ceiling'][0])) < 1e-13, 'ceiling')
    return dict(grid_max=float(peak), corner_min=float(min(limits)), bessel_discrepancy=float(disagreement))


def negative_time():
    # Minimal counterexample from the earlier method. The signed-time formula gave K=5.
    # This direct finite ring calculation is independent of the prior script.
    with ctx.workprec(176):
        unit = acb(0, 1)
        def ring(t, k, n):
            total = acb(0)
            for j in range(k):
                x = 2*arb.pi()*j/k
                total += (unit*(n*x+t*(2*x.cos()-x.sin()-arb(1)/3))).exp()
            return total/k
        exact = (unit/3).exp()*acb(1, 2)/arb(5).sqrt()*(-arb(5).sqrt()).bessel_j(1)
        wrong = ring(-1, 5, 1)
        sigma = arb('2.995')
        signed = 2*(-arb(5).sqrt()*sigma.sinh()-4*sigma).exp()/(1-(-5*sigma).exp())
        require(signed < arb('3e-15') and abs(exact-wrong) > arb('0.05'), 'signed alias mutant')
        controls = []
        for t, n, k, h in [(-1,1,20,'2.73'), (20,22,105,'1.2'), (2000,2236,6874,'0.27')]:
            eta = arb(h)
            bound = 2*(abs(t)*arb(5).sqrt()*eta.sinh()-(k-n)*eta).exp()/(1-(-k*eta).exp())
            val = ring(t, k, n)
            # Gauge and real integral midpoint at an incommensurate size for a signed-time reference.
            K = 16*abs(t)+2*n+100
            arg = arb(5).sqrt()*t
            m = K - n
            tail = 2*(m*abs(arg).log()-arb(m+1).lgamma()).exp()
            ref = arb(0)
            for j in range(1, K, 2):
                x = arb.pi()*j/K
                ref += (arg*x.sin()-n*x).cos()
            ref = (2*ref/K)*(acb(1,2)/arb(5).sqrt())**n*(-unit*t/3).exp()
            require(bound < arb('2.5e-13') and tail < arb('1e-24')
                    and abs(val-ref) < bound+tail and val.rad() < arb('1e-21')
                    and ref.rad() < arb('1e-21'), 'unsigned corrected ring')
            controls.append(dict(t=t, n=n, grid=k, bound=float(bound), delta=float(abs(val-ref))))
        return dict(wrong=str(wrong), exact=str(exact), signed_radius=str(signed), corrected=controls)


if __name__ == '__main__':
    print(json.dumps(dict(measurements=measurements(), design=design(), ring=negative_time()), indent=2))
