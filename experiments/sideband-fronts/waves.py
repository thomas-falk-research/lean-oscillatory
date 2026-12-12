# SPDX-License-Identifier: Apache-2.0
"""Experimental real Fourier amplitudes. All inclusion decisions use Arb, never float."""
from fractions import Fraction
from math import ceil
from flint import arb, ctx


class Budget(Exception):
    """No conclusion within this method's budget."""


def ball(q):
    return arb(str(q))


def endpoints(x, digits=18):
    """Outward decimal endpoints by exact conversion of Arb's dyadic bounds."""
    scale = 10**digits

    def scaled_floor(d):
        # A tiny tail can have an exponent below -10^12. Arithmetic right shift
        # floors signed integers directly without allocating that denominator.
        m, e = map(int, d.man_exp())
        return (m*scale << e) if e >= 0 else (m*scale >> -e)

    def decimal(y):
        whole, frac = divmod(abs(y), scale)
        return ('-' if y < 0 else '') + f'{whole}.{frac:0{digits}d}'

    return [decimal(scaled_floor(x.lower())), decimal(-scaled_floor(-x.upper()))]


def grid_size(log_bound, eta, eps):
    """Normalized PA-T. A cheap proposal, then an outward check."""
    proposed = float((log_bound + (4 / eps).log()) / eta)
    k = max(1, ceil(proposed))
    # Evaluate in log form to avoid creating exp(large) or cancellation in exp(x)-1.
    error = 2 * (log_bound - k * eta).exp() / (1 - (-k * eta).exp())
    if not error < eps:
        raise Budget('strip bound inconclusive')
    return k, error


def peak(A, B, right):
    """Max A*x+B*(2*x^2-1) on [-1,right], A nonnegative."""
    end = (B - A).max(A * right + B * (2 * right**2 - 1))
    if B < 0:
        vertex = (-A / (4 * B)).min(right)
        return end.max(A * vertex + B * (2 * vertex**2 - 1))
    if B >= 0:
        return end
    raise Budget('unresolved curvature sign')


def _grid(a, b, n, eps, shifted):
    best = None
    # Geometric strip-width search, from 2^-16 to 2. A suboptimal width only costs work.
    for j in range(-64, 5):
        h = arb(2)**(arb(j) / 4)
        if shifted:
            top = peak(a * (2*h).sinh(), b * (4*h).sinh(), arb(1))
            M = (top - 2*h*n).max(0)
        else:
            M = a * h.sinh() + abs(b) * (2*h).sinh() + n*h
        score = float((M + (4 / eps).log()) / h)
        if best is None or score < best[0]:
            best = (score, h, M)
    _, eta, M = best
    k, alias = grid_size(M, eta, eps)
    return k, alias, eta if shifted else arb(0)


def _truncate(A, B, n, eta, k, eps):
    """Discard a *set of grid nodes*, never an unbounded piece of the integral."""
    lo, hi = 0, k // 2 + 1
    discarded = arb(0)
    while lo + 1 < hi:
        j = (lo + hi) // 2
        edge = (arb(2*j) / k).cos_pi()
        maximum = peak(A, B, edge) - n*eta
        if maximum < eps.log():
            hi, discarded = j, maximum.exp()
        else:
            lo = j
    return hi, discarded


def _front(a, b, n, eps):
    """Fixed shift near the merging saddles. Recheck both errors even inside the window."""
    h = 1 / a.root(5)
    top = peak(a * (2*h).sinh(), b * (4*h).sinh(), arb(1))
    k, alias = grid_size((top - 2*h*n).max(0), h, eps)
    return k, alias, h


def in_window(a, b, n):
    # Compare fifth powers to avoid rounding the window. Inputs are exact.
    d = Fraction(b) + Fraction(a, 8)
    return (a >= 32 and (100*abs(d))**5 <= a**3
            and abs(n - Fraction(3*a, 4) - 2*d)**5 <= a)


def coefficient(a, b, n, *, route='auto', cap=250000, digits=12):
    """[z^n] exp(a(z-1/z)/2 + b(z²-1/z²)/2). Signed exact rational a,b."""
    if type(n) is not int or type(cap) is not int or cap < 1 or type(digits) is not int or not 6 <= digits <= 30:
        raise ValueError('integer order, positive node cap and 6..30 digits required')
    if route not in ('real', 'shift', 'auto', 'front'):
        raise ValueError('unknown route')
    if not all(type(v) in (Fraction, int) for v in (a, b)):
        raise TypeError('use Fraction or int')
    if max(abs(a), abs(b), abs(n)) > 10**12:
        raise Budget('parameter limit')
    # x -> -x, then x -> x+pi. This retains the phase for signed time and odd orders.
    if n < 0:
        a, b, n = -a, -b, -n
    sign = -1 if a < 0 and n % 2 else 1
    if route == 'auto' and in_window(abs(a), b, n) and digits == 12:
        route = 'front'
    if route == 'front' and not in_window(abs(a), b, n):
        raise ValueError('outside the fifth-order front window')
    with ctx.workprec(176):
        a, b = ball(abs(a)), ball(b)
        eps = arb(1) / (8 * 10**digits)
        plans = []
        for method in (('real', 'shift') if route == 'auto' else (route,)):
            k, alias, h = (_front(a, b, n, eps) if method == 'front' else
                           _grid(a, b, n, eps, method == 'shift'))
            A, B = a * h.sinh(), b * (2*h).sinh()
            count, omitted = (_truncate(A, B, n, h, k, eps) if method != 'real'
                              else (k // 2 + 1, arb(0)))
            plans.append((count, method, k, alias, h, A, B, omitted))
        count, method, k, alias, h, A, B, omitted = min(plans, key=lambda p: p[0])
        if count > cap:
            raise Budget(f'{method} needs {count} paired-grid evaluations, cap {cap}')
        P, Q = a*h.cosh(), b*(2*h).cosh()
        total = arb(0)
        for j in range(count):
            x = arb(2*j) / k
            s, c = x.sin_cos_pi()
            phase = P*s + 2*Q*s*c - n*arb.pi()*x
            weight = (A*c + B*(2*c*c - 1) - n*h).exp()
            total += (1 if j == 0 or 2*j == k else 2) * weight * phase.cos()
        z = sign * total/k + arb(0, 1) * (alias + omitted)
        if not (z.is_finite() and 2*z.rad() < 8*eps):
            raise Budget('requested width missed')
        return z, dict(route=method, grid=k, evaluations=count, shift=str(h.mid()),
                       alias_upper=endpoints(alias, digits+8)[1], omitted_upper=endpoints(omitted, digits+8)[1])


ORDERS = (0, 1, -1, 2, -2)


def optical(pm, beta, bias, harmonic, *, rf_error=0, harmonic_error=0, orders=ORDERS, cap=256):
    """PM rms / Vpi, MZM index in rad, differential bias in rad, common 2f index in rad.
    Arb boxes specify deterministic tolerances. Output is corrected input power fraction.
    """
    delta, m = arb(2).sqrt()*arb.pi()*pm, beta/arb(2).sqrt()
    # Two equal arms. Their independent real-strip bounds also bound their average.
    bound = (abs(delta)+abs(m))*arb(1).sinh() + abs(harmonic)*arb(2).sinh() + max(map(abs, orders))
    k, error = grid_size(bound, arb(1), arb('1e-22'))
    if k > cap:
        raise Budget(f'optical grid requires {k} nodes')
    re, im = [arb(0) for _ in orders], [arb(0) for _ in orders]
    for j in range(k):
        x = arb(2*j)/k
        envelope = (bias/2 - m*x.cos_pi()).cos()
        phase = delta*(arb.pi()*x + rf_error).sin() + harmonic*(2*arb.pi()*x + harmonic_error).sin()
        for i, n in enumerate(orders):
            sn, cs = (phase - n*arb.pi()*x).sin_cos()
            re[i] += envelope*cs
            im[i] += envelope*sn
    u = arb(0, 1)*error
    return [(abs(r/k + u)**2 + abs(v/k + u)**2).nonnegative_part() for r, v in zip(re, im)]
