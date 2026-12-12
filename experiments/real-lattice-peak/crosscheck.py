# SPDX-License-Identifier: Apache-2.0
"""Independent numerical route. Does not import the integer checker or its tables."""

from fractions import Fraction
from flint import acb, arb, arb_mat, ctx

I = acb(0, 1)


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def direct(t, x, p=0, q=0):
    """Original integral and mixed derivatives, normalized by 2 pi."""
    def f(k, _):
        c = k.cos()
        return (I*(t*c+x*k)).exp() * (I*c)**p * (I*k)**q
    pi = arb.pi()
    return acb.integral(f, -pi, pi) / (2*pi)


def rotated(t, nu):
    """Schläfli plus the rotated endpoint integral with an explicit tail."""
    def f(r, analytic):
        z = (1-I)*r/2
        a = (1+z*z).sqrt(analytic=analytic)
        s = (z+a).log(analytic=analytic)
        return (-t*r*r-2*nu*s).exp()/a

    pi = arb.pi()
    j = (I*pi*nu/2).exp()*t.bessel_j(nu)
    if nu.is_integer():
        return j
    end = (160/t).sqrt()
    tail = (-t*end*end).exp()/(2*t*end)
    e = arb(0, tail)
    integral = acb.integral(f, 0, end) + acb(e, e)
    return j+(1-I)*(-I*t).exp()*nu.sin_pi()/pi*integral


def gauss(ts, xs, n):
    """Tensor of normalized integrals via four Gauss panels, including remainder."""
    pi = arb.pi()
    check(all(0 <= t <= 20 for t in ts) and all(abs(x) <= 24 for x in xs),
          "Gauss domain")
    roots = [arb.legendre_p_root(n, j, weight=True) for j in range(n)]
    nodes = [(pi*(z+2*k+1)/8, w/8) for k in range(4) for z, w in roots]
    phases = [(u.cos(), w) for u, w in nodes]
    a, b = [], []
    for t in ts:
        row = [(s*w, c*w) for u, w in phases for s, c in [(t*u).sin_cos()]]
        a.append([c for s, c in row])
        b.append([s for s, c in row])
    f = arb_mat([[(x*u).cos() for u, _ in nodes] for x in xs]).transpose()
    re, im = arb_mat(a)*f, arb_mat(b)*f
    majorant = (20*(pi/2).sinh() + 12*pi).exp()
    error = arb(0, 2*majorant*arb(4)**(-2*n)*4/3)
    return [[acb(re[j, k]+error, im[j, k]+error)
             for k in range(len(xs))] for j in range(len(ts))]


def grid():
    # Rectangular initial cells, then nine children per split. Work on F itself.
    t0 = arb("5.79507613599418653783926585461508879279072494483829")
    x0 = arb("4.40305399346571314814660148898799410751304960853274")
    level = arb("0.80366525")
    m, n = 6, 8
    active = {(i, j) for i in range(m//2, 20*m) for j in range(24*n)}
    area = Fraction(0)
    print("time denominator, frequency denominator, tested, excluded, inner, split")
    while active:
        check(n < 100000, "unresolved search")
        rows = sorted({i+d for i, j in active for d in (0, 1)})
        cols = sorted({j+d for i, j in active for d in (0, 1)})
        t = {i: arb(i)/m for i in rows}
        x = {j: arb(j)/n for j in cols}
        vals = gauss(list(t.values()), list(x.values()), 48)
        diff = {(i, j): abs(v)-level/t[i].root(3)
                for i, row in zip(rows, vals) for j, v in zip(cols, row)}
        # For |F|-L t^(-1/3), bound interpolation of complex F and the
        # interpolation excess of the scalar convex function L t^(-1/3).
        err = {i: ((arb(1)/2+4*level/(9*t[i]**2*t[i].root(3)))/m**2
                   + arb.pi()**2/(3*n*n))/8 for i in rows}
        todo = set()
        outside = inner = 0
        for i, j in active:
            if all(diff[i+a, j+b] + err[i] < 0 for a in range(2) for b in range(2)):
                outside += 1
            elif (abs(t[i]-t0) < arb(".001") and abs(t[i+1]-t0) < arb(".001")
                  and abs(x[j]-x0) < arb(".001") and abs(x[j+1]-x0) < arb(".001")):
                inner += 1
            else:
                todo.update((3*i+a, 3*j+b) for a in range(3) for b in range(3))
        print(m, n, len(active), outside, inner, len(todo)//9)
        area += Fraction(outside+inner, m*n)
        active = todo
        m *= 3
        n *= 3
    check(area == 468, "area")


def peak():
    t = arb("5.79507613599418653783926585461508879279072494483829")
    x = arb("4.40305399346571314814660148898799410751304960853274")
    orders = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    vals = [direct(t, x, p, q) for p, q in orders]
    f, ft, fx = vals[:3]
    grad = abs((ft/f).real+1/(3*t)) + abs((fx/f).real)
    check(grad < arb("1e-47"), "nonstationary")
    print("Direct integration, gradient one-norm < 1e-47")
    pi = arb.pi()
    h = arb(".001")
    enlarged = []
    for z, (_, q) in zip(vals, orders):
        e = arb(0, h*pi**q*(1/(arb(q)+1)+pi/(q+2)))
        enlarged.append(z+acb(e, e))
    a, b, c, d, e, g = enlarged
    tt = (d/a-(b/a)**2).real - 1/(3*(t+arb(0, h))**2)
    tx = (e/a-b*c/(a*a)).real
    xx = (g/a-(c/a)**2).real
    check(tt < -arb(".25") and (tt+arb(".25"))*(xx+arb(".25")) > tx**2,
          "curvature")
    print("Hessian enclosures", tt, tx, xx)
    for k, s in [(2*pi, "5.049578530471845788237787452996655243116044449"),
                 (arb(1), "0.803665383655303094080832053260491862098304619")]:
        v = t.root(3)*abs(f)*k
        check(v > arb(s) and v*(2*grad*grad).exp() < arb(s)+arb("1e-45"), "score")
        print("Center score", v)


def endpoints():
    tests = [("0.5", "0.000000000001"), ("1", "0"), ("5.795", "4.403"),
             ("20", "10"), ("20", "16.00000000001"), ("20", "24.5"),
             ("20.5", "20.5"), ("41", "40.75"), ("80", "0.5"),
             ("81.25", "64.99999999999"), ("125", "123.5")]
    for time, freq in tests:
        t, x = arb(time), arb(freq)
        u, v = direct(t, -x), rotated(t, x)
        check(u.overlaps(v) and abs(u-v) < arb("1e-50"), ("identity", time, freq))
    print("Endpoint identity and reflection passed at", len(tests), "points")


if __name__ == "__main__":
    with ctx.workprec(112):
        grid()
    with ctx.workprec(256):
        peak()
        endpoints()
    print("PASS")
