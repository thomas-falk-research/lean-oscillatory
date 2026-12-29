# SPDX-License-Identifier: Apache-2.0
"""Conditional localization of an interior global solution after band coverage."""

from fractions import Fraction as Q
from flint import arb as R, arb_mat as M, acb as C, ctx
from .proof import real, Data, decision
from .inputs import check


def column(a):
    return M([[v] for v in a])


def elements(a):
    return [a[i, 0] for i in range(a.nrows())]


class Stationary(Data):
    def __init__(self, p, rotated):
        super().__init__(p)
        self.fixed = [real(f * p.span) for f in p.fixed]
        self.q = len(p.bands)
        self.k = 1 + 2 * (len(self.fixed) + self.q)
        self.sqrtw = [w.sqrt() for w in self.w]
        self.y = column([t * z for t, z in zip(self.sqrtw, self.z)])
        self.freq = [R.pi() * x for x in self.x]
        self.rotated = rotated
        self.fixedcols = [self.sqrtw]
        for x in self.fixed:
            self.fixedcols.extend(self.pair(x))

    def pair(self, f):
        if self.rotated:
            vals = [C(f * u + R(1) / 4).exp_pi_i() * s for u, s in zip(self.x, self.sqrtw)]
            return [z.real for z in vals], [z.imag for z in vals]
        pairs = [(u * f).sin_cos() for u in self.freq]
        return tuple([s * x[j] for s, x in zip(self.sqrtw, pairs)] for j in (1, 0))

    def columns(self, f):
        cols = list(self.fixedcols)
        for t in f:
            cols.extend(self.pair(t))
        return cols

    def fitted(self, f):
        a = M(self.columns(f))
        return elements((a * a.transpose()).solve(a * self.y))

    def jet(self, z, hessian):
        k = self.k
        cols = self.columns(z[k:])
        residual = M(cols).transpose() * column(z[:k]) - self.y
        q = len(z)
        corr = M(q, q)
        for j in range(self.q):
            idx = k - 2 * self.q + 2 * j
            c, s = cols[idx : idx + 2]
            dc = [-u * b for u, b in zip(self.freq, s)]
            ds = [u * a for u, a in zip(self.freq, c)]
            cols.append([v * z[idx] + w * z[idx + 1] for v, w in zip(dc, ds)])
            if hessian:
                d2 = [-u * u * (v * z[idx] + w * z[idx + 1]) for u, v, w in zip(self.freq, c, s)]
                cv = M([dc, ds, d2]) * residual
                corr[idx, k + j] = corr[k + j, idx] = cv[0, 0]
                corr[idx + 1, k + j] = corr[k + j, idx + 1] = cv[1, 0]
                corr[k + j, k + j] = cv[2, 0]
        a = M(cols)
        if hessian:
            return a * a.transpose() + corr
        return a * residual, (residual.transpose() * residual)[0, 0]

    def isolate(self, bounds):
        f = [real(self.span * left).union(real(self.span * r)) for left, r in bounds]
        box = self.fitted(f) + f
        n = len(box)
        for k in range(13):
            h = self.jet(box, True)
            if k == 0:
                v = decision(h, [R(0)] * n, "direct" if self.rotated else "spectral")
                if v is None or not v > 0:
                    return {"status": "unresolved", "reason": "Hessian"}
            x = [u.mid() for u in box]
            grad, _ = self.jet(x, False)
            if self.rotated:
                # Any root satisfies the fixed-point identity using this preconditioner.
                b = h.mid().inv()
                rad = column([u - v for u, v in zip(box, x)])
                # Reassociate the last two terms before taking intervals.
                eye = M([[int(i == j) for j in range(n)] for i in range(n)])
                new = column(x) - b * grad + (eye - b * h) * rad
            else:
                new = column(x) - h.solve(grad)
            box = [a.intersection(b) for a, b in zip(box, elements(new))]
            if max(float(v.rad()) for v in box) < 1e-32:
                break
        g, rss = self.jet(box, False)
        check(all(0 in t for t in elements(g)), "root gradient")
        sd = self.variance.sqrt()
        coef = [self.mean + box[0] * sd]
        for j in range(1, self.k, 2):
            c, s = box[j : j + 2]
            if self.rotated:
                c, s = (c + s) / R(2).sqrt(), (s - c) / R(2).sqrt()
            coef.extend([c * sd, s * sd])
        periods = [real(self.span) / v for v in box[self.k :]]
        vals = periods + coef + [rss * self.scale]
        if not all(v.is_finite() and v.rad() < R("1e-18") * (1 + abs(v)) for v in vals):
            return {"status": "unresolved", "reason": "contraction"}
        return {
            "status": "isolated",
            "iterations": k + 1,
            "period": [v.str(23) for v in periods],
            "coefficients": [v.str(23) for v in coef],
            "weighted_sse": vals[-1].str(23),
        }


def isolate(p, result):
    if result["status"] != "bounded":
        return {"status": "unresolved", "reason": "missing coverage"}
    boxes = result["retained_boxes"]
    bounds = [
        (min(Q(x[j][0]) for x in boxes), max(Q(x[j][1]) for x in boxes))
        for j in range(len(p.bands))
    ]
    if any(not (a < left < r < b) for (a, b), (left, r) in zip(p.bands, bounds)):
        return {"status": "unresolved", "reason": "boundary included"}
    if any((r - left) * p.span > Q("0.05") for left, r in bounds):
        return {"status": "unresolved", "reason": "wide or multiple basins"}
    try:
        with ctx.workprec(196):
            return Stationary(p, result["method"] == "direct").isolate(bounds)
    except (ZeroDivisionError, ValueError, ArithmeticError):
        return {"status": "unresolved", "reason": "local system inconclusive"}
