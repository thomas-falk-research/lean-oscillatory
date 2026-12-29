# SPDX-License-Identifier: Apache-2.0
"""A posteriori band bounds for weighted harmonic regression. See notes/MATH.md."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial
from flint import acb as C, arb as R, acb_poly as P, arb_mat as M, ctx
from oscint_cert.kernels import bessel_j
from .inputs import check, number


def real(v):
    return R(v.numerator) / v.denominator


def ceil(v, n=10**14):
    return Q(int((v.upper() * n).ceil().unique_fmpz()), n)


def sq(v):
    return v * v


def expansion():
    # e^(2ix) = J0(2) + sum_{k=1}^30 2 i^k J_k(2) T_k(x) + tail.
    a, b = P([1]), P([0, 1])
    out = P()
    for j in range(31):
        lo, hi = bessel_j(j, Q(2), 64)
        coeff = real(lo).union(real(hi))
        out += a * (C(0, 1) ** j * coeff * (2 if j else 1))
        a, b = b, 2 * P([0, 1]) * b - a
    return out.coeffs(), real(Q(2 * 32, 31 * factorial(31)))


class Data:
    def __init__(self, p):
        c = p.center
        self.span = p.span
        self.x = [real(2 * (t - c) / p.span) for t, y, s in p.train]
        raw = [real(1 / (s * s)) for t, y, s in p.train]
        self.sumw = sum(raw)
        self.w = [a / self.sumw for a in raw]
        zero = p.train[0][1]
        vals = [real(y - zero) for t, y, s in p.train]
        avg = sum(w * y for w, y in zip(self.w, vals))
        self.variance = sum(w * sq(v - avg) for v, w in zip(vals, self.w))
        self.mean = real(zero) + avg
        check(self.variance > 0, "variance unresolved")
        self.z = [(v - avg) / self.variance.sqrt() for v in vals]
        self.m2 = sum(w * x * x for w, x in zip(self.w, self.x))
        self.m2z = sum(w * x * x * abs(z) for w, x, z in zip(self.w, self.x, self.z))
        self.scale = self.variance * self.sumw


class Spectral(Data):
    """Accelerated moments on dimensionless panels. No FFT or rounded angles."""

    def __init__(self, p):
        super().__init__(p)
        self.cf, self.error = expansion()
        self.powers = M([[x**k if k else R(1) for x in self.x] for k in range(31)])
        self.panel = lru_cache(1024)(self._panel)
        self.moment = lru_cache(50000)(self._moment)
        self.gram = lru_cache(16000)(self._gram)

    def _panel(self, k):
        raw = []
        for x, w, z in zip(self.x, self.w, self.z):
            s, c = (x * k).sin_cos_pi()
            raw.append([w * c, w * s, w * z * c, w * z * s])
        vals = self.powers * M(raw)
        return tuple(
            P([self.cf[j] * C(vals[j, r], vals[j, r + 1]) for j in range(31)]) for r in (0, 2)
        )

    def _moment(self, v):
        v *= self.span
        k = round(v)
        z = real(v - k) * R.pi() / 2
        e = R(0, self.error)
        return tuple(poly(z) + C(e, e) for poly in self.panel(k))

    def _gram(self, f):
        n = 2 * len(f) + 2
        a = M(n, n)
        a[0, 0] = a[n - 1, n - 1] = 1
        for j, u in enumerate(f):
            r = 1 + 2 * j
            z, w = self.moment(u)
            a[0, r] = a[r, 0] = z.real
            a[0, r + 1] = a[r + 1, 0] = z.imag
            a[n - 1, r] = a[r, n - 1] = w.real
            a[n - 1, r + 1] = a[r + 1, n - 1] = w.imag
            for k in range(j + 1):
                c = 1 + 2 * k
                p = self.moment(u + f[k])[0]
                m = C(1) if j == k else self.moment(u - f[k])[0]
                a[r, c] = a[c, r] = (m.real + p.real) / 2
                a[r + 1, c + 1] = a[c + 1, r + 1] = (m.real - p.real) / 2
                a[r, c + 1] = a[c + 1, r] = (p.imag - m.imag) / 2
                a[r + 1, c] = a[c, r + 1] = (p.imag + m.imag) / 2
        return a


class Direct(Data):
    """Second construction. Real design rows at input times, no Bessel expansion."""

    def __init__(self, p):
        super().__init__(p)
        self.cols = lru_cache(480)(self._cols)
        self.gram = lru_cache(16000)(self._gram)
        self.one = [w.sqrt() for w in self.w]
        self.rhs = [u * z for u, z in zip(self.one, self.z)]

    def _cols(self, v):
        a, b = [], []
        k = real(v * self.span) * R.pi()
        for x, w in zip(self.x, self.one):
            s, c = (x * k).sin_cos()
            a.append(c * w)
            b.append(s * w)
        return a, b

    def _gram(self, f):
        x = [self.one]
        for v in f:
            x.extend(self.cols(v))
        mat = M(x + [self.rhs])
        return mat * mat.transpose()


def objective(a):
    n = a.nrows() - 1
    x = M([[a[i, j] for j in range(n)] for i in range(n)])
    b = M([[a[i, n]] for i in range(n)])
    return a[n, n] - (b.transpose() * x.solve(b))[0, 0]


def loading(data, widths):
    # Each nonconstant basis pair is one Euclidean block.
    d = [sq(R.pi() * real(data.span * h) / 2) / 2 for h in widths]
    total = sum(d)
    m, y = data.m2, data.m2z
    vals = [m * total]
    for v in d:
        # self 2*v*m, other pairs (v+w)*m, intercept v*m, response v*y
        q = m * (total + (len(d) + 1) * v) + y * v
        vals.extend((q, q))
    return vals + [y * total]


def directional_loading(data, widths):
    # Independent scalar route. Differentiate the squared residual along
    # one frequency at a time and charge every mixed product to both terms.
    moment = sum(w * u**2 for u, w in zip(data.x, data.w))
    response = sum(w * abs(z * u**2) for u, w, z in zip(data.x, data.w, data.z))
    diag = [R(0) for _ in range(2 + 2 * len(widths))]
    for j, width in enumerate(widths):
        if not width:
            continue
        factor = (real(width) * real(data.span) * R.pi()) ** 2 / 8
        self_cost = 2 * moment
        for k in range(len(widths)):
            if k != j:
                self_cost += moment
                for pos in (2 * k + 1, 2 * k + 2):
                    diag[pos] += factor * moment
        diag[0] += factor * moment
        diag[-1] += factor * response
        for pos in (2 * j + 1, 2 * j + 2):
            diag[pos] += factor * (self_cost + moment + response)
    return diag


def decision(a, diag, method):
    # Return a lower bound for the bottom Schur complement, or no bound.
    n = a.nrows() - 1
    if method == "direct":
        # Sylvester's criterion followed by the ratio of successive determinants.
        mat = M(a)
        for i, v in enumerate(diag):
            mat[i, i] -= v
        for j in range(1, n + 1):
            t = M([[mat[k, left] for left in range(j)] for k in range(j)]).det()
            if not t > 0:
                return None
        return mat.det() / t
    b = a.tolist()
    for i, v in enumerate(diag):
        b[i][i] -= v
    for i in range(n):
        if not b[i][i] > 0:
            return None
        for j in range(i + 1, n + 1):
            t = b[j][i] / b[i][i]
            for k in range(i + 1, j + 1):
                b[j][k] -= t * b[k][i]
    return b[n][n]


def components(survive, bands):
    out = []
    for j in range(len(bands)):
        parts = []
        for left, h in sorted(box[j] for box in survive):
            if parts and parts[-1][1] >= left:
                parts[-1][1] = max(h, parts[-1][1])
            else:
                parts.append([left, h])
        out.append([[str(1 / b), str(1 / a)] for a, b in reversed(parts)])
    return out


def cover(p, trial, method="spectral", budget=60000):
    check(
        method in ("spectral", "direct") and type(budget) is int and 1 <= budget <= 200000,
        "method or budget",
    )
    trial = tuple(number(v) for v in trial)
    check(
        len(trial) == len(p.bands) and all(left <= v <= h for v, (left, h) in zip(trial, p.bands)),
        "witness outside band",
    )
    with ctx.workprec(160 if method == "direct" else 144):
        eng = (Direct if method == "direct" else Spectral)(p)
        first = eng.gram(p.fixed + trial)
        try:
            u = objective(first)
        except (ZeroDivisionError, ValueError):
            return {"status": "unresolved", "reason": "witness rank"}
        if not (u.is_finite() and u.rad() < real(p.gap) / 100):
            return {"status": "unresolved", "reason": "witness precision"}
        hi = ceil(u, 10**18)
        lo = max(Q(0), hi - p.gap)
        high, low = real(hi), real(hi - p.gap)
        survive = []
        stack = [(p.bands, 0)]
        base = 3 if method == "direct" else 2
        stats = {"visited": 0, "pruned": 0, "kept": 0, "split": 0}
        loads = {}
        while stack:
            box, level = stack.pop()
            if stats["visited"] >= budget or level >= 75:
                return {
                    "status": "unresolved",
                    "reason": "partition limit or rank loss",
                    "counts": stats,
                }
            stats["visited"] += 1
            widths = tuple(b - a for a, b in box)
            if widths not in loads:
                load_fn = directional_loading if method == "direct" else loading
                loads[widths] = load_fn(eng, (Q(0),) * len(p.fixed) + widths)
            diag = loads[widths]
            discard = True
            for x in product(*box):
                g = decision(eng.gram(p.fixed + x), diag, method)
                if g is None or not g > low:
                    break
                if not g > high:
                    discard = False
            else:
                if discard:
                    stats["pruned"] += 1
                else:
                    stats["kept"] += 1
                    survive.append(box)
                continue
            j = max(range(len(widths)), key=widths.__getitem__)
            a, b = box[j]
            dx = (b - a) / base
            for k in reversed(range(base)):
                stack.append(
                    (box[:j] + ((a + k * dx, a + (k + 1) * dx),) + box[j + 1 :], level + 1)
                )
            stats["split"] += 1
        check(
            survive and (base - 1) * stats["split"] + 1 == len(survive) + stats["pruned"],
            "partition accounting",
        )
        stats["vertices"] = eng.gram.cache_info().misses
        if method == "spectral":
            stats["panels"] = eng.panel.cache_info().misses
        bound = real(lo).union(real(hi))
        return {
            "format": "oscint-field/1",
            "status": "bounded",
            "method": method,
            "training_sha256": p.identifier,
            "witness_frequency": list(map(str, trial)),
            "normalized_sse": [str(lo), str(hi)],
            "sse_at_witness": (u * eng.scale).str(20),
            "weighted_sse_range": (bound * eng.scale).str(15),
            "counts": stats,
            "possible_periods": components(survive, p.bands),
            "retained_boxes": [[[str(left), str(r)] for left, r in z] for z in survive],
        }
