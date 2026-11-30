# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""The arithmetic of the certificate kind `hop-entry` (contract 0.2, section 8; statement HOP-E, frozen and proved in
Lean; the kind stays gated): exact Gaussian-integer recurrence and rational enclosures. No floating point.

Written from the Lean definitions of `OscInt/Statements/FiniteRangePropagation.lean`:
  gaussWalk:       W_0 = delta_y,  W_{k+1}(x) = sum_{z in S} c(z) * W_k(x - z)
  gaussTaylorNum:  A_0 = delta_y,  A_{k+1}(x) = (b*D*(k+1)) * A_k(x) + (i*a)^(k+1) * W_{k+1}(x)
  P = A_N(x) / ((b*D)^N * N!),  M' = sum_{z in S} (|Re c(z)| + |Im c(z)|) / D,  r = (|a/b| * M')^(N+1) / (N+1)!
The recurrence for A is pointwise in x, so only A_N at the target is formed; W_k is formed on its whole support.
A Gaussian integer is a pair (re, im) of Python ints.
"""
from fractions import Fraction as F
from math import factorial, isqrt, lcm

from . import rational as R

GATE = "hop-entry is gated (contract 0.2, section 8): the owner has not lifted the gate"

MAX_D = 4
MAX_HOPS = 64
MAX_OFFSET = 1000
MAX_DEGREE = 256
MAX_SITE = 10**6
MAX_DIGITS = 100
RECOMPUTE_CAP = 210

# The conformance envelope (contract 0.2, section 8, revision 2, item 4'): at most 16 entries, N <= 32, at most 2000
# sites in R_N(y), and D (the least common multiple of the reduced coefficient denominators), the reduced time's
# numerator and denominator, and every reduced coefficient numerator at most 10^6 in modulus. R_N(y) is hopReach of
# the Lean statement: R_0 = {y}, R_{k+1} = R_k | (R_k + S), S the offsets of every entry, also those with coefficient
# 0, and z = 0 when present (`reach` below); it is computed from the offsets before the recurrence, never from the
# live support of W_k. Every input in the envelope is decided by exact arithmetic, with no budget at all.
# Outside the envelope three budgets apply (contract 0.2, section 4: UNRESOLVED, never REJECTED): before any step,
# rho_{floor(N/2)} * max(1, |S|) * max(1, N) above OUTSIDE_SITE_WORK, rho_{floor(N/2)} the size of the largest set
# the target-cone recurrence holds (ADOPT-R22 proposal, `admit_cone`; 0.4.1 used |R_N(y)| here and the full
# recurrence); during the recurrence, work counted in site-hop products, each weighted by the size of its two
# factors in units of 2048 bits, above OUTSIDE_WORK; and numbers holding more than OUTSIDE_BITS bits. There is no
# approximate evaluation path (revision 2, item 4').
#
# Facts the envelope and the first budget rely on (the recurrence of `taylor_numerator`, by induction on k):
# supp W_0 = {y} = R_0(y); every key inserted into the dictionary for W_{k+1} is s + z with s a key of W_k (its
# support) and z an offset of S, so it is in R_k(y) + S, inside R_{k+1}(y); hence supp W_{k+1} is inside R_{k+1}(y),
# and since R_k(y) grows with k, |R_N(y)| bounds the size of every dictionary the recurrence builds (W_k and the
# dictionary for W_{k+1}, k < N). Inside the envelope that is at most 2000 keys.
ENVELOPE_ENTRIES = 16
ENVELOPE_DEGREE = 32
ENVELOPE_SITES = 2000
ENVELOPE_MAGNITUDE = 10**6
WEIGHT_UNIT = 2048
OUTSIDE_WORK = 4 * 10**6
OUTSIDE_BITS = 4 * 10**8
# The site-work budget, rho_{floor(N/2)} * max(1, |S|) * max(1, N), with rho_j the number of sites of R*_j(x), the
# sites within j live hops (entries with a nonzero coefficient) of the target, the largest set the target-cone
# recurrence holds (`admit_cone`, `taylor_numerator_cone`). It is checked before the recurrence allocates anything,
# only outside the envelope (inside it `taylor_numerator` runs with no budget). Its value is 0.4.1's, unchanged; 0.4.1
# derived it from OUTSIDE_WORK for the direct recurrence, whose dictionaries |R_N(y)| bounds (it refused nothing the
# work budget would let through cheaply). With the cone the bound on every dictionary is rho_{floor(N/2)} <= |R_N(y)|,
# so it admits everything 0.4.1 admitted, and near its boundary the work budget, not this one, now decides
# (review ADOPT-R22R, M3). It also bounds the search: with cap = OUTSIDE_SITE_WORK // (|S| N), `cone_distances` makes
# at most (cap + 1) |S*| site additions.
OUTSIDE_SITE_WORK = (MAX_D + 1) * OUTSIDE_WORK


def reach(offsets, y, N, cap):
    """min(|R_N(y)|, cap + 1) for hopReach: R_0 = {y}, R_{k+1} = R_k | (R_k + S), S = `offsets` (every offset, also
    of an entry with coefficient 0; repeated offsets add nothing). By a frontier search: R_{k+1} minus R_k is inside
    (R_k minus R_{k-1}) + S (a site s + z with s in R_{k-1} is already in R_k), so only the sites found at step k are
    moved at step k + 1, each site of R_{N-1} exactly once. The search stops as soon as it holds cap + 1 sites and
    when a step finds nothing new; every site it moves is one it holds, so it makes at most
    min(|R_N(y)|, cap + 1) * |S| site additions.

    A site x is held as one integer, sum_i (x_i + span) * base^i with span = max|y_i| + N * max|z_i| and
    base = 2 * span + 1: every site of R_N(y) has |x_i| <= span, so its digits x_i + span lie in [0, base - 1] and the
    code is one-to-one on R_N(y); and code(s + z) = code(s) + sum_i z_i * base^i exactly, so adding an offset is
    one integer addition."""
    y = tuple(y)
    S = list(dict.fromkeys(tuple(z) for z in offsets))
    span = max((abs(c) for c in y), default=0) + N * max((abs(c) for z in S for c in z), default=0)
    base = 2 * span + 1

    def code(x, shift):
        n = 0
        for c in reversed(x):
            n = n * base + c + shift
        return n

    start = code(y, span)
    steps = [code(z, 0) for z in S]
    held = {start}
    if len(held) > cap:
        return cap + 1
    frontier = [start]
    for _ in range(N):
        found = []
        for s in frontier:
            for dz in steps:
                t = s + dz
                if t not in held:
                    held.add(t)
                    if len(held) > cap:
                        return cap + 1
                    found.append(t)
        if not found:
            break
        frontier = found
    return len(held)


def in_envelope(v):
    """The conformance envelope of item 4' exactly, for validated values `v` (hops as (z, re, im) with Fraction
    coefficients, t, degree, source): the conditions on the text first, then |R_N(y)| <= 2000 by `reach` with cap
    2000 (at most 2001 * 16 site additions)."""
    hops, t = v["hops"], v["t"]
    m = ENVELOPE_MAGNITUDE
    return (len(hops) <= ENVELOPE_ENTRIES and v["degree"] <= ENVELOPE_DEGREE and common_denominator(hops) <= m and
            abs(t.numerator) <= m and t.denominator <= m and
            all(abs(re.numerator) <= m and abs(im.numerator) <= m for _, re, im in hops) and
            reach([z for z, _, _ in hops], v["source"], v["degree"], ENVELOPE_SITES) <= ENVELOPE_SITES)


def admit_outside(offsets, y, N):
    """The site-work budget, outside the envelope, before the recurrence allocates anything: R.Unresolved if
    |R_N(y)| * max(1, |S|) * max(1, N) > OUTSIDE_SITE_WORK, else |R_N(y)|. With m = max(1, |S|) * max(1, N) and
    cap = OUTSIDE_SITE_WORK // m, |R_N(y)| * m exceeds the budget exactly when |R_N(y)| exceeds cap."""
    m = max(1, len(offsets)) * max(1, N)
    cap = OUTSIDE_SITE_WORK // m
    n = reach(offsets, y, N, cap)
    if n > cap:
        raise _over_budget(f"site-work budget of {OUTSIDE_SITE_WORK} sites of R_N(y) times entries times N: more "
                           f"than {cap} sites in R_N(y) for {len(offsets)} entries and N = {N}")
    return n


# ---- ADOPT-R22 (proposal, not in force): the target-cone recurrence and its admission, outside the envelope only ----
#
# A_N(x) needs W_k(x) for k = 0..N only, and by the recurrence W_k(t) is the sum of c(z) W_{k-1}(t - z) over the live
# offsets S* (those of entries with c(z) != 0). Let R*_j be hopReach of S* and T_k = x - R*_{N-k}(0), the sites t
# with x reachable from t in N - k live steps. Then, by induction on k:
#   (i)   for t in T_k and z in S*, t - z is in T_{k-1}: x - (t - z) = (x - t) + z is in R*_{N-k}(0) + S*, which is
#         inside R*_{N-k+1}(0);
#   (ii)  hence W_k on T_k is formed exactly, by the same sums, from W_{k-1} on T_{k-1} (every term c(z) W_{k-1}(s)
#         with s + z = t in T_k has s in T_{k-1});
#   (iii) x is in every T_k (0 is in R*_j(0)), so the W_k(x) it yields are those of the full recurrence, and A_N(x)
#         is the Gaussian integer of taylor_numerator.
# `taylor_numerator_cone` forms W_k in full for k < h2 = N - floor(N/2), as taylor_numerator does, and only on T_k
# for k >= h2, where N - k <= h1 = floor(N/2): there T_k is read from `cone_distances`, a frontier search from x over
# the negated live offsets to depth h1. No property of H is used (not the Hermitian condition, not an adjoint
# identity): only the definition of gaussWalk. The half-depth identity of the split backend below is not used.
# Sizes, with rho_j = |R*_j(0)| (the same size from x or from y): the search holds rho_{h1} sites; W_k for k < h2 has
# at most rho_k <= rho_{h1} keys (k <= h2 - 1 <= h1), and so has the dictionary that forms it; for k >= h2 every key
# is in T_k, at most rho_{N-k} <= rho_{h1}. So every dictionary and the search hold at most rho_{h1} keys, and the
# recurrence makes at most N * rho_{h1} * |S*| site-hop products. `admit_cone` refuses before any dictionary of the
# recurrence exists when rho_{h1} * max(1, |S|) * max(1, N) > OUTSIDE_SITE_WORK: the rule of 0.4.1 with |R_N(y)|
# replaced by the largest set the cone recurrence holds. Since rho_{h1} <= |R*_N(y)| <= |R_N(y)|, it admits every
# input 0.4.1 admits, and the two bounds 0.4.1 gives hold for the sets actually built: at most
# cap = OUTSIDE_SITE_WORK // (max(1, |S|) max(1, N)) keys in each, at most OUTSIDE_SITE_WORK site-hop products; the
# search makes at most (cap + 1) |S*| site additions. The work and bit budgets apply during the recurrence unchanged.

def cone_distances(c, x, depth, cap):
    """{t: j} for every site t = x - (a sum of j live offsets), j <= depth the least such (a frontier search from x
    over the negated live offsets; each offset once). None as soon as more than `cap` sites are held."""
    neg = list(dict.fromkeys(tuple(-e for e in z) for z, cz in c if cz != (0, 0)))
    x = tuple(x)
    dist = {x: 0}
    if len(dist) > cap:
        return None
    frontier = [x]
    for j in range(1, depth + 1):
        found = []
        for s in frontier:
            for z in neg:
                t = _shift(s, z)
                if t not in dist:
                    dist[t] = j
                    if len(dist) > cap:
                        return None
                    found.append(t)
        if not found:
            break
        frontier = found
    return dist


def admit_cone(c, x, N):
    """The site-work budget of the cone recurrence, outside the envelope, before the recurrence allocates anything:
    R.Unresolved if rho_{floor(N/2)} * max(1, |S|) * max(1, N) > OUTSIDE_SITE_WORK (|S| the number of entries), else
    the distance map for `taylor_numerator_cone`."""
    m = max(1, len(c)) * max(1, N)
    cap = OUTSIDE_SITE_WORK // m
    dist = cone_distances(c, x, N // 2, cap)
    if dist is None:
        raise _over_budget(f"site-work budget of {OUTSIDE_SITE_WORK} sites of the target cone times entries times N: "
                           f"more than {cap} sites in R*_{N // 2}(x) of the live offsets for {len(c)} entries and "
                           f"N = {N}")
    return dist


def taylor_numerator_cone(c, D, a, b, y, x, N, dist):
    """A_N(x) of gaussTaylorNum, the same Gaussian integer as taylor_numerator, by the target-cone recurrence (see
    above), with the work and bit budgets of taylor_numerator (outside the envelope; never used inside it). `dist` is
    the map of `admit_cone(c, x, N)`."""
    y, x = tuple(y), tuple(x)
    W = {y: (1, 0)}                                # W_0 = delta_y
    A = (1, 0) if x == y else (0, 0)               # A_0(x) = delta_y(x)
    ia = _time_unit(a)
    p = (1, 0)
    work = 0
    live = [(z, cz) for z, cz in c if cz != (0, 0)]
    live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in live]
    wc = _weight(max((_bits(cz) for _, cz in live), default=0))
    wbits = 1
    h1 = N // 2
    for k in range(1, N + 1):
        work += len(W) * len(c) * _weight(wbits) * wc
        if work > OUTSIDE_WORK:
            raise _over_budget(f"{OUTSIDE_WORK} weighted site-hop products")
        need = N - k                               # W_k is needed on T_k = {t : x - t in R*_need(0)}
        nxt = {}
        for s, (wr, wi) in W.items():
            ws = wr + wi
            for z, cr, cpi, cmr in live3:
                t = _shift(s, z)
                if need <= h1:
                    j = dist.get(t)
                    if j is None or j > need:      # t is not in T_k: W_k(t) is never used
                        continue
                k1 = cr * ws
                pr, pi = k1 - (cpi * wi), k1 + (cmr * wr)
                q = nxt.get(t)
                nxt[t] = (pr, pi) if q is None else (q[0] + pr, q[1] + pi)
        W = {s: w for s, w in nxt.items() if w != (0, 0)}
        if W:
            wbits = max(_bits(w) for w in W.values())
            if len(W) * wbits > OUTSIDE_BITS:
                raise _over_budget(f"{OUTSIDE_BITS} bits held")
        wk = W.get(x, (0, 0))
        f = b * D * k
        p = gmul(ia, p)
        term = gmul(p, wk)
        A = (f * A[0] + term[0], f * A[1] + term[1])
    return A


def _over_budget(what):
    return R.Unresolved(f"hop-entry: the recurrence exceeds the checker's budget ({what}), outside the conformance "
                        "envelope of 16 entries, N <= 32, 2000 sites in R_N(y) and D, the time's numerator and "
                        "denominator and every coefficient numerator at most 10^6")


def _weight(bits):
    return max(1, -(-bits // WEIGHT_UNIT))


def _bits(g):
    return max(abs(g[0]).bit_length(), abs(g[1]).bit_length())


def gmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def _time_unit(a):
    """i * a as a Gaussian integer: the factor whose k-th power multiplies W_k(x) in A_k(x)."""
    return (0, a)


def common_denominator(hops):
    """D: the least common multiple of the (reduced) denominators of every re and im; 1 for no hops."""
    D = 1
    for _, re, im in hops:
        D = lcm(D, re.denominator, im.denominator)
    return D


def numerators(hops, D):
    """c(z) = D * h(z) as Gaussian integers, as a list of (z, (re, im))."""
    out = []
    for z, re, im in hops:
        cr, ci = re * D, im * D
        if cr.denominator != 1 or ci.denominator != 1:  # cannot happen for D a common multiple
            raise ArithmeticError("hop-entry: D is not a common denominator")
        out.append((z, (cr.numerator, ci.numerator)))
    return out


def _shift(x, z):
    return tuple(a + b for a, b in zip(x, z))


def taylor_numerator(c, D, a, b, y, x, N, envelope=False):
    """A_N(x) of gaussTaylorNum, by the recurrence, with W_k of gaussWalk formed on its support. With `envelope`
    true (the caller has established that the input is in the envelope of item 4') no budget applies; a dictionary
    of more than 2000 keys would then contradict the facts stated above and is an internal failure (R.Unresolved),
    never a budget. Otherwise (the default since 0.4.1) the work and bit budgets apply (R.Unresolved beyond them);
    the site-work budget is checked before this function is called (`centre_and_radius`)."""
    W = {tuple(y): (1, 0)}                        # W_0 = delta_y
    x = tuple(x)
    A = (1, 0) if x == tuple(y) else (0, 0)       # A_0(x) = delta_y(x)
    ia = _time_unit(a)
    p = (1, 0)                                    # p_0 = (i a)^0
    work = 0
    live = [(z, cz) for z, cz in c if cz != (0, 0)]
    # (cr + i ci)(wr + i wi) = (k1 - (cr + ci) wi) + i (k1 + (ci - cr) wr), k1 = cr (wr + wi)
    live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in live]
    wc = _weight(max((_bits(cz) for _, cz in live), default=0))
    wbits = 1
    for k in range(1, N + 1):
        work += len(W) * len(c) * _weight(wbits) * wc
        if not envelope and work > OUTSIDE_WORK:
            raise _over_budget(f"{OUTSIDE_WORK} weighted site-hop products")
        nxt = {}
        for s, (wr, wi) in W.items():              # W_k(s + z) += c(z) * W_{k-1}(s), 3 multiplications each
            ws = wr + wi
            for z, cr, cpi, cmr in live3:
                t = _shift(s, z)
                k1 = cr * ws
                pr, pi = k1 - (cpi * wi), k1 + (cmr * wr)
                q = nxt.get(t)
                nxt[t] = (pr, pi) if q is None else (q[0] + pr, q[1] + pi)
        if envelope and len(nxt) > ENVELOPE_SITES:  # impossible: the keys are in R_k(y), at most 2000 sites
            raise R.Unresolved(f"hop-entry: internal failure: the recurrence reached more than {ENVELOPE_SITES} "
                               "sites for an input in the conformance envelope (a defect of the checker)")
        W = {s: w for s, w in nxt.items() if w != (0, 0)}
        if W:
            wbits = max(_bits(w) for w in W.values())
            if not envelope and len(W) * wbits > OUTSIDE_BITS:
                raise _over_budget(f"{OUTSIDE_BITS} bits held")
        wk = W.get(x, (0, 0))
        f = b * D * k                              # A_k(x) = (b D k) A_{k-1}(x) + (i a)^k W_k(x)
        p = gmul(ia, p)                            # p_k = (i a) p_{k-1} = (i a)^k, the same Gaussian integer
        term = gmul(p, wk)
        A = (f * A[0] + term[0], f * A[1] + term[1])
    return A


# ---- the half-depth ("split") backend: an identical-result alternative to `taylor_numerator`, not used by any
# verdict. The checker computes A_N(x) by `taylor_numerator` only; nothing in `centre_and_radius`, the budgets or
# the envelope calls what follows. The identity it rests on is not yet a statement of the repository.
#
# With <f, g> = sum_s conj(f(s)) g(s) (conjugate-linear in f) and (H g)(s) = sum_z h(z) g(s - z):
#   <f, H g> = sum_u g(u) sum_z h(z) conj(f(u + z)) = <H* f, g>,  (H* f)(u) = sum_z conj(h(z)) f(u + z),
# and with z -> -z and conj h(-z) = h(z) (Hermitian, S = -S), H* f = H f. Hence for p + q = k,
#   (H^k delta_y)(x) = <delta_x, H^k delta_y> = <H^p delta_x, H^q delta_y>
#                    = sum_s conj((H^p delta_x)(s)) (H^q delta_y)(s),
# and, D being a positive integer, W_k(x) = D^k (H^k delta_y)(x) = sum_s conj(V_p(s)) U_q(s) with V_p = D^p H^p delta_x
# (the walk of gaussWalk started at the target) and U_q = D^q H^q delta_y (started at the source). The conjugate is
# on the walk from the target; on the other factor the sum is conj(W_k(x)). With p = floor(k/2), q = k - p only walks
# of depth up to ceil(N/2) are formed. Both walks have the same support sizes as W_p, W_q (R_p(x) = R_p(y) + x - y),
# so every dictionary held has at most |R_ceil(N/2)(y)| keys. No budget applies here: a caller must admit the input.

def stencil_is_hermitian(c):
    """True when the stencil c (a list of (z, (re, im)), offsets summed if repeated) satisfies c(-z) = conj c(z) for
    every offset, a missing offset counting as 0: the condition under which H is self-adjoint and the split identity
    holds. Every validated hop-entry input satisfies it (c = D h with D > 0 and h Hermitian)."""
    total = {}
    for z, (re, im) in c:
        z = tuple(z)
        q = total.get(z, (0, 0))
        total[z] = (q[0] + re, q[1] + im)
    return all(total.get(tuple(-e for e in z), (0, 0)) == (re, -im) for z, (re, im) in total.items())


def _walk_step(W, live3):
    """One step of gaussWalk on the support, as in `taylor_numerator`: out(s + z) += c(z) W(s) by 3 multiplications
    (live3 as there), entries that cancel to 0 dropped. W is not modified."""
    nxt = {}
    for s, (wr, wi) in W.items():
        ws = wr + wi
        for z, cr, cpi, cmr in live3:
            t = _shift(s, z)
            k1 = cr * ws
            pr, pi = k1 - (cpi * wi), k1 + (cmr * wr)
            q = nxt.get(t)
            nxt[t] = (pr, pi) if q is None else (q[0] + pr, q[1] + pi)
    return {s: w for s, w in nxt.items() if w != (0, 0)}


def _conj_inner(V, U):
    """sum_s conj(V(s)) U(s) as a Gaussian integer, over the smaller of the two supports (a missing key is 0)."""
    sr = si = 0
    if len(V) <= len(U):
        for s, (vr, vi) in V.items():
            u = U.get(s)
            if u is not None:
                sr += vr * u[0] + vi * u[1]        # (vr - i vi)(ur + i ui)
                si += vr * u[1] - vi * u[0]
    else:
        for s, (ur, ui) in U.items():
            v = V.get(s)
            if v is not None:
                sr += v[0] * ur + v[1] * ui
                si += v[0] * ui - v[1] * ur
    return (sr, si)


def _require_hermitian(c):
    if not stencil_is_hermitian(c):
        raise ValueError("hop-entry split: the stencil is not Hermitian (c(-z) != conj c(z)); the half-depth identity "
                         "needs a self-adjoint H")


def _split_entries(c, y, x, N):
    """Yields W_0(x), ..., W_N(x) of gaussWalk (W_k = D^k H^k delta_y for c = D h), each as sum_s conj(V_p(s)) U_q(s)
    with p = floor(k/2), q = k - p, V the walk from x and U the walk from y. The walks advance alternately: U at odd
    k, V at even k (when x = y, V_{k/2} is U_{k/2} itself and is not formed again). Only V and U are held between
    steps. The caller has checked that c is Hermitian."""
    y, x = tuple(y), tuple(x)
    live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
    U = {y: (1, 0)}                               # U_0 = delta_y
    V = {x: (1, 0)}                               # V_0 = delta_x
    yield (1, 0) if x == y else (0, 0)            # W_0(x) = delta_y(x)
    for k in range(1, N + 1):
        if k % 2:                                 # q = (k + 1) / 2: U_{q-1} -> U_q, p = q - 1 unchanged
            U = _walk_step(U, live3)
        elif x == y:                              # p = q = k / 2 and the two walks coincide
            V = U
        else:                                     # p = k / 2: V_{p-1} -> V_p, q = p unchanged
            V = _walk_step(V, live3)
        yield _conj_inner(V, U)


def walk_entries_split(c, y, x, N):
    """[W_0(x), ..., W_N(x)] by the half-depth identity (see `_split_entries`). ValueError if c is not Hermitian."""
    _require_hermitian(c)
    return list(_split_entries(c, y, x, N))


def taylor_numerator_split(c, D, a, b, y, x, N):
    """A_N(x) of gaussTaylorNum, the same Gaussian integer as `taylor_numerator(c, D, a, b, y, x, N)` for every
    Hermitian stencil, with W_k(x) from `_split_entries` (walks of depth at most ceil(N/2)), consumed as they come,
    and the same recurrence A_k = (b D k) A_{k-1} + (i a)^k W_k(x). Not used by the checker; no budget; ValueError if
    c is not Hermitian."""
    _require_hermitian(c)
    w = _split_entries(c, y, x, N)
    A = next(w)
    ia = _time_unit(a)
    p = (1, 0)
    for k, wk in enumerate(w, 1):
        f = b * D * k
        p = gmul(ia, p)
        term = gmul(p, wk)
        A = (f * A[0] + term[0], f * A[1] + term[1])
    return A


def radius(v):
    """r = (|t| M')^(N+1) / (N+1)!, M' = sum (|re| + |im|), exactly."""
    Mp = sum((abs(re) + abs(im) for _, re, im in v["hops"]), F(0))
    return (abs(v["t"]) * Mp) ** (v["degree"] + 1) / factorial(v["degree"] + 1)


def centre_and_radius(v, envelope=None):
    """(Re P, Im P, r) exactly, for validated values `v` (d, hops as (z, re, im), t, degree, source, target), by the
    exact recurrence. `envelope` defaults to `in_envelope(v)`; inside it, `taylor_numerator` with no budget (as in
    0.4.1); outside it (ADOPT-R22 proposal), the target-cone recurrence, the same Gaussian integer, with its
    site-work budget checked before the recurrence allocates anything and the work and bit budgets during it."""
    hops, t, N = v["hops"], v["t"], v["degree"]
    if envelope is None:
        envelope = in_envelope(v)
    D = common_denominator(hops)
    c = numerators(hops, D)
    a, b = t.numerator, t.denominator              # lowest terms, b > 0 (Fraction)
    if envelope:
        A = taylor_numerator(c, D, a, b, v["source"], v["target"], N, True)
    else:
        dist = admit_cone(c, v["target"], N)
        A = taylor_numerator_cone(c, D, a, b, v["source"], v["target"], N, dist)
    den = (b * D) ** N * factorial(N)
    return F(A[0], den), F(A[1], den), radius(v)


def modulus(pr, pi, digits):
    """Rationals L <= |P| <= U with U - L <= 10^-digits (so at most 2 * 10^-digits), by integer square roots,
    rounded outward: L = floor(10^digits |P|) / 10^digits, U = ceil(10^digits |P|) / 10^digits."""
    q = pr * pr + pi * pi
    s = 10**digits
    n_lo = (q.numerator * s * s) // q.denominator
    n_hi = -((-q.numerator * s * s) // q.denominator)
    lo = isqrt(n_lo)                               # floor(sqrt(floor x)) = floor(sqrt x)
    hi = isqrt(n_hi)
    if hi * hi != n_hi:
        hi += 1                                    # ceil(sqrt(ceil x)) = ceil(sqrt x)
    return F(lo, s), F(hi, s)


def enclosures(pr, pi, r, digits):
    """The checker's four enclosures (contract 0.2, section 8), exact rationals."""
    L, U = modulus(pr, pi, digits)
    alo, ahi = max(F(0), L - r), min(F(1), U + r)
    out = {"re": (pr - r, pr + r), "im": (pi - r, pi + r), "amplitude": (alo, ahi), "probability": (alo * alo,
                                                                                                    ahi * ahi)}
    for k, (lo, hi) in out.items():
        if lo > hi:  # impossible if HOP-E holds (|P| - r <= |u| <= 1); never decided against the claim
            raise R.Unresolved(f"hop-entry: the checker's {k} enclosure is empty (lower end above upper end); "
                               "this contradicts statement HOP-E and is a defect of the checker")
    return out


def round_outward(enc, digits):
    """An enclosure rounded outward to `digits` decimal places (contract 0.2, section 8, revision 2, item 5)."""
    s = 10**digits
    lo, hi = enc
    return F((lo.numerator * s) // lo.denominator, s), F(-((-hi.numerator * s) // hi.denominator), s)


def decimal_numeral(q, digits):
    """A multiple of 10^-digits as the shortest finite decimal numeral (an integer when it is one)."""
    n = q * 10**digits
    if n.denominator != 1:
        raise ValueError("not a multiple of 10^-digits")
    n = n.numerator
    sign = "-" if n < 0 else ""
    ip, fp = divmod(abs(n), 10**digits)
    frac = str(fp).rjust(digits, "0").rstrip("0") if digits else ""
    ips = R.int_to_digits(ip)
    if not frac:
        return "0" if ip == 0 else sign + ips
    return f"{sign}{ips}.{frac}"


def recompute_digits(digits):
    return min(2 * digits + 10, RECOMPUTE_CAP)
