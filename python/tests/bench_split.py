#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
#
# SPDX-License-Identifier: Apache-2.0
"""Benchmark (not a test): the direct recurrence `hop.taylor_numerator` against the half-depth backend
`hop.taylor_numerator_split` on fixed workloads, with the exact outputs compared.

Usage, from python/:  python3 -I tests/bench_split.py [REPEATS]   (REPEATS >= 3, default 3)

Per workload: wall time per call (time.perf_counter, median of REPEATS runs; a run makes the number of calls given
with the workload, 1 except for workloads of microseconds; each call from scratch; garbage collector on as
usual); peak memory by tracemalloc (Python allocations of one call, in a further untimed run per path); map
entries held,
counted by replicas of the two loops in this file (their outputs are checked equal to the functions'); the largest
integer bit length of the walk values, of the split's inner products and of A_N. Three timings: "direct" is
`taylor_numerator` as the checker calls it (envelope flag from `in_envelope`, so with its budget bookkeeping);
"plain" is the same loop with the bookkeeping left out (hop._walk_step at every step), to separate the gain of the
half depth from that of the bookkeeping; "split" is `taylor_numerator_split`.
"""
import itertools
import os
import platform
import statistics
import subprocess
import sys
import time
import tracemalloc
from fractions import Fraction as F
from hashlib import sha256

PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, PKG)
from oscint_cert import hop  # noqa: E402


def herm(pairs, centre=None, d=None):
    out = []
    if centre is not None:
        out.append((tuple([0] * d), F(centre), F(0)))
    for z, re, im in pairs:
        out.append((tuple(z), F(re), F(im)))
        out.append((tuple(-e for e in z), F(re), -F(im)))
    return out


def unit(d, i):
    return tuple(1 if j == i else 0 for j in range(d))


NN1 = herm([((1,), "1/2", "1/3")])                                           # |S| = 2
NN1Z = herm([((1,), "1/2", "1/3")], centre="3/4", d=1)                        # |S| = 3
P5 = herm([((1, 0), "1/2", "-1/3"), ((0, 1), "2/5", "1/4")], centre="-1/2", d=2)
P9 = herm([((1, 0), "1/2", "-1/3"), ((0, 1), "2/5", "1/4"), ((1, 1), "-1/7", "1/6"), ((1, -1), "1/9", "-1/8")],
          centre="-1/2", d=2)
BIG5 = herm([((1, 0), "999983/999979", "-765431/999961"), ((0, 1), "-654321/999959", "999931/999953")],
            centre="123457/999907", d=2)          # numerators and denominators ~ 10^6 (20 bits); D ~ 2^100
P7 = herm([(unit(3, 0), "1/2", "1/3"), (unit(3, 1), "0", "1"), (unit(3, 2), "-2/3", "1/5")], centre="1/7", d=3)
P9D4 = herm([(unit(4, i), F(1, i + 2), F(1, i + 3)) for i in range(4)], centre="-1", d=4)
D0 = [((), F(3, 4), F(0))]
HUGE0 = [((), F(10**30 + 57, 10**30 + 3), F(0))]                              # c = 10^30 + 57: 100 bits
BIG1Z = herm([((1,), "999983/999979", "-765431/999961")], centre="123457/999907", d=1)
HUGE1 = herm([((1,), F(10**30 + 57, 10**30 + 3), F(-(10**29 + 11), 10**30 + 7))])
S64 = herm([(z, F(1, 2 + i % 5), F(1, 3 + i % 4)) for i, z in enumerate(
    [z for z in itertools.product(range(-1, 2), repeat=4) if z > (0, 0, 0, 0)][:32])])   # 64 entries, d = 4

T = F(-3, 4)
WORKLOADS = [  # name, hops, t, N, y, x, calls per timed run
    ("d0 N=256", D0, T, 256, (), (), 20),
    ("d0 N=256 100-bit c", HUGE0, T, 256, (), (), 5),
    ("d1 |S|=2 N=0", NN1, T, 0, (0,), (1,), 5000),
    ("d1 |S|=2 N=1", NN1, T, 1, (0,), (1,), 5000),
    ("d1 |S|=2 N=4", NN1, T, 4, (0,), (1,), 2000),
    ("d4 |S|=64 N=0", S64, T, 0, (0, 0, 0, 0), (1, 0, 0, 0), 500),
    ("d4 |S|=64 N=1", S64, T, 1, (0, 0, 0, 0), (1, 0, 0, 0), 500),
    ("d4 |S|=64 N=2", S64, T, 2, (0, 0, 0, 0), (1, 0, 0, 0), 5),
    ("d1 |S|=2 N=64 x=y", NN1, T, 64, (5,), (5,), 20),
    ("d1 |S|=2 N=64", NN1, T, 64, (0,), (1,), 20),
    ("d1 |S|=3 N=64", NN1Z, T, 64, (0,), (1,), 10),
    ("d1 |S|=3 N=256", NN1Z, T, 256, (0,), (3,), 1),
    ("d1 |S|=3 N=128 60-bit c", BIG1Z, T, 128, (0,), (1,), 1),
    ("d1 |S|=3 N=256 60-bit c", BIG1Z, T, 256, (0,), (1,), 1),
    ("d1 |S|=2 N=256 200-bit c", HUGE1, T, 256, (0,), (1,), 1),
    ("d2 |S|=5 N=32", P5, T, 32, (0, 0), (2, 1), 1),
    ("d2 |S|=9 N=16", P9, T, 16, (0, 0), (1, 1), 1),
    ("d2 |S|=9 N=32", P9, T, 32, (0, 0), (1, 1), 1),
    ("d2 |S|=5 N=32 100-bit c", BIG5, T, 32, (0, 0), (2, 1), 1),
    ("d2 |S|=5 N=32 edge target", P5, T, 32, (0, 0), (32, 0), 1),
    ("d2 |S|=5 N=32 beyond reach", P5, T, 32, (0, 0), (40, 0), 1),
    ("d3 |S|=7 N=16", P7, T, 16, (0, 0, 0), (1, 0, 0), 1),
    ("d3 |S|=7 N=32", P7, T, 32, (0, 0, 0), (1, 0, 0), 1),
    ("d4 |S|=9 N=12", P9D4, T, 12, (0, 0, 0, 0), (1, 0, 0, 0), 1),
]


def bits(n):
    return abs(n).bit_length()


def gbits(g):
    return max(bits(g[0]), bits(g[1]))


def replica_direct(c, D, a, b, y, x, N):
    """The loop of taylor_numerator (without budgets), counting map entries and bit lengths.
    Between steps the code holds W_k; while forming W_k it holds W_{k-1}, the unfiltered map and the filtered copy."""
    live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
    W = {tuple(y): (1, 0)}
    x = tuple(x)
    A = (1, 0) if x == tuple(y) else (0, 0)
    p = (1, 0)
    held = largest = transient = 1
    wb = 1
    for k in range(1, N + 1):
        nxt = {}
        for s, (wr, wi) in W.items():
            ws = wr + wi
            for z, cr, cpi, cmr in live3:
                t = hop._shift(s, z)
                k1 = cr * ws
                pr, pi = k1 - (cpi * wi), k1 + (cmr * wr)
                q = nxt.get(t)
                nxt[t] = (pr, pi) if q is None else (q[0] + pr, q[1] + pi)
        new = {s: w for s, w in nxt.items() if w != (0, 0)}
        transient = max(transient, len(W) + len(nxt) + len(new))
        W = new
        held, largest = max(held, len(W)), max(largest, len(nxt))
        wb = max([wb] + [gbits(w) for w in W.values()])
        p = hop.gmul((0, a), p)
        term = hop.gmul(p, W.get(x, (0, 0)))
        f = b * D * k
        A = (f * A[0] + term[0], f * A[1] + term[1])
    return A, {"held": held, "transient": transient, "largest": largest, "walk_bits": wb, "inner_bits": 0}


def replica_split(c, D, a, b, y, x, N):
    """The loops of _split_entries and taylor_numerator_split, counting map entries (distinct maps only: when
    x = y, V and U are one object at even k) and bit lengths."""
    y, x = tuple(y), tuple(x)
    live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
    U, V = {y: (1, 0)}, {x: (1, 0)}
    held = transient = 2                          # V_0 and U_0, one entry each
    largest = 1
    wb, ib = 1, 0

    def step(M):
        nonlocal transient, largest
        nxt = {}
        for s, (wr, wi) in M.items():
            ws = wr + wi
            for z, cr, cpi, cmr in live3:
                t = hop._shift(s, z)
                k1 = cr * ws
                pr, pi = k1 - (cpi * wi), k1 + (cmr * wr)
                q = nxt.get(t)
                nxt[t] = (pr, pi) if q is None else (q[0] + pr, q[1] + pi)
        new = {s: g for s, g in nxt.items() if g != (0, 0)}
        other = 0 if (V is U) else (len(V) if M is U else len(U))
        transient = max(transient, other + len(M) + len(nxt) + len(new))
        largest = max(largest, len(nxt))
        return new

    A = (1, 0) if x == y else (0, 0)
    p = (1, 0)
    for k in range(1, N + 1):
        if k % 2:
            U = step(U)
        elif x == y:
            V = U
        else:
            V = step(V)
        held = max(held, len(U) + (0 if V is U else len(V)))
        wb = max([wb] + [gbits(g) for g in U.values()] + [gbits(g) for g in V.values()])
        g = hop._conj_inner(V, U)
        ib = max(ib, gbits(g))
        p = hop.gmul((0, a), p)
        term = hop.gmul(p, g)
        f = b * D * k
        A = (f * A[0] + term[0], f * A[1] + term[1])
    return A, {"held": held, "transient": transient, "largest": largest, "walk_bits": wb, "inner_bits": ib}


def plain_direct(c, D, a, b, y, x, N):
    """taylor_numerator without its budget bookkeeping: hop._walk_step at every step, the same recurrence."""
    live3 = [(z, cz[0], cz[0] + cz[1], cz[1] - cz[0]) for z, cz in c if cz != (0, 0)]
    W = {tuple(y): (1, 0)}
    x = tuple(x)
    A = (1, 0) if x == tuple(y) else (0, 0)
    p = (1, 0)
    for k in range(1, N + 1):
        W = hop._walk_step(W, live3)
        p = hop.gmul((0, a), p)
        term = hop.gmul(p, W.get(x, (0, 0)))
        f = b * D * k
        A = (f * A[0] + term[0], f * A[1] + term[1])
    return A


def timed(fn, repeats, calls):
    """Median over `repeats` runs of the time per call, each run making `calls` calls (calls > 1 only for workloads
    of microseconds, where one call is below the timer's useful resolution)."""
    ts, out = [], None
    for _ in range(repeats):
        t0 = time.perf_counter()
        for _ in range(calls):
            out = fn()
        ts.append((time.perf_counter() - t0) / calls)
    return statistics.median(ts), ts, out


def traced_peak(fn):
    tracemalloc.start()
    try:
        fn()
        return tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()


def cpu_model():
    try:
        out = subprocess.run(["lscpu"], capture_output=True, text=True, check=True).stdout
        for line in out.splitlines():
            if line.startswith("Model name:"):
                return line.split(":", 1)[1].strip()
    except (OSError, subprocess.CalledProcessError):
        pass
    return platform.processor() or "unknown"


def main(argv):
    repeats = int(argv[1]) if len(argv) > 1 else 3
    if repeats < 3:
        raise SystemExit("REPEATS must be at least 3")
    with open(hop.__file__, "rb") as f:
        hop_sha = sha256(f.read()).hexdigest()
    print("# bench_split: direct (hop.taylor_numerator) vs split (hop.taylor_numerator_split)")
    print(f"# machine: {cpu_model()}; {os.cpu_count()} logical CPUs; one thread used")
    print(f"# python {platform.python_version()} ({platform.python_implementation()}), flags -I"
          f"{' -O' if not __debug__ else ''}; hop.py sha256 {hop_sha}")
    print(f"# wall time per call: median of {repeats} runs (perf_counter), 'calls' calls per run; memory: tracemalloc "
          f"peak of one call, in a separate untimed run")
    print("# entries: 'held' = max entries in the walk maps between steps, 'trans' = max while a step forms its"
          " maps (old, unfiltered, filtered), 'big' = largest single map; bits: largest walk value (wbits), split"
          " inner product (ibits), A_N; cbits: largest part of c(z) = D h(z)")
    print()
    hdr = (f"{'workload':30} {'d':>1} {'|S|':>3} {'N':>3} {'x-y':>12} {'cbits':>5} {'env':>3} {'calls':>5} | "
           f"{'direct ms':>10} {'plain ms':>10} {'split ms':>10} {'dir/spl':>7} | "
           f"{'peak KiB d':>10} {'peak KiB s':>10} | "
           f"{'held d':>6} {'held s':>6} {'trans d':>7} {'trans s':>7} {'big d':>6} {'big s':>6} | "
           f"{'wbits d':>7} {'wbits s':>7} {'ibits s':>7} {'A bits':>7}")
    print(hdr)
    print("-" * len(hdr))
    rows = []
    for name, hops, t, N, y, x, calls in WORKLOADS:
        D = hop.common_denominator(hops)
        c = hop.numerators(hops, D)
        a, b = t.numerator, t.denominator
        v = {"hops": hops, "t": t, "degree": N, "source": y, "target": x}
        env = hop.in_envelope(v)
        args = (c, D, a, b, y, x, N)
        td, _, Ad = timed(lambda: hop.taylor_numerator(*args, envelope=env), repeats, calls)
        tp, _, Ap = timed(lambda: plain_direct(*args), repeats, calls)
        ts, _, As = timed(lambda: hop.taylor_numerator_split(*args), repeats, calls)
        Ard, sd = replica_direct(*args)
        Ars, ss = replica_split(*args)
        if not (Ad == Ap == As == Ard == Ars):
            raise SystemExit(f"MISMATCH on {name}: the outputs differ")
        md = traced_peak(lambda: hop.taylor_numerator(*args, envelope=env))
        ms = traced_peak(lambda: hop.taylor_numerator_split(*args))
        cb = max([gbits(cz) for _, cz in c] + [0])
        dist = "(" + ",".join(str(p - q) for p, q in zip(x, y)) + ")"
        row = (f"{name:30} {len(y):>1} {len(hops):>3} {N:>3} {dist:>12} {cb:>5} {('yes' if env else 'no'):>3} "
               f"{calls:>5} | "
               f"{td * 1e3:>10.4f} {tp * 1e3:>10.4f} {ts * 1e3:>10.4f} {td / ts:>7.2f} | "
               f"{md / 1024:>10.1f} {ms / 1024:>10.1f} | "
               f"{sd['held']:>6} {ss['held']:>6} {sd['transient']:>7} {ss['transient']:>7} {sd['largest']:>6} "
               f"{ss['largest']:>6} | {sd['walk_bits']:>7} {ss['walk_bits']:>7} {ss['inner_bits']:>7} {gbits(As):>7}")
        print(row, flush=True)
        rows.append((name, td, ts))
    print()
    print("# same exact output (direct, plain, split and both replicas) on every workload: yes")
    slower = [n for n, td, ts in rows if ts > td]
    print(f"# workloads where split is slower than direct: {', '.join(slower) if slower else 'none'}")


if __name__ == "__main__":
    main(sys.argv)
