# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Exact Hermitian models, instrument calibration, and observational witnesses."""
import hashlib
import json
import re
from dataclasses import dataclass
from fractions import Fraction as Q

ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))
D = 10**8


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exact(x):
    require(type(x) in (int, str) and len(str(x)) <= 100, "expected bounded exact rational")
    # Bound the decimal exponent before Fraction constructs a power of ten.
    if type(x) is str:
        require(re.fullmatch(r"[+-]?(?:[0-9]+/[0-9]+|(?:[0-9]+(?:[.][0-9]*)?|[.][0-9]+)(?:[eE][+-]?[0-9]{1,3})?)", x),
                "expected integer, fraction or bounded decimal")
    try:
        q = Q(x)
    except ZeroDivisionError as exc:
        raise ValueError("zero denominator") from exc
    require(max(q.numerator.bit_length(), q.denominator.bit_length()) <= 128, "rational too large")
    return q


def box(row, probability=False):
    require(type(row) is list and len(row) == 2, "expected [lower, upper]")
    lo, hi = map(exact, row)
    require(0 <= lo <= hi and (not probability or hi <= 1), "invalid interval")
    return lo, hi


def keys(x, names):
    require(type(x) is dict and set(x) == set(names.split()), "expected fields " + names)


def index(x, n):
    require(type(x) is int and 0 <= x < n, "invalid port index")
    return x


def neg(z):
    return -z[0], -z[1]


def conj(z):
    return z[0], -z[1]


def times(z, w):
    return z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0]


def squared(z):
    return z[0]**2 + z[1]**2


@dataclass
class Model:
    label: str
    h: list
    rad: list

    def norm(self, table):
        return max(sum(abs(a)+abs(b) for a,b in row) for row in table)


def model(data):
    keys(data, "label diagonal edges")
    label = data["label"]
    require(type(label) is str and 0 < len(label) <= 80, "invalid model label")
    diag = data["diagonal"]
    require(type(diag) is list and 1 <= len(diag) <= 64, "supported mode count 1..64")
    n = len(diag)
    h = [[ZERO]*n for _ in diag]
    rad = [[ZERO]*n for _ in diag]
    for i, row in enumerate(diag):
        require(type(row) is list and len(row)==2, "expected diagonal [center,radius]")
        value, err = map(exact, row)
        require(err >= 0, "negative diagonal radius")
        h[i][i], rad[i][i] = (value,Q(0)), (err,Q(0))
    seen = set()
    require(type(data["edges"]) is list and len(data["edges"]) <= n*(n-1)//2, "invalid edge list")
    for row in data["edges"]:
        require(type(row) is list and len(row)==6, "expected edge [i,j,re,im,re_radius,im_radius]")
        i,j = index(row[0],n), index(row[1],n)
        require(i<j and (i,j) not in seen, "use each upper-triangular edge once")
        seen.add((i,j))
        re,im,er,ei = map(exact,row[2:])
        require(er>=0 and ei>=0, "negative edge radius")
        h[i][j],h[j][i] = (re,im),(re,-im)
        rad[i][j] = rad[j][i] = (er,ei)
    return Model(label,h,rad)


def fingerprint(data):
    raw=json.dumps(data,sort_keys=True,separators=(",",":"),allow_nan=False).encode()
    return hashlib.sha256(raw).hexdigest()


def parse(data):
    keys(data,"schema models ports windows unit efficiency dark launches alpha policy")
    require(data["schema"]=="oscint-placement/1", "unknown schema")
    require(type(data["models"]) is list and len(data["models"])==2, "two hypotheses required")
    a,b=map(model,data["models"])
    n=len(a.h)
    require(len(b.h)==n and a.label!=b.label, "incompatible labels or dimensions")
    require(type(data["unit"]) is str and 0<len(data["unit"])<=60, "specify time or length unit")
    require(type(data["ports"]) is list and all(type(x) is list and len(x)==2 for x in data["ports"]), "invalid ports")
    ports=[(index(s,n),index(d,n)) for s,d in data["ports"]]
    require(type(data["windows"]) is list,"invalid windows")
    windows=[box(w) for w in data["windows"]]
    require(ports and windows and len(windows)<=64 and len(ports)*len(windows)<=2400, "empty or excessive action menu")
    require(len(set(ports))==len(ports) and len(set(windows))==len(windows), "duplicate action")
    for m in (a,b):
        scale=m.norm(m.h)+m.norm(m.rad)
        require(max(w[1] for w in windows)*scale<=128,"operator-time budget exceeded")
    eta,dark=box(data["efficiency"],True),box(data["dark"],True)
    nshots=data["launches"]
    require(type(nshots) is int and 1<=nshots<=256, "launch budget must be 1..256")
    alpha=exact(data["alpha"])
    require(0<alpha<Q(1,2), "alpha must be between zero and one half")
    require(data["policy"] in ("single","single_or_pair"), "unknown policy")
    return (a,b),ports,windows,eta,dark,nshots,alpha


def gauge(a,b,anti):
    # Test B = diag(g) K diag(g)* + cI with K=A or -conj(A), |g_i|=1.
    n=len(a.h)
    g=[None]*n
    entry=lambda i,j: neg(conj(a.h[i][j])) if anti else a.h[i][j]
    shift=b.h[0][0][0]-entry(0,0)[0]
    for i in range(n):
        if b.h[i][i][0]-entry(i,i)[0]!=shift:
            return None
        for j in range(i):
            if squared(entry(i,j))!=squared(b.h[i][j]):
                return None
    for root in range(n):
        if g[root] is not None:
            continue
        g[root]=ONE
        todo=[root]
        while todo:
            i=todo.pop()
            for j in range(n):
                z=entry(i,j)
                if i==j or z==ZERO:
                    continue
                ratio=times(b.h[i][j],conj(z))
                ratio=tuple(x/squared(z) for x in ratio)
                want=times(g[i],conj(ratio))
                if g[j] is None:
                    g[j]=want
                    todo.append(j)
                elif g[j]!=want:
                    return None
    return dict(kind="negative_conjugate_gauge" if anti else "diagonal_gauge",
                shift=str(shift),phases=[[str(x),str(y)] for x,y in g])


def collision(a,b,ports,windows,eta,dark):
    n=len(a.h)
    if not eta[0] or dark[1]==1:
        return {"kind":"uninformative_readout","efficiency":str(eta[0]),"dark":str(dark[1])}
    if all(hi==0 for _,hi in windows):
        return {"kind":"zero_time"}
    if all(abs(a.h[i][j][k]-b.h[i][j][k])<=a.rad[i][j][k]+b.rad[i][j][k]
           for i in range(n) for j in range(i,n) for k in (0,1)):
        return {"kind":"intersecting_H_boxes","construction":"componentwise maximum of the two lower endpoints"}
    if all(s==d for s,d in ports) and all(a.h[i][j]==b.h[j][i] for i in range(n) for j in range(n)):
        return {"kind":"transpose_return","realization":"both centers"}
    return gauge(a,b,False) or gauge(a,b,True)


def read_request(path,limit=2_000_000):
    def reject_duplicates(items):
        obj={}
        for k,v in items:
            require(k not in obj, "duplicate JSON key")
            obj[k]=v
        return obj
    with open(path,"rb") as f:
        raw=f.read(limit+1)
    require(len(raw)<=limit,"JSON input too large")
    return json.loads(raw,object_pairs_hook=reject_duplicates)
