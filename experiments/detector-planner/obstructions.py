# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Independent rational checks of positive assertions that a distinction is impossible."""
from copy import deepcopy
from fractions import Fraction as F
from reference import SCALE, physical_bounds, observation, floor, ceil, root


def entries(m):
    table={(i,i):(F(z),F(0),F(e),F(0)) for i,(z,e) in enumerate(m["diagonal"])}
    for i,j,x,y,r,s in m["edges"]:
        table[i,j]=tuple(map(F,(x,y,r,s)))
    return table


def mul(z,w):
    return z[0]*w[0]-z[1]*w[1], z[1]*w[0]+z[0]*w[1]


def structural(req,w):
    a,b=map(entries,req["models"])
    kind=w["kind"]
    if kind=="uninformative_readout":
        return F(req["efficiency"][0])==0 or F(req["dark"][1])==1
    if kind=="zero_time":
        return all(F(j)==0 for _,j in req["windows"])
    if kind=="transpose_return" and any(s!=d for s,d in req["ports"]):
        return False
    gauge=kind in ("diagonal_gauge","negative_conjugate_gauge")
    if gauge:
        g=[tuple(map(F,z)) for z in w["phases"]]
        if len(g)!=len(req["models"][0]["diagonal"]) or any(x*x+y*y!=1 for x,y in g):
            return False
    for i,j in a.keys() | b.keys():
        x,y,r,s=a.get((i,j),(0,0,0,0))
        u,v,h,k=b.get((i,j),(0,0,0,0))
        if kind=="intersecting_H_boxes":
            if max(x-r,u-h)>min(x+r,u+h) or max(y-s,v-k)>min(y+s,v+k):
                return False
        elif kind=="transpose_return":
            if (u,v)!=(x,-y):
                return False
        elif gauge:
            z=(-x,y) if kind=="negative_conjugate_gauge" else (x,y)
            re,im=mul(mul(g[i],z),(g[j][0],-g[j][1]))
            if (u,v)!=(re+(F(w["shift"]) if i==j else 0),im):
                return False
        else:
            return False
    return True


def check_obstruction(req,report):
    status=report["status"]
    if status=="INDISTINGUISHABLE":
        return dict(verified=structural(req,report["witness"]),kind=report["witness"]["kind"])
    if status not in ("BUDGET_IMPOSSIBLE","SINGLE_SETTING_BLIND"):
        return None
    centers=deepcopy(req["models"])
    for m in centers:
        for d in m["diagonal"]:
            d[1]=0
        for e in m["edges"]:
            e[4:]=[0,0]
    eta=tuple(map(F,req["efficiency"]))
    dark=tuple(map(F,req["dark"]))
    em=(sum(eta)/2,)*2
    dm=(sum(dark)/2,)*2
    rho=F(1)
    overlaps=0
    for a,b in req["windows"]:
        t=(F(a)+F(b))/2
        columns={(i,s):physical_bounds(h,(t,t),s,None)
                 for i,h in enumerate(centers) for s in {p[0] for p in req["ports"]}}
        for s,d in req["ports"]:
            p=[columns[i,s][d] for i in (0,1)]
            q=[observation(x,em,dm) for x in p]
            lo=root(F(q[0][0]*q[1][0],SCALE**2))[0]
            hi=root(F((SCALE-q[0][1])*(SCALE-q[1][1]),SCALE**2))[0]
            rho=min(rho,lo+hi)
            inner=[(ceil(dark[0]*SCALE+(1-dark[0])*eta[0]*upper),
                    floor(dark[1]*SCALE+(1-dark[1])*eta[1]*lower)) for lower,upper in p]
            overlaps+=max(x[0] for x in inner)<=min(x[1] for x in inner)
    if status=="SINGLE_SETTING_BLIND":
        return dict(verified=overlaps==len(req["ports"])*len(req["windows"]),single_collisions=overlaps)
    factor=rho**(2*req["launches"])
    alpha=F(req["alpha"])
    lb=(1-root(1-factor)[1])/2
    return dict(verified=factor>4*alpha*(1-alpha),minimax_lower_ticks=max(0,floor(lb*10**12)))
