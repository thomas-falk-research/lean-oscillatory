# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Deterministic prospective synthetic requests, plus named scientific controls."""
from copy import deepcopy
from fractions import Fraction as Q
import random


def herm(label,n,edges,diagonals=None):
    return {"label":label,"diagonal":diagonals or [[0,0] for _ in range(n)],"edges":edges}


def request(a,b,budget=40):
    n=len(a["diagonal"])
    return dict(schema="oscint-placement/1",models=[a,b],unit="inverse nominal hopping",
                ports=[[s,d] for s in range(n) for d in range(n)],
                windows=[["1/5","1/4"],["7/10","3/4"],["6/5","5/4"],["3/2","8/5"]],
                efficiency=["19/20",1],dark=[0,"1/100"],launches=budget,alpha="1/20",policy="single_or_pair")


def named():
    a=herm("A",3,[[0,2,1,0,"1/100",0]])
    b=herm("B",3,[[1,2,1,0,"1/100",0]])
    base=request(a,b,240)
    base.update(ports=[[0,2],[1,2]],windows=[["31/20","8/5"]],efficiency=["1/2",1],dark=[0,"3/5"])
    base1=dict(deepcopy(base),policy="single")
    chip=request(a,b,12)
    ring=herm("forward",4,[[0,1,1,0,0,0],[1,2,1,0,0,0],[2,3,1,0,0,0],[0,3,0,1,0,0],[0,2,"1/3",0,0,0]])
    reverse=deepcopy(ring)
    reverse["label"]="reverse"
    reverse["edges"][3][3]=-1
    home=request(ring,reverse)
    home["ports"]=[[j,j] for j in range(4)]
    gauged=deepcopy(ring)
    gauged["label"]="rephased"
    for e in gauged["edges"]:
        if 0 in e[:2]:
            e[2],e[3]=str(-Q(e[3])),str(Q(e[2]))
    for d in gauged["diagonal"]:
        d[0]="7/11"
    anti=deepcopy(ring)
    anti["label"]="antiunitary twin"
    for e in anti["edges"]:
        e[2]=str(-Q(e[2]))
    weak=deepcopy(ring)
    weak["label"]="weak defect"
    weak["edges"][0][2]="1001/1000"
    overlap=deepcopy(weak)
    overlap["edges"][0][4]="1/100"
    unresolved=request(ring,weak,80)
    unresolved["windows"]=[["1/10","11"]]
    unresolved["models"][1]=deepcopy(reverse)
    degenerate=request(a,b)
    degenerate["efficiency"]=[0,1]
    return {"contrast":base,"contrast-single":base1,"switch":chip,"return-twin":home,
            "gauge":request(ring,gauged),"antiunitary":request(ring,anti),
            "common-H":request(ring,overlap),"tiny-defect":dict(request(ring,weak,6),efficiency=[1,1],dark=[0,0]),
            "wide-window":unresolved,"detector-off":degenerate}


def fresh(i):
    rng=random.Random(73512026+i)
    n=[4,5,6,8,12,16][i%6]
    edges=[]
    for j in range(n-1):
        edges.append([j,j+1,str(Q(rng.randint(6,15),10)),str(Q(rng.randint(-4,4),10)),"1/100","1/100"])
    for j in range(0,n-2,3):
        edges.append([j,j+2,str(Q(rng.randint(-6,6),10)),str(Q(rng.randint(2,8),10)),"1/100","1/100"])
    diag=[[str(Q(rng.randint(-3,3),8)),"1/80"] for _ in range(n)]
    a=herm("reference",n,edges,diag)
    b=deepcopy(a)
    b["label"]="alternative"
    kind=i%5
    edge=b["edges"][rng.randrange(len(edges))]
    if kind==0:
        edge[2],edge[3]=0,0
    elif kind==1:
        b["diagonal"][rng.randrange(n)][0]="5/2"
    elif kind==2:
        for e in b["edges"]:
            e[3]=str(-Q(e[3]))
    elif kind==3:
        edge[2]=str(Q(edge[2])+Q(1,25))
    else:
        b["edges"].append([0,n-1,"4/5","-2/5","1/75","1/75"])
    q=request(a,b,[8,24,48,96,128][(i//5+i)%5])
    if i%4==1:
        q["efficiency"]=["13/20","9/10"]
        q["dark"]=["1/50","1/5"]
    return q
