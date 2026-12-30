# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Small exhaustive tail oracle, calibration crossovers and request/reply integrity checks."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
import json
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from decision import paired, single, tails, threshold, RISK_SCALE
from fixtures import named, fresh
from models import D, parse, read_request
from planner import plan, decide
from verify import verify


def ensure(condition, message):
    if not condition:
        raise AssertionError(message)


def exhaustive():
    checks=0
    ticks=[0,1,D//4,D//2,3*D//4,D-1,D]
    for n in range(1,13):
        direct={}
        for v in ticks:
            masses=[comb(n,i)*v**i*(D-v)**(n-i) for i in range(n+1)]
            direct[v]=[sum(masses[k:]) for k in range(n+2)]
            ensure(list(tails(n,v))==direct[v], "tail recurrence")
        for lo,hi in product(ticks,ticks):
            if lo>=hi:
                continue
            k,fp,fn=threshold(n,lo,hi)
            den=D**n
            optimum=min(max(direct[lo][j],den-direct[hi][j]) for j in range(n+2))
            ensure(max(direct[lo][k],den-direct[hi][k])==optimum, "threshold optimum")
            ensure((fp,fn)==tuple((p*RISK_SCALE+den-1)//den for p in (direct[lo][k],den-direct[hi][k])), "risk rounding")
            checks+=1
    return checks


def rejects(name,fn,bad):
    try:
        fn()
    except ValueError:
        bad.append(name)
        return
    raise AssertionError("accepted altered input "+name)


def controls():
    q=named()["contrast"]
    report=plan(q)
    ensure(decide(report,[0,0])=="A" and decide(report,[0,1])=="B", "tie and neighbor decisions")
    ensure(verify(q,report)["status"]=="REPLAY_MATCH", "paired plan replay")
    bad=[]
    for name,field,value in [("shortened budget","launches",239),("swapped model order","models",q["models"][::-1]),
                            ("changed time","windows",[["7/5","8/5"]]),("changed dark upper","dark",[0,"1/2"])]:
        rejects(name,lambda: verify(dict(q,**{field:value}),report),bad)
    for field,value in [("threshold",1),("risk_ticks",0),("shots",[120,119]),("actions",[1,0]),("high_model",1)]:
        altered=deepcopy(report)
        altered["design"][field]=value
        rejects("changed "+field,lambda:verify(q,altered),bad)
    for counts in ([0],[121,0],[-1,0],[True,2]):
        rejects("counts "+str(counts),lambda:decide(report,counts),bad)
    for key,value in [("launches",0),("alpha","1/2"),("efficiency",[0,2]),("windows",[[2,1]]),
                      ("ports",[[0,2],[0,2]]),("alpha",0.05)]:
        rejects("invalid "+key+" "+str(value),lambda:parse(dict(q,**{key:value})),bad)
    m=deepcopy(q)
    m["models"][0]["edges"][0][4]=-1
    rejects("negative coupling tolerance",lambda:parse(m),bad)
    m["models"][0]["edges"]=[[2,0,1,0,0,0]]
    rejects("lower triangular input",lambda:parse(m),bad)
    with TemporaryDirectory() as t:
        f=Path(t)/"duplicate.json"
        f.write_text('{"launches":10,"launches":11}')
        rejects("duplicate JSON key",lambda:read_request(f),bad)
    one=fresh(2)
    ensure(plan(one,1,audit=True)==plan(one,20,audit=True), "worker count changed the menu")
    collision=plan(dict(q,windows=[[0,0]]))
    ensure(collision["witness"]["kind"]=="zero_time", "zero time witness")
    return bad


def sweep():
    req=named()["contrast"]
    rows=[]
    for upper in ("0","1/5","2/5","3/5","4/5","99/100"):
        q=dict(req,dark=[0,upper])
        menu=plan(q,audit=True)["menu"]
        eta=tuple(map(Q,q["efficiency"]))
        dark=tuple(map(Q,q["dark"]))
        first={"single":None,"paired":None}
        hits={"single":0,"paired":0}
        for n in range(1,257):
            for k,r in (("single",single(menu,n)),("paired",paired(menu,n,eta,dark))):
                if r and r["risk_ticks"]<=RISK_SCALE//20:
                    hits[k]+=1
                    if first[k] is None:
                        first[k]=n
        rows.append(dict(dark_upper=upper,first_qualifying_budget=first,qualifying_budget_count=hits))
    return rows


def stop_early():
    q=dict(named()["contrast"],dark=[0,"1/5"],policy="single",launches=33)
    r=plan(q,audit=True)
    fixed=single(r["menu"],33)
    rule=r["design"]
    ensure(fixed["risk_ticks"]>5*10**10 and rule["shots"]==[32], "early stopping")
    ensure(verify(q,r)["status"]=="REPLAY_MATCH", "short plan replay")
    return dict(request_budget=33,full_budget_risk_ticks=fixed["risk_ticks"],
                selected_launches=32,selected_risk_ticks=rule["risk_ticks"])


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("out",type=Path)
    args=ap.parse_args()
    data=dict(exact_threshold_problems=exhaustive(),rejected=controls(),sweep=sweep(),early_stop=stop_early(),
              parallel_menu_replay=True,zero_time_witness=True,tie_and_neighbor_decisions=True)
    args.out.write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(data))
