# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Choose a robust finite-network detector experiment from a supplied menu."""
import argparse
import json
import multiprocessing
import os
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from pathlib import Path

from flint import ctx
from decision import RISK_SCALE, single, single_rule, pair_rule, single_options, pair_options, under_budget, obstacles
from models import D, collision, fingerprint, parse, read_request, require
from propagation import sensor, window_job


def plan(request,workers=1,audit=False,refined=True):
    ctx.prec=160
    ctx.threads=1
    require(type(workers) is int and workers>=1,"workers must be positive")
    models,ports,windows,eta,dark,n,alpha=parse(request)
    output=dict(schema="oscint-placement-result/1",request_sha256=fingerprint(request),
                model_labels=[m.label for m in models],unit=request["unit"],risk_scale=RISK_SCALE,
                probability_scale=D,budget=n,alpha=str(alpha),candidate_settings=len(ports)*len(windows),
                enclosure="local-four-panel" if refined else "global-one-panel")
    witness=collision(*models,ports,windows,eta,dark)
    if witness:
        output.update(status="INDISTINGUISHABLE",witness=witness,minimax_error_lower="1/2")
        return output
    jobs=[(models,w,ports,refined) for w in windows]
    if workers>1 and len(jobs)>1:
        with ProcessPoolExecutor(max_workers=min(workers,len(jobs),len(os.sched_getaffinity(0))),
                                 mp_context=multiprocessing.get_context("spawn")) as pool:
            blocks=list(pool.map(window_job,jobs))
    else:
        blocks=list(map(window_job,jobs))
    rows=[]
    ep=(sum(eta)/2,)*2
    dp=(sum(dark)/2,)*2
    for w,pair in zip(windows,blocks,strict=True):
        for j,(s,d) in enumerate(ports):
            full=[by_model[j][0] for by_model in pair]
            mid=[by_model[j][1] for by_model in pair]
            rows.append(dict(source=s,detector=d,window=list(map(str,w)),
                             physical=full,center_physical=mid,
                             click=[sensor(iv,eta,dark) for iv in full],
                             point=[sensor(iv,ep,dp) for iv in mid]))
    one=under_budget(single_options(rows),single_rule,n,alpha,1)
    two=(under_budget(pair_options(rows,eta,dark),pair_rule,n,alpha,2)
         if request["policy"]=="single_or_pair" else None)
    alternatives=[p for p in (one,two) if p]
    best=min(alternatives,key=lambda p:p["risk_ticks"]) if alternatives else None
    barrier=obstacles(rows,eta,dark,n,alpha)
    def describe(rule):
        if rule is None:
            return None
        return dict(rule,settings=[rows[i] for i in rule["actions"]])
    output.update(best_single=describe(one),best_paired=describe(two),obstacles=barrier,
                  nominal_baseline=describe(single(rows,n,True)),
                  first_setting_baseline=describe(single(rows[:1],n)))
    if best and Q(best["risk_ticks"],RISK_SCALE)<=alpha:
        if barrier["budget_impossible"]:
            raise ArithmeticError("contradictory upper/lower decision bounds")
        output.update(status="PLAN",design=describe(best))
    elif barrier["budget_impossible"]:
        output.update(status="BUDGET_IMPOSSIBLE")
    elif request["policy"]=="single" and barrier["single_setting_collisions"]==len(rows):
        output.update(status="SINGLE_SETTING_BLIND")
    else:
        output.update(status="UNRESOLVED")
    if audit:
        output["menu"]=rows
    return output


def decide(result,counts):
    require(result["status"]=="PLAN","no qualifying experiment")
    p=result["design"]
    require(type(counts) is list and len(counts)==len(p["shots"]) and
            all(type(c) is int and 0<=c<=n for c,n in zip(counts,p["shots"])), "invalid launch counts")
    stat=counts[0] if len(counts)==1 else counts[0]-counts[1]
    idx=p["high_model"] if stat>=p["threshold"] else 1-p["high_model"]
    return result["model_labels"][idx]


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request",type=Path)
    parser.add_argument("--workers",type=int,default=1)
    parser.add_argument("--audit",action="store_true",help="include all eligible settings and enclosures")
    parser.add_argument("--coarse",action="store_true",help="use the whole-window operator-norm baseline")
    parser.add_argument("--counts",nargs="+",type=int,help="observed clicks in returned setting order")
    args=parser.parse_args()
    try:
        answer=plan(read_request(args.request),args.workers,args.audit,not args.coarse)
        if args.counts is not None:
            answer["observed_label"]=decide(answer,args.counts)
        print(json.dumps(answer,indent=2))
    except (ValueError,ZeroDivisionError,TypeError) as err:
        parser.exit(2,f"placement: {err}\n")
