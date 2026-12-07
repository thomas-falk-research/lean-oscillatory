# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0

"""Parallel fresh-network tournament. Stable evidence is separate from runtime metadata."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
import json
import multiprocessing
import os
from pathlib import Path
import time

from fixtures import fresh, named, herm, request
from planner import plan, decide
from reference import check
from obstructions import check_obstruction


def large(n):
    edges=[[j,j+1,1,0,"1/200",0] for j in range(n-1)]
    a=herm("intact",n,edges)
    b=herm("defect",n,[e.copy() for e in edges])
    b["edges"][n//2][2]="1/10"
    q=request(a,b,96)
    q["ports"]=[[s,d] for s in range(n//2-3,n//2+4) for d in range(n//2-3,n//2+4)]
    return q


def run(item):
    name,q=item
    start=time.monotonic()
    res=plan(q)
    coarse=plan(q,refined=False)
    ref=check(q,res)
    lower=check_obstruction(q,res)
    if lower and not lower["verified"]:
        raise ArithmeticError((name,"independent obstruction failed",lower))
    if ref and not ref["meets_target"]:
        raise ArithmeticError((name,"independent count rule missed",ref))
    if ref:
        rule=res["design"]
        extremes=[[s for s in rule["shots"]],[0]*len(rule["shots"])]
        if len(rule["shots"])==2:
            extremes=[[rule["shots"][0],0],[0,rule["shots"][1]]]
        if len({decide(res,v) for v in extremes})!=2:
            raise ArithmeticError("constant classifier")
    row=dict(id=name,request=q,report=res,reference=ref,obstruction_reference=lower,coarse_status=coarse["status"])
    return row,dict(id=name,pid=os.getpid(),seconds=round(time.monotonic()-start,6))


def campaign(target,workers):
    jobs=list(named().items())+[(f"fresh-{i:02}",fresh(i)) for i in range(50)]
    jobs.extend((f"stress-{n}",large(n)) for n in (24,48))
    jobs.extend((f"holdout-{i:02}",fresh(1000+i)) for i in range(24))
    jobs.extend((f"locked-{i:02}",fresh(3000+i)) for i in range(32))
    start=time.monotonic()
    with ProcessPoolExecutor(max_workers=workers,mp_context=multiprocessing.get_context("spawn")) as pool:
        results=list(pool.map(run,jobs,chunksize=1))
    rows=[pair[0] for pair in results]
    names={x["id"]:x["report"]["status"] for x in rows}
    required={"contrast":"PLAN","contrast-single":"SINGLE_SETTING_BLIND","switch":"PLAN",
              "return-twin":"INDISTINGUISHABLE","gauge":"INDISTINGUISHABLE","antiunitary":"INDISTINGUISHABLE",
              "common-H":"INDISTINGUISHABLE","tiny-defect":"BUDGET_IMPOSSIBLE","wide-window":"UNRESOLVED",
              "detector-off":"INDISTINGUISHABLE"}
    if any(names[k]!=v for k,v in required.items()) or rows[0]["report"]["design"]["kind"]!="paired":
        raise ArithmeticError(names)
    target.mkdir(parents=True,exist_ok=True)
    (target/"campaign.jsonl").write_text("".join(json.dumps(row,sort_keys=True)+"\n" for row in rows))
    selected=[x for x in rows if x["report"]["status"]=="PLAN"]
    def meets(row,key):
        r=row["report"].get(key)
        return bool(r and Q(r["risk_ticks"],10**12)<=Q(row["request"]["alpha"]))
    def summarize(part):
        return {"statuses":dict(Counter(x["report"]["status"] for x in part)),
                "coarse_statuses":dict(Counter(x["coarse_status"] for x in part)),
                "nominal_qualifies":sum(meets(x,"nominal_baseline") for x in part),
                "first_robust_qualifies":sum(meets(x,"first_setting_baseline") for x in part),
                "any_single_qualifies":sum(meets(x,"best_single") for x in part),
                "paired_selected":sum(x["report"].get("design",{}).get("kind")=="paired" for x in part)}
    summary={"all":summarize(rows),"fresh":summarize([x for x in rows if x["id"].startswith("fresh-")]),
             "holdout":summarize([x for x in rows if x["id"].startswith("holdout-")]),
             "locked":summarize([x for x in rows if x["id"].startswith("locked-")]),
             "independent_rules_confirmed":len(selected),
             "independent_obstructions_confirmed":sum(x["obstruction_reference"] is not None for x in rows),
             "max_independent_rounding_ticks":max(x["reference"]["max_probability_rounding_ticks"] for x in selected)}
    (target/"campaign-summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    timing=dict(workers_requested=workers,workers_observed=len({r[1]["pid"] for r in results}),
                available_cpus=len(os.sched_getaffinity(0)),wall_seconds=round(time.monotonic()-start,4),
                timings=[r[1] for r in results])
    (target/"runtime.json").write_text(json.dumps(timing,indent=2)+"\n")
    print(json.dumps(summary))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("out",type=Path)
    ap.add_argument("--workers",type=int,default=20)
    args=ap.parse_args()
    campaign(args.out,min(args.workers,len(os.sched_getaffinity(0))))
