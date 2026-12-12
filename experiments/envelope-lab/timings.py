# SPDX-License-Identifier: Apache-2.0
"""Paired cold and warm runs. Writes JSON lines to stdout."""
from fractions import Fraction as Q
import json
from pathlib import Path
from os import getloadavg
from platform import python_version,machine
from random import Random
import time
from statistics import median
import sys
import flint
from flint import arb as R,ctx
from fast import clear,Packet,solve,precision
from rivals import Pointwise,Reduced,flush
from recheck import geometric
from record import finite,literal,midpoint
from targets import require

def temp():
    src=Path("/sys/class/thermal/thermal_zone6")
    try:
        if (src/"type").read_text().strip()=="x86_pkg_temp":
            return int((src/"temp").read_text())/1000
    except OSError:
        pass
    return None

def now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime())

def emit(**kv):
    print(json.dumps(kv,sort_keys=True),flush=True)

def bench(label,methods,cmp,rng):
    for state in ("cold","warm"):
        if state=="warm":
            for f in methods.values(): f()
        for trial in range(9):
            keys=list(methods)
            rng.shuffle(keys)
            vals={}
            rows=[]
            for key in keys:
                if state=="cold":
                    clear()
                    flush()
                load=getloadavg()[0]
                before=temp()
                tic=time.perf_counter_ns()
                cpu=time.process_time_ns()
                vals[key]=methods[key]()
                cost=time.process_time_ns()-cpu
                wall=time.perf_counter_ns()-tic
                rows.append(dict(label=label,method=key,state=state,trial=trial,
                                 wall_ns=wall,cpu_ns=cost,start_c=before,end_c=temp(),
                                 load1=load,utc=now()))
            cmp(list(vals.values()))
            for r in rows:emit(**r)
            time.sleep(.045 if (temp() or 0)<92 else .23)

def report(path):
    data=[json.loads(line) for line in Path(path).read_text().splitlines()]
    print(data[0])
    rows=data[1:]
    require(len(rows)==360,"truncated benchmark")
    for group in dict.fromkeys(r['label'] for r in rows):
        for state in ('cold','warm'):
            rr=[r for r in rows if r['label']==group and r['state']==state]
            types=sorted(set(r['method'] for r in rr))
            times={m:sorted((r for r in rr if r["method"]==m),key=lambda r:r["trial"]) for m in types}
            for m,rs in times.items():
                require([w['trial'] for w in rs]==list(range(9)),"trials")
                out=[]
                for name in ['wall_ns','cpu_ns']:
                    arr=[r[name]/1e6 for r in rs]
                    quot=[r[name]/v[name] for r,v in zip(rs,times["new"])]
                    out.append("%.4f [%.4f,%.4f] ratio %.3f wins %d/9"%(median(arr),min(arr),max(arr),
                                             median(quot),sum(x>1 for x in quot)))
                print(group,state,m,"wall",out[0],"cpu",out[1])
    for key in ['load1','start_c','end_c']:
        vals=[r[key] for r in rows if r[key] is not None]
        if vals:print(key,min(vals),median(vals),max(vals))

def run():
    rng=Random(661827)
    emit(utc=now(),python=python_version(),arch=machine(),flint=flint.__version__,
         lib=flint.__FLINT_VERSION__,threads=ctx.threads)
    def compare(rows):
        for k in ["scaled_peak","scaled_grid","scaled_miss"]:
            vals=[R(o[k]) for o in rows]
            require(all(v.is_finite() and v.rad()<R("3e-8") and v.overlaps(w)
                        for v in vals for w in vals),"peak mismatch")
        require(len(set(o["grid_witness"] for o in rows))==1,"grid")
    for t in (4096,10**6,10**12,10**18):
        methods={k:(lambda f=f:solve(t,4,Q("1e-8"),f)) for k,f in
                 [("new",Packet),("previous",Pointwise),("reduced",Reduced)]}
        bench(str(t),methods,compare,rng)
    def compare_records(rows):
        require(all(v.overlaps(w) and v.is_finite() and v.rad()*4096<R("1e-11")
                    for v in rows for w in rows),"record mismatch")
    for m in (8167,12288):
        x=Q("4083.5")
        methods={k:(lambda f=f:f(4096,m,x)) for k,f in
                 [("new",lambda *a:finite(*a)[0]),("direct",literal),
                  ("paired",midpoint),("geometric",geometric)]}
        bench("M"+str(m),methods,compare_records,rng)

if __name__=="__main__":
    if len(sys.argv)>1:report(sys.argv[1])
    else:
        with precision(): run()

