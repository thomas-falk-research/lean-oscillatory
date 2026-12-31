# SPDX-License-Identifier: Apache-2.0
"""Independent cross-check of both watcher logs, time series and kept output for SPARSE.
Run with the evidence directory, which contains the two watcher logs and outer.pid.
"""
import datetime, json, hashlib, pathlib, re, sys
from collections import Counter

out=pathlib.Path(sys.argv[1])
def check(ok, what):
    if not ok:
        raise ValueError(what)
def utc(s):
    return datetime.datetime.strptime(s,"%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc).timestamp()

after=json.loads((out/"meta-after.json").read_text())
start,end=after["start_epoch"],after["end_epoch"]
pid=dict(l.split()[:2] for l in (out/"pids").read_text().splitlines())
for choice,owner in [('host-watch.log',(out/'outer.pid').read_text().strip()),('watch.log',pid['make'])]:
    *raw,last=(out/choice).read_text().splitlines()
    check(last[21:] == f"process {owner} has ended", "end pid")
    check(int(end)<=utc(last[:20])<=end+300,"end time")
    stamps=[]
    sizes=[]
    for line in raw:
        m=re.fullmatch(r"(\S+) 0 foreign Lean process\(es\); free (\d+) bytes \((\d+\.\d+) GB\)",line)
        check(m, "nonzero count or bad sample")
        stamps.append(utc(m[1]))
        size=int(m[2])
        check(f"{size/2**30:.2f}"==m[3] and size>=3*2**30,"disk")
        sizes.append(size)
    gaps=[b-a for a,b in zip(stamps,stamps[1:])]
    check(len(stamps)>250 and stamps[-1]-stamps[0]>=3000 and stamps[3]>start+120,"plant preconditions")
    check(abs(stamps[0]-start)<6 and abs(end-stamps[-1])<76 and min(gaps)>0 and max(gaps)<=75,"coverage")
    print(choice,len(raw),"zero-foreign samples, minimum free bytes",min(sizes),"largest gap",int(max(gaps)))
T=[l.split(b'\t',1) for l in (out/"ts.log").read_bytes().splitlines(keepends=True)]
check(b''.join(l[1] for l in T)==(out/"raw.log").read_bytes(),"raw output vs timestamped")
times=[float(t[0]) for t in T]
check(times==sorted(times) and any(a<b for a,b in zip(times[len(T)//2:],times[len(T)//2+1:])),"times")
samples=(out/"samples.tsv").read_text().splitlines()[1:]
stamps=[utc(line.split()[0]) for line in samples]
check(stamps[0]<=start+1 and abs(end-stamps[-1])<45,"sampler coverage")
gaps=[b-a for a,b in zip(stamps,stamps[1:])]
check(min(gaps)>0 and max(gaps)<46,"sampler gap")
print(len(samples),"resource samples, largest gap",int(max(gaps)))
print(len(T),"timestamped lines reconstruct raw log exactly",hashlib.sha256((out/'raw.log').read_bytes()).hexdigest())
for filename in ("watch.log","host-watch.log","raw.log","ts.log","samples.tsv"):
    print(hashlib.sha256((out/filename).read_bytes()).hexdigest(),filename)
print("WATCHERS AND TRANSCRIPT OK")
