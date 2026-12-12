# SPDX-License-Identifier: Apache-2.0
"""Retrospective comparison against the fastest alternative within each trial."""
from collections import defaultdict
import json
from pathlib import Path
from statistics import median
import sys

def summary(path):
    groups=defaultdict(dict)
    for line in Path(path).read_text().splitlines()[1:]:
        r=json.loads(line)
        g=groups[(r['state'],r['label'],r['trial'])]
        if r['method'] in g:raise ArithmeticError("duplicate")
        g[r['method']]=r
    if len(groups)!=108:raise ArithmeticError("block count")
    table=defaultdict(list)
    for (state,label,n),g in groups.items():
        others=[v for k,v in g.items() if k!='new']
        if len(others)!=(3 if label.startswith("M") else 2):raise ArithmeticError("comparison")
        for clock in ('wall_ns','cpu_ns'):
            t=g['new'][clock]
            table[(state,label,clock)].append((t/1e6,min(v[clock] for v in others)/t))
    for k,data in table.items():
        if len(data)!=9:raise ArithmeticError("missing trial")
        t,u=zip(*data)
        print(*k,"%.4f ms  ratio %.3f [%.3f, %.3f]  faster %d/9"%(median(t),median(u),min(u),max(u),sum(r>1 for r in u)))

if __name__=="__main__":
    for p in sys.argv[1:] or ["results/timing.jsonl","results/timing2.jsonl"]:
        print(p)
        summary(p)
