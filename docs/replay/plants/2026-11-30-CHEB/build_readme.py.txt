"""Build plants/README.md from SUMMARY.txt, the plant table and the evidence strings. Usage: build_readme.py ROOT
HEADER_FILE (the provenance paragraph, written by hand after the run)."""
import os, re, sys
ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(ROOT, 'gen'))
from plants_list import PLANTS
from evidence import EVIDENCE
summ = open(os.path.join(ROOT, 'plants/SUMMARY.txt')).read()
header = open(sys.argv[2]).read().rstrip('\n')
LABEL = {'C': 'CHEB-C', 'P': 'CHEB-P', 'N': 'CHEB-N', 'E': 'CHEB-E', 'R': 'CHEB-R', 'X': 'CHEB-X', 'M': 'CHEB-M'}
SHORT = [('DETECTED (witness', 'DETECTED'), ('TRUE WEAKENING', 'TRUE WEAKENING'), ('EQUIVALENT (compiled', 'EQUIVALENT'),
         ('NOT DETECTED: equivalent relative', 'NOT DETECTED (equivalent relative to CHEB-C)'),
         ('NOT DETECTED (no witness)', 'NOT DETECTED'), ('NOT DETECTED (witness did not compile)', 'NOT DETECTED (tool)')]
verd = {}
for m in re.finditer(r'^  (\S+) (CHEB-\w) \[.*?\]: (.*)$', summ, re.M):
    v = m.group(3)
    short = next(sv for k, sv in SHORT if v.startswith(k))
    verd[(m.group(1), m.group(2))] = short
first_of = {}
rows, counts, stmt_counts = [], {}, {}
for pid, first, mut, note, kinds, why, wit in PLANTS:
    tags = [t for t in 'CPNERXM' if t in kinds]
    vs = [verd[(pid, LABEL[t])] for t in tags]
    outcome = '; '.join(f'{LABEL[t][5:]}: {v}' for t, v in zip(tags, vs)) if len(tags) > 1 else vs[0]
    where = first if first.endswith('Statement') else f'`{first}` (def)'
    stm = ', '.join(LABEL[t] for t in tags)
    rows.append(f'| {pid} | {stm} | {where.replace("Statement", "") if first.endswith("Statement") else where} | '
                f'{note.replace("|", chr(92) + "|")} | {outcome} | {EVIDENCE[pid]} |')
    # plant-level verdict: DETECTED if detected in at least one statement copy, else the common verdict
    if any(v == 'DETECTED' for v in vs):
        pv = 'DETECTED'
    else:
        pv = vs[0] if len(set(vs)) == 1 else ' / '.join(sorted(set(vs)))
    counts[pv] = counts.get(pv, 0) + 1
    for t, v in zip(tags, vs):
        stmt_counts[v] = stmt_counts.get(v, 0) + 1
n_copies = sum(stmt_counts.values())
out = [header, '', '## Outcome', '',
       f'{len(PLANTS)} plants ({sum(1 for p in PLANTS if not p[1].endswith("Statement"))} in definitions, '
       f'{sum(1 for p in PLANTS if p[1].endswith("Statement"))} in statements); {n_copies} planted statement copies.',
       '', 'By plant (a definition plant counts as DETECTED when at least one of its planted statement copies is '
       'refuted): ' + ', '.join(f'{v} {c}' for v, c in sorted(counts.items(), key=lambda kv: -kv[1])) + '.',
       '', 'By planted statement copy: ' + ', '.join(f'{v} {c}' for v, c in sorted(stmt_counts.items(),
                                                                               key=lambda kv: -kv[1])) + '.', '',
       '| plant | statements | planted constant | mutation | outcome | evidence |', '|---|---|---|---|---|---|']
out += rows
out.append('')
open(os.path.join(ROOT, 'plants/README.body.md'), 'w').write('\n'.join(out) + '\n')
print('\n'.join(out[:12]))
