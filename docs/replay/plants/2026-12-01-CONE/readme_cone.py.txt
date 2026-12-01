#!/usr/bin/env python3
"""Write plants/README.md from the plant table (plants_list.py) and the verdicts in plants/SUMMARY.txt.

The outcome column is read from SUMMARY.txt (the generator log), never typed. Usage: readme_cone.py ROOT HEADER_FILE
[TAIL_FILE] (HEADER_FILE: the provenance paragraphs, written by hand from the session's recorded values; the marker
@@TALLY@@ is replaced by the counts).
"""
import collections
import os
import re
import sys

ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(ROOT, 'gen'))
from plants_list import PLANTS  # noqa: E402

summary = open(os.path.join(ROOT, 'plants/SUMMARY.txt')).read()
LABEL = {'ConeWeightedStatement': 'CONE-W', 'ConeTailStatement': 'CONE-T', 'ConeAmplitudeStatement': 'CONE-A',
         'ConeExpStatement': 'CONE-X', 'HopTailStatement': 'CONE-E'}
rows, counts = [], collections.Counter()
for pid, stmt, muts, note, kind, why, wit in PLANTS:
    m = re.search(r'^  ' + re.escape(pid) + r' \[.*?\] \([^)]*\): (.*)$', summary, re.M)
    assert m, pid
    v = m.group(1)
    if v.startswith('DETECTED'):
        out = 'DETECTED'
    elif v.startswith('TRUE WEAKENING'):
        out = 'TRUE WEAKENING'
    elif v.startswith('NOT DETECTABLE: EQUIVALENT'):
        out = 'NOT DETECTABLE (equivalent)'
    elif v.startswith('NOT DETECTED: a STRENGTHENING'):
        out = 'NOT DETECTED (strengthening)'
    else:
        out = 'NOT DETECTED'
    counts[out] += 1
    esc = lambda x: x.replace('|', '\\|')
    rows.append(f'| {pid} | {LABEL[stmt]} | {esc(note)} | {out} | {esc(why)} |')

head = open(sys.argv[2]).read().rstrip('\n')
tally = ', '.join(f'{n} {k}' for k, n in sorted(counts.items(), key=lambda kv: -kv[1]))
text = head.replace('@@TALLY@@', f'{len(PLANTS)} plants: {tally}.')
text += '\n\n| plant | statement | mutation | outcome | evidence |\n|---|---|---|---|---|\n' + '\n'.join(rows) + '\n'
tail_path = sys.argv[3] if len(sys.argv) > 3 else None
if tail_path:
    text += '\n' + open(tail_path).read()
open(os.path.join(ROOT, 'plants/README.md'), 'w').write(text)
print(tally)
