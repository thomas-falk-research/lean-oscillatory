# SPDX-License-Identifier: Apache-2.0
from pathlib import Path as P
from hashlib import sha256 as sh
import sys,re,json
root=P('.')
ch=P('build/challenge')
keys = {i.name for i in root.glob('comparator*.json')}
names = {i.name.split('comparator-')[-1][:-5]+'.ndjson' for i in root.glob('comparator*.json')}
if 'comparator.ndjson' in names: names.remove('comparator.ndjson'); names.add('challenge.ndjson')
assert len(keys)==40
print(len(keys),"configurations",flush=True)
pins=dict(i.split() for i in P('stamps/pins.txt').read_text().splitlines() if i and not i.startswith('#'))
new = ['OscInt.Statements.Order'+n+'Statement' for n in ('Index','Sum','Pair','Period')] + ['challenge:comparator-ORD.json']
assert len(pins) in (180,185),len(pins)
if len(pins)==180:
 assert all(k not in pins for k in new) and len(sys.argv)==4
 for k in new: pins[k]=sys.argv[3]
assert len(pins)==185
if 'ch' in sys.argv:
 files = {i.name for i in ch.glob('*.ndjson')}
 assert files==names,files^names
 for fn in sorted(names):
  h=sh((ch/fn).read_bytes()).hexdigest()
  k="challenge:comparator-"+fn.replace(".ndjson",".json")
  if fn=='challenge.ndjson': k='challenge:comparator.json'
  assert k in pins,k
  assert f"challenge-export {h}  {fn}" in (P(pins[k])/'manifest.txt').read_text().splitlines(), k
  print(fn,h)
if 'co' in sys.argv:
 d=P('build/commit')
 table={name:h for h,name in [ln.split() for ln in (d/'commitments.txt').read_text().splitlines()]}
 assert len(table)==145 and set(table)==set((d/'statements.txt').read_text().splitlines())
 for name,h in table.items():
  env=(d/(name+'.env.txt')).read_bytes()
  assert env==(d/(name+'.export.txt')).read_bytes() and sh(env).hexdigest()==h,name
  assert name in pins,name
  assert f'commitment {h}  {name}' in (P(pins[name])/'manifest.txt').read_text().splitlines(),name
 print('145 environment and export pairs identical, 145 matching digests.')
print('ok')
