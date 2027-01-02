#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>
# SPDX-License-Identifier: Apache-2.0
# Host-specific launch record. Run from the root of the pinned checkout.
set -euo pipefail
export D=/workspace/private/pr41-audit/local F=/workspace/private/orders25/repeat
export PATH="$D/lean-4.35.0-linux/bin:$D/rust-tools/bin:/usr/local/bin:/usr/bin:/bin"
export REG="$F/reg" OUT="$F/run" REV=7de80f906bb6618b544da1904031d7ee89883cf0
export CARGO_HOME="$D/rust-home" XDG_CACHE_HOME="$D/cache" MATHLIB_CACHE_DIR="$D/mathlib-cache" LEAN_NUM_THREADS=3
export GIT_OPTIONAL_LOCKS=0 LC_ALL=C.UTF-8 TZ=UTC
unset COMPARATOR_BWRAP OSCINT_REPLAY_JOBS LAKE ONLY JOBS MAKEFLAGS MFLAGS MAKELEVEL MAKEFILES GNUMAKEFLAGS
test "$(git rev-parse HEAD)" = "$REV"
test "$(git rev-parse HEAD^{tree})" = "ae9dce616d12dfb9b9a95f0a5a7450bc415391f7"
test -z "$(git status --porcelain)"
test "$(git rev-parse --is-shallow-repository)" = false
test "$(readlink -f .lake/packages)" = "$D/checkout/.lake/packages"
git show -s --format='%H %T %P'
python3 -I tools/replay_preflight.py check .
python3 -IB - <<'PY'
import sys,pathlib,hashlib,subprocess,json
sys.path.insert(0,'tools')
import replay_preflight as p
assert not [(pid,name) for pid,(_,name) in p.read_procs().items() if name in p.FAMILY]
for pkg in json.loads(pathlib.Path('lake-manifest.json').read_text())['packages']:
    g=['git','-C','.lake/packages/'+pkg['name']]
    assert subprocess.check_output(g+['rev-parse','HEAD']).decode().strip()==pkg['rev']
    assert not subprocess.check_output(g+['status','--porcelain','--untracked-files=no'])
print('Pinned dependencies verified, no Lean family process at preflight')
PY
guarded=(bwrap --ro-bind / / --tmpfs /run --dir /run/user --tmpfs /tmp --dev /dev --proc /proc
  --bind "$PWD/build" "$PWD/build" --bind "$PWD/.lake" "$PWD/.lake"
  --bind "$D/checkout/.lake/packages" "$D/checkout/.lake/packages"
  --bind "$PWD/tools/target" "$PWD/tools/target" --bind "$CARGO_HOME" "$CARGO_HOME"
  --bind "$OUT" "$OUT" --unshare-all --die-with-parent --new-session --)

test -z "$(ls -A "$OUT")"
test ! -e "$F/host-watch.log"
python3 -IB "$REG/verify_reg.py" "$REG" "$PWD/stamps/roots" reference.log
date -u
setsid nohup "${guarded[@]}" python3 -IB "$REG/run.py" "$PWD" "$OUT" "$REV" "$D/lean-4.35.0-linux/bin" "$REG" >"$F/runner.out" 2>&1 </dev/null &
pid=$!
echo "$pid" > "$F/outer.pid"
python3 -I tools/replay_preflight.py watch "$pid" "$F/host-watch.log" &
mon=$!
rc=0
wait "$pid" || rc=$?
wait "$mon"
date -u
git show -s --format='%H %T %P'
test -z "$(git status --porcelain)"
test "$rc" = 0
cat "$OUT/meta-after.json"
python3 -IB - "$OUT/meta-after.json" <<'PY'
import json,sys
a=json.load(open(sys.argv[1]))
assert a["exit_status"]==0 and a["watcher_exit"]==0
PY
test "$(tail -1 "$OUT/raw.log")" = 'RESULT PASS'
echo finished
