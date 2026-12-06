#!/bin/bash
# Dry run of the final run.py version 2 on throwaway repositories with stand-in verify-all targets (no Lean build):
#   good: echo, sleep 70, RESULT PASS                       -> exit 0, tree_after = tree, worktree_after 0 mismatches, tree on disk = tree
#   mod:  appends to the tracked file lean-toolchain         -> status dirty after, worktree_after 1 mismatch, tree on disk differs
#   hide: the same, then git update-index --assume-unchanged -> status clean after, worktree_after still 1 mismatch and a differing tree on disk
#   dirty, env, reg: the three refusals (exit 2), on the good repository
D=/tmp/claude-0/s/635999928894/scratchpad/method2/dry3
LB=$(ls -d ~/lean/lean-*-linux)/bin
export PATH=$LB:$PATH
{
echo "# Dry run of run.py version 2 (SHA-256 $(sha256sum $D/reg/run.py | cut -c1-64)), start $(date -u +%FT%TZ)"
for c in good mod hide dirty env reg; do
  case $c in good|mod|hide) R=$D/repo-$c ;; *) R=$D/repo-good ;; esac
  H=$(git -C $R rev-parse HEAD); T=$(git -C $R rev-parse HEAD^{tree})
  echo "## case $c (repository HEAD $H, tree $T)"
  case $c in
    good|mod|hide) python3 -I $D/reg/run.py $R $D/out-$c $H $LB $D/reg 2> $D/err-$c; e=$? ;;
    dirty) touch $R/untracked.txt; python3 -I $D/reg/run.py $R $D/out-$c $H $LB $D/reg 2> $D/err-$c; e=$?; rm -f $R/untracked.txt ;;
    env)   OSCINT_REPLAY_JOBS=2 python3 -I $D/reg/run.py $R $D/out-$c $H $LB $D/reg 2> $D/err-$c; e=$? ;;
    reg)   printf 'y\n' >> $D/reg/x.txt; python3 -I $D/reg/run.py $R $D/out-$c $H $LB $D/reg 2> $D/err-$c; e=$?; printf 'x\n' > $D/reg/x.txt ;;
  esac
  echo "exit status: $e"; echo "stderr:"; cat $D/err-$c
  case $c in good|mod|hide)
    python3 -I -c "
import json,sys
m=json.load(open(sys.argv[1]))
print('head_after', m['head_after'], 'EQUAL' if m['head_after']==sys.argv[2] else 'DIFFERENT')
print('tree_after', m['tree_after'], 'EQUAL' if m['tree_after']==sys.argv[3] else 'DIFFERENT')
print('status_porcelain_after', repr(m['status_porcelain_after']))
print('worktree_after', json.dumps(m['worktree_after']))
print('worktree_after.tree_on_disk', 'EQUAL to the tree' if m['worktree_after'].get('tree_on_disk')==sys.argv[3] else 'DIFFERENT from the tree')
print('raw.log', open(sys.argv[4]).read().splitlines())" $D/out-$c/meta-after.json $H $T $D/out-$c/raw.log ;;
  esac
done
echo "## out-good/meta-after.json"; cat $D/out-good/meta-after.json; echo
echo "# end $(date -u +%FT%TZ)"
} > $D/dry-run-v2-final.txt 2>&1
