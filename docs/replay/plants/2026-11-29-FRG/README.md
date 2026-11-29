# Batch FRG: planted controls of the sanity layer (docs/lessons.md, rules 8 and 9)

Written by the FRG sanity agent on 2026-11-29. Generator run 2026-11-29T01:54:19Z to 2026-11-29T01:57:20Z UTC, exit code
0. It ran against the draft statement text, which was not changed:

- `OscInt/Statements/FiniteRange.lean`, SHA-256 8f044e194f754390582755bd4daa0d84577a49f159d7be0872edf89d21156067. This
  is identical to the copy `stmt/FiniteRange.lean` from which the generator reads the statement text. The module itself
  is the repository's built `.olean`, built 01:07Z, after the source's last change at 01:00:35Z. The repository HEAD is
  not recorded, because the brief forbids every git command.
- Sanity layer `src/OscInt/Front/FiniteRangeSanity.lean` (module `OscInt.Front.FiniteRangeSanity`, namespace
  `OscInt.API.FiniteRangeSanity`, 62 theorems and 8 definitions), SHA-256
  47f0f327d5a7498883664877e9b5f8c57e97fcc841855408220a3d5389913417. Guard on a scratch copy: `sanity-guard.out`
  (0 violations). `#print axioms` of all 62 theorems: `sanity-axioms.out`. All 62 use only a subset of propext,
  Classical.choice and Quot.sound.
- Generator `plants_frg.py.txt` (= `gen/plants_frg.py`), SHA-256 fb89c098fc76da9f1661ff8f42f541914944940d5ba846a3779fecd17f436ae3.
- Data taken from the repository's built modules: `OscInt.Front.LatticeGroupSanity` (`delta0`, `delta0_apply`,
  `latticeUnit_ne_zero`), `OscInt.Front.HypercubicSanity` (`hypercubeBox_volume`), the proved LS-E
  `OscInt.API.latticeSchrodingerExists` (`OscInt.Front.LatticeGroupFinal`), and `triPhase`
  (`OscInt.Statements.TriangularAniso`).
- Mathlib names used, each `#check`ed at the pin: `mathlib-checks.lean.txt` and `mathlib-checks.out`. The one name
  not found, `Real.cos_lt_one`, is not used. `Real.cos_one_le` is `cos 1 ≤ 5/9` at the pin, which is too weak for
  `|e^i − 1| > 1/2`. The witnesses use `Real.sin_gt_sub_cube` instead (`sin 1 > 5/6`, through the imaginary part).

Harness (as batch A5U): `.lake/build/lib/lean/OscInt` is mirrored into `lib/`, with symlinked files and real
directories, and placed first on `LEAN_PATH` before the repository's `lake env` path. The sanity module is compiled
with `--root=src -o lib/OscInt/Front/FiniteRangeSanity.olean`. Every compile ran through `lean.sh` =
`bin/leanrun nice -n 10 lake env bash -c 'LEAN_PATH=<scratch>/lib:$LEAN_PATH exec lean -DautoImplicit=false …'` from
`/home/user/lean-oscillatory` (Lean 4.35.0, Mathlib 56a005855ea1). This agent ran one Lean process at a time.
`leanrun` serialises its jobs with other agents' Lean jobs. Nothing in the repository was written.

Method (as batch A5U):
- `ok-`: an unplanted copy `P_<statement>` (plus `P_IsHermitianHopping` for H-a and `P_hopKernel` for K-c),
  followed by renamed copies of every sanity declaration whose text names a copied constant or an earlier copied
  declaration. It must compile.
- `plant-`: the same files with ONE textual mutation. Whether the copied scripts reject it is recorded, but a
  rejection there is never counted as a detection.
- `witness-`: the planted copy plus compiled theorems, each with `#print axioms`. The generator checks that every one
  depends only on propext, Classical.choice and Quot.sound.

Witness kinds:

| kind | compiled evidence | outcome |
|---|---|---|
| `not` | ¬ planted, from unconditional data | DETECTED |
| `weak` | draft → planted | TRUE WEAKENING |
| `rel` | draft FRG-E ∧ FRG-K ∧ FRG-T → ¬ planted | DETECTED relative to unproved drafts only |
| `none` | no witness | NOT DETECTED |

The `not` witnesses build their solutions explicitly:
- `t ↦ exp(i h(0) t) • f` at one site (`d = 0`, `S = {0}`, `w_expSolution`, any `h`, including the non-Hermitian
  `h(0) = −i`).
- The constant curve for a zero hopping (`const_solution`, in the sanity layer).

These refute false planted copies. They are not part of a proof of any FRG statement. No file proves, or uses a proof
of, FRG-E, FRG-N, FRG-T or FRG-K.

## Outcome

13 plants:
- 9 DETECTED unconditionally: N-a, H-a, T-a, T-b, T-c, T-d, K-a, K-c, E-a.
- 1 DETECTED only relative to the drafts: K-d.
- 2 TRUE WEAKENINGS: N-b, E-b.
- 1 NOT DETECTED: K-b. This plant is believed to be a true strengthening.

All 13 unplanted copies compile. The copied scripts reject all 13 planted copies, which is script-only evidence and
is not counted.

| plant | mutation | outcome | evidence |
|---|---|---|---|
| N-a | FRG-N: `IsHermitianHopping` dropped | DETECTED | `d = 0`, `h(0) = −i`: `u(t) = e^t δ₀` is a solution, `‖u(1)‖ = e ≠ 1` |
| N-b | FRG-N: `‖u t‖ = ‖f‖` ↦ `≤` | TRUE WEAKENING | draft → plant |
| H-a | `IsHermitianHopping`: `h(−z) = conj h(z)` ↦ `h(−z) = h(z)` (with FRG-N) | DETECTED | `h(0) = −i` is even, `‖u(1)‖ = e` |
| T-a | FRG-T: `M` ↦ `M/2` | DETECTED | `d = 0`, `h(0) = 1`, `u = e^{it} δ₀`, `N = 0`, `t = 1`: `\|e^i − 1\| ≥ sin 1 > 5/6 > 1/2` |
| T-b | FRG-T: `IsHermitianHopping` dropped | DETECTED | `h(0) = −i`, `u = e^t δ₀`: `e − 1 > 1` |
| T-c | FRG-T: `(N+1)!` ↦ `(N+2)!` | DETECTED | as T-a: the plant claims `\|e^i − 1\| ≤ 1/2` |
| T-d | FRG-T: `\|t\|` ↦ `t` | DETECTED | `t = −1`: the plant claims `\|e^{−i} − 1\| ≤ −1` |
| K-a | FRG-K: kernel time `t` ↦ `−t` (both occurrences) | DETECTED | `d = 0`, `h(0) = 1`, `t = 1`: `e^i = e^{−i}` is false since `sin 1 > 0` |
| K-b | FRG-K: `IsHermitianHopping` dropped | NOT DETECTED | believed true (Fourier multiplier `e^{itP}` bounded for complex `P`); see finding 1 |
| K-c | `hopKernel`: `(2π)^{−d}` ↦ `(2π)^d` | DETECTED | `d = 1`, `S = ∅`, constant solution `δ₀`, `t = 0`: `1 = (2π)²` is false |
| K-d | FRG-K: kernel argument `x − y` ↦ `y − x` | DETECTED relative to FRG-E, FRG-K, FRG-T | at the `d = 1` data, `u(1/4, e) = u(1/4, −e)`, but FRG-T puts these within `< 1/10` of points `1/3` apart; invisible at `d = 0` and for `S = ∅` |
| E-a | FRG-E: `u(0) = f` dropped from the solution notion | DETECTED | `d = 0`, `h = 0`: the constant curves `0` and `δ₀` both qualify |
| E-b | FRG-E: `∃!` ↦ `∃` | TRUE WEAKENING | draft → plant |

Every hypothesis of every statement is exercised:
- `IsHermitianHopping` is discharged on 6 data sets: `d = 1`, triangular for every `α`, range-2, LS for every `d`,
  `d = 0` real, and `S = ∅`.
- It has 3 bite instances.
- The plants N-a, T-b and H-a show that it bites in FRG-N and FRG-T. K-b shows that it does not bite in FRG-K.
- The solution hypothesis is discharged through FRG-E, through the LS bridge with the proved LS-E, and by
  `const_solution`.
- `const_not_solution_herm1` is a bite for its derivative clause.

## Generator log

`SUMMARY.txt` is the verbatim generator log. It ends with the run times.

## File hashes (SHA-256)

`SHA256SUMS.txt` in this directory, written after the run by `sha256sum`.
