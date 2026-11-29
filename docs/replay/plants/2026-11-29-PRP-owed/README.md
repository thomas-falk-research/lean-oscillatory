# Batch PRP: the owed planted controls of the shared definitions (pre-proof review, finding F1)

Written by the PRP owed-plants agent on 2026-11-29, after the freeze and the proof of the five batch-PRP statements.
The pre-proof referee (`review/2026-11-29-PRP-preproof-answers.md`, F1) found that no plant of
`docs/replay/plants/2026-11-29-PRP/` mutates the shared definitions `hopTaylor`, `hopRadius`, `siteDelta`, and that
`gaussMass` had only a weakening plant (M-a). The answer owed five plants; they are here, in the format of that
directory. Generator run 2026-11-29T13:48:28Z to 2026-11-29T13:49:50Z UTC, exit code 0 (15 compiles, 4.4 to 7.0 s each).

Inputs (read-only; nothing in the repository was written, no git command and no build was run):

- Frozen statement module `OscInt/Statements/FiniteRangePropagation.lean`, SHA-256
  482be4bee44bb7fa83c554f320c035653c56414321d9d064d56ce7ebfa3ca157 (the same bytes as the draft of the first plant
  run). The generator reads the statement text from the identical copy `stmt/FiniteRangePropagation.lean`.
- Sanity layer `OscInt/Front/FiniteRangePropagationSanity.lean`, SHA-256
  d456c78a7648b9fe688ae0f334064eda498dc8a684576c3f4112a923d60f9d76 (unchanged since the first plant run), read from
  an identical copy and imported from the repository's built `.olean` (built 11:07:29Z, after the source's last change
  at 11:07:19Z). No scratch library is needed now.
- The PROVED theorems `OscInt.API.finiteRangeEnclosure`, `finiteRangeSupportBound`, `finiteRangePerturbation`,
  `finiteRangeRecurrence`, `hopEntry` (`OscInt/Front/FiniteRangePropagationFinal.lean`, SHA-256
  51e9ae749248cd420bcecb983a891322c11fb9317b242388cca4425767b38b95, `.olean` built 13:26:10Z after the source at
  13:25:47Z), imported as `OscInt.Front.FiniteRangePropagationFinal`. The repository HEAD is the one the brief names
  (95b472d431ca496488e43f45a6db6514a8a9081b); it was not checked, because the brief forbids every git command.
- Generator `plants_prp_owed.py.txt` (= `gen/plants_prp_owed.py`), SHA-256
  7d191eb4cbb2c2130af246efbca3a479b5202cc4305b79158c8a1fc3c0a92459. Harness `lean.sh.txt`: every compile ran
  `bin/leanrun nice -n 10 lake env lean -DautoImplicit=false <file>` from `/home/user/lean-oscillatory` after
  `source ~/.elan/env` (Lean v4.35.0), one Lean process at a time under the session lock.

Method (as the first PRP plant run, for plants in a definition):
- `ok-`: an unplanted copy `P_<definition>` and copies `P_<statement>` of EVERY statement that uses the definition
  (`hopRadius`: PROP-P, PROP-S, HOP-E; `hopTaylor`: PROP-P, PROP-S, PROP-R; `siteDelta`: PROP-S, PROP-R; `gaussMass`:
  HOP-E; the generator asserts against the frozen text that no user is left out and that no other definition uses the
  planted one), followed by renamed copies of every sanity declaration whose text names a copied constant or an
  earlier copied declaration (15, 23, 23, 17 and 9 declarations in all). All 5 compile.
- `plant-`: the same files with ONE textual mutation in the definition. All 5 are rejected by the copied sanity
  scripts (recorded; a rejection there is never counted as a detection).
- `witness-`: the planted copies plus compiled theorems, each with `#print axioms`. A witness counts only if it
  compiles and every theorem depends on a subset of propext, Classical.choice and Quot.sound. The witnesses may now
  use the PROVED theorems and the sanity layer as data: `finiteRangeRecurrence` (O-a), `finiteRangeEnclosure` (O-c),
  `hopEntry` (O-e). No witness proves, or uses a proof of, a planted statement.
- Guard: the five witness files, copied to a scratch tree, pass the repository's guard
  (`tools/target/release/guard`: 5 files, 0 violations, 26 theorem declarations; `witness-guard.out`). The generator
  also refuses a witness text containing a forbidden token (CONTRIBUTING.md, hard rules).
- Axioms: all 26 witness theorems depend on exactly propext, Classical.choice and Quot.sound (`witness-*.out`).

## Outcome

5 plants: 5 DETECTED (all unconditionally). In 11 of the 12 planted user statements the plant is refuted by a
compiled witness; the one exception is PROP-S under O-c, whose planted copy is true (below).

| plant | definition (users) | mutation | outcome | evidence |
|---|---|---|---|---|
| O-a | `hopRadius` (PROP-P, PROP-S, HOP-E) | exponent `N + 1 ↦ N` | DETECTED (all three users) | `d = 0`, `h = c = D = 1`, `t = 2/1`, `N = 4`: `p_4 = A_4/4! = (−8 + 16i)/24` (proved PROP-R, `decide`), `\|p_4\| ≤ 3/4`, planted `r = 2⁴/5! = 2/15` (draft `4/15`); the cap clause claims `1 = \|u(2, 0)\| ≤ 3/4 + 2/15` (PROP-P, PROP-S with `m = 3/4`, HOP-E with `M' = 1`) |
| O-b | `hopTaylor` (PROP-P, PROP-S, PROP-R) | factorial `k! ↦ (k+1)!` | DETECTED (all three users) | P, S: `d = 0`, `h = 1`, `t = 1`, `N = 4`: planted `p_4 = Σ i^k/(k+1)! = 101/120 + (11/24)i`, `\|p_4\| ≤ 24/25`, `r = 1/120`: `1 = \|u(1, 0)\| ≤ 24/25 + 1/120`; R: `c = D = a = b = 1`, `N = 1`: `Im(1 + i/2) = 1/2 ≠ 1 = Im A_1` |
| O-c | `hopTaylor` (PROP-P, PROP-S, PROP-R) | `(it)^k ↦ (−it)^k` | DETECTED (PROP-P, PROP-R); PROP-S copy true | P: `d = 0`, `h = 1`, `t = 1`, `N = 1`, `r = 1/2`: the plant gives `\|Im u(1, 0) + 1\| ≤ 1/2`, the proved PROP-P `\|Im u(1, 0) − 1\| ≤ 1/2`; R: `1 − i ≠ 1 + i`; S: see below |
| O-d | `siteDelta` (PROP-S, PROP-R) | condition `x = y ↦ x = 0` | DETECTED (both users) | S: `d = 1`, `S = ∅`, `y = e`, constant solution `δ_e`, `N = 0`: planted `p_0 = δ_0` is `1` at `0 ∉ R_0(e) = {e}`; R: same data, `x = e`: `p_0(e) = 0 ≠ 1 = A_0(e)` |
| O-e | `gaussMass` (HOP-E) | `\|Re c\| + \|Im c\| ↦ \|Re c\|` | DETECTED | `d = 1`, `S = {e, −e}`, `h(±e) = ±i = c/1` (Hermitian, purely imaginary), `a/b = 1/4`, `y = 0`, `x = e`, the solution of the proved HOP-E: planted `M' = 0`, so at `N = 0` (`P = A_0(e) = 0`, `r = 0`) the plant gives `Re u(1/4, e) = 0`; the proved HOP-E at `N = 1` (`P = A_1(e)/4 = −1/4`, `r = (2/4)²/2 = 1/8`) gives `Re u(1/4, e) ≤ −1/8` |

O-c, PROP-S (recorded, not a gap in the detection of O-c): the planted Taylor polynomial is `p'_N(t) = p_N(−t)`, and
`r_N(−t) = r_N(t)`. For Hermitian `h` (`h(−z) = conj h(z)`), `w(t, x) = conj u(t, 2y − x)` solves `w′ = −iHw` with
`w(0) = δ_y`, so `w(t) = u(−t)` by uniqueness and `|u(t, x)| = |u(−t, 2y − x)|`. The support clause does not depend
on the sign; the bound clause of the plant at time `t` is the draft's bound clause at time `−t` at the reflected
site. So the planted PROP-S is equivalent to the draft under its own hypotheses (paper argument; no compiled
witness, since it needs the conjugation-reflection symmetry of solutions, which neither the sanity layer nor the
proved modules provide as a lemma). The mutation is still caught by the two other users.

Planted radii and masses, for a reader's check: O-a makes the radius smaller exactly when `|t| M > 1` (the witness
has `|t| M = 2`); O-e makes `M'` smaller than `M = Σ |h(z)|` for every hop with a nonzero imaginary part, so the
plant fails already at `N = 0`.

## Files

Per plant `O-a` … `O-e`: `ok-<id>.lean.txt` / `.out`, `plant-<id>.lean.txt` / `.out`, `witness-<id>.lean.txt` /
`.out` (compiled source and verbatim compiler output with the scratch paths removed; the first line of each `.out`
is the exit code). `witness-guard.out`: the guard run on the witness copies. `plants_prp_owed.py.txt`: the
generator; `lean.sh.txt`: its compile harness.

## Generator log

`SUMMARY.txt` is the verbatim generator log. It ends with the run times.

## File hashes (SHA-256)

`SHA256SUMS.txt` in this directory, written after the run by `sha256sum`.
