# Batch SPLIT: planted controls of the sanity layer (docs/lessons.md, rules 8 and 9)

Written by the SPLIT sanity agent on 2026-11-30, against the DRAFT statements (not frozen). Generator run
2026-11-30T13:19:07Z to 2026-11-30T13:34:57Z UTC, exit code 0 (`problems: 0`). The draft statement text was not changed:

- `OscInt/Statements/SplitTaylor.lean`, SHA-256 49d6df1d9feb350e7aa966256e32b432b0d3a22b4886d91cdd49d057f414f349 at
  the start of this work (2026-11-30T12:44:20Z) and at its end (2026-11-30T13:35:36Z). This is identical to the copy
  `stmt/SplitTaylor.lean` from which the generator reads the statement text (the generator asserts the hash). The
  module itself is the repository's built `.olean` (built 12:43:34Z, after the source's last change at 12:41:23Z).
  Repository HEAD at the start: 71d8c5c (`git log`).
- Sanity layer `SplitTaylorSanity.lean` (namespace `OscInt.API.SplitTaylorSanity`, 67 theorems and 3 definitions),
  SHA-256 246a1b53ad667a2f48c81175390030dc3eede42bd0a284af91c1582ef691e83e. It compiles with the brief's command with
  no output (`sanity-compile.out`). Guard on a scratch root (the file under `OscInt/Front/`, a root module that only
  imports it, and `comparator-SPLIT.json`): `sanity-guard.out` (0 violations, 67 theorem declarations); its negative
  control (a planted `native_decide` and a declared `splitWalk`) is rejected with both violations
  (`sanity-guard-negative-control.out`). `#print axioms` of all 67 theorems: `sanity-axioms.out`; all 67 use exactly
  propext, Classical.choice and Quot.sound. Every Mathlib name used by the layer and the witnesses is `#check`ed at
  the pin: `mathlib-checks.lean.txt`, `mathlib-checks.out` (86 names, exit 0).
- Generator `plants_split.py.txt` (= `gen/plants_split.py`) and plant table `plants_list.py.txt`
  (= `gen/plants_list.py`); their SHA-256 are in `SHA256SUMS.txt`.
- Data from the repository's built modules: the FRG and PRP sanity layers (`hermS1`, `hermH1`, `isHermitian_herm1`,
  `herm1C`, `herm1_eq_c`, `pmS`, `oneS`, `expSol`, `expSol_solution`, `norm_exp_I_sub_one`, `herm1_centre`,
  `radius_herm1`, ...) and the PROVED theorems `OscInt.API.finiteRangeExistsUnique` (FRG-E),
  `OscInt.API.finiteRangeSupportBound` (PROP-S, witness T-h only), `OscInt.API.finiteRangeEnclosure` (PROP-P) and
  `OscInt.API.finiteRangeRecurrence` (PROP-R).

Harness. The brief's command, `cd /home/user/lean-oscillatory && nice -n 10 lake env lean -DautoImplicit=false F.lean`
(Lean 4.35.0), wrapped in `gen/lean.sh`, which holds a lock so that this agent runs one Lean process at a time.
That command writes no `.olean`, so the sanity layer is not imported but INLINED: every generated file is the layer's
imports, the whole body of `SplitTaylorSanity.lean` verbatim, then the copies. Nothing in the repository was written.
An earlier run of the same generator, on the previous version of the sanity layer (66 theorems, without
`moment_enclosure_herm1`), was stopped by the agent after seven compiles (T-a, T-b and `ok-T-c`; 14 files) so that the
record would
inline the final layer; its start time was not recorded. Every file it wrote has been overwritten by this run (the
same 150 file names) and none of its output is used.

Copied-script rejections: all 25 `plant-` files are rejected by the copied sanity proofs, including the three plants
that no datum can refute (T-h, M-c, M-i). A script rejection is therefore not evidence (lessons 44); only the
`witness-` files decide the outcome.

Method (as batch PRP):
- `ok-`: an unplanted copy `O_<statement>`, a theorem `O_eq_<statement> : O_<statement> = <statement> := rfl` (the
  copy is the draft), and renamed copies of every sanity declaration whose text names the statement or an earlier
  copied declaration. It must compile. All 25 compile.
- `plant-`: the same files with ONE textual mutation (prefix `P_`), without the `rfl` theorem. Whether the copied
  sanity proofs reject it is recorded, but a rejection there is never counted as a detection.
- `witness-`: the planted copy plus compiled theorems, each with `#print axioms`; a witness counts only if it compiles
  and every theorem depends on a subset of propext, Classical.choice and Quot.sound.

Witness kinds:

| kind | compiled evidence | outcome |
|---|---|---|
| `not` | ¬ planted, from closed data (explicit solutions, exact computation) and PROVED theorems | DETECTED |
| `weak` | draft → planted | TRUE WEAKENING |
| `equiv` | draft → planted and planted → draft | NOT DETECTABLE (equivalent) |
| `none` | no witness | NOT DETECTED (not used) |

No file proves, or uses a proof of, SPLIT-T, SPLIT-G or RES-M; every theorem about one takes it as a hypothesis.

## Outcome

25 plants: 22 DETECTED, 2 NOT DETECTABLE (equivalent), 1 TRUE WEAKENING.

| plant | statement | mutation | outcome | evidence |
|---|---|---|---|---|
| T-a | SPLIT-T | IsHermitianHopping dropped | DETECTED | shift `h(e) = 1`, `h(−e) = 0` on `{e, −e}`, `p = 1`, `q = 0`, `x = e`, `y = 0`: `1 = 0` |
| T-b | SPLIT-T | conjugation dropped | DETECTED | `d = 1` Hermitian data, `p = 1`, `q = 0`, `x = e`, `y = 0`: `(1 + 2i)/3 = (1 − 2i)/3` |
| T-c | SPLIT-T | conjugation moved to the second factor | DETECTED | `d = 1` Hermitian data, `p = 1`, `q = 0`, `x = e`, `y = 0`: `(1 + 2i)/3 = (1 − 2i)/3` |
| T-d | SPLIT-T | sum over R_{p−1}(x) instead of R_p(x) | DETECTED | `d = 1` Hermitian data, `p = 1`, `q = 0`, `x = e`, `y = 0`: `(1 + 2i)/3 = 0` |
| T-e | SPLIT-T | sum over R_p(y) instead of R_p(x) | DETECTED | `d = 1` Hermitian data, `p = 0`, `q = 1`, `x = e`, `y = 0`: `(1 + 2i)/3 = 0` |
| T-f | SPLIT-T | depth p + q replaced by p + q + 1 | DETECTED | `d = 1` Hermitian data, `p = q = 0`, `x = y = 0`: `1/5 = 1` |
| T-g | SPLIT-T | first factor started at y instead of x (δ_x ↦ δ_y) | DETECTED | `d = 1` Hermitian data, `p = 1`, `q = 0`, `x = e`, `y = 0`: `(1 + 2i)/3 = 1/5` |
| T-h | SPLIT-T | sum over the larger R_{p+q}(x) instead of R_p(x) | NOT DETECTABLE (equivalent) | both directions compiled: `H^p δ_x` vanishes off `R_p(x)` for Hermitian `h` (from the PROVED PROP-S and FRG-E, `t = 1`, two consecutive orders) and `R_p(x) ⊆ R_{p+q}(x)` |
| G-a | SPLIT-G | hypothesis S = −S, c(−z) = conj c(z) dropped | DETECTED | shift numerators `c(e) = 1`, `c(−e) = 0` on `{e, −e}`, `p = 1`, `q = 0`, `x = e`, `y = 0`: `1 = 0` |
| G-b | SPLIT-G | star moved to the second factor | DETECTED | `d = 1` numerators, `p = 1`, `q = 0`, `x = e`, `y = 0`: `5 + 10i = 5 − 10i` |
| G-c | SPLIT-G | star dropped | DETECTED | `d = 1` numerators, `p = 1`, `q = 0`, `x = e`, `y = 0`: `5 + 10i = 5 − 10i` |
| G-d | SPLIT-G | sum over R_{p−1}(x) instead of R_p(x) | DETECTED | `d = 1` numerators, `p = 1`, `q = 0`, `x = e`, `y = 0`: `5 + 10i = 0` |
| G-e | SPLIT-G | half S = −S of the hypothesis dropped | DETECTED | `S = {e}`, `c = 1` (conjugation half holds), `p = 1`, `q = 0`, `x = e`, `y = 0`: `1 = 0` |
| G-f | SPLIT-G | conjugation half of the hypothesis dropped | DETECTED | shift numerators on `{e, −e}` (`S = −S` holds), `p = 1`, `q = 0`, `x = e`, `y = 0`: `1 = 0` |
| M-a | RES-M | Taylor order p_{N+M+1} replaced by p_{N+M} | DETECTED | `d = 0`, `h(0) = 1`, `t = 1`, `N = M = 0`: `\|e^i − 1\| ≤ 1/2`, false |
| M-b | RES-M | exponent N + M + 2 replaced by N + M + 1 | DETECTED | `d = 0`, `h(0) = 1`, `t = 10`, `N = M = 0`: `\|e^{10i} − 1 − 10i\| ≥ 9 > 5` |
| M-c | RES-M | factorial (N + M + 2)! replaced by (N + M + 1)! | TRUE WEAKENING | draft → planted compiled (`(N+M+1)! ≤ (N+M+2)!`, larger radius) |
| M-d | RES-M | factorial (N + M + 2)! replaced by (N + M + 3)! | DETECTED | `d = 0`, `h(0) = 1`, `t = 1/10`, `N = M = 0`: `\|u − p_1\| ≥ 1/200 − 5/960000 > 1/600` |
| M-e | RES-M | first norm squared (square root dropped) | DETECTED | `d = 0`, `h(0) = 1/2`, `t = 1`, `N = M = 0`: `\|u − p_1\| ≥ 1/8 − 5/1536 > 1/16` |
| M-f | RES-M | first norm at depth N instead of N + 1 (H^N δ_y over R_N(y)) | DETECTED | `d = 0`, `h(0) = 2`, `t = 1/10`, `N = M = 0`: `\|u − p_1\| ≥ 1/50 − 1/12000 > 1/100` |
| M-g | RES-M | IsHermitianHopping dropped | DETECTED | `d = 0`, `h(0) = −i`, `u = e^t δ_0`, `t = 1`, `N = M = 0`: `e − 2 ≤ 1/2`, false |
| M-h | RES-M | constant 1 lowered to 99/100 | DETECTED | `d = 0`, `h(0) = 1`, `t = 1/10`, `N = M = 0`: `\|u − p_1\| ≥ 1/200 − 5/960000 > (99/100)/200` |
| M-i | RES-M | depths N + 1 and M + 1 exchanged between the two norms | NOT DETECTABLE (equivalent) | both directions compiled: instantiate the other statement at `(M, N)` and use `M + N = N + M` |
| M-j | RES-M | absolute value \|t\| replaced by t | DETECTED | `d = 0`, `h(0) = 1`, `t = −1`, `N = 1`, `M = 0`: the right side is `−1/6 < 0` |
| M-k | RES-M | solution datum δ_y replaced by δ_0 (Taylor datum and norms unchanged) | DETECTED | `d = 1`, `S = ∅`, `y = x = e`, the constant solution `δ_0`, `t = 0`: `\|0 − 1\| ≤ 0` |

Equivalences and weakenings recorded (what the drafts' sanity data cannot see):
- T-h: any reach set containing `R_p(x)` gives the same sum, because for a Hermitian hopping `H^p δ_x` vanishes
  outside `R_p(x)`. The witness derives that support fact from the PROVED PROP-S (`OscInt.API.finiteRangeSupportBound`,
  with a solution from the PROVED FRG-E) by comparing the Taylor polynomials of orders `p − 1` and `p` at `t = 1`; it
  proves nothing about SPLIT-T. Only a reach set that is too small (T-d) or centred wrongly (T-e) is visible.
- M-i: RES-M quantifies over all `N`, `M`, so attaching depth `N + 1` to `x` and `M + 1` to `y` instead of the reverse
  is the same statement (instantiate at `(M, N)`; `M + N = N + M`).
- M-c: `(N+M+1)!` in place of `(N+M+2)!` enlarges the radius; the draft implies it. The opposite shift (M-d) is
  refuted.

Every hypothesis and every part bites (sanity layer, unconditional, `SplitTaylorSanity.lean`):
- SPLIT-T: `bite_walk_hermitian` (conjugation half of `IsHermitianHopping`, shift on `{e, −e}`),
  `bite_walk_hermitian_set` (half `S = −S`, `h = 1` on `{e}`), `bite_walk_conj` (conjugation dropped or moved),
  `bite_walk_reach` (`R_{p−1}(x)`, `R_p(y)`), `bite_walk_depth_source` (`p + q + 1`, `δ_y` in the first factor).
- SPLIT-G: `bite_gauss_hermitian`, `bite_gauss_hermitian_set` (each half of the hypothesis), `bite_gauss_star_reach`
  (`star` dropped or moved, `R_{p−1}(x)`).
- RES-M: `bite_moment_hermitian` (`h(0) = −i`, `e − 2 > 1/2`), `bite_moment_solution` (constant curve; zero curve
  with the wrong datum), `bite_moment_constant` (the constant `1` cannot be `99/100`), `bite_moment_order`,
  `bite_moment_exponent`, `bite_moment_factorial`, `bite_moment_norms` (both norms). The witnesses of T-a…T-g,
  G-a…G-f and M-a, M-b, M-d…M-h cite these theorems, so the plants confirm each bite inside its statement; M-j and
  M-k are refuted by direct computation in their witness files (`walkNorm_dim0`; `S = ∅`, constant solution).

## Generator log

`SUMMARY.txt` is the verbatim generator log. It ends with the run times.

## File hashes (SHA-256)

`SHA256SUMS.txt` in this directory, written after the run by `sha256sum`.
