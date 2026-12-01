# Batch CHEB: planted controls of the sanity layer (docs/lessons.md, rules 8 and 9)

Written by the CHEB sanity agent on 2026-11-30, against the DRAFT statements (not frozen, not stamped). Generator run
1 2026-11-30T12:56:02Z to 13:22:37Z (all 35 plants) and run 2 13:22:48Z to 13:25:42Z (A-a, G-a, G-b, after a harness fix, see SUMMARY.txt) UTC, exit code 0 (both runs). The draft statement text was not changed:

- `OscInt/Statements/ChebPropagation.lean`, SHA-256 08eb17a46b738653381018a1d6757ea8c87350fe821cf42a4035fe6e904f3694
  at the start of this work (2026-11-30T11:57:39Z, HEAD 5d549ec) and at its end (2026-11-30T13:27:19Z, HEAD 6838d12; the commits
  in between touch other files). The generator reads the statement text from the copy `stmt/ChebPropagation.lean` and
  refuses to run unless its SHA-256 is the one above. The module itself is the repository's built `.olean`.
- Sanity layer `ChebPropagationSanity.lean` (namespace `OscInt.API.ChebPropagationSanity`, 142 theorems and 10
  definitions), SHA-256 08946e97c705a20c684466d053e65ec412e96708ce505776e8da60768de42489. It compiles with no warning (`sanity-compile.out`). The repository's guard binary
  on a scratch copy: `sanity-guard.out` (0 violations). `#print axioms` of all 142 theorems: `sanity-axioms.out`
  (135 use propext, Classical.choice, Quot.sound; 4 propext, Quot.sound; 2 propext; `neg_pt` none).
- Generator `plants_cheb.py.txt` (= `gen/plants_cheb.py`) with the plant table `plants_list.py.txt`
  (= `gen/plants_list.py`); this README is assembled by `build_readme.py.txt` from SUMMARY.txt and
  `evidence.py.txt`. Rule 12: `mathlib-checks.lean.txt` / `.out` `#check`s every external name the sanity layer and
  the witnesses use.

Harness. Every file was compiled with the brief's command, `cd /home/user/lean-oscillatory && nice -n 10 lake env
lean -DautoImplicit=false <file>` (Lean 4.35.0), one Lean process at a time (`gen/lean.sh` holds a lock). That
command writes no `.olean`, so the sanity layer cannot be imported by the plant files as in batch PRP: each
generated file INLINES the whole body of the sanity layer (verbatim, from `namespace` to `end`) after its imports.
This makes every file about 70 KB; the copies and witnesses are at the end of each file. Nothing in the repository
was written; the only commands run there were the compile command, `git log`/`git show` (read-only) and the guard
binary on a scratch copy.

Method (as batches FRG and PRP):
- `ok-`: the UNPLANTED copies (`O_…`) of the planted constant and of every constant of the statement file that uses
  it, the theorems `O_x = x := rfl` (the copy is the draft), and renamed copies of every sanity declaration whose text
  names a copied constant or an earlier copied declaration. All must compile.
- A plant in a DEFINITION is a plant in every statement that uses it (the generator computes the users and copies
  them all: `chebCoeff` → `chebRadius`, `chebPoly`, CHEB-C, -P, -E, -M; `chebRadius` → CHEB-P, -E, -M; `hopOnsite`,
  `chebPoly` → CHEB-E; `chebApply` → `chebPoly`, CHEB-N, -E, -R, -X; `gaussCheb` → CHEB-X, -M). The verdict is
  given per planted statement copy.
- `plant-`: the same files with ONE textual mutation (`P_…`), asserted to occur the stated number of times.
  Whether the copied sanity layer rejects it is recorded but never counted.
- `witness-`: the planted copies and compiled witness theorems, each followed by `#print axioms`. Kinds: `not`
  (¬ planted, from closed data and proved theorems: DETECTED), `weak` (draft → plant: TRUE WEAKENING), `equiv`
  (draft ↔ plant: EQUIVALENT), `relequiv` (unproved CHEB-C → (plant ↔ draft): NOT DETECTED), `none` (NOT DETECTED).
  A witness counts only if its file compiles and every witness theorem depends on a subset of propext,
  Classical.choice and Quot.sound. No file proves, or uses a proof of, a CHEB statement.

## Outcome

35 plants (14 in definitions, 21 in statements); 61 planted statement copies.

By plant (a definition plant counts as DETECTED when at least one of its planted statement copies is refuted): DETECTED 30, EQUIVALENT 3, TRUE WEAKENING 1, NOT DETECTED (equivalent relative to CHEB-C) 1.

By planted statement copy: DETECTED 50, EQUIVALENT 6, NOT DETECTED (equivalent relative to CHEB-C) 3, TRUE WEAKENING 1, NOT DETECTED 1.

| plant | statements | planted constant | mutation | outcome | evidence |
|---|---|---|---|---|---|
| P-a | CHEB-P | ChebScalar | hypothesis \|x\| ≤ 1 dropped | DETECTED | `a = 1`, `x = 4`, `N = M = 1`: `\|e^{4i} − 1 − 4i\| ≥ 3 > 1/2` (`bite_scalar_interval`) |
| N-a | CHEB-N | ChebContraction | IsHermitianHopping dropped | DETECTED | shift stencil `h(e) = 1`, `h(−e) = 0` (`R = 1`): `(T_2(𝒮) δ₀)(2) = 2 > 1 = ‖δ₀‖` |
| E-a | CHEB-E | ChebPropagation | IsHermitianHopping dropped | DETECTED | `d = 0`, `h(0) = −i`, `u = e^t δ₀`: radius `0`, `u(1) ≠ δ₀` |
| R-a | CHEB-R | ChebHalfDepth | IsHermitianHopping dropped | DETECTED | shift stencil, `m = 1`, `x = y = 0`: `−1 ≠ 1` |
| X-a | CHEB-X | ChebRecurrence | hypothesis R' > 0 dropped | DETECTED | `S = ∅`, `n = 2`: `(T_2(𝒮) δ₀)(0) = −1 ≠ 0 = B_2(0)/0²` |
| M-d | CHEB-M | HopChebModulus | IsHermitianHopping dropped | DETECTED | `d = 0`, `h(0) = −i = c/1`, `u = e^t δ₀`: `\|u(1, 0)\| = e > 1 = min(1, \|P\| + e)` |
| M-g | CHEB-M | HopChebModulus | hypothesis h = c/D on S dropped | DETECTED | `S = {e, −e}`, `h = 0`, `c = 1`, constant `δ₀`, `t = 1/4`, `N = M = 1`, `x = e`: `\|P\| − e = 1/8 > 0` |
| M-e | CHEB-M | HopChebModulus | hypothesis 0 < D dropped | EQUIVALENT | `D = 0` forces `h = 0` on `S`, `α = 0`, centre `δ_y(x)`, radius `0`: both directions compiled (`nobite_modulus_denominator`) |
| M-f | CHEB-M | HopChebModulus | hypothesis 0 < b dropped | EQUIVALENT | `b = 0` gives `t = a/0 = 0`, `α = 0`: both directions compiled (`nobite_modulus_time`) |
| M-c | CHEB-M | HopChebModulus | cap min 1 dropped in the upper modulus bound | TRUE WEAKENING | draft → plant (`min 1 (\|P\| + e) ≤ \|P\| + e`) |
| R-b | CHEB-R | ChebHalfDepth | conjugation dropped in the odd identity | DETECTED | Hermitian `h(±e) = ±i`, `m = 1`, `x = 0`, `y = e`: without `conj` the right side is `i`, the left `0` |
| K-a | CHEB-C, CHEB-P, CHEB-E, CHEB-M | `chebCoeff` (def) | weight w_0 = 2 (instead of 1) | C: DETECTED; P: DETECTED; E: DETECTED; M: DETECTED | C: `M = 0`: `1 = 2`; P: `a = x = 0`: `\|1 − 2\| ≤ 0`; E: `d = 0`, `S = ∅`, `t = 0`: `\|1 − 2\| ≤ 0`; M: `d = 0`, `S = ∅`: `P = 2`, `e = 0`, `\|w\| = 1` |
| K-c | CHEB-C, CHEB-P, CHEB-E, CHEB-M | `chebCoeff` (def) | parity test Odd for Even | C: DETECTED; P: DETECTED; E: DETECTED; M: DETECTED | C: `1 = 0`; P: `1 ≤ 0`; E: `1 ≤ 0`; M: `\|w\| = 1 ≤ min 1 0` |
| K-d | CHEB-C, CHEB-P, CHEB-E, CHEB-M | `chebCoeff` (def) | binomial index (j + n)/2 instead of (j − n)/2 | C: EQUIVALENT; P: EQUIVALENT; E: EQUIVALENT; M: EQUIVALENT | `C(j, (j+n)/2) = C(j, (j−n)/2)` for `j − n` even: `P_chebCoeff = chebCoeff` compiled, hence every planted statement equals the draft |
| O-a | CHEB-E | `hopOnsite` (def) | onsite value Im h(0) instead of Re h(0) | DETECTED | `d = 0`, `h = 1`, `u = e^{it} δ₀`, `t = 1`: planted gauge `1`, `\|e^i − 1\| > 1/2`, radius `0` |
| O-b | CHEB-E | `hopOnsite` (def) | onsite value Re h(0) without the test 0 ∈ S | DETECTED | `d = 0`, `S = ∅`, `h = 1` off `S`, constant `δ₀`, `t = 1`: planted gauge `e^{i}`, radius `0` |
| C-a | CHEB-C | ChebCoeff | T_n(x) replaced by x^n | DETECTED | `a = 1`, `x = 0`, `M = 2`: `1 = 3/4` |
| C-b | CHEB-C | ChebCoeff | parity clauses swapped (Re for Im) | DETECTED | `Re c_0(0, 0) = 1 ≠ 0` |
| P-b | CHEB-P | ChebScalar | T_n(x) replaced by x^n | DETECTED | `a = 1`, `x = 0`, `N = M = 2`: `\|1 − 3/4\| = 1/4 > 1/6` |
| R-c | CHEB-R | ChebHalfDepth | odd identity ends with δ_y(x) instead of (𝒮 δ_y)(x) | DETECTED | `d = 0`, `S = ∅` (`𝒮 = 0`), `m = 0`, `x = y`: `0 = −1` |
| R-d | CHEB-R | ChebHalfDepth | sums over the reach of m − 1 hops | DETECTED | `S = {e, −e}`, `h = 1`, `m = 1`, `x = y = 0`: `0 = −1` |
| E-b | CHEB-E | ChebPropagation | gauge factor e^{−i t c₀} instead of e^{i t c₀} | DETECTED | `d = 0`, `h = 1`, `t = 1`: `\|e^{i} − e^{−i}\| = 2 sin 1 > 0 = radius` |
| E-c | CHEB-E | ChebPropagation | gauge factor dropped | DETECTED | `d = 0`, `h = 1`, `t = 1`: `\|e^{i} − 1\| > 1/2 > 0 = radius` |
| K-b | CHEB-C, CHEB-P, CHEB-E, CHEB-M | `chebCoeff` (def) | division by 2^j dropped | C: DETECTED; P: DETECTED; E: DETECTED; M: DETECTED | C: `a = x = 1`, `M = 1`: Im `1 = 2`; P: `\|Im(e^i − 1 − 2i)\| = 2 − sin 1 > 1/2`; E: pm, `t = 1/8`, `N = M = 1`, `x = e`: centre `i/4`, radius `1/32`, against `Im u ∈ 1/8 ± 1/384` (HOP-E); M: same data, `\|u\| ≥ 7/32` against `\|u\| ≤ 1/8 + 1/192` |
| K-e | CHEB-C, CHEB-P, CHEB-E, CHEB-M | `chebCoeff` (def) | sign of i in the coefficients: (−i a)^j | C: DETECTED; P: DETECTED; E: DETECTED; M: DETECTED | C: Im `1 = −1`; P: `sin 1 + 1 > 1/2`; E: pm, centre `−i/8 ± 1/32` against `Im u ≈ 1/8`; M: non-bipartite complex `S = {±e, ±2e}`, `c(±e) = 1 ± i`, `c(±2e) = 1`, `t = 1/100`, `N = M = 2`, `x = 2e`: `\|P\| − e = 2516/250000 > 2493/250000 ≥ \|u\|` (HOP-E) |
| D-a | CHEB-P, CHEB-E, CHEB-M | `chebRadius` (def) | radius without its tail Σ_{N<n≤M} | P: DETECTED; E: DETECTED; M: DETECTED | P: `a = x = 1`, `N = 0`, `M = 1`: `\|e^i − 1\| > 1/2`; E, M: pm, `t = 1/8`, `N = 0`, `M = 1`, `x = e`: planted radius `1/32` against `Im u ≥ 1/8 − 1/384` |
| D-b | CHEB-P, CHEB-E, CHEB-M | `chebRadius` (def) | Taylor term \|a\|^M/M! instead of \|a\|^{M+1}/(M+1)! | P: DETECTED; E: DETECTED; M: NOT DETECTED | P: `a = 3`, `x = 1`, `N = M = 0`: `1 − cos 3 > 1`; E: pm, `t = 1`, `N = M = 0`: three sites give `‖u(1) − δ₀‖² ≥ (237/315)² + 2(7/12 − 8/315)² > 1` (HOP-E, `N = 6`); M: none |
| D-c | CHEB-P, CHEB-E, CHEB-M | `chebRadius` (def) | radius tail with ‖c_n‖ instead of \|Re c_n\| + \|Im c_n\| | P: NOT DETECTED (equivalent relative to CHEB-C); E: NOT DETECTED (equivalent relative to CHEB-C); M: NOT DETECTED (equivalent relative to CHEB-C) | `CHEB-C → P_chebRadius = chebRadius` (`coeff_norm`), hence planted ↔ draft for P, E, M |
| Q-a | CHEB-E | `chebPoly` (def) | coefficients c_n(t, M) instead of c_n(t R, M) (scales of coefficients and of 𝒮 inconsistent) | DETECTED | pm, `t = 1/8`, `N = M = 1`, `x = e`: planted centre `i/16`, radius `1/32`, against `Im u ≥ 1/8 − 1/384` |
| A-a | CHEB-N, CHEB-E, CHEB-R, CHEB-X | `chebApply` (def) | recurrence T_{n+2} = 2 𝒮 T_{n+1} + T_n (sign of T_n) | N: DETECTED; E: DETECTED; R: DETECTED; X: DETECTED | N: pm, `(T_2(𝒮) δ₀)(0) = 2 > 1`; X: `2 ≠ 0 = B_2(0)/4`; R: `2 ≠ 2(1/4 + 1/4) − 1`; E: pm, `t = 1/8`, `N = M = 2`, `x = 0`: centre `61/64 ± 1/384` against `Re u ≥ 63/64 − 1/384` |
| G-a | CHEB-X, CHEB-M | `gaussCheb` (def) | recurrence B_{n+2} = 2 C B_{n+1} − R' B_n (R' for R'²) | X: DETECTED; M: DETECTED | X: pm, `n = 2`: `0 ≠ 2/4`; M: pm, `t = 1/8`, `N = M = 2`, `x = 0`: cap `125/128 + 1/384` against `Re u ≥ 63/64 − 1/384` |
| G-b | CHEB-X, CHEB-M | `gaussCheb` (def) | walk orientation x − z ↦ x + z in the numerators B_n | X: DETECTED; M: DETECTED | X: `S = {e}`, `c = 1 + 2i`: `(1 + 2i)/3 ≠ 0`; M: the non-bipartite complex data: planted `P = i·101/10000`, `\|P\| − e > \|u\|` |
| E-d | CHEB-E | ChebPropagation | radius halved | DETECTED | pm, `t = 1/8`, `N = M = 0`: two sites give `‖u − δ₀‖² ≥ 2(1/8 − 1/384)² > (1/8)²` |
| M-a | CHEB-M | HopChebModulus | α = t R' (division by D dropped) | DETECTED | `h = 1/2 = c/2` (`D = 2`), `t = 1/8`, `N = M = 2`, `x = 0`: planted `α = 1/4`, cap `63/64 + 1/384` against `Re u ≥ 255/256 − 1/3072` (HOP-E, `D = 2`) |
| M-b | CHEB-M | HopChebModulus | radius halved | DETECTED | three pairs `S = {±e, ±2e, ±3e}`, `h = 1`, `t = 1/50`, `N = 1`, `M = 2`, `x = y = 0`: cap `\|P\| + e/2 = 0.998344` against `\|u\| ≥ 0.998512` (HOP-E) |

## What the verdicts rest on

- DETECTED: the witness file compiles, each witness theorem proves `¬ P_<statement>` from closed data, the PROVED
  FRG-E (`OscInt.API.finiteRangeExistsUnique`) and HOP-E (`OscInt.API.hopEntry`, through `pm_eighth`, `pm_one`,
  `half_eighth`, `s4_hundredth`, `s6_fiftieth` of the sanity layer), and `#print axioms` lists a subset of
  propext, Classical.choice, Quot.sound. No witness uses an unproved CHEB statement. (rule 9)
- EQUIVALENT / TRUE WEAKENING: compiled `draft ↔ plant` / `draft → plant`; no datum can refute these.
- D-c is NOT DETECTED: what compiles is `ChebCoeffStatement → (P_X ↔ X)` for P, E, M, a relation to an UNPROVED draft.
  If CHEB-C is true (the parity part makes `|Re c_n| + |Im c_n| = ‖c_n‖`), no datum can separate the plant from the
  draft. The `|Re| + |Im|` in the radius is a presentational choice with no mathematical effect, unlike the
  `|Re| + |Im|` in `R` and `R'`, which CHEB-X and CHEB-M see.
- D-b through CHEB-M is NOT DETECTED (no witness). The planted Taylor term `|α|^M/M!` is smaller than the draft's
  only when `|α| > M + 1`; there it is at least `(M+1)^M/M! ≥ 1`, the upper modulus clause is vacuous (`|u| ≤ 1`), and
  no datum I could construct refutes the lower clause `|P| − e ≤ |u|` (an argument, not a search: at a site the
  degree-`M` centre is of the size of its last term, which the planted term already exceeds). The same plant IS detected through CHEB-P and
  CHEB-E, so the plant counts as DETECTED at the plant level.
- `plant-` files: a rejection there means the copied sanity layer noticed the mutation (a script rejection); it is
  never counted. Only two `plant-` files were ACCEPTED by the copied layer: K-d and D-c, the two mutations that are
  equal to the draft (outright, resp. given CHEB-C). Every other mutation is also rejected by the copied layer.

## Equivalences and redundancies recorded (for the reviewer)

- K-d: `C(j, (j+n)/2) = C(j, (j−n)/2)` whenever `j − n` is even, so the binomial index may be written either way.
- M-e, M-f: in CHEB-M the hypotheses `0 < D` and `0 < b` are redundant. With `D = 0` the hypothesis `h = c/0` forces
  `h = 0` on `S`, so `α = (a/b)·(R'/0) = 0`, the centre is `δ_y(x)`, the radius `0`, and the unique solution is the
  constant `δ_y`; with `b = 0` the time is `a/0 = 0`. The sanity layer proves both degenerate cases for every datum
  (`nobite_modulus_denominator`, `nobite_modulus_time`). In PROP-R/HOP-E the analogous hypotheses bit (the
  denominator `(bD)^N` appears there); in CHEB-M nothing divides by `b` or `D` except inside `α`.
- M-c: CHEB-M's `min 1` cap is a strengthening (the plant without it is implied).

## Sanity-layer coverage learned from the plants

- With the first version of the layer, `plant-R-b` (conjugation dropped in the odd identity) was ACCEPTED by the
  copied form-B theorems: none of them used the odd identity. `halfdepth_odd_im` (the odd identity on the
  imaginary Hermitian stencil) was added; in this run `plant-R-b` is rejected by it.
- The sign of `i` in the coefficients (K-e) and the orientation of the numerators (G-b) map the CHEB-M centre `P`
  to `conj P` on every real stencil and on every stencil whose off-diagonal part is `{e, −e}` (all walks from `y`
  to `x` then carry the same phase `c(e)^{x−y}`), so the modulus cannot see them there. The FRG/PRP data `{e, −e, 0}`
  is of that kind (the on-site term is not in `𝒮`). The witnesses use the non-bipartite complex stencil
  `{±e, ±2e}`, `c(±e) = 1 ± i`, `c(±2e) = 1`, at `x = 2e`, where the two-step and one-step walks interfere.
- The factor `1/2` on CHEB-M's radius (M-b) is invisible on one-pair stencils: there the leading site error is
  exactly `e/2` (`Σ_z |h(z)|²/R² ≤ 1/2` for a Hermitian pair). It is refuted with three pairs (`Σ |h|²/R² = 1/6`),
  `N = 1`, `M = 2`, at `x = y`, where the truncation error `|c_2| (1 − 2 Σ|h|²/R²)` exceeds half the tail.
- The factor `1/2` on CHEB-E's radius (E-d) needs two sites of `ℓ²` (one site gives only about half at leading order).
- Harness: in run 1 the `ok-` files of A-a, G-a and G-b were rejected because `O_chebApply = chebApply := rfl` and
  `O_gaussCheb = gaussCheb := rfl` fail (two copies of a structurally recursive definition are not definitionally
  equal as functions). That is a tool error, not a rejection; run 2 proves the faithfulness of those copies by the
  same recursion and of their users by unfolding (`REC_EQ` in the generator). The run-1 files are kept as
  `ok-<id>.run1.lean.txt` / `.out`.
- Machine: during run 1 (observed at 12:57Z) another agent's Lean process (`lean Axioms.lean` in the repository) ran at the same
  time; this layer's compiles were serialised among themselves only.

## Generator log

`SUMMARY.txt` is the merged generator log (run 1 with the sections of A-a, G-a, G-b replaced by run 2);
`SUMMARY-run1.txt` and `SUMMARY-run2.txt` are the two logs verbatim. Each ends with its run times.

## File hashes (SHA-256)

`SHA256SUMS.txt` in this directory, written after the run by `sha256sum`; it covers every other file here.
