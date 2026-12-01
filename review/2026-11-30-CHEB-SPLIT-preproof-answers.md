<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batches CHEB and SPLIT: answers to the blind pre-proof reviews (2026-11-30, session 20)

Written by the lead, in the lead's words (lessons 46). Three referees from fresh contexts, all of the lead's model
family, reviewed the frozen statements of batches CHEB (`OscInt/Statements/ChebPropagation.lean`, SHA-256 08eb17a4…3694)
and SPLIT (`OscInt/Statements/SplitTaylor.lean`, SHA-256 49d6df1d…f349), stamp `stamps/20261130T140411Z-2ca5fddf5271`,
pinned in the freeze commit c1316fc. Each was given that commit and read its files with `git show c1316fc:<path>`, so
what it read could not change while it ran. Referee A (fidelity, all ten statements; brief dc790fc8…31f5)
14:31:39Z–15:45:30Z; referee B (truth and counterexamples, CHEB; brief 7e8504e0…e0f3) 14:31:35Z–15:07:17Z; referee C
(truth and counterexamples, SPLIT; brief 6dec7442…88d1) 14:31:34Z–15:13:10Z (their own records; the lead recomputed the
brief digests). None wrote a proof, none ran Lean, and none read a route file (`docs/proof-*`) or anything under
`review/` about these batches. B and C read only the statement files their briefs named and the frozen definitions they
reuse (C also the rules of `docs/lessons.md`), and no numeric-check code or output, sanity layer or packet; A, the
fidelity referee, read in addition the batches' prose in `docs/statements.md`, the sanity layers and the plant records,
as its brief asked. One referee wrote into the repository by mistake (section 5). The lead checksummed each referee's
scratch files after it ended (`SHA256SUMS` lists, SHA-256 707cba7f…ee78 for A, 18 files; 60297c8d…2935 for B, 18
files; 78d560fc…9911 for C, 26 files; their virtual environments excluded).

**Outcome: all ten statements FAITHFUL (A); CHEB-C, -P, -N, -E, -R, -X, -M TRUE (B); SPLIT-T, SPLIT-G, RES-M TRUE (C);
no BLOCKER, no MAJOR; fifteen MINOR (seven of A, five of B, three of C), none against the Lean text of a statement.**
One finding of A refutes a sentence of the CHEB sanity layer's documentation and plant record (A1; corrected there,
the statements unaffected). Two questions the numeric referees could not settle without Lean (how `2 * ∑ …, A * B - C`
parses; which `star` GaussianInt carries) were settled by the lead by elaboration at the pin. The independent
computations reach the same verdicts where they overlap (A and B on CHEB, A and C on SPLIT). This is numerical evidence
(VALIDATED by independent computations), not a proof.

## 1. Referee A (statement fidelity, both batches)

Verdicts: all ten FAITHFUL. Evidence it cites, in the lead's words: every definition of `ChebPropagation.lean`
transcribed literally (`chebCoeff`: the natural subtraction `j − n` is exact on `Icc n M`, the weight `1` for `n = 0`
and `2` otherwise is the right one, checked against `x^j = 2^{−j} Σ_k C(j, k) T_{|j−2k|}` exactly for `j ≤ 40`;
`chebRadius` over `N < n ≤ M`; `hopOnsite`; `chebStep` with Lean's division by zero hiding nothing, since `R = 0`
forces `h = 0` off the origin; `chebApply`, `gaussCheb`); `Polynomial.Chebyshev.T` takes an integer index and the
natural argument is cast; the casts as intended; the parse of `2 * ∑ s, A s * B s − δ` confirmed through compiled
sanity instances (`halfdepth_instance_herm1`, `gauss_pm`). Per statement: CHEB-C exact for 128 pairs `(a, M)`; CHEB-P
by rational enclosures, 15,930 cases, worst ratio `0.99998`; CHEB-N exact on 414 cases; CHEB-E by periodic-box FFTs
(double precision), 3,472 cases, worst ratio `0.694`, and the sign `e^{+itc₀}` right (the opposite sign refuted in 195
of 195 cases); CHEB-R exact on 684 cases with supports inside `hopReach`; CHEB-X exact on 3,520 cases, Hermitian or
not, and its exclusion of `R' = 0` needed; CHEB-M: the `let` bindings and their types, `R' = 0` correctly included,
21,930 FFT cases; SPLIT-T and SPLIT-G exact on 2,316 cases each; RES-M: 19,800 FFT cases, worst ratio `0.9955`, and
its radius never above FRG-T's at the same order (19,800 of 19,800). No statement vacuous (CHEB-X only at `d = 0`); none
follows trivially from an earlier proved one; the filter `S \ {0}` in CHEB-R immaterial; no name collision among the 19
new constants and 10 challenge names; 129 distinct labels.

| # | Finding (lead's words) | Severity | Answer |
|---|---|---|---|
| A1 | The CHEB sanity layer's header and the plant record (paragraph on M-b) say that halving CHEB-M's radius is "invisible on one-pair stencils, where the leading site error is exactly `e/2`", and `docs/statements.md` item 6 speaks of "about a factor 2 of slack" there. As a bound this is false: on `S = {±e}`, `h(±e) = (1 ± i)/4`, `y = 0`, `x = −e`, `t = 1/8`, `N = 2`, `M = 16`, exactly (Taylor of `u` to order 40), `(\|u\| − \|P\|)/e = 0.5220681…`, so the halved clause fails on a one-pair stencil too. | MINOR | Agreed and reproduced by the lead independently (exact rationals to order 80, 60-digit moduli; scratch `check_onepair.py`, SHA-256 8e22baf6…260e): `(\|u\| − \|P\|)/e = 0.522068100663`. The statements are unaffected (the full radius holds; M-b stays DETECTED). Corrected: the sanity layer's header (`OscInt/Front/ChebPropagationSanity.lean`, a documentation comment, not a statement file); a dated correction note appended to the plant record (the record's text is kept); clarification CS-a (1). |
| A2 | In the SPLIT prose ("Why"), `M` means the hopping mass in `(\|t\| M)^{K+1}` and `M^n` but a depth in `K = N + M + 1`. | MINOR | Agreed (also C3); clarification CS-b (1). |
| A3 | The module docstring of `ChebPropagation.lean` says "for `R = 0` the radius is 0 and the centre is `δ_y(x)`": that centre is CHEB-M's at `R' = 0`; CHEB-E's centre at `R = 0` is `e^{itc₀} f`. | MINOR | Agreed; the frozen file's text stays (a comment changes its hash; lessons 39). Clarification CS-a (2). |
| A4 | The labels' suffix letters change meaning against the frozen family (CHEB-R is the half-depth identity while PROP-R is a recurrence; CHEB-E a bound while FRG-E and HOP-E are existence and entry; CHEB-N a contraction while FRG-N is conservation; RES-M sits in batch SPLIT; "Split" also names `OscInt/VanDerCorput/Split.lean`, without a declaration clash). | MINOR | Agreed; frozen labels stay. Clarification CS-a (3) gives the table of meanings. |
| A5 | CHEB-N and CHEB-R assume `IsHermitianHopping` on `S`, which also makes `h(0)` real although `𝒮` ignores `h(0)`; harmless, since the statement applied to `S \ {0}` has the same scale, step, recurrence and reach. | MINOR | Agreed; clarification CS-a (4), with the caveat that the equality of those definitions on `S` and `S \ {0}` is read from their text, not compiled. |
| A6 | Item 3 of the CHEB prose says CHEB-X's identity fails at `R' = 0` "for every even `n ≥ 2`": only at `x = y`; elsewhere both sides are `0`. | MINOR | Agreed; clarification CS-a (5). |
| A7 | The CHEB prior-art paragraph cites the propagator `e^{−iHt}`, while the batch states `e^{+itH}` (`u′ = iHu`, inherited from FRG); consistent, but the CHEB section does not repeat the convention. | MINOR | Agreed; clarification CS-a (6). |
## 2. Referee B (truth and counterexamples, batch CHEB)

Verdicts: CHEB-C, CHEB-P, CHEB-N, CHEB-E, CHEB-R, CHEB-X and CHEB-M TRUE; no counterexample. Environment: Python 3.13.18,
mpmath 1.3.0, sympy 1.14.0, numpy 2.5.3 (the system copy, used only for one FFT cross-check). Evidence, in the lead's
words:
- Every definition re-implemented from the Lean text in exact arithmetic (Gaussian rationals as fractions, with Lean's
  `x/0 = 0` and `0^0 = 1`): `chebCoeff`, `chebRadius`, `hopOnsite`, `chebScale`, `chebStep`, `chebApply`, `chebPoly`,
  `gaussChebScale`, `gaussCheb` and the reused FRG/PRP definitions. Reference solutions `u(t)`: the exact Taylor
  polynomial of the full operator with the rigorous remainder `(|t|M')^{K+1}/(K+1)! ‖f‖`; that engine was checked
  against a second Taylor code, the Bessel closed form of the one-dimensional chain (difference `4.5·10⁻³⁷`) and a
  periodic-box FFT (difference `1.7·10⁻¹⁶`, wrap-around bounded). Only `e^{itc₀}`, `e^{iax}` and square roots went
  through interval arithmetic (up to about 190 digits).
- CHEB-C: 36,540 triples `(a, x, M)` exact, `M ≤ 57` (including `a = 0`, `|a| = 1000`, `|x| > 1`, `x = ±1`); parity
  and `c_n = 0` for `n > M`; the polynomial identity symbolically in `a` and `x` for `M ≤ 30`, with sympy's own `T_n`.
- CHEB-P: 941 cases, `|a|` from `10⁻³` to 500, `M ≤ 1400`, `N ≤ M + 7`; worst ratio of error to radius
  `0.9999999995413` (at `a = ±10⁻³`, `N ≥ M = 30`, `x = −1`), certified at the worst grid point of every case;
  `1 − 4.2·10⁻¹⁴` as `a → 0` at `x = 1`, `N = M`: the bound is sharp and never exceeded.
- CHEB-N: 10,431 exact checks (literal recurrence and the integer form), `n` up to 300 (one dimension), d = 0 to 3,
  complex and onsite coefficients, zero coefficients, near-degenerate stencils; worst ratio `0.99988`; `R = 0` gives
  `T_n(0) f`. It fails without the Hermitian hypothesis: `‖T_2 δ_0‖² = 5` for `S = {1}`, `h(1) = 1`, and three more.
- CHEB-E: 859 instances, d = 0 to 3, `t` from −15 to 5/2 (negative and zero included), `|tR| ≤ 48`, `N > M` included;
  all 468 with a positive radius certified; worst ratio `0.8517`, `0.99984` for packets aimed at the scalar bound's
  worst point; the 391 with radius 0 exact. The gauge sign: with `e^{−itc₀}` the error exceeds the radius by up to
  `4.9·10⁴⁸`.
- CHEB-R: 56,128 exact checks (`m ≤ 12`; `m = 0`, `x = y`, targets outside the reach, `R = 0`, `d = 0`); the support of
  `T_m(𝒮)δ_x` stays inside `hopReach`; the even identity fails on non-Hermitian stencils (238 of 1,722).
- CHEB-X: 358,711 exact site checks, Hermitian or not, `R' > 0`; it fails at `R' = 0` (left side −1, right side 0 at
  `x = y`, `n = 2`), which its hypothesis excludes.
- CHEB-M: 17,234 instances (9,263 outside the `N`-step reach); every instance with `e > 0` certified for all four
  bounds; the 248 with `e = 0` exact (`P = δ_y(x)`); the smallest margin `0.507·e`.
- Its own limits, stated by it: finitely supported data only, rational parameters only, `d ≤ 3`, `n ≤ 300`, `m ≤ 12`;
  CHEB-P certified only at grid points; no Lean elaboration.

| # | Finding (lead's words) | Severity | Answer |
|---|---|---|---|
| B1 | The radii of CHEB-P and CHEB-E have no slack (ratio → 1 as `a → 0` at `\|x\| = 1`, `N ≥ M`): a proof must use the sharp real remainder `\|e^{iy} − Σ_{j≤M} (iy)^j/j!\| ≤ \|y\|^{M+1}/(M+1)!` and `‖p(𝒮)‖ ≤ sup_{[−1,1]} \|p\|` with constant 1; any lossy step (a factor `(M+2)/(M+1)`, `e^{\|y\|}`, `√2` from separate real and imaginary parts, a scale cruder than `R`) will not close. | MINOR | Agreed; no change to the statements. The route (written after these answers are stamped) will use the sharp remainder (FRG-T's constant, at `d = 0`) and bounds the tail term by term with `\|T_n(x)\| ≤ 1` and the contraction CHEB-N, both with constant 1. |
| B2 | CHEB-M drops `R' > 0`; it holds at `R' = 0` only because `α = 0` makes `c_n(0, M) = 0` for `n ≥ 1` (hiding Lean's `B_n/0^n = 0`), while `0^0 = 1` keeps the term `n = 0`. A proof cannot apply CHEB-X there. | MINOR | Agreed; the route will treat `R' = 0` as its own case (part M1). |
| B3 | Whether `2 * ∑ s ∈ X, A * B - C` (CHEB-R) and the same shape in `gaussCheb` parse as `(2·Σ) − C`; under the other reading CHEB-R's even identity is false at `x = y` and CHEB-X, CHEB-M change. It could not elaborate the Lean. | MINOR | Settled by the lead by elaboration at the pin (scratch files `parse-check.lean`, `parse-check2.lean`; `set_option pp.notation false`): `ChebHalfDepthStatement` and `gaussCheb.eq_def` are `HSub.hSub (HMul.hMul 2 (Finset.sum …)) …`, the reading the referees assumed and the prose states. No change. |
| B4 | Two parts of CHEB-M are not checkable numerically: the `∃!` clause (FRG-E) and the cap `min(1, ·)` (FRG-N; uncertifiable where `\|w\| = 1` exactly). | MINOR | Agreed; the route will take both from the proved FRG-E and FRG-N. |
| B5 | The hypotheses are necessary and correctly placed: CHEB-N and CHEB-R fail without the Hermitian hypothesis, CHEB-X holds without it; natural subtraction appears only as `j − n` with `j ≥ n`. | MINOR (confirmation) | Noted; no change. |

## 3. Referee C (truth and counterexamples, batch SPLIT)

Verdicts: SPLIT-T, SPLIT-G and RES-M TRUE; no counterexample. Environment: Python 3.13.18 in a scratch virtual
environment (system site-packages), mpmath 1.3.0 and sympy 1.14.0 installed there, numpy 2.5.3. Evidence, in the lead's
words:
- SPLIT-T: literal transcriptions of `hopApply` iterates, `siteDelta`, `hopReach` and `IsHermitianHopping` in exact
  Gaussian-rational arithmetic; 262 Hermitian stencils per seed (d = 0 to 3, complex and onsite coefficients, zero
  coefficients, `S = ∅`, colliding offsets, sublattices, non-Hermitian values of `h` off `S`); 83,552 and 87,863
  instances for two seeds, 0 failures; supports inside `R_p` (1,735 checks); a symbolic identity with generic
  coefficients on seven offset sets (3,999 instances, difference 0). It fails without the Hermitian hypothesis (all
  233 random non-Hermitian stencils; minimal case `S = {1}`, `h(1) = 1`, `x = 0`, `y = 1`, `p = 1`, `q = 0`), without
  the conjugation (all 105 Hermitian stencils with non-real values), for complex-symmetric `h`, and with the sum over
  `R_{p−1}(x)` (571 of 1,566).
- SPLIT-G: `gaussWalk` transcribed literally; 246 stencils with `c(−z) = star c(z)`; 82,349 and 78,929 instances, 0
  failures; the walks equal the iterates with `h = c` (660 values); it fails for non-Hermitian `c` (177 of 179; the
  other two have `c = 0` on `S`) and with `star` dropped (129 of 129).
- RES-M: 204,360 checks over 56 stencils (d = 0 to 3), `N`, `M` up to 5, sites inside and outside the reach, times from
  0 to `250/M'` and `±1000`, by five methods (exact Taylor with a rigorous tail; Bessel closed forms; periodic boxes in
  one, two and three dimensions), cross-checked against each other; 0 violations. The bound is tight as `t → 0` at
  `x = y`, `N = M` (worst ratio `1 − 1.6·10⁻²¹`); the exact small-`t` limit `≤ 1` on 9,473 configurations; away from
  `t → 0` the best ratios found are `0.99991` (`x = y`) and `0.913` (`x ≠ y`). It fails without the Hermitian
  hypothesis (three exact cases, for example `S = {1}`, `h(1) = 1`, `t = 4`, `x = 3`: `|E| = 32/3 > 8`) and with
  `R_N`, `R_M` in place of `R_{N+1}`, `R_{M+1}`.
- Its own limits, stated by it: no Lean elaboration (coercions, `star`, `Nat.iterate`, `Finset.image₂` read by
  reading), Gaussian-rational coefficients only, `d ≤ 3`, `p + q ≤ 9`, `N, M ≤ 5`; the Taylor rounding allowance is
  an estimate, the FFT values are double precision; 13,071 large-`|t|` checks rely on unitarity. Process, stated by
  it: a first RES-M run with an absolute rounding allowance produced spurious "violations" at `|t|M' = 10⁻⁹` and a
  cross-check ran at the wrong precision; both fixed and all parts re-run; the reported figures are from the final
  code.

| # | Finding (lead's words) | Severity | Answer |
|---|---|---|---|
| C1 | RES-M has no slack (supremum of the ratio is 1, approached as `t → 0` at `x = y`, `N = M`, and for all `N`, `M` when `H = αI`): a proof cannot lose a constant; a certificate evaluating the radius in floating point must round up. | MINOR | Agreed; no change. The route will use Taylor's remainder in integral form with the Cauchy–Schwarz inequality exactly. No checker uses RES-M; a certificate kind that does (later work, statement 3 of the prose) must state in its contract that the radius is rounded up. |
| C2 | SPLIT-G is true under either reading of `star` on `GaussianInt` (with a trivial `star` the hypothesis becomes `c(−z) = c(z)` and the star-free identity holds), so neither numerics nor a proof would catch a wrong instance; the fidelity reviewer should confirm `star` is the conjugation. | MINOR | Settled by the lead at the pin (scratch file `star-check.lean`): `#synth Star GaussianInt` gives `Zsqrtd.instStar`; `star ⟨1, 2⟩ = ⟨1, −2⟩` by `decide`; `(star ⟨3, 5⟩).im` evaluates to −5. The SPLIT sanity record agrees independently (plants G-b and G-c, star moved or dropped, are refuted by `5 + 10i ≠ 5 − 10i`). No change. |
| C3 | `M` is a depth in RES-M but the hopping mass in the prose of FRG-T and `hopMass`; readers may conflate them. | MINOR | Agreed (also A2); clarification CS-b (1). The frozen names stay. |

## 4. Clarifications (added to `docs/statements.md`; no statement changes)

CS-a (CHEB): (1) the sentence on one-pair stencils (A1) and its replacement; (2) the degenerate cases (A3); (3) the
labels (A4); (4) the origin in CHEB-N and CHEB-R (A5); (5) CHEB-X at `R' = 0` (A6); (6) the sign convention (A7); and
the settled parse (B3). CS-b (SPLIT): (1) the two meanings of `M` (A2, C3); (2) the settled `star` (C2); (3) no slack in
RES-M (C1). The text is in `docs/statements.md` after each batch's prose.

## 5. Process notes (also in `docs/progress/2026-11-30-session20-log.md`)

- Referee A wrote into the repository: a command of the form `cd <its directory> && (job 1) & (job 2) & wait` ran its
  second job in the shell's working directory, which was the repository, because `&` binds more loosely than `&&`; the
  job could not find its script and wrote a two-line error file `out_chebM_resM.txt` into the repository root at
  15:14:07Z. The lead found it through the stop hook's report of an untracked file, kept a copy (SHA-256
  201568fa…6df4), told the referee, and removed it; the referee reran the job from its own directory. The frozen
  commit, which the referees read through `git show`, was not affected, and the file computed nothing. Referee A also
  reports reading `lakefile.toml` and `lean-toolchain` from the working tree and running `git status --short` at its
  start (which may refresh git's index cache); no finding rests on those reads.
- Referees A and C each stopped and reran first runs after defects in their own code (A: a generator that looped for
  `d = 1`; C: a rounding allowance and a cross-check precision); the reported results are from the completed reruns.
- The lead, during the referee window, ran `lake env lean` from the repository root on three scratch files (the CHEB
  route's Mathlib names, the elaboration of B3, the `star` check of C2) and checked CI and drafted these answers in the
  scratchpad. Nothing was written in the tree and nothing was built, but rule 4 asks for no activity on the tree while
  referees run: recorded as a deviation of the lead.

## 6. What these reviews do and do not establish

They establish, at the level of one blind fidelity reading and two independent numerical computations (three for the
overlap), that the ten frozen statements say what the prose says and are true on every case computed; no statement is
changed. They do not prove anything. The proofs are owed, on a route the lead writes after these answers are stamped
(one route document per batch under `docs/`), with a route referee, a full isolated replay and post-proof reviews. The
referees are instances of the lead's model family, not humans or other model families.
