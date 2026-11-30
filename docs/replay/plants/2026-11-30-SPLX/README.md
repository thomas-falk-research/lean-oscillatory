# Batch SPLX: planted controls of the sanity layer (docs/lessons.md, rules 8 and 9)

Written by the SPLX sanity agent on 2026-11-30, against the DRAFT statements (not frozen). Agent run 2026-11-30T00:47:04Z
to the end time in the final report; generator run 2026-11-30T01:14:37Z to 01:18:25Z UTC, exit code 0 (Python 3.13.18).
The draft statement text was not changed:

- `OscInt/Statements/StationaryLeadingExtremum.lean`, SHA-256
  0f2fd4ab4d92410b90323b5ce89e0d82df7f99e699b2af04ee65d0447f7462f9 at the start of this work (00:47:04Z) and at its
  end. The generator reads the statement text from a byte-identical copy (`work/stmt/StationaryLeadingExtremum.lean`);
  the module itself is the repository's built `.olean` (built 00:34:18Z, after the source's last change at 00:32:59Z).
  Repository HEAD (read with `git log` only): `67704f8` at the start; during the run the lead committed `5c4b910`,
  `1dffc7f`, `354255a`, `48adda1`, which change no Lean file and not the statement file (`git log --stat`).
- Sanity layer `StationaryLeadingExtremumSanity.lean` (intended module `OscInt.Front.StationaryLeadingExtremumSanity`,
  namespace `OscInt.API.StationaryLeadingExtremumSanity`; 68 theorems, no definitions: 36 unconditional (form A), 32
  conditional (form B)), SHA-256 96d670bd70fdba051cef9d0861e89b786d0ed8dda464c5ba9a48501f61d2eae6. Compiles with no
  output (`sanity-compile.out`). Guard on a scratch copy: `sanity-guard.out` (0 violations, 68 theorem declarations).
  `#print axioms` of all 68 theorems and `#check` of every name used: `names-and-axioms.out` (68 lines, each
  `[propext, Classical.choice, Quot.sound]`; no error, no warning).
- Generator `plants_splx.py.txt` (= `work/plants_splx.py`), SHA-256
  682da96b6537930556c2079470f264d05fa77576f28c002fd8b3b1c9c7e684ca.

Harness. Every compile is the brief's command, from `/home/user/lean-oscillatory`:
`nice -n 10 lake env lean -DautoImplicit=false FILE` (Lean 4.35.0, Mathlib 56a005855ea1), one Lean process at a time.
Unlike batches SPL-N and PRP, the sanity layer is not compiled into a scratch library: each generated file imports
only the three repository modules the sanity layer imports (`OscInt.Statements.StationaryLeadingExtremum`,
`OscInt.Front.StationaryLeadingSharpSanity`, `OscInt.Front.StationaryLeadingSharpFinal`) and carries verbatim copies
of exactly the unconditional sanity declarations it uses (the dependency closure, computed by the generator, in the
order of the sanity file). Nothing in the repository was written; no `lake build`, `make`, `leanchecker` or replay was
run. The generic cell checker was not used anywhere.

Method (as batches SPL-N and PRP). For each plant: `ok-` = unplanted copy `P_<Statement>` followed by renamed copies
(`P_…`) of every sanity theorem that names that statement constant, after their unconditional dependencies; it must
compile. `plant-` = the same with ONE textual replacement in the statement copy; its rejection by the copied scripts is
recorded and never counted as a detection. `witness-` = the planted copy and compiled theorem(s), each followed by
`#print axioms`; a witness counts only if it compiles and every theorem in it depends on a subset of propext,
Classical.choice and Quot.sound (checked by the generator). Kinds:

| kind | compiled evidence | outcome |
|---|---|---|
| `not` | ¬ planted, from proved repository theorems and unconditional sanity data | DETECTED |
| `rel` | unproved SPLX draft → ¬ planted | NOT DETECTED (refuted only relative to an unproved draft) |
| `weak` | draft → planted | TRUE WEAKENING |
| `equiv` | draft → planted and planted → draft | TRUE WEAKENING, EQUIVALENT (not detectable) |
| `strong` | planted → draft | NOT DETECTED (a strengthening) |
| `char` | planted → what a detection would have to refute | NOT DETECTED (characterised) |

No file proves, or uses a proof of, SPLX-M, SPLX-V, SPLX-K or SPLX-B. Proved repository theorems used by witnesses
(through the sanity layer): SPL-NU `splKernelCap`, SPL-NL `splKernelLower`, SPL-NK `stationaryLeadingSharp`, SPL-NC
`stationaryLeadingSharpness`, SPL-K, SPL-A, SPL-S (through `spln_kernel_large`), the SPL-N branch facts
`OscInt.SPLNAux.splnSmall` and `OscInt.SPLNAux.splnTail`, and the SPL and SPL-N sanity layers.

## Outcome

30 plants, at least one unconditional detection per statement: 16 DETECTED (M-a, M-e, M-g, M-l, V-a, V-b, V-j, K-b,
K-c, K-e, K-f, B-a, B-b, B-e, B-h, B-k); 5 NOT DETECTED (M-c, V-f, K-a refuted only relative to an unproved SPLX draft;
M-b characterised; V-d a strengthening); 9 TRUE WEAKENINGS (M-j, M-k, V-c, V-i, K-d, B-c; and M-f, M-h, B-f, which are
moreover EQUIVALENT to the draft, both directions compiled; K-d is moreover proved outright, it is SPL-NK). All 30
unplanted copies compile (identical output `exit code 0`); all 30 planted copies are rejected by the copied scripts
(script-only, not counted; for the nine weakenings the rejection is of a true statement). Warnings (unused binders
`g₁`, `g₂` in the planted definition) appear only in `plant-`/`witness-` files of K-e and B-h, and linter warnings in
`plant-M-e`; all witness files exit 0.

| plant | statement | mutation | outcome | evidence |
|---|---|---|---|---|
| M-a | SPLX-M | bracket `(a, b)` ↦ `(0, 1/2)` | DETECTED | proved branch fact `\|κ₊\| ≤ 11/16` on `[0, 1/2]` < SPL-NL's value (`splx_no_maximiser_small`) |
| M-b | SPLX-M | bracket ↦ `(0, 1)` | NOT DETECTED | compiled: plant → a maximiser in `[1/2, 1)` with `\|κ\| > 72197399/10⁸`; refuting it needs a cell bound on `[1/2, 1)` (not proved; forbidden to this agent); decimal `max \|κ\|` on `[1/2, 1]` ≈ 0.6294, so false |
| M-c | SPLX-M | bracket ↦ `(b, 2b − a)` (shifted right by its width) | NOT DETECTED (rel. to SPLX-M) | compiled: SPLX-M → every positive maximiser in `(a, b)`; decimal `b − x* ≈ 4.6·10⁻¹⁴`, so false |
| M-e | SPLX-M | iff: disjunct `x = −x*` dropped | DETECTED | `\|κ\|` even and a maximiser is nonzero (`splx_iff_needs_neg`, `splx_maximiser_facts`) |
| M-f | SPLX-M | `∃ x*` ↦ `∃! x*` (bracket, iff kept) | TRUE WEAKENING, EQUIVALENT | draft → plant (a second point with the clause is `x*` by the iff) and `ExistsUnique.exists` |
| M-g | SPLX-M | bracket dropped, `∃` ↦ `∃!` (unique maximiser over ℝ) | DETECTED | `−x*` satisfies the same clause and `x* ≠ 0` (SPL-NL) |
| M-h | SPLX-M | bracket ↦ `(−b, −a)` | TRUE WEAKENING, EQUIVALENT | `x* ↦ −x*` both ways (`\|κ\|` even, iff symmetric) |
| M-j | SPLX-M | bracket ↦ `(1/2, 4)` (weakened) | TRUE WEAKENING | draft → plant (`1/2 < a`, `b < 4`) |
| M-k | SPLX-M | iff ↦ its reverse implication only | TRUE WEAKENING | draft → plant; plant ↔ "a maximiser lies in `(a, b)`" (the reverse implication is vacuous, `splx_iff_reverse`) |
| M-l | SPLX-M | iff: third disjunct `x = 0` added | DETECTED | `\|κ(x*)\| = \|κ(0)\| = 0` against SPL-NL |
| V-a | SPLX-V | `U` ↦ `72197399/10⁸` (below SPL-NL's value) | DETECTED | a maximiser has `\|κ\| > 72197399/10⁸` (SPL-NL) |
| V-b | SPLX-V | `L` ↦ `360987/500000` (SPL-NU's cap), strict | DETECTED | proved SPL-NU (the planted window is also empty, `U < 360987/500000`) |
| V-c | SPLX-V | strict `L <` ↦ `L ≤` | TRUE WEAKENING | draft → plant |
| V-d | SPLX-V | `≤ U` ↦ `< U` | NOT DETECTED (strengthening) | compiled: plant → draft; decimal `U − \|κ(x*)\| ≈ 2.65·10⁻¹⁵ > 0`, so the plant is true too |
| V-f | SPLX-V | window `(L, U]` ↦ `(U, U + 10⁻¹⁴]` (shifted up by its width) | NOT DETECTED (rel. to SPLX-V) | compiled: SPLX-V → every maximiser has `\|κ\| ≤ U`; decimal value `L + 7.3·10⁻¹⁵`, so false |
| V-i | SPLX-V | maximiser clause dropped | TRUE WEAKENING | draft → plant |
| V-j | SPLX-V | bracket ↦ `(4, 5)` | DETECTED | proved tail fact `\|κ₊\| ≤ 277/400` on `[4, ∞)` < SPL-NL's value (`splx_no_maximiser_tail`) |
| K-a | SPLX-K | constant `U` ↦ `L` (below the supremum) | NOT DETECTED (rel. to SPLX-V) | compiled: SPLX-V and proved SPL-A → ¬ plant (`splx_set_bounds_kernel`) |
| K-b | SPLX-K | constant ↦ `72197399/10⁸` | DETECTED | proved SPL-NC at `c = 72197399/10⁸` |
| K-c | SPLX-K | `0 < λ` ↦ `0 ≤ λ` | DETECTED | `λ = 0`: `0^{−3/2} = 0`, `\|R(G_1, 0)\| = √(2π)` |
| K-d | SPLX-K | constant ↦ `360987/500000` | TRUE WEAKENING | draft → plant (`splx_tight_sharp`); plant = proved SPL-NK |
| K-e | SPLX-K | `SplAmplitude` dropped | DETECTED | the constant `1`, zero derivatives, `λ = 1`: `\|R\| = √(2π) > 0` |
| K-f | SPLX-K | `λ^{−3/2}` ↦ `λ^{−1/2}` | DETECTED | `G_{1/2}`, `λ = 1/16`: plant `≤ 2.74`, `\|R\| ≥ 4.8` |
| B-a | SPLX-B | `IsLeast` ↦ `IsGreatest` | DETECTED | the set is closed upwards (`splx_set_not_isGreatest`) |
| B-b | SPLX-B | `0 < λ` ↦ `0 ≤ λ` in the set | DETECTED | the planted set is empty (`G_1` at `λ = 0`) |
| B-c | SPLX-B | `IsLeast` ↦ `∈ lowerBounds` | TRUE WEAKENING | draft → plant |
| B-e | SPLX-B | `λ^{−3/2}` ↦ `λ^{−1/2}` in the set | DETECTED | `\|κ(x*)\| ≤ 360987/500000` (SPL-NU) is not in the planted set (`G_{1/2}`, `λ = 1/16`) |
| B-f | SPLX-B | maximiser clause dropped | TRUE WEAKENING, EQUIVALENT | draft → plant; plant → draft through proved SPL-A: `IsLeast` puts `\|κ(x*)\|` in the set, and every element bounds `\|κ\|` |
| B-h | SPLX-B | `SplAmplitude` dropped in the set | DETECTED | the planted set is empty (`splx_set_needs_amplitude`) |
| B-k | SPLX-B | least element `\|κ(x*)\|` ↦ `7/8` | DETECTED | `7/8` is in the set but not least: `360987/500000` is in it (proved SPL-NK) |

Why five plants are not detected. M-c, V-f and K-a move the bracket or the value across the draft's own location or
value; refuting them needs SPLX-M or SPLX-V themselves (an enclosure of the maximiser to `10⁻¹²` or of the maximum to
`10⁻¹⁴`), which the proved theorems do not give: they give only `|κ| ≤ 0.721974` everywhere and `|κ(8123/5000)| >
0.72197399`. Each is refuted by a compiled theorem relative to the unproved draft, which rule 9 does not count. M-b
needs `|κ| ≤ 72197399/10⁸` on `[1/2, 1)`, a cell bound on `[1/2, 4]` that no proved fact gives and that the brief
forbids this agent to prove. V-d is a strengthening, true by the decimal evaluation, so no datum refutes it.

Equivalences recorded (what the drafts cannot see):
- M-f: `∃!` adds nothing to SPLX-M (the bracket and the iff already force uniqueness of the point named).
- M-h: the sign of the bracket is a convention; SPLX-M with `(−b, −a)` is the same proposition.
- B-f: the explicit maximiser clause of SPLX-B is redundant given the proved SPL-A.

Every hypothesis-like ingredient bites (sanity layer, form A, unconditional): the maximiser clause
(`splx_zero_not_maximiser`), the bracket (`splx_bracket_swapped_empty`, `splx_no_maximiser_small`,
`splx_no_maximiser_tail`), the value clauses (`splx_value_window_bite`), the `iff` (`splx_iff_needs_neg`,
`splx_iff_forward_bite`; its reverse implication is vacuous, `splx_iff_reverse`), `0 < λ`
(`splx_tight_conclusion_fails_lam_zero`, `splx_set_needs_pos_lam`), `SplAmplitude` (`splx_tight_amplitude_bite`,
`splx_set_needs_amplitude`), the constant (`splx_tight_constant_bite`), `IsLeast` (`splx_isLeast_bite`,
`splx_set_not_isGreatest`). The plants M-a, M-e, M-g, M-l, V-a, V-b, V-j, K-b, K-c, K-e, K-f, B-a, B-b, B-e, B-h, B-k
confirm them inside the statements.

## Exploratory numerics (`numerics/`)

`splx_kappa.py.txt` (stdlib Python, `python3 -I`, 90-digit decimal arithmetic, π by Machin's formula, truncated
power series; not an enclosure, nothing depends on it), output `splx_kappa.out`: `x* ≈ 1.62460061793240039661`,
`x* − a ≈ 6.81·10⁻¹³`, `b − x* ≈ 4.64·10⁻¹⁴`, `G′(a) ≈ 4.086·10⁻¹³`, `G′(b) ≈ −2.781·10⁻¹⁴` (`G = |κ₊|²`),
`G″(x*) ≈ −0.5998`, `|κ(x*)| ≈ 0.7219739989980173466`, `|κ(x*)| − L ≈ 7.35·10⁻¹⁵`, `U − |κ(x*)| ≈ 2.65·10⁻¹⁵`;
`|κ(8123/5000)| ≈ 0.72197399899794`; max of `|κ|` on the grid `{i/1000 : 500 ≤ i ≤ 1000}` ≈ 0.62943 (at `1`);
`|κ(4)| ≈ 0.63863`; `|F(∞)|/2 ≈ 0.62666`. These agree with the enclosures the packet record reports for `G′(a)`,
`G′(b)` and `G″`. They are used only to say that NOT DETECTED plants are false (or, for V-d, true).

## Generator log

`SUMMARY.txt` is the verbatim generator log, with start and end times.

## File hashes (SHA-256)

`SHA256SUMS.txt` in this directory, written after the run by `sha256sum`, covers every other file here.
