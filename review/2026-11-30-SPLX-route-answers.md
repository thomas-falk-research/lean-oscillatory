<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch SPLX: answers to the route referee (2026-11-30, session 20)

Written by the lead, in the lead's words (lessons 46). One referee from a fresh context, of the lead's model family,
reviewed the proof route of batch SPLX on the commit ba515dd (`docs/proof-SPLX.md`, the blueprint
`Blueprint/StationaryLeadingExtremum.lean`, the compiled assembly and the compiled parts X1 and X2, the frozen
statements, the SPL and SPL-N tools, and the exact check `numerics/review/splx_exact_checks.py`), reading files with
`git show` only; brief df989c81…4e83 (digest recomputed by the referee), 05:25:04Z–05:36:37Z (its record). It read
nothing under `review/` or `docs/progress/`, wrote nothing in the repository, and ran read-only Lean probes in its
own scratch directory (none containing `sorry`, each using the three standard axioms). The tree was frozen while it
ran (HEAD ba515dd; the parts written meanwhile stayed in scratch, rule 1).

**Outcome: X1 to X6 and the assembly SOUND; no FATAL, no MAJOR; one MINOR (M1), six NIT.**

Evidence the referee produced, in brief: the exact check re-run from a byte-identical copy (SHA-256 3b0dffca…, RESULT
PASS in both modes, output identical to the committed record); its own exact re-implementation from the route text,
which reproduces the bounds of `G1_bounds`, `G2_cell_upper` and `encl` as identical fractions, and a second,
structurally different certificate (centre of κ₊ built from the series of E and F, Euclidean radii throughout) that
also passes with tighter bounds; a 60-digit computation (two methods for F, agreeing to about 10⁻⁶¹) placing the true
`G₁(a) ≈ 4.086·10⁻¹³` and `G₁(b) ≈ −2.781·10⁻¹⁴` inside the certified intervals, `max G₂ ≈ −0.586` on `[A, B]` (bound
−0.348), `max ‖κ₂‖ ≈ 0.547` there (bound 1.25), and `max ‖κ₊‖ ≈ 0.7218474` outside `[A, B]` on `[0, 8]`, 1.27·10⁻⁴
below q; and scratch Lean proofs of X3, X6 and the real-analysis half of X5, and an X4-style kernel checker with a
negative control, all compiling in seconds.

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| M1 | MINOR | The route takes `κ₊′ = κ₁`, `κ₁′ = κ₂` and `‖κ₂‖ ≤ 2/x` "from SPL-N N4 (`splnSecond`)", but `SplnSecondFacts` is an existential, so the explicit `splxK1`, `splxK2` cannot be obtained from it; X5 also needs `κ₂′ = −iE`, which N4 does not give. | Accepted; the route text is revised (notation paragraph): `splKer_hasDerivAt_kernelPos splnT_fresnelFacts x` gives `κ₊′ = splxK1` literally, `κ₁′ = κ₂` is re-proved as in `splnSecond`'s proof, `κ₂′` comes from `splValue_prim_hasDerivAt`, and the bound from `splnT_fresnelFacts`. The parts as proved already do exactly this (X4/X5: its own derivative lemmas; X6: `splxD_hasDerivAt_kernelPos`, `splxD_hasDerivAt_K1`). No proposition changes. |
| N1 | NIT | "Radii in the ℓ¹ norm" is mislabelled: r₀, r₁, r₂ bound Euclidean norms; ℓ¹ enters only as an upper bound for the centres' norms and the `s`-terms. | Accepted; reworded. The formula was correct as written. |
| N2 | NIT | `U_m` is described only in words. | Accepted; written out. |
| N3 | NIT | `L` denotes both `fresnelLimit` and the value bound. | Accepted; the route now writes `L₋` for the value bound, as the blueprint does. |
| N4 | NIT | `HasDerivAt.norm_sq` and `HasDerivAt.inner` are not in the import closure of SPL-N's Taylor module; `MathlibNames.lean` imports all of Mathlib, so it cannot show such a gap. | Noted. The X6 part imports `OscInt.Front.StationaryLeadingSharpFinal` and proves the derivatives through the real and imaginary parts, so it uses neither. |
| N5 | NIT | `norm_image_sub_le_of_norm_deriv_le_segment'` is one-sided and awkward for `\|x − m\| ≤ h`. | Noted; the X4/X5 part uses `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on the cell, as the referee suggests. |
| N6 | NIT | The exact check's control "bracket shifted right" is detected only through its second disjunct, which repeats the control "G′(a) sign reversed". | Accepted as a weakness of that control; the script is not edited (it is the record of a run, hashed in its output). The PASS does not depend on it. In Lean, the negations of the kernel checks of X1 and X2 at perturbed thresholds are decided `false` (session log), and the X4/X5 part's own reversed tests fail. |

These answers change no statement and no blueprint proposition. The route referee is an instance of the lead's model
family, not a human or another model family.
