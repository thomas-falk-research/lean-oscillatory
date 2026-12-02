# Notes on `resg_checks.py` (written before any run)

The program was never executed, in whole or in part, by its author: no function of it was called, no draft of it
was run. It was only byte-compiled (`python3 -I -W error -m py_compile`) and read. The only snippets executed were
about library behaviour (`Fraction(0)**0 == 1`, `str(Fraction)`, `math.comb`, `'%d.%d.%d' % sys.version_info[:3]`,
sorting of tuples), none computing a quantity of the test.

Lines 2 to 4 of the file are empty (for the licence header); nothing depends on line numbers. The SHA-256 printed in
the header is computed at run time, so it changes with the header.

## Deviation from the brief, on purpose

The brief proposed the l2 tail bound `‖u(t) − p_K‖ ≤ Σ_{k>K} (|t|M)^k/k! ‖f‖`. That is not a machine-checked
statement. The decisions use instead the per-site FRG-T (machine-checked) on a finite set `X` of sites, with the
factor `ceil(√|X|)`; the radius is the brief's expression (with the geometric factor and a rational `M′ ≥ M`), which
is at least the FRG-T radius. Facts not among the machine-checked statements:

1. assumed (standard, Mathlib's definition of the `lp` norm): the l2 norm dominates the Euclidean norm of the
   restriction to a finite set of sites; coordinates of `finiteL2 d T c` are `c` on `T`, `0` elsewhere.
2. assumed (standard), for the control NC-herm only: `u(t,x) = (it)^x/x!` (`x ≥ 0`) is the solution of the shift.

The l2 tail bound is mentioned in the docstring as true but unused (it only enters the resolution remark).

## Revision for the third draft of the statements (GlobalResidual-v3.lean, SHA-256 f92c3a24…57e3)

Revised in place, still without any execution of any version. Changed: line G uses `E(s)` (`resEnergyUpTo`); line D
is split into D-F (`√D(δ + √F)`) and D-J (`√D δ + √(J/2)`), both required; identities Z7 (E(s) against the
convolution coefficients, E(1) = E, 0 ≤ E(s) ≤ E, monotone), Z8 (F, 0 ≤ F ≤ E/2), Z9 (D, J against an independent
polynomial integration, 0 ≤ J ≤ E·D, J + J_rev = E·D); two new fixed cases F21 (designed (b)) and F22 (designed (c)),
a second designed dual on F01 (designed (a)); guard G7 with the lead's exact values ((a): D·F = 1/3, J/2 = 1/4 = gap²;
(b): E = D = 1/3, F = 3/20, J/2 = 19/360, J_rev/2 = 1/360, gap² = 25/576; (c): gap 0, E = D = 1; plus F01 with
W = 1 + s²/2: gap² = D·F = 1/9). I recomputed all of these by hand and agree; the program raises if its exact
arithmetic disagrees. Unchanged: cases F01–F20, random cases, engine, guards G1–G6, line B, Z1–Z6, output rules.
Note that the two new fixed cases are placed after F20 and have no random draws of their own, but each case draws
its generic duals from the common stream, in case order, after all random cases are generated; so the random CASES
are those of the first version and the random DUALS of the random cases come later in the stream than before.

Controls replaced: NC-s (√(sE) → s√E) and NC-half (E/2 → E/8) no longer match the text; they are replaced by NC-Es
(√(s·E(s)) → s√E(s); F01 at s = 1/2 and 1/7), NC-F2 (F → F/2; F01 with W = 1 + s²/2), NC-Jq (J/2 → J/4; F01 with
W = 1 + s), NC-rev (J → J_rev; F21). NC-pair and NC-w0 (centre plants) are judged against the smaller of the two
upper bounds. NC-ext, NC-conj, NC-jk, NC-sign now plant into E(s); they fail on the same cases as before
(at s = 1 they coincide with the earlier plants). NC-e0, NC-herm, NC-bern, NC-div unchanged.

## Detection of the controls

All fourteen controls were designed by hand to fail with a gap of at least about 0.09 on a named fixed case
(docstring, section CONTROLS). None relies on luck, but none was confirmed by a run. NC-jk is the variant
`1/(j+k+2)` only.

## Run-time estimate (not measured)

One core, about 1 to 4 minutes. Dominant: the integer walks `W_k`, `k ≤ K`, of F16 (`d = 3`, `K ≈ 26`, about
10^6 Gaussian-integer products, 25 000 sites), F15 and the `d = 2` random cases (`K ≈ 35`, up to about 5·10^5
products each, about a third of the 40 random cases). `d ≤ 1` cases are negligible (`K ≤ about 55` at `|t|M = 6`).
The Fraction work (residuals, Gram matrices, the four-fold sum of J with (N+1)²(M+1)² terms per dual, planted variants, six or seven dual candidates per case) is small
because supports of candidates stay below about 250 sites. If the estimate is wrong it is wrong for the `d = 2`
random cases with `N = 5` Taylor candidates and all eight diagonal offsets.

## Places where I am less than sure it runs correctly

1. No part was run, so a `TypeError`/`KeyError` in a rarely taken branch is possible; it would print `CRASH` and
   `OVERALL FAIL`, never a false PASS. Branches I rechecked most: `d = 0` (site `()`), `T = []`, `S = []`, `t = 0`.
2. Type guards use `type(x) is Fraction`; every value is built from `Fraction` arithmetic, but one `int` slipping
   in (for example through a sum starting at an `int`) would raise a guard, not corrupt a result.
3. Guard G5 requires the support of `H^k f` computed with Fractions to equal that of the integer walk for `k ≤ 3`;
   both drop exact zeros, so they should agree, also when coefficients of `h` are zero (random models allow that).
4. The self-check "empty walk" (`sumset`) assumes `H^k δ ≠ 0` for the complex stencil, which holds (the symbol is not
   identically zero).
5. Random streams: only `randrange` is used, whose output for a given seed has been stable across CPython 3.x
   releases as far as I know; a different interpreter could give different random cases (still a valid test, but a
   different output).
6. Exact fractions in the output have denominators up to about 10^100 (scales 10^40 and 10^60); lines are long.
7. `K` is capped at 400 and the tolerance is 10^-30 (1 + ‖f‖); with the fixed and random data `K` should stay below
   about 60. A guard raises otherwise.
8. Equalities (F01, F02, the zero candidates F04, F15, F19) pass with margin 0 or about 10^-28; this is intended.
9. If the registrar's header changes line 1 or inserts a non-comment, nothing else is affected.
10. (Revision) `combine_D` now returns four values and the Gram-matrix helpers are new; they were re-read twice but,
    like the rest, never run. The cost of `J` and `J_rev` is at most 100·25 Fraction products per dual (N = 9, M = 4).
11. (Revision) Guard G7 compares exact rationals; if the lead's values and the program disagree the run stops with
    `GUARD VIOLATION`, which would need an explanation, not a silent change.
