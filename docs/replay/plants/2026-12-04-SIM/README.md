# Batch SIM: planted controls by exact computation (docs/lessons.md, rules 8 and 9)

Written by the lead on 2026-12-04 (session 22), against the DRAFT statements of `OscInt/Statements/SimEntry.lean`
(not frozen; SHA-256 `7f7e2089a5c003547e546996e3dd501fa2565f08e45657444044e6d459d7cd7a` when the scripts ran). Both
scripts ran from 2026-12-04T13:28:34Z to 2026-12-04T13:28:34Z UTC (start and end read from `date -u`), each with exit
code 0; interpreter and library versions in `environment.txt`. The scripts are copied here as `.txt` files; their
outputs are `derive.out`, `plants.out` and `plants.json`; SHA-256 sums in `SHA256SUMS.txt`.

## What the two scripts do

- `derive.py.txt` transcribes the frozen definitions `gaussWalk`, `gaussTaylorNum`, `gaussMass` and `hopRadius`
  (`OscInt/Statements/FiniteRangePropagation.lean`) for `d = 1` literally, in exact integer and `Fraction` arithmetic,
  and prints the HOP-E data (`A_N(+1)`, denominator, centre, mass, radius, `|P|`, the two squared ends, the width) for
  the batch's model at `N = 2` and `N = 8`. These are the numbers of SIM-ENTRY-2 and SIM-ENTRY-8.
- `plants.py.txt` evaluates each mutation of the model or of the conclusion against a rigorous enclosure of the true
  amplitude: the closed form `u(t, x) = (σ i)^x J_x(2t|h|)` on the chain with hopping `h` on `±1` (`σ` the sign of `h`;
  generating function of the Bessel functions), with `J_n` bracketed by two consecutive partial sums of its alternating
  series in exact rationals (terms decrease since `|2th| ≤ 1` in every row), and `mpmath` 1.3.0 at 50 digits as a
  second, floating check. Rows without a Bessel form use an exact argument: time `0` (`u(0) = δ₀`), datum `2δ₀`
  (linearity), datum `δ₊₁` (translation), offset set `{+1}` (the explicit solution `u(t, k) = (it)^k/k!`, `k ≥ 0`, unique
  by FRG-E). A row's verdict is FALSE when the enclosure of the true value lies outside one clause of the mutated
  statement (the clause is named in `refuted_by`), TRUE when it lies inside every clause.

## Results (`plants.out`)

| Mutation | SIM-ENTRY-2 | SIM-ENTRY-8 |
|---|---|---|
| none (positive control) | true | true |
| detector `0`, `+2` | rejected | rejected |
| detector `−1` | NOT DETECTED (true: mirror symmetry) | NOT DETECTED (true) |
| time `1/5`, `0` | rejected | rejected |
| time `−1/10` | rejected (imaginary part only) | rejected (imaginary part only) |
| hopping `2` | rejected | rejected |
| hopping `−1` (`H_phys` read as `H`) | rejected (imaginary part only) | rejected (imaginary part only) |
| datum `δ₊₁`, `2δ₀` | rejected | rejected |
| offset set `{+1}` (opposite hop missing) | NOT DETECTED (true: `u = i/10` exactly) | rejected |
| centre without `N!`; denominator `20`; real and imaginary parts swapped; interval `(1/10)² ± 10⁻⁶` | rejected | — |
| SIM-ENTRY-8 interval shifted by its width | — | rejected |

The two NOT DETECTED rows are true weakenings or true variants that no data can refute: the detector `−1` gives the
same proposition up to the mirror `x ↦ −x`; the one-sided stencil happens to have `u(1/10, +1) = i/10`, inside the
SIM-ENTRY-2 box. Both are recorded in `docs/statements.md`, "Batch SIM".

## What this record is not

The verdicts are exact computations on the mathematical content of each mutated proposition, not compiled Lean
witnesses: a compiled refutation of a mutated SIM statement would be an instance of HOP-E for a model one mutation away
from the batch's, written before the freeze, which rule 1 keeps out. The correspondence between the Lean text and the
claim objects `C2`, `C8` of `plants.py.txt` (centres, radii, ends) is by reading: the endpoints are the literals of the
statement file, checked by eye and by `derive.out`. The Bessel closed form is classical but is not proved in the
repository; it is a test oracle only.
