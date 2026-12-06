# Batch USIM: witnesses and planted controls by exact computation (docs/lessons.md, rules 8 and 9)

Written by the lead on 2026-12-05 (session 23), against the DRAFT statement of `OscInt/Statements/UserSim.lean` (not
frozen; SHA-256 `22a88539670a1299d86f0f86cc46f7a82266eca7c28ddc9eb0aa7d3d40386041` when the scripts ran). The four
scripts ran from 2026-12-05T16:22:11Z to 2026-12-05T16:22:11Z UTC (start and end read from `date -u`), each with exit
code 0. The interpreter, platform and command line are in `environment.txt`. Everything is the standard library: exact
integers and `fractions.Fraction`, with no floating-point step in any verdict or endpoint. The scripts are copied here
as `.txt` files. To run them, put them in one directory under their `.py` names, since they import each other. Their
outputs are `derive.out`, `oracle.out`, `endpoints.out`, `plants.out` and `plants.json`. SHA-256 sums are in
`SHA256SUMS.txt`.

## What the four scripts do

- `derive.py.txt` transcribes the frozen definitions `gaussWalk`, `gaussTaylorNum`, `gaussMass` and `hopRadius`
  (`OscInt/Statements/FiniteRangePropagation.lean`) for `d = 1` literally. It prints the HOP-E data for the batch's
  model (`D = 6`, `c(0) = −2`, `c(+1) = 6 − 3i`, `c(−1) = 6 + 3i`, `a = 1`, `b = 5`, `y = −2`, `x = −1`) at the degrees
  `N = 6` to `10`: `A_N(−1)`, the denominator, the mass, the radius and the centre.
- `oracle.py.txt` is a second, independent computation of the true amplitude. For the stencil `h(0) = h₀` real,
  `h(+1) = p`, `h(−1) = conj p`, the Fourier representation and the generating function of the Bessel functions give
  `u(t, y + n) = e^{i t h₀} (i t p)ⁿ Σ_k (−|p|² t²)^k/(k! (k + n)!)` for `n ≥ 0`, and the mirror formula with `conj p`
  for `y − n`. The series in `k`, and those of `cos(t h₀)` and `sin(t h₀)`, alternate with decreasing terms here. Each
  is bracketed by two consecutive partial sums in exact rationals, and the brackets are combined by exact interval
  arithmetic. It prints the box for the batch's amplitude and its width (`2.5 · 10⁻³⁹`).
- `endpoints.py.txt` computes the statement's endpoints from `derive` at `N = 8`: `Re P ∓ r` and `Im P ∓ r` rounded
  outward (floor and ceiling) to multiples of `10⁻⁹`; then, as both lower ends are positive, the sums of the squares of
  the lower ends and of the upper ends, rounded outward to multiples of `10⁻¹⁰`. It checks that each rounding is
  outward, that each width is at most `10⁻⁶`, and that the oracle box lies inside every clause. It prints the distance
  of the oracle value to each end.
- `plants.py.txt` evaluates each mutation of the model or of the conclusion against two rigorous enclosures of the
  mutant's true amplitude:
  - (O) the oracle above;
  - (H) HOP-E (proved: `OscInt.API.hopEntry`) applied to the mutant model at `N = 12`, in exact rationals.

  A finite box (open or periodic ends) has no HOP-E instance. Its enclosure is the exact order-30 Taylor polynomial of
  the finite Hermitian matrix plus the remainder `(|t| m)^{31}/31!`, where `m` is the largest row sum of
  `|Re| + |Im|` of the entries, an upper bound of the operator norm. A row's verdict is FALSE when the enclosure lies
  outside one clause of the claim (the clauses are named in `refuted_by`). It is TRUE when the enclosure lies inside
  every clause. The script reports every row where (O) and (H) disagree or either is undecided. There is none.

## Results (`endpoints.out`, `plants.out`)

- Witness: `A₈(−1) = 2917798169286576 + 4976296804995312 i`, denominator `26453952000000000`,
  `P = (60787461860137 + 103672850104069 i)/551124000000000`, mass `10/3`, radius `4/55801305 ≈ 7.17 · 10⁻⁸`. At
  `N = 7` the radius is `2/2066715`, and `2r ≈ 1.94 · 10⁻⁶` exceeds the required width. Degree 8 is the least that
  meets it.
- The ends are the literals of the statement file (`110297178/10⁹` is printed in lowest terms as `55148589/500000000`,
  and `475514366/10¹⁰` as `237757183/5000000000`). The widths are `1.45 · 10⁻⁷`, `1.44 · 10⁻⁷` and `8.63 · 10⁻⁸`. The
  oracle value `0.11029725092 + 0.18811166010 i`, with `|u|² ≈ 0.047551480`, lies at least `7.08 · 10⁻⁸` from every
  real or imaginary end and `4.26 · 10⁻⁸` from both probability ends.

| Mutation | Verdict | Clauses that reject it |
|---|---|---|
| none (positive control) | true | — |
| physical sign not flipped (`h = +h_phys`) | rejected | Re, Im |
| time `−1/5` | rejected | Re, Im |
| diagonal term dropped; diagonal sign alone not flipped; hopping sign alone not flipped | rejected | Re, Im |
| orientation swapped (`h(+1) ↔ h(−1)`) | rejected | Re, Im |
| source and detector swapped; detector `−3`; datum `δ₀` with detector `−1` | rejected | Re, Im |
| detector `−2` or `0`; time `2/5` or `0`; datum `2δ₋₂`; hopping doubled | rejected | Re, Im, probability |
| complex conjugate amplitude | rejected | Im |
| real and imaginary parts swapped | rejected | Re, Im |
| offset set `{0, +1}` (backward hop missing; exact solution `u(t, y + 1) = e^{i t h₀} i t h(+1)`) | rejected | Re, Im, probability |
| open box `{−2, −1}` or `[−4, 0]`; periodic ring of 3 sites | rejected | Re, Im, probability |
| periodic ring of 7 sites `[−5, 1]` | rejected | Re |
| endpoints at `P₈` with no radius | rejected | Re, Im, probability |
| real interval shifted by its width | rejected | Re |
| centre without `N!` | rejected | Re, Im |
| probability interval narrowed to its midpoint `± 10⁻¹⁰` | rejected | probability |
| `H_phys` kept and time reversed (rule (b)) | true: the same amplitude, not a mutation | — |
| translation of the whole problem (datum `δ₀`, detector `+1`) | true: the same amplitude | — |
| every endpoint moved inward by `10⁻⁹` | true: a strengthening | — |
| open box `[−5, 1]` or `[−6, 2]`; periodic ring of 12 sites | NOT DETECTED | — |

The physical sign, the time sign, the orientation and the conjugation are each rejected by the real and imaginary
clauses only. A probability-only statement would not have seen them. The three NOT DETECTED boundary rows are true
statements about other models: their boundary is at least three hops from the source and the detector, and its effect
on `u(1/5, −1)` is below the width. Open, infinite and periodic domains are distinct propositions; this statement is
about the infinite lattice only, and these rows show how little of the domain one amplitude constrains.

## What this record is not

The verdicts are exact computations on the mathematical content of each mutated proposition, not compiled Lean
witnesses. A compiled refutation of a mutated statement would be an instance of HOP-E for a nearby model written
before the freeze, which rule 1 keeps out. The correspondence between the Lean text and the claim object `CLAIM` of
`plants.py.txt` is by reading. The endpoints are the literals of the statement file, checked by eye and by
`endpoints.out`. The closed form of the oracle is classical but is not proved in the repository. It is a test oracle
only. The finite-box rows rest on the remainder bound for a Hermitian matrix, and every finite matrix built here is
Hermitian by construction. The orientation and sign facts the Lean text relies on (`hopApply` at `−1`, the values of
`h`, Hermiticity, the datum's source and detector values) are compiled in `OscInt/Front/UserSimSanity.lean`.
