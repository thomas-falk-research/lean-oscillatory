<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# OscInt documentation — oscillatory integrals, lattice dynamics and proof evidence

Start with the [researcher quickstart](researcher-quickstart.md) for a worked bound or the
[Lean integration guide](downstream.md) to use the library in a proof.
The [v0.8.0 archive](https://doi.org/10.5281/zenodo.24738728) contains 129 pinned statements.
This tree contains those 129 plus [sixteen later statements](#beyond-v080).
The statements are machine-checked. Statement fidelity has been reviewed by AI referees, not yet by a human expert.

## Where to start

| Research task | References |
|---|---|
| Choose a theorem for a phase or lattice | [Selection guide](which-theorem.md) · [Applications](applications.md) · [Explicit constants](which-theorem.md#6-explicit-constants) |
| Check assumptions, normalisation and quantifiers | [Mathematical statements](statements.md) · [Lean definitions](../OscInt/Statements/) · [Registry](../stamps/statements.json) |
| Use a Lean theorem | [Cookbook](cookbook.md) · [API index](api.json) · [Compiled snippets](../examples/api/Snippets.lean) |
| Check a numerical bound or investigate a refusal | [Python and Rust workflow](consumer/README.md) · [Strict certificate format](contract/certificate-v0.3.md) · [Acceptance evidence](acceptance/README.md) |
| Audit a proof or reproduce the checks | [Status and evidence](STATUS.md) · [Review limitations](../README.md#known-caveats) · [Toolchain](toolchain.md) |
| Cite a result or trace its mathematical sources | [Software citation](../README.md#how-to-cite) · [Prior art](prior_art.md) · [Annotated bibliography](references.bib) |
| Contribute or continue a working session | [Contributing](../CONTRIBUTING.md) · [Policy](policy.md) · [Rules](lessons.md) · [Handoff](HANDOFF.md) |

## Labels used throughout

The exact text and status of each label are in `statements.md` and `STATUS.md`.

- **S1.1–S1.3**: one-dimensional van der Corput bounds (first, second, third derivative), with amplitude.
- **S1.k**: the k-th derivative van der Corput bound.
- **S2.1**: non-stationary phase.
- **S2.2**: nondegenerate stationary phase, decay `m^{−1}`.
- **S3**: the uniform fold bound, `m^{−5/6}`.
- **S4.1, S4.1′**: the uniform D4 bound, `t^{−2/3}`.
- **S4.2–S4.4**: the D4 limit, the positivity of its constant, and the closed forms of the constant.
- **S5.1, S5.1′**: the uniform cusp (A3) bound, `t^{−3/4}`.
- **F1, F2**: the first front ends (`ContDiff` amplitudes; the D4 limit with its constant).
- **C1–C10, C7′**: conversions from textbook notation (derivatives, Hessians, discriminants, norms, support).
- **FE-…**: front ends restating S2–S4 for users. **…L** and **…l**: their local-smoothness forms.
- **S2.2F, S3c**: the compact-family forms of S2.2 and S3.
- **GD-C, GD, GD-F, GD-N**: global decay from a pointwise classification.
- **SH**: sharpness.
- **T1**: torus unfolding.
- **T6, T6L**: the 2D lattice-Laplacian dispersive bound and its leading term.
- **T0E, T6F, T6E** (batch LE): explicit lattice constants.
- **GD-…-V** (batch VT): the global decay estimates for amplitudes in a Banach space.
- **T0E′, T6E′** (batch LE2): the cube-root constant 8(1 + √7)/3 for the 1D and 2D lattice kernels.
- **TdF, TdE′** (batch HC): the d-dimensional hypercubic lattice kernel factorises; its bound (8(1 + √7)/3)^d t^{−d/3}.
- **LS-E, LS-K, LS-D, LS-D′** (batch LS): the free lattice Schrödinger group on ℓ²(ℤ^d), its kernel representation,
  and its dispersive decay (machine-checked as stated 2026-11-14, replay of 35dc5c0).
- **S4.2U, S4.2O** (batch D4U): the D4 limit uniformly over C²-totally bounded families of amplitudes, and over
  bounded linear offsets.
- **PA-C, PA-T, LC-1** (batch PA): Fourier coefficients of a periodic function analytic in a strip; the trapezoidal
  rule for such a function; the light cone of the 1D lattice kernel.
- **KL-D, KL-C, KL-F** (batch KL): the Kusmin–Landau inequality for exponential sums, on differences with the bound
  cot(πλ/2), with the constant 2/π, and in the derivative form.
- **FR-K, FR-U, FR-S, FR-P** (batch FR, ring of N sites): the ring kernel, that it is the propagator, the method of
  images, the finite-size error against the line. **FC-K, FC-U, FC-P** (batch FR, open chain of M sites): the chain
  kernel, that it is the propagator, the finite-size error against the line.
- **VC2-S, VC2-A, VC2-N, VC2-K** (batch VC2): the second-derivative van der Corput bound with its sharp constant, its
  attainment by the quadratic phase, the bound 7/2 for the profile, and the test with amplitude with 7/2 in place of 8.
- **HW-R, HW-K, HW-D, HW-L** (batch HW): the Hadamard walk on the line in terms of a scalar kernel, the kernel bound,
  the decay t^{−1/3} from a point state, and the dispersive estimate ℓ¹ → ℓ^∞.
- The 21 statements of batches PA, KL, FR, VC2 and HW are new in release v0.7.0.
- **SPL-I, SPL-S, SPL-K, SPL-A** (batch SPL): the leading term of a quadratic-phase integral, its remainder as an
  integral against a kernel κ, the bound with the supremum of κ and with 7/8, and that the supremum is the best constant.
- **SPL-NU, SPL-NL, SPL-NK, SPL-NC** (batch SPL-N): a cap and a lower point value of |κ|, the remainder with the
  constant 360987/500000, and no constant at most 72197399/10⁸ (the best constant lies in (0.72197399, 0.721974]).
- **SPLX-M, SPLX-V, SPLX-K, SPLX-B** (batch SPLX): the two maximisers ±x* of |κ|, the positive one located to within 10⁻¹²,
  the maximum in an interval of width 10⁻¹⁴, the remainder with its upper end, and the best constant as |κ(x*)|.
- **TRI-K, TRI-X, TRI-W, TRI-Q** (batch TRI): the singularity types of the anisotropic triangular lattice phase
  cos k₁ + cos k₂ + α cos(k₁ + k₂) for α ≠ 0, the A5 locus, the A5 witness, and a jet invariant.
- **K2-L, K2-MA, K2-ML, K2-F, K2-U, K2-D** (batch K2): the local bound of order m, monomial asymptotics and lower
  bound, Fourier localisation, and the fixed-coupling upper and lower bounds of the triangular lattice kernel (rate
  2/3 at α ∈ {0, ±1/(2√2)}, 3/4 otherwise).
- **A5U** (batch A5U): an upper bound on the triangular lattice kernel uniform near the couplings ±1/(2√2).
  **K2-FQ** (batch LOC2): Fourier localisation for C² cutoffs with an explicit constant.
- **FRG-E, FRG-N, FRG-T, FRG-K** (batch FRG): for u′ = iHu on ℓ²(ℤ^d) with finite-range hopping, existence and
  uniqueness. For Hermitian hopping, also conservation of the norm, the Taylor bound and the kernel representation.
- **PROP-P, PROP-S, PROP-U, PROP-R** (batch PRP): enclosures from the Taylor polynomial, the support bound, the
  perturbation bound, and the exact Gaussian-integer recurrence; **HOP-E**: the statement of the certificate kind
  `hop-entry`.
- **CHEB-C, CHEB-P, CHEB-N, CHEB-E, CHEB-R, CHEB-X, CHEB-M** (batch CHEB): Chebyshev coefficients, the scalar radius,
  the contraction, Chebyshev propagation, half-depth identities, the exact recurrence, and the composite statement of
  the proposed kind `hop-cheb-modulus`.
- **SPLIT-T, SPLIT-G** (batch SPLIT): half-depth walk identities; **RES-M**: the moment radius.
- The 43 statements of batches SPL, SPL-N, SPLX, TRI, K2, A5U, LOC2, FRG, PRP, CHEB and SPLIT are machine-checked as
  stated and new in v0.8.0.
- **Batch labels:** **API1–API3** are the front-end batches; **GD, LE, LE2, VT, HC, A3, LS, D4U, PA, KL, FR, VC2, HW,
  SPL, SPL-N, SPLX, TRI, K2, A5U, LOC2, FRG, PRP, CHEB, SPLIT, CONE, SIM, USIM, SPARSE, ORD** are the other batches, most named after their
  statements.

## Beyond v0.8.0

These results require a later source revision. One such revision is
[7de80f9](https://github.com/thomas-falk-research/lean-oscillatory/commit/7de80f906bb6618b544da1904031d7ee89883cf0).
Use its own statement registry. Start with the [status rows](STATUS.md) and read the addenda with their
respective replays. The audits upheld the recorded verdicts while finding that the automated checks
missed some altered logs.

| Labels | Scope | Replay evidence |
|---|---|---|
| CONE-W, CONE-T, CONE-A, CONE-X, CONE-E | [Weighted propagation](../OscInt/Statements/FiniteRangeCone.lean), an exponential majorant and the statement for the proposed `hop-tail` kind | [CONE](replay/2026-12-03-session21-CONE-verify-all.txt) |
| SIM-ENTRY-2, SIM-ENTRY-8 | [Nearest-neighbour chain](../OscInt/Statements/SimEntry.lean), one input, time 1/10, site +1 | [SIM](replay/2026-12-04-session22-SIM-verify-all.txt) · [First addendum](replay/2026-12-04-session22-SIM-verify-all-addendum.txt) · [Second addendum](replay/2026-12-04-session22-SIM-verify-all-addendum-2.txt) |
| USER-SIM-1 | [Complex Hermitian chain](../OscInt/Statements/UserSim.lean), input at −2, time 1/5, site −1 | [USIM](replay/2026-12-05-session23-USIM-verify-all.txt) · [Addendum](replay/2026-12-05-session23-USIM-verify-all-addendum.txt) |
| SPARSE-TAIL, SPARSE-BOX, SPARSE-READ, SPARSE-ENTRY | [Conditional series bound and interval checks](statements.md#sparse-box-rounded-output-and-a-probability-interval) · [Run the detector example](../experiments/ring-lab/README.md#check-a-detector-result-in-lean) | [SPARSE](replay/2026-12-31-session24-SPARSE-verify-all.txt) · [Review](../review/2026-12-31-SPARSE-post-proof-answers.md) |
| ORD-INDEX, ORD-SUM, ORD-PAIR, ORD-PERIOD | [Signed series](../experiments/ring-lab/README.md#check-the-sparse-series-itself) · [Six periodic sites](../experiments/ring-lab/README.md#a-six-site-periodic-example) | [ORD](replay/2027-01-01-session25-ORD-verify-all.txt) · [Review](../review/2027-01-01-ORD-post-proof-answers.md) |

## Reference

| File | What it is |
|---|---|
| `statements.md` | The mathematics of every statement: hypotheses, conclusion, modelling choices |
| `STATUS.md` | One row per statement, derived from the evidence (replays, reviews) |
| `which-theorem.md` | Which theorem to use for a given phase |
| `cookbook.md` | Copy-paste recipes for using the library |
| `api.json`, `api/` | Machine-readable index of the public API (generated by `tools/gen_api.py`) |
| `downstream.md` | How to depend on OscInt from another Lean project |
| `prior_art.md` | Prior art for every statement, with verdicts and an AI-use disclosure where one applies |
| `applications.md` | Where the results apply (models, domains) |
| `constants.md` | Explicit constants for S2.2 and S3: what the present proofs give and what they could give (exploration draft of 2026-11-07); the explicit constants that exist are in `which-theorem.md` §6 |
| `policy.md` | Versioning, stability and upgrade policy; wording rules |
| `toolchain.md`, `dependencies.md` | Toolchain pins and dependencies |
| `commitment-format.md` | The statement-commitment format checked by `make commit` |
| `calibration.md` | Referee calibration rounds (test data in `review/calibration/`) |
| `upstream.md` | Candidates for contribution to Mathlib |
| `outreach.md` | Adoption and outreach, prepared for the owner |

## Proof routes (one per batch; CONTRIBUTING step 6)

`proof-S2S3.md`, `proof-S4.md`, `proof-S42.md`, `proof-S43.md`, `proof-S44.md`, `proof-API2.md`, `proof-API3.md`,
`proof-GD.md`, `proof-LE.md`, `proof-VT.md`, `proof-LE2.md`, `proof-HC.md`, `proof-A3.md`, `proof-LS.md` (route
refereed; parts proved, replayed and reviewed 2026-11-14; machine-checked as stated), `proof-D4U.md`, `proof-PA.md`,
`proof-KL.md`, `proof-FR.md`, `proof-VC2.md`, `proof-HW.md`, `proof-SPL.md`, `proof-TRI.md`, `proof-K2.md`,
`proof-SPLN.md`, `proof-A5U.md`, `proof-LOC2.md`, `proof-FRG.md`, `proof-PRP.md`, `proof-SPLX.md`, `proof-CHEB.md`,
`proof-SPLIT.md`, [CONE](proof-CONE.md), [SIM](proof-SIM.md), [USIM](proof-USIM.md), [SPARSE](proof-SPARSE.md) and [ORD](proof-ORD.md).

## Process and history

| File or folder | What it is |
|---|---|
| `lessons.md` | Durable lessons; each is a binding rule |
| `HANDOFF.md` | State and next steps, newest session first |
| `ROADMAP.md` | Plan, programmes, gated candidates, standing hygiene |
| `progress.md` | Chronological log of sessions 1–3; sessions 7–13 are in `HANDOFF.md`, sessions 4–6 in its history and in `CHANGELOG.md` |
| `progress/` | Per-session logs written as events happen (session 13: `progress/2026-11-16-session13-log.md`) |
| `decisions/` | Owner decisions and the memos behind them |
| `design/` | Design notes (torus lattice, vector amplitudes, leading terms) |
| `prereg/` | Pre-registered numerical studies and their ledger (`prereg/LEDGER.md`) |
| `replay/` | Records of full replays (`make verify-all`) and of planted controls |
| `release-notes/` | One file per release, with the pins of its trust chain |

Review answers (the lead's account of every review) are in `review/`, indexed by `review/README.md`.
