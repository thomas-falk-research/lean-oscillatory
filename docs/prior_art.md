<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Prior art (gate run 2026-11-05)

Searched by a fresh-context search agent (sources it read are marked A) and spot-checked by the lead (L: file
downloaded and read in this session). Nothing listed was built by us. "Not found" means PLAUSIBLE-not-novel: the
search can miss work, notably Lean Zulip threads (the archive was not searchable from this session) and private
repositories.

The works cited on this page, with identifiers and published versions checked against Crossref, arXiv and zbMATH
Open on 2026-11-19, are collected in `docs/references.bib` (its "annote" fields repeat how each was used). A post-proof referee found on
2026-11-20 that the works cited in the section on batch SPL (Erdélyi's report of 1955 and book of 1956, Olver 1974,
Ali Mehmeti and Dewez, the external Lean file) were missing from that file; they, and the works cited for batches
SPLX, CHEB and SPLIT, were added by the metadata audit of 2026-12-01, which checked their identifiers against
Crossref and arXiv (Erdélyi's book of 1956 and the external Lean file have no identifier that could be checked;
their entries say so). Published
versions found there for preprints cited below: Hiary–Patel–Yang, J. Number Theory 256 (2024) 195–217; Maeda et al.
(arXiv:1808.05714), J. Math. Soc. Japan 74(1) (2022) 217–246; Sunada–Tate, J. Funct. Anal. 262(6) (2012) 2608–2645;
Chou (arXiv:2008.03698), Phys. Lett. A 386 (2021) 126986; Akramov et al. (arXiv:2411.14397), EPL 147(6) (2024) 62001.
"Ikromov–Müller" without a title, in two places of the documents, may mean their 2016 book or their 2011 paper
(J. Fourier Anal. Appl. 17(6) 1292–1332); which one was meant is not recorded.

## Source check on 2026-12-11 for PA and the lattice estimates

The dated searches below document what was found at the time. The negative finding for PA-T
and PA-C is superseded by this comparison of [OscInt's strip statements](../OscInt/Statements/PeriodicAnalytic.lean)
with the Lean sources in `google-deepmind/formal-papers` at
`92f7e90c6cc043b89f95d6aca88b24d01484c288` (Lean v4.36.0). This was a source comparison.
Compilation, transitive axiom checks and priority remain open.

- [PeriodicAnalyticTrapezoid.lean](https://github.com/google-deepmind/formal-papers/blob/92f7e90c6cc043b89f95d6aca88b24d01484c288/PaperLib/NumericalAnalysis/Quadrature/PeriodicAnalyticTrapezoid.lean#L393-L399)
  has the same `4πM/(exp(aN) − 1)` bound as PA-T. It requires global periodicity and explicit
  nonnegativity of M. OscInt requires periodicity on the open strip and nonnegativity follows
  from the bound at zero. The node sets 1 through N and 0 through N−1 give equal sums by periodicity.
  The private lemma at line 305 has the normalized PA-C decay rate. The example at line 633
  already treats the reciprocal of `2 + cos x` with strip width 1/2 and M = 2.
- [BesselUniform.lean](https://github.com/google-deepmind/formal-papers/blob/92f7e90c6cc043b89f95d6aca88b24d01484c288/PaperLib/Analysis/SpecialFunctions/BesselUniform.lean#L179-L198)
  states an existential bound for all real orders ν ≥ 1 and arguments x > 0. Its proof supplies
  the witness `(10√(π/2) + 3)/π` (about 4.94435) for the factor multiplying ν^(−1/3).
  The private lemma at line 92 covers x ≥ ν. The public proof uses the value at ν to cover
  0 < x < ν as well. This gives decay in the order. The Landau bound discussed below uses
  the argument. OscInt's T0E′ estimates the unnormalized finite integral at every real linear
  frequency, for which the integer-order Bessel identification need not hold.

## Verdicts

| Target | Verdict | Basis |
|---|---|---|
| S1 1D van der Corput, constants 3, 8, 18, amplitude | **ANTICIPATED** (not merged in Mathlib) | roos-j/lean-oscillatory, Mathlib PR #39406 |
| S1.k k-th derivative van der Corput, k ≥ 2, constant 5·2^{k−1} − 2, amplitude (batch A3, frozen 2026-11-09, proved in Lean at 93a8a8d; machine-checked as stated by the isolated replay of 1f7d041) | **ANTICIPATED** (not merged in Mathlib) | roos-j/lean-oscillatory `norm_integral_exp_mul_I_le_of_order_ge_two` at `cf564e0` (Sources below), under stronger regularity (`ContDiffOn ℝ k φ`, ψ `ContDiffOn ℝ 1`) than S1.k's derivative chain. Row added 2026-11-10: the external audit (`review/2026-11-10-external-audit-answers.md`) pointed out that this table omitted S1.k, although the source row below has listed the theorem since 2026-11-05. A proof of S1.k can claim only a machine-checked port under weaker regularity. AI-use disclosure (added 2026-11-13): the Lean proof of S1.k for every k (`OscInt/Cusp/VdCk.lean`) was drafted with an OpenAI model (the reviewer's tool; version not stated for this packet) and integrated by the lead (`review/2026-11-12-A3-packet-answers.md`). It had no route review; it was read by the post-proof referees (`review/2026-11-12-A3-post-proof-answers.md`) |
| S5.1′ / S5.1 uniform A3 cusp bound t^{−3/4}, C² amplitudes, uniform in the linear term (batch A3, frozen 2026-11-09, proved in Lean at 93a8a8d; machine-checked as stated by the isolated replay of 1f7d041) | **AI-assisted route, disclosed** (owner decision 2026-11-10) | AI-use disclosure, following the COPE and ICMJE practice of naming the tool and version (not as authorship or credit): the complete hand proof was produced with OpenAI ChatGPT 6 (version as given by the owner), 2026-11-10. Responsibility for its use rests with the project. Checked by the lead and a fresh-context referee, and re-derived in `review/2026-11-10-external-results-answers.md`. The mechanism (exact transverse dephasing plus an order-4 van der Corput estimate) and the exponent are classical. Ikromov–Müller and Borovyk–Goldberg give C³-amplitude cusp estimates (reported by the reviewer, not re-read by the lead); C² control was not found in the reviewer's logged search. The Lean proofs of the A3 parts and of S1.k (2026-11-12) were drafted with an OpenAI model (the reviewer's tool; version not stated for this packet; corrected 2026-11-13 from "the same external tool", which the record does not support). The cusp parts follow the route refereed at b719ba4 (P4 deviates, recorded in `docs/proof-A3.md`); S1.k for general k had no route review. Compiled, fixed in five places and integrated by the lead (`review/2026-11-12-A3-packet-answers.md`); post-proof reviews answered in `review/2026-11-12-A3-post-proof-answers.md` |
| T0E′ / T6E′ cube-root bound for the 1D lattice kernel, constant 8(1 + √7)/3, all real ξ (batch LE2, frozen and reviewed 2026-11-10/11, proved in Lean at 48e7f24; see `docs/STATUS.md` for the replay) | **AI-assisted route, disclosed** (owner decision 2026-11-10) | AI-use disclosure, as for S5.1′ (tools named, not authorship or credit): the constant and the hand proof come from an external reviewer's submission produced with OpenAI ChatGPT 6 (version as given by the owner, not verified by the lead), 2026-11-10. The lead's re-derivation, the blind statement referees, the route referee, the post-proof referees and the proof agents who wrote the Lean parts are all instances of Claude (Anthropic), the lead's own tool (also named in the commit trailers); "independent" in these records means fresh-context, not a different model family or a human. "Found TRUE by two blind referees" means floating-point evidence and hand checks; the Lean proof is the machine check. Responsibility for the use of both tools rests with the project. Re-derived by the lead (`review/2026-11-10-external-followup-answers.md`, Result 1, with its 2026-11-11 correction of one unjustified step). The ingredients (integration by parts with end-point terms, arcsine band lengths, convexity) are classical; for integer ξ Landau's sharp constant 2π·0.7857 is smaller. The constant was not found in the reviewer's logged search, which the lead did not re-run; that is the entire novelty claim |
| TdF / TdE′ the d-dimensional hypercubic lattice kernel, decay t^{−d/3} with constant (8(1 + √7)/3)^d (batch HC, frozen 2026-11-12, proved in Lean at 5a5f714 and replayed; see `docs/STATUS.md`) | **ANTICIPATED** (rate and factorisation; the explicit constant is new only through T0E′) | A. Stefanov and P. G. Kevrekidis, *Asymptotic behaviour of small solutions for the discrete nonlinear Schrödinger and Klein–Gordon equations*, Nonlinearity 18 (2005) 1841–1857 (arXiv nlin/0409009): ℓ¹ → ℓ^∞ decay (1 + \|t\|)^{−d/3} for the discrete Schrödinger group on ℤ^d, non-explicit constant (CITED-ABSTRACT, read at abstract level 2026-11-12). The factorisation is Fubini. Claim: machine-checked, with an explicit constant |
| LS-E, LS-K, LS-D, LS-D′ the free lattice Schrödinger group on ℤ^d: existence, kernel representation and uniqueness, dispersive decay with explicit constants (batch LS, frozen and reviewed 2026-11-12; proved in Lean 2026-11-14, post-proof reviewed (`review/2026-11-14-LS-post-proof-answers.md`), machine-checked as stated since the replay of 35dc5c0 (`docs/STATUS.md`); route `docs/proof-LS.md`) | **ANTICIPATED** (rate; the explicit constants are new only through T0E′ and TdE′) | A. Stefanov and P. G. Kevrekidis, Nonlinearity 18 (2005) 1841–1857: ℓ¹ → ℓ^∞ decay (1 + \|t\|)^{−d/3} for the discrete Schrödinger group, non-explicit constant (CITED-ABSTRACT, as in the TdF/TdE′ row). The existence and kernel identities are classical functional analysis (bounded generator, exponential series). Statements, sanity layer, route and assembly by the lead (a Claude instance); blind statement referees and the route referee also Claude instances (`review/2026-11-12-LS-pre-proof-answers.md`, `docs/proof-LS.md`). Claim: machine-checked statements with explicit constants (the mathematics is classical). AI-use disclosure (added 2026-11-14), naming the tools as COPE and ICMJE ask, not as authorship or credit: the Lean proofs of the nine parts and the final file were drafted by an external reviewer with OpenAI ChatGPT (exposed model name GPT-6 Astra Pro, version as the packet states it; not verified by the lead), R4 packet, against the frozen Blueprint interfaces and the refereed route. They did not compile as shipped; the lead's proof agents (Claude instances) made them elaborate with 32 mechanical changes and no change of route, statement or lemma (`review/2026-11-14-external-R4-answers.md`). Responsibility for the use of both tools rests with the project |
| S2 2D nondegenerate stationary phase, uniform in p | PARTIAL | non-stationary O(μ^{-N}) in ℝⁿ and O(λ^{-n/2}) for *definite* Hessians, existential constants (roos-j/lean-variationalsw); no indefinite case |
| S3 uniform fold, m^{-5/6} | not found | only a 1D cubic-point limit (lean-DLMF) |
| S4 D4 umbilic, t^{-2/3}, constant Γ(1/3)²/(√3·\|Disc\|^{1/6}) (and, found here, Γ(1/3)²/Disc^{1/6} for the elliptic umbilic; PLAUSIBLE known, no novelty claimed) | not found | lean-DLMF defines umbilic canonical integrals on complex contours; their link to real integrals is `sorry` there |
| Infrastructure | PARTIAL | Mathlib: whole-space integration by parts, normed-parameter IFT, non-parametric multivariate Taylor (`docs/toolchain.md`) |

## Sources

| Item | URL | What it proves | Verdict | Read |
|---|---|---|---|---|
| roos-j/lean-oscillatory `LeanOscillatory/VanDerCorput.lean` at `cf564e0e100e91de222a53b85b106fa9a03a0ec5` (Joris Roos, Manasa Praveen; Apache-2.0 header; Lean v4.32.0-rc1) | https://github.com/roos-j/lean-oscillatory | `c k = 5·2^(k−1) − 2`. `norm_integral_exp_mul_I_le_of_order_one`: `ContDiffOn ℝ 2 φ [[a,b]]`, `L ≤ \|derivWithin φ\|`, `derivWithin φ` monotone, `0 < L`, `ψ` `ContDiffOn ℝ 1` (Banach-valued) ⇒ `‖∫ exp(φ x·I)•ψ x‖ ≤ c 1·L⁻¹·(‖ψ b‖ + \|∫‖derivWithin ψ‖\|)`. `…_order_ge_two` (k ≥ 2, `ContDiffOn ℝ k φ`, `L ≤ \|iteratedDerivWithin k φ\|`): `c k·L^(−1/k)·(…)`. 494 lines, no `sorry` | ANTICIPATES S1 | L, A |
| Mathlib PR #39406 "van der Corput's lemma" (same authors), open, `awaiting-author` | https://github.com/leanprover-community/mathlib4/pull/39406 | the file above as `Mathlib/Analysis/OscillatoryIntegrals/VanDerCorput.lean` | ANTICIPATES S1 | A |
| roos-j/lean-dfr `DFR/Auto/VanDerCorput.lean` | https://github.com/roos-j/lean-dfr | first derivative 4/μ (no amplitude); k ≥ 2 with existential constant | PARTIAL S1 | A |
| fxeqxmulfx/transformer `Section5_*DerivativeTest` | https://github.com/fxeqxmulfx/transformer | first derivative 4/(\|ρ\|δ), second 10/√(\|ρ\|κ), no amplitude | PARTIAL S1 | A |
| roos-j/lean-spherical `RS/KernelEstimate.lean`, `OneDimStationaryPhase.lean` | https://github.com/roos-j/lean-spherical | second-derivative test with amplitude, (10M + 2M₁(b−a))/√(λκ); 1D quadratic stationary phase | PARTIAL S1, 1D analogue of S2 | A |
| roos-j/lean-variationalsw `OscillatoryIntegralEstimates.lean`, `CarlesonSjolin.lean` | https://github.com/roos-j/lean-variationalsw | ℝⁿ non-stationary phase ≤ C μ^{−N} Σ∫‖D^k a‖; strongly convex phase ≤ C λ^{−n/2}; 2D integration by parts for O(μ^{−4}) | PARTIAL S2, infrastructure | A |
| bjbraams/lean-DLMF `Analysis/Asymptotics/StationaryPhase.lean`, `CoalescingSaddles/*` | https://github.com/bjbraams/lean-DLMF | 1D cubic-point limit λ^{1/3}∫ → Γ(4/3)c^{−1/3}e^{iπ/6}; umbilic canonical integrals (contour definitions), scaling; real-integral representations `sorry` | PARTIAL (adjacent to S3, S4) | A |
| fpvandoorn/carleson `Classical/VanDerCorput.lean`, `HolderVanDerCorput.lean` | https://github.com/fpvandoorn/carleson | linear phase e^{inx} bound; Hölder version on doubling spaces | UNRELATED | A |
| rwst/lean-code, TomasOrtega/Sidon, roos-j/lean-discretesw | (see agent log) | van der Corput *difference inequality* for exponential sums | UNRELATED | A |
| AxiomMath/PrimeNumberTheoremAnd `IEANTN/ZetaAppendix.lean` | https://github.com/AxiomMath/PrimeNumberTheoremAnd | 1D first-derivative non-stationary bound | PARTIAL S1 | A (blueprint text only) |
| Isabelle AFP (mirror) | https://github.com/isabelle-prover/mirror-afp-devel | code search "Corput", "oscillatory", "stationary phase": nothing | not found | A |
| Rocq: MathComp-Analysis, Coquelicot | https://github.com/math-comp/analysis | "Corput", "oscillatory": nothing | not found | A |
| HOL Light, HOL4 | https://github.com/jrh13/hol-light, https://github.com/HOL-Theorem-Prover/HOL | "Corput": nothing | not found | A |
| zbMATH Open API | https://api.zbmath.org/v1/document/_search | "stationary phase & formal proof": 13 hits, all informal | not found | A |
| arXiv API | https://export.arxiv.org/api/query | "van der Corput" ∧ Lean, "stationary phase" ∧ Lean, formalization ∧ oscillatory: nothing relevant | not found | A |
| Mathlib at the pin | local clone | no van der Corput, no stationary phase (`docs/toolchain.md`) | not found | L |

Not checked directly: PFR, sphere-eversion, FLT (their repositories could not be listed from the session; none
appeared in the cross-repository code searches), Lean Zulip archive.

## Lattice kernels T6, T6L: classical, separable (disclosure added 2026-11-08, session 7)

Found by the lead while preparing session 7; neither the GD pre-proof nor the post-proof referees, nor an external
review of `main` at 96f55a2, raised it. **Severity MEDIUM (presentation; no proof is affected).**

The kernel of T6 (`latticeKernel` in `OscInt/Statements/Global.lean`) integrates over the square `[−π, π]²` and its
phase `t(cos k₁ + cos k₂) + x₁k₁ + x₂k₂` is a sum of a `k₁` part and a `k₂` part, so by Fubini
`K(t, x) = I(t, x₁) · I(t, x₂)` with `I(t, n) = ∫_{−π}^{π} e^{i(t cos k + nk)} dk = 2π iⁿ Jₙ(t)` (Bessel's integral).
PROVEN on paper (Fubini and the Bessel integral, DLMF 10.9.2); the factorisation is machine-checked by batch LE
(statement T6F; proved and replayed on a1d2a64, post-proof reviews `review/2026-11-08-LE-post-proof-{A,B}.md`), the
Bessel identification is not formalised (Mathlib has no Bessel functions at the pin).
Consequences:
- **T6** is equivalent to the classical bound `sup_n |Jₙ(t)| ≤ c t^{−1/3}`. L. J. Landau, *Monotonicity and bounds on
  Bessel functions*, Electron. J. Differ. Equ. Conf. 04 (2000) 147–154, states the best constant `c = 0.7857···` for
  `|J_ν(x)| ≤ c x^{−1/3}`, `ν ≥ 0`, `x > 0` (its inequality (10); paper read 2026-11-09 from
  https://ejde.math.txstate.edu/conf-proc/04/l1/landau.pdf; cited in Fungrim, https://fungrim.org/entry/7f3485/). That
  paper surveys, and cites as its reference [5], the full treatment: L. J. Landau, *Bessel functions: monotonicity and
  bounds*, J. London Math. Soc. (2) 61 (2000) 197–215, DOI 10.1112/S0024610799008352 (bibliographic record checked
  against Crossref 2026-11-09; that paper not read). `c = sup_{x>0} x^{1/3} J₀(x)`, attained at the first stationary
  point `x₀ ≈ 0.7837`: recomputed 2026-11-09 with mpmath at 40 digits (not rigorous) as `c = 0.785746870498513…`,
  `x₀ = 0.783662818503470…` (the paper's table gives 0.7837). In our normalisation
  `|I(t, n)| ≤ 2π c t^{−1/3} ≈ 4.937 t^{−1/3}` (an earlier version of this entry rounded c to 0.7858; 0.7857 is correct
  to four places). The registered LE protocol (`docs/prereg/2026-11-08-LE-lattice-constants.md`), its program
  (`numerics/src/bin/lattice1.rs`) and the LE reviews keep 0.7858 and are not edited (registered and verbatim
  records). No verdict depends on the rounding: criterion (c) tested `max t^{1/3}|I|/(2π) ≤ 0.7858 + 1e−4`, a threshold
  above the true c (by about 1.5e−4) with either value, and the ratios it reports change in the fourth digit.
- **T6L** is the classical Cauchy–Watson asymptotic `Jₙ(n) ~ Γ(1/3) / (2^{2/3} 3^{1/6} π) · n^{−1/3}`:
  `4π² (Γ(1/3) / (2^{2/3} 3^{1/6} π))² = Γ(1/3)² 2^{2/3} 3^{−1/3} = Γ(1/3)² 48^{1/6} / √3`, the frozen constant.
- The proof in the repository is genuine and does exercise the global theorem (the points `(±π/2, ±π/2)` are D4 points
  of the 2D phase), but T6 and T6L **are not evidence that GD reaches non-separable symbols**. That needs a
  non-separable model (session-7 batch VV: a two-band or triangular-lattice symbol).
- No novelty is claimed for the mathematics of T6, T6L; the claim is "machine-checked", nothing more.
- Scope (adversarial review m2): every GD demonstration in the repository uses a separable phase (T6; x³ + y³ in the
  consumer example). The candidate non-separable model of batch VV, the QWZ band at m = 3, turned out to have exact cusp
  points (`docs/design/vector-amplitudes.md` §6), so no proved theorem applies to it; no non-separable symbol satisfying
  the GD hypotheses has been found yet.

## An explicit, smaller constant for the lattice ℓ¹ → ℓ^∞ estimate is in print (disclosure added 2026-11-16, session 13)

Found by a literature sweep of session 13 and confirmed by a second, separate read of the paper's text. **Severity
MEDIUM (novelty wording; no proof and no statement is affected).**

E. L. Korotyaev and J. S. Møller, *Weighted estimates for the discrete Laplacian on the cubic lattice*,
arXiv:1701.03605 (v1 13 January 2017, v2 3 May 2017; journal reference not on the arXiv page; published, by the
Crossref record read on 2026-11-19, as *Weighted estimates for the Laplacian on the cubic lattice*, Ark. Mat. 57(2)
(2019) 397–428, DOI 10.4310/arkiv.2019.v57.n2.a8), take
`(Δf)(n) = ½ Σ_j (f(n + e_j) + f(n − e_j))`, whose group has the kernel `∏_j J_{n_j}(t)` up to a unimodular factor
(their (1.26), (1.27)), and state in the proof of their Lemma 2.1: "‖e^{itΔ}f‖_∞ ⩽ C_Lan^d t^{−d/3} ‖f‖_1", with
"C_Lan < 4/5" (Theorem 1.1(a)) "one of Landaus optimal constants" (CITED-READ: the arXiv abstract page and the first
third of the HTML rendering, verbatim; their appendix and bibliography were not readable in this session). In the
normalisation of batch LS (hopping 1, kernel `J_n(2t)`) that is

    ‖u(t)‖_∞ ≤ (0.7857…)^d (2|t|)^{−d/3} ‖f‖₁     against LS-D's     (1.5473…)^d (2|t|)^{−d/3} ‖f‖₁.

Consequences for the claims in this file and in the release notes:
- The rows for TdF/TdE′ and for LS-E, LS-K, LS-D, LS-D′ say the explicit constants are "new only through T0E′". That
  wording is too strong. For lattice sites (integer ξ) an explicit and smaller constant was published in 2017. What
  remains true: T0E′ holds for every real ξ, which Landau's theorem on `J_ν`, ν ≥ 0, does not cover (the integral at a
  non-integer ξ is not a Bessel function of the first kind); and the OscInt statements are machine-checked, while
  Landau's proof has, by his own survey (Electron. J. Differ. Equ. Conf. 04 (2000) 147–154, read in session 13 by the
  sweep agent), a step that rests on five computed table values. Whether the journal paper controls that step
  rigorously was not checked (only its abstract page was read).
- LS-D's constant is therefore not the best known for lattice sites, by a factor 1.9692 per dimension (computed in ball arithmetic as the ratio of
  the two numbers above). Texts must not call it sharp or best known. The frozen rows above are not edited; this
  section is the correction.
- The sharp constant `sup_{n ∈ ℤ, t > 0} t^{1/3} |J_n(t)| = 0.7857…` is a formalisation target, not an open problem
  (`docs/design/unlock-map.md`, node N6).

Same sweep, same day (CITED-READ by the sweep agent, not re-read by the lead):
- Mathlib's master branch has gained `Mathlib/Analysis/SpecialFunctions/Bessel.lean` (2026): `besselJ`, parity,
  analyticity, a recurrence; no bound, no integral representation. It is not in the Mathlib commit OscInt pins.
- `bjbraams/lean-DLMF` has Bessel's integral (`besselJ_int_eq_integral_exp`), the generating function, Jacobi–Anger
  and `|J_n| ≤ 1`; its README reports 820 admissions project-wide. With it, the identification
  `latticeKernel1 t n = 2π iⁿ J_n(t)`, which OscInt does not formalise, is PLAUSIBLY available outside Mathlib.
- No formalisation was found of a Landau-type `x^{−1/3}` Bessel bound, of a lattice dispersive estimate, of uniform
  fold, cusp or umbilic estimates, of the k-th derivative van der Corput lemma with constants (none beyond Roos and
  Praveen's, which the tables above credit; wording corrected 2026-11-19), or of the exponential
  convergence of the trapezoidal rule. Absence of a found result is PLAUSIBLE-not-novel. No repository was built or
  audited, and zbMATH and the Lean Zulip archive were not queried.
- Continuum (ℝⁿ) dispersive and Strichartz estimates and two Lieb–Robinson developments exist in Lean
  (`TauCetiProject/TauCeti`, `Robertboy18/PDEAtlas`, `Crotalus/ai-formalized`, `zblore/csd-lean4`); none is a lattice
  estimate.

## Batches PA and KL: prior art found before the freeze (2026-11-16, session 13)

A targeted check by a fresh-context agent of the lead (128 searches and page reads; repositories cloned and grepped
by the agent, none built or audited; the lead read its report, not the sources). Labels are the agent's.

**Batch KL (Kusmin–Landau). Verdict: ANTICIPATED with a weaker constant; the sharp form was not found formalised.**
- `dbsanfte/RiemannGaussian` (read as vendored in `TomasOrtega/Sidon` at 735de6d, files
  `FiniteKuzminLandau.lean`, `FirstDerivativeTest.lean`; no `sorry` in the files read):
  `RiemannGaussian.FiniteKuzminLandau.bound`, increments of a phase sequence monotone in `[η, 2π − η]` give a sum of
  norm at most `2π/η`, which is `1/λ` in the normalisation `e(x) = e^{2πix}`; `FirstDerivativeTest.bound` is the
  derivative form with the same constant; second- and higher-derivative tests for sums are there too. CITED-READ.
- `inozemtsev/formal-math` at 43f0988, `Green64/Library/Sieve/Foundation/Lemma9/Part005.lean`:
  `Salt.ExpSum.kusmin_landau`, differences nondecreasing in `[m + δ, m + 1 − δ]`, bound `1/δ`; its docstring makes the
  same point as modelling choice 2 of batch KL (one cell, not distance to ℤ). CITED-READ.
- Not in Mathlib master (2b80d47), not in `AlexKontorovich/PrimeNumberTheoremAnd`, not in `teorth/IEANTN` (d60421f).
  In the last, the node for Cheng and Graham's paper is a deliberate stub that names the corrected lemmas as what to
  add first: an unfilled, named dependency of a live community project. CITED-READ.
- What batch KL adds, if proved: Landau's bound `cot(πλ/2)` and the constant `2/π` (the two existing formalisations
  have `1/λ`, which is a factor π/2 above `2/(πλ)` and cannot settle the `1/π` against `2/π` question), with data on
  which the bound is attained. The claim is "machine-checked sharp form"; the inequality itself is not new in Lean.
- Sources for the mathematics: `docs/statements.md`, Batch KL. Kuzmin 1927, Landau 1928, Mordell 1958 and
  Graham–Kolesnik were not opened by anyone in this session; two secondary quotations of Graham–Kolesnik's Theorem 2.1
  disagree on whether it prints `cot(πθ/2)` or `≪ λ^{−1}`.

**Batch PA (periodic-analytic statements). Verdict: not found formalised (PLAUSIBLE-not-formalised).**

Update of 2026-12-11. The [source check above](#source-check-on-2026-12-11-for-pa-and-the-lattice-estimates)
supersedes the historical verdict for PA-T and PA-C.

- Trefethen and Weideman's Theorem 3.2, the decay `|c_k| ≤ M e^{−a|k|}` of Fourier coefficients for a function
  analytic in a strip, the aliasing identity for the trapezoidal rule, and Kapteyn's inequality: none found in Lean,
  Isabelle's AFP (titles only) or Coq. Nearest: Mathlib's `O(N^{−2})` trapezoidal error
  (`Mathlib/MeasureTheory/Integral/IntervalIntegral/TrapezoidalRule.lean`), its contour-shift lemmas for q-expansions
  on the half-plane, and Bernstein-ellipse analogues in `TSGut/LeanFun`. Open Mathlib pull requests and the Lean
  Zulip archive were not searched.
- Added 2026-11-19 (named by the external review of batch PA; the entry page and the session's theory listing were
  fetched that day, the theory files were not read): M. Eberl, *Bessel Functions of the First Kind*, Archive of
  Formal Proofs, submitted 3 July 2026, Isabelle session `Bessel` with theories `Bessel` and
  `Bessel_Hankel_Integral`. By its abstract it has J_a and I_a with the series definition, contiguous relations,
  derivatives, half-integer closed forms and a contour-integral representation of J_a. The entry page names no
  Kapteyn-type inequality and no bound outside the light cone; whether the theories contain one is not known here.
  It is the nearest formal Bessel development found outside Lean. It was online when the "titles only" sweep
  above was made (2026-11-16), and that sweep did not report it.
- The mathematics is classical and the paper says so: its Theorem 3.2 "is essentially" Theorem 1 of Davis (1959).
  The agent flags one sentence of the paper's proof sketch (after its (3.18)) as naming the wrong direction of the
  contour shift for negative indices; the route for PA-C takes the direction from the formula, not from that sentence.

## Singularities of lattice dispersion relations (CENSUS prior art; added 2026-11-09)

Logged sweep: `review/2026-11-09-CENSUS-prior-art-sweep.md` (244 queries, `review/2026-11-09-CENSUS-prior-art-querylog.tsv`;
the brief is not published). Keys: [CR] record checked against Crossref, [arX] arXiv
text read, [not read] record only. Per-model classifications of every torus point for the phase `Ψ − ∇Ψ(k₀)·k`, the
problem of the census (`docs/prereg/2026-11-09-CENSUS-spec.md`), already exist for:
- the discrete Klein–Gordon equation on ℤ²: J.-C. Cuenin, I. A. Ikromov, *Sharp time decay estimates for the discrete
  Klein–Gordon equation*, Nonlinearity 34 (2021) 7938–7962, DOI 10.1088/1361-6544/ac2b86, arXiv:2011.12076 [CR][arX]
  (mass 1; 2D rate |t|^{−3/4}; A_k with k ≤ 3, A3 exactly at cos x₁ = cos x₂ = 0, Prop. 9); V. Borovyk, M. Goldberg,
  *The Klein–Gordon equation on ℤ² and the quantum harmonic lattice*, J. Math. Pures Appl. 107 (2017) 667–696,
  DOI 10.1016/j.matpur.2016.10.002, arXiv:1304.6353 [CR][arX] (all masses, anisotropic couplings; folds and cusps only);
- the lattice wave equation: P. Schultz, *The wave equation on the lattice in two and three dimensions*, Comm. Pure
  Appl. Math. 51 (1998) 663–695 [CR, not read]; C. Bi, J. Cheng, B. Hua, *The wave equation on lattices and
  oscillatory integrals*, arXiv:2312.04130 [arX];
- the triangular lattice: H. Ge, B. Hua, L. Jia, P. Zhou, Calc. Var. PDE 64 (2025) art. 176,
  DOI 10.1007/s00526-025-03026-1, arXiv:2412.02947 [CR][arX] (A2 or A3 only, Lemma 4.3; rate |t|^{−3/4});
- the King's graph (t–t′ at t′ = t): Z. Wan, H. Zhang, arXiv:2507.20142 [arX] (A1, A2, A3 only);
- graphene: Y. Hong, Y. Tadano, C. Yang, Adv. Math. 507 (2026) 111368, DOI 10.1016/j.aim.2026.111368,
  arXiv:2503.08996 [CR][arX] (degenerate set three curves; global rate 2/3; Dirac cones).
Related, not the same problem: classifications of the critical points of the band itself (∇ε = 0, higher-order van
Hove singularities): A. Chandrasekaran, A. Shtyk, J. J. Betouras, C. Chamon, Phys. Rev. Research 2 (2020) 013355,
DOI 10.1103/physrevresearch.2.013355 [CR][arX]; N. F. Q. Yuan, H. Isobe, L. Fu, Nat. Commun. 10 (2019) 5769,
DOI 10.1038/s41467-019-13670-9 [CR][arX]. Numerical schemes lose dispersion where the symbol's Hessian degenerates:
L. I. Ignat, E. Zuazua, SIAM J. Numer. Anal. 47 (2009) 1366–1390, DOI 10.1137/070683787 [CR, abstract]; no
classification of Yee/FDTD caustics was found. 2D quantum walks: K. Watabe, N. Kobayashi, M. Katori, N. Konno,
Phys. Rev. A 77 (2008) 062331, DOI 10.1103/physreva.77.062331 [CR][arX] (limit distributions; eq. (7) dispersion);
Y. Baryshnikov, W. Brady, A. Bressler, R. Pemantle, *Two-dimensional quantum random walk*, J. Stat. Phys. 142 (print
2011, online 2010) 78–107, DOI 10.1007/s10955-010-0098-2 [CR][arX] (caustic geometry); no 2D quantum-walk ℓ¹ → ℓ^∞ dispersive estimate was found. General theory: V. I. Arnol'd,
Funct. Anal. Appl. 6 (1972) 254–272, DOI 10.1007/bf01077644 [CR]; A. N. Varchenko, Funct. Anal. Appl. 10 (1976)
175–196, DOI 10.1007/bf01075524 [CR]; I. A. Ikromov, M. Kempe, D. Müller, Acta Math. 204 (2010) 151–271,
DOI 10.1007/s11511-010-0047-6 [CR]; I. A. Ikromov, D. Müller, *Fourier Restriction for Hypersurfaces in Three Dimensions
and Newton Polyhedra*, Princeton UP 2016, DOI 10.1515/9781400881246 [CR] (Crossref and zbMATH differ by a year for the
two Funct. Anal. Appl. papers; the Crossref year is given). Formalisations: none of 2D degenerate (A2/A3/D4) bounds or
of singularity classification was found in Mathlib, Isabelle AFP or Coq (code search; 1D Morse stationary phase exists
in roos-j/lean-spherical).

**What follows.** No census across several models was found, nor a classification for the t–t′ model at general t′/t,
the 9-point stencil, Yee/FDTD, Qi–Wu–Zhang, gapped graphene or 2D quantum walks: PLAUSIBLE-not-novel (search limits:
Google Scholar unreachable, Crossref search largely rate-limited, several texts paywalled). For the models above, the
census re-derives published results and claims no novelty; they serve as external known answers (spec §5). A machine-checked
A3 (cusp) bound would serve the largest set of already-classified models (discrete Klein–Gordon, triangular lattice,
King's graph, lattice wave equation).

## Consequence

S1 must cite roos-j/lean-oscillatory and PR #39406. Building it again from scratch would duplicate open
upstream work; the decision how to proceed with M1 is the owner's (see `docs/HANDOFF.md`).

## The sharp constant of the second-derivative test is classical (found 2026-11-16, session 13)

What happened. While choosing the next mathematics the lead found a short argument that, for `f″ ≥ λ > 0` on
`[a, b]`, `|∫_a^b e^{if}| ≤ m/√λ` with `m = max_b 2|∫_0^b e^{iu²/2} du|`, attained by a quadratic phase on a symmetric
interval. The session's own map (`docs/design/unlock-map.md`, row O1) called this constant open, on the word of
K. Rogers's paper (arXiv:math/0311013), which proves `3^{3/4}·2 ≈ 4.56` and says that numerical experiments suggest
3.3643. A short proof of a problem called open is a warning sign, so the lead ran a logged search before anything
else.

What the search found (log: `numerics/results-vdc2-prior-art-search-2026-11-16.txt`, 14 queries on arXiv, zbMATH Open,
MathOverflow, Crossref and the OEIS, with positive controls):
- R. Kershner, *Determination of a van der Corput–Landau absolute constant*, Amer. J. Math. 57 (1935), and
  *Determination of a van der Corput absolute constant*, Amer. J. Math. 60 (1938) (zbMATH 0012.34801 and 0019.10902;
  titles and years from zbMATH and Crossref; **neither paper was read**).
- OEIS A143305, "Decimal expansion of van der Corput's constant", 3.3643175781…, with the formula
  `2√2 ∫_0^{√(π/2 − c)} cos(x² + c) dx` and the reference S. Finch, *Mathematical Constants* (2003), pp. 245–246 (the
  OEIS entry was read through its API; Finch's pages were not).
- Nothing among the ten papers that zbMATH lists as citing Rogers resolves the question differently, and
  MathOverflow returned no hit for two formulations.

What the lead computed: `m = 3.36431757815589910606…` by two methods that share no code (adaptive quadrature of the
defining integral with a root search for the maximum; the Fresnel functions C and S), equal to each other to 29
digits and to the OEIS value to the digits it prints.

Labels. That the sharp constant is 3.3643… and that Kershner determined it: CITED from titles, the OEIS entry and
the lead's memory of the literature, originals unread (FOLKLORE until someone reads Kershner). About Rogers's paper
(corrected 2026-11-19 after an external review, `review/2026-11-19-VC2-external-review-answers.md`): the arXiv
preprint (math/0311013 v1 of 3 November 2003, the only version on arXiv) does not cite Kershner and says that
numerical experiments suggest the value of the sharp constant for n = 2; the external reviewer reports that the
published version (Proc. Amer. Math. Soc. 133 (2005) 3543–3550, p. 3549) attributes the sharp constant for n = 2 to
Kershner (its references [6] and [7]); the lead could not open the published text and has not seen that page.
Nothing is inferred here about what the author knew. An earlier wording of this paragraph ("Rogers did not know
it") drew that inference from the preprint alone and is withdrawn. The lead's argument: a proof on paper,
unrefereed, of a known theorem; whether it differs from Kershner's is unknown. **Nothing here is claimed as new.**
What remains worth doing is a machine check of the classical sharp theorem, which would replace the constant 8 of
S1.2 by 3.3643… everywhere downstream; no formalisation of it was searched for yet.

The lead's argument, for the record (not a statement of OscInt, not refereed). Let `x₀` be the point of `[a, b]`
where the increasing function `f′` changes sign (an end point if it does not). On each side of `x₀` take the phase
`v = f(x) − f(x₀) ≥ 0` as the variable: `∫_a^b e^{if} = e^{if(x₀)} ∫_0^∞ e^{iv} ρ(v) dv`, where `ρ` is the sum over the two
sides of `1/|f′|` at the point of phase `v` (zero beyond the phase of each end point). Because `f′(y) − f′(x) ≥ y − x`,
each summand is nonincreasing in `v` and at most `1/√(2v)`, so `ρ` is nonincreasing and `ρ(v) ≤ √(2/v) =: E(v)`. For
such `ρ` and any angle θ, pairing each arc where `cos(v − θ) < 0` with the following arc where it is positive gives a
nonpositive sum, so `∫ cos(v − θ) ρ` is at most the integral over the first positive arc; if that arc starts at 0 it
is at most `Re(e^{−iθ} ∫_0^{v₁} e^{iv} E) ≤ m`, and if it starts at `v₀ > 0` it is at most
`∫_0^π sin(s) E(v₀ + s) ds ≤ ∫_0^π sin(s) E(s) ds = Im ∫_0^π e^{iv} E ≤ m`. Equality for `ρ = E` cut at the maximising
phase, that is, for a quadratic phase on a symmetric interval.

Addendum of the same day (batch VC2). The bound is now stated for a freeze as batch VC2 (`docs/statements.md`),
in a form with the profile A(w) and no supremum. The lead's proof was read step by step by a fresh referee (same
model family): correct after two minor repairs, which were made and not re-refereed (the attainment of the maximum
now rests on a hand bound for |F(2)|, at least √(144/25 + 1600/441) > √(2π); the remark on the first-derivative test
needs a reflection when the derivative decreases). Label of the theorem: classical, CITED. Label of this proof:
PROVEN on paper, one fresh referee; not machine-checked. Nothing is claimed as new.

## Batch FR (finite ring, open chain): prior art found before the freeze (2026-11-16)

The mathematics is classical: the propagator of a ring is the propagator of the line summed over images, and the
open chain with identical sites is the odd part of a ring of twice the size plus two (the discrete sine transform).
Nothing in the batch is claimed as new mathematics. What was looked for is a formalisation, and the explicit
finite-size inequalities were not searched for in print.

First pass (lead, two web searches; results pages only, no repository or paper opened):
- Query 1: Lean 4 / Mathlib formalisation of the continuous-time quantum walk on a cycle, propagator, Bessel, method
  of images, periodisation. Closest hit: github.com/emberian/graphplay (Lean 4; equitable-partition quotients of
  quantum walks, perfect state transfer, continuous-time search on K_n; per the search summary no cycle graph, Bessel
  function or images). Also inQWIRE/LeanQuantum (quantum information; not graph walks).
- Query 2: Lean / Isabelle / Coq, discrete Schrödinger equation on a finite chain with Dirichlet ends, sine transform,
  reflection. No formalisation found; analytic papers only (arXiv:2008.03698, arXiv:2608.05338, arXiv:2411.14397).
- Mathlib has the discrete Fourier transform on ZMod N (read in the second pass, below).
Label after the first pass: PLAUSIBLE-not-formalised (absence of a hit in two searches is not evidence of novelty).
Not done in either pass: the Lean Zulip archive was not searched, and the graphplay repository was not opened.

Second pass (2026-11-16, lead, during the replay; two more standard web searches, results pages only; Mathlib
sources read at the pin):
- Query 3: Isabelle AFP, circulant matrices, eigenvalues, discrete Fourier transform, cycle-graph spectrum: no
  formalisation among the results (mathematical papers only).
- Query 4: the repository emberian/graphplay: per the search summary of its README, "the equitable-partition quotient
  of quantum walks, formalized in Lean 4", with perfect-state-transfer criteria; the summary found no cycle or path
  graph in it. The repository itself was not opened (outside this session's GitHub scope); its self-reported build
  status is not verified.
- Mathlib at the pin (read by the lead): `Mathlib/Analysis/Fourier/ZMod.lean` has the discrete Fourier transform on
  `ZMod N` as a linear equivalence with its inversion formula (`ZMod.dft`, `ZMod.dft_dft`);
  `Mathlib/LinearAlgebra/Matrix/Circulant.lean` has circulant matrices; `Mathlib/Combinatorics/SimpleGraph/Circulant.lean`
  circulant graphs. None states a propagator, a method of images or a finite-size bound. FR-K's unit datum is a
  special case of orthogonality of characters, which `ZMod.dft_dft` contains in another form.
Label unchanged: PLAUSIBLE-not-formalised. The mathematics is classical; nothing in batch FR is claimed as new
mathematics. One open point recorded as CONJECTURED, not claimed: FR-P without the "− 1" in its denominator (no
certified violation in 159003 comparisons by the lead; not proved; not in the batch).

## Batch HW (the Hadamard walk on the line): prior art found before the freeze (2026-11-16)

Logged sweep: `numerics/results-hw-prior-art-search-2026-11-16.txt` (12 queries on arXiv, zbMATH Open, Crossref and
MathOverflow, 20:46Z to 21:36Z; the two Crossref free-text queries returned nothing usable).
- The rate. A. Nayak and A. Vishwanath, arXiv:quant-ph/0010117 (CITED-READ, full text): the wave function "goes as
  t^{−1/3}" near the two peaks; the appendices sketch proofs. T. Sunada and T. Tate, arXiv:1108.1878 (CITED-READ,
  sections 1 and 3): asymptotics of one-dimensional quantum walks, Airy behaviour at the walls, implicit constants.
  H. A. Carteret, B. Richmond and N. M. Temme, *Evanescence in coined quantum walks* (2005; found by title in zbMATH,
  CITED-NOT-READ): uniform asymptotics.
- The dispersive estimate. M. Maeda, H. Sasaki, E. Segawa, A. Suzuki and K. Suzuki, *Dispersive estimates for quantum
  walks on 1D lattice*, arXiv:1808.05714 (CITED-READ in LaTeX source, section on the constant coin): the estimate
  ‖U^t u‖_{ℓ^∞} ≲ t^{−1/3} ‖u‖_{ℓ¹} for a constant coin is "a direct consequence of van der Corput lemma", by "dividing
  the integral in the region" where the second or the third derivative of the dispersion relation is bounded below;
  the constant is implicit and the result is credited there to Sunada and Tate. This is the route of batch HW.
  Correction, 2026-11-19 (external review of batch HW; the lead opened both papers that day). Proposition 4.12 of
  version 3 of that paper bounds the evolution composed with the projection onto one spectral branch,
  ‖U₀ᵗ P₊‖ ≲ ⟨t⟩^{−1/3} from ℓ¹ to ℓ^∞. The estimate for the whole walk with a constant coin is Theorem 2.1 (equation
  (2.14)) of the same authors' *Scattering and inverse scattering for nonlinear quantum walks*, arXiv:1801.03214
  (version 2; Discrete Contin. Dyn. Syst. 38 (2018) 3687–3703): ‖U₀ᵗ u‖_{ℓ^∞} ≤ C t^{−1/3} ‖u‖_{ℓ¹} for t ≥ 1 and a coin
  entry with 0 < |a| < 1, C depending on a, by the same division of the integral and the van der Corput lemma; it
  says there that the estimate was first obtained by Sunada and Tate "in a slightly different form". On Sunada
  and Tate, "implicit constants" above is too coarse according to the reviewer, who read the paper in full: the
  leading Airy coefficient of their Theorem 1.3 is explicit and the remainder is not (not re-read by the lead).
  S. Richard and R. Tiedra de Aldecoa, *Decay estimates for unitary representations with applications to continuous-
  and discrete-time models* (2023; found by title in zbMATH, CITED-NOT-READ).
- Formalisation: no formal proof of a decay or dispersive estimate for a quantum walk was found (one query in this
  sweep; the searches of the batch-FR section found a Lean development of quantum walks on graphs without such
  estimates).
Labels. The rate t^{−1/3} and the dispersive estimate with an implicit constant: known (CITED). An explicit constant
for the Hadamard walk: not found in this sweep; PLAUSIBLE-not-in-print, with the stated search limits (no Google
Scholar, no subscription database, two papers known by title only). The constants of batch HW are far from sharp
(`docs/statements.md`, Batch HW, choice 3). **Nothing in batch HW is claimed as new mathematics**; the claim, if
proved, is "machine-checked, explicit constants".

## Explicit remainders for the stationary-phase leading term (gate of 2026-11-19, batch SPL)

Gate for the batch opened on 2026-11-19 (`docs/design/batch-SPL-opening.md`, section 4, which has the details).
Sixteen logged queries: `numerics/results-spl-prior-art-search-2026-11-19.txt`. Closest results: Olver, *Error bounds
for stationary phase approximations*, SIAM J. Math. Anal. 5 (1974) 19–29 (bibliographic data only; text NOT READ);
Ali Mehmeti and Dewez, arXiv:1412.5789, arXiv:1412.5792, arXiv:1512.05940, after Erdélyi (1956, NOT READ), read in
part: one variable, explicit constants, the integral split at the stationary point, remainder `O(ω^{−δ})` with
`δ < 1` after the first term for a regular amplitude; Hörmander, ALPDO I, Theorem 7.7.5 (constant not explicit). The
two-sided bound of the draft statement SPL-S (remainder at most `sup |κ| · ‖g‴‖₁ · λ^{−3/2}` with an explicit kernel
κ) was not found. That is a statement about this search, not a claim of novelty: the identity behind it is three
integrations by parts (corrected 2026-11-20; this sentence said two), and Olver's paper is unread. No formalisation of a stationary-phase leading term was found
by one arXiv query; Mathlib and the upstream repository are still to be searched.

Addendum, the same day (`review/2026-11-19-SPL-plan-referee-answers.md`, section 2). A reader with a fresh context
found that the identity behind SPL-S is classical in substance: it is the two-sided case (stationary point of order
two, regular amplitude, three integrations by parts) of Erdélyi's remainder representation, read in the
reproduction of Ali Mehmeti and Dewez (arXiv:1412.5789, Theorem 1.3), with the term in `g″(0)` folded into the
kernel; the relation between the two kernels was checked by the lead numerically. Erdélyi's bound with the separate
term gives the constant 1.2533. Olver (1974) was read only through a later account of its theorem (one-sided,
total variations over the large parameter). Mathlib at the pin has no Fresnel integral and no stationary phase.
Still unread: Olver (1974), Erdélyi's originals, the books of Olver, Wong and Zworski; the upstream repository was
not inspected. The bound with the constant `sup |κ| = 0.72197` was not found; nothing is claimed as new.

Correction and second addendum, the same day (`review/2026-11-19-SPL-external-sessions-answers.md`). The sentence
above "No formalisation of a stationary-phase leading term was found" is wrong. A session of another model family,
run by the owner, found one, and the lead read the source: `openai/math`,
`lean/OAI/Dynamics/ThreeTorus/StationaryPhase.lean` (commit 4eaee87), lemmas `quadratic_stationary_identity`,
`quadratic_stationary_error`, `quadratic_stationary_limit`: for a Schwartz amplitude `f` and `t > 0`,
`|√t ∫ f(x) e^{iπtx²} dx − e^{iπ/4} f(0)| ≤ (π/t) ∫ ξ² |𝓕⁻¹f(ξ)| dξ`. In the normalisation of batch SPL this is the
leading term with a remainder of order `λ^{−3/2}` in a Fourier-moment norm (the bound of Zworski's proof). The
value of the Fresnel integral is also formalised in Lean in two public repositories (an FLMF release,
`tendsto_fresnelC` and `tendsto_fresnelS`; lean-DLMF, `fresnel_integrals_elementary`). The lead read these three
files and did not compile them. What batch SPL would add: the remainder in `‖g‴‖₁` with an explicit kernel and
constant, for amplitudes that are not Schwartz; neither bound implies the other. The same session's literature
search (its ledger has 265 search requests) reached the verdict of the lead's reader: the identity follows from a
published remainder formula; the folded kernel with `0.72197…` was not found; Olver (1974) and Erdélyi's originals
are unread, so the evidence justifies calling the refinement neither folklore nor new. A third session derived
the identity and the constant without sight of the lead's work and got the same kernel up to a factor `i` and the
same number.

Third addendum, the same day: Erdélyi's original, READ by the lead. The owner's external session identified the
1956 book as a republication of a technical report (A. Erdélyi, *Asymptotic Expansions*, Technical Report 3,
contract Nonr-220(11), California Institute of Technology, 1955; DTIC accession AD0055660). The lead found a scan
of that report, marked as cleared for public release, at the Internet Archive (item `DTIC_AD0055660`; SHA-256 of
the PDF fetched 799cd55269d1327873cc67d7d0426980586e40af2572104d7c3c334aa81823df), and read its sections 2.8
(Fourier integrals) and 2.9 (the method of stationary phase), pages 46 to 56, in the scan's text layer, and
pages 54 and 55 as page images. What is there: the integral is broken at the stationary points into pieces on
which the phase is monotone, a neutralizer separates the two ends, and after the substitution `u^ρ = h(t) − h(α)`
the piece is integrated by parts N times against the kernels `φ_{−n−1}(u) = ((−1)^{n+1}/n!) ∫_u^∞ (z − u)^n z^{λ−1}
exp(ixz^ρ) dz` taken along the ray `arg(z − u) = π/(2ρ)` (its equation (11)); the remainder is
`R_N(x) = (−1)^{N+1} e^{ixh(α)} ∫ φ_{−N}(u) d^N(ν₁k)/du^N du` (13), bounded through
`|φ_{−n−1}(u)| ≤ (1/n!) Γ((n+1)/ρ) u^{λ−1} x^{−(n+1)/ρ}` (15, as printed). The theorem itself is stated as an asymptotic
expansion "to N terms". This confirms the account of Ali Mehmeti and Dewez and of the two readers: the identity
of SPL-I is the case `ρ = 2, λ = 1, N = 3` of (11) and (13), taken on both sides of the stationary point and added.
Not in those sections: a kernel for the two-sided integral, the folding of the term in `g″(0)`, or a number for
the supremum. Limits of this reading: it is the report, which catalogue records give as the source of the Dover
book, not the printed book; the text layer garbles formulas, and only two pages were read as images. Still
unread in the original: Olver (1974) and Erdélyi's article of 1955 (J. SIAM 3, 17–27).

## Batch SPLX: the maximiser of the SPL kernel and the best constant (targeted search, 2026-11-30, session 20)

Before the freeze of batch SPLX the lead ran two targeted queries of the alphaXiv index (arXiv only; full text of
arXiv papers; no zbMATH Open, MathSciNet, Crossref or library catalogue in this pass):
1. "Explicit or sharp constants in the error bound of the stationary phase approximation for a quadratic phase
   (one-dimensional, third derivative of the amplitude), including where the remainder kernel attains its maximum";
   keywords stationary phase, remainder, sharp constant, Fresnel.
2. "Optimal or best constant in an explicit error bound for the leading term of stationary phase ... bounded by a
   constant times the L1 norm of g‴ times λ^{−3/2}"; keywords Erdélyi, stationary phase, error bound, explicit
   constant.

Results: thirteen hits, none on this remainder or this kernel. The closest, M. Greenblatt, "A method for bounding
oscillatory integrals in terms of non-oscillatory integrals" (arXiv:2210.09093v3), was read in its theorem
statements and proofs (pages 1 to 24 as served): its one-dimensional bounds (Theorems 1.1, 1.2) carry unspecified
constants `B_{A,k}`, `B` in terms of `‖φ‖_∞ + ‖φ′‖₁` and a sublevel-set integral; no remainder kernel, no explicit
or best constant for the quadratic-phase leading term. The other hits (Airy turning-point error bounds, Jacobi and
Hartman–Watson expansions, exponential sums, piecewise polynomial approximation, cubic-phase operators) concern other
problems. Together with the sixteen queries of session 13 (`numerics/results-spl-prior-art-search-2026-11-19.txt`) and
the reading of Erdélyi's report recorded above, no source was found that locates the maximiser of `|κ|` or states the
best constant of SPL-K beyond SPL-N's bracket. This is a negative result of a narrow search, not evidence of novelty;
Olver (1974) and Erdélyi (1955) remain unread in the original, and the human specialist review that the owner's policy
requires before any novelty claim (`docs/policy.md`) has not happened.

## Batches CHEB and SPLIT: prior art found before the freeze (2026-11-30, session 20)

Batch CHEB. Search by the lead on 2026-11-30 (alphaXiv `discover_papers`, two queries: rigorous error bounds for Chebyshev
approximation of `exp(−iHt)` with exact rational coefficients or certified computation for tight-binding lattices; and
Chebyshev/Jacobi–Anger expansion of the time-evolution operator with truncation bounds and half-depth evaluation of
matrix elements by `T_{2m} = 2T_m² − 1`). Found: the Chebyshev expansion method for unitary time evolution described as
well established (arXiv:2510.10643, which extends it to non-unitary evolution); Jacobi–Anger expansions of the
propagator as the standard input of quantum signal processing (arXiv:2608.02734); nothing on an exact-rational
Chebyshev re-expansion of a truncated Taylor polynomial with a checkable certificate, and nothing formalised in a
proof assistant. Recalled, not re-read in this session: Tal-Ezer and Kosloff, J. Chem. Phys. 81, 3967 (1984) (the
Chebyshev propagator); the kernel polynomial method (Weiße, Wellein, Alvermann, Fehske, Rev. Mod. Phys. 78, 275
(2006)), whose moment doubling `μ_{2n} = 2⟨φ_n|φ_n⟩ − μ_0`, `μ_{2n+1} = 2⟨φ_{n+1}|φ_n⟩ − μ_1` is the identity CHEB-R
states for matrix elements. Conclusion: every mathematical ingredient of the batch is classical; the batch states them
for this repository's lattice group and an exact certificate. A negative search is not a claim of novelty; nothing is
claimed as new, and the human specialist review that the owner's policy requires before any such claim has not
happened.

Batch SPLIT. Search by the lead on 2026-11-30 (alphaXiv `discover_papers`, one query: rigorous bounds for the
truncated Taylor series of `exp(−iHt)` on a lattice where the remainder of a matrix element is bounded by
`|t|^{K+1}/(K+1)!` times norms of `H^{N+1}` applied to the two site vectors, and splitting `⟨x|H^{p+q}|y⟩` as
`⟨H^p x, H^q y⟩` for exact computation). Found, from titles and abstracts only (none read in full): error bounds for
splitting, Zassenhaus, Baker–Campbell–Hausdorff and Fer expansions in unitary problems (arXiv:2604.01026,
arXiv:2607.07692, arXiv:2609.28302, arXiv:2611.09571) and a Lean 4 formalisation of commutator-scaling Trotter error
bounds (arXiv:2611.27359); none is about the Taylor remainder of a single matrix element or the half-depth walk
identity. Recalled, not re-read: SPLIT-T and SPLIT-G are self-adjointness applied `p` times; RES-M is Taylor's
remainder in integral form with the Cauchy–Schwarz inequality and unitarity. Conclusion: classical; nothing is claimed
as new.

## Batch CONE: prior art found before the freeze (2026-12-02, session 21)

Search by the lead on 2026-12-02 (alphaXiv `discover_papers`, one query: exponentially weighted `ℓ²` bounds for the
unitary group of a finite-range lattice hopping operator, of Combes–Thomas or Lieb–Robinson type, with explicit
constants). Found, by title and abstract only (none read in full in this session): Lieb–Robinson bounds derived from
the Combes–Thomas estimate for quantum spin systems (arXiv:2610.28927); maximal-velocity bounds for few-body quantum
mechanics with general dispersion relations (arXiv:2409.01473); Lieb–Robinson bounds for quantum walks in electric
fields (arXiv:2611.20516). The mechanism of CONE-W, conjugating the generator by an exponential weight and bounding the
anti-Hermitian part of the conjugated operator, is the Combes–Thomas argument (J. M. Combes and L. Thomas, Comm.
Math. Phys. 34, 251–270 (1973), recalled, not re-read), standard for lattice Schrödinger operators. Nothing new is
claimed for the bound. Not found: a machine-checked statement of it, or the rational majorant CONE-X as a checkable
form. One search of one index is not a survey; absence of a result here is not evidence of novelty.

Correction of 2026-12-02, after the post-proof review (the entry above is left as written). The closest prior
statement is the one the statements' prose already names as the packet's source and that session 20 read at the
passages cited: C. Cedzich, A. Joye, A. H. Werner and R. F. Werner, *Exponential tail estimates for quantum lattice
dynamics*, arXiv:2408.02108, Ann. Henri Poincaré (2025), doi:10.1007/s00023-025-01598-4, eq. (3.6) and Lemma 3.2. It
belongs in this entry and was missing from it. Named by the adversarial referee from memory, not verified by anyone
in this session: Lieb–Robinson bounds with exponential weights (Nachtergaele and Sims; Hastings and Koma),
maximal-velocity bounds by exponential conjugation (Sigal and Wu; Arbunich, Faupin, Pusateri and Sigal), and Radin
and Simon (1978). The two arXiv identifiers of the search above (2610.28927, 2611.20516) were taken from the index's
listing and were not opened. Nothing is claimed as new for CONE-W, CONE-T or CONE-A.

## Batch SIM: prior art (2026-12-04, session 22)

No search was run for this batch: both statements are instances of HOP-E (prior art above, batch PRP) at one model,
one time and one site, followed by exact arithmetic. Recalled, not re-read: the closed form `iˣ Jₓ(2t)` of the
nearest-neighbour chain is the continuous-time quantum walk on the line (e.g. A. M. Childs, E. Farhi and S. Gutmann,
Quantum Inf. Process. 1, 35–43 (2002)), and the truncated Taylor series of `e^{itH}` with the remainder
`(|t| M)^{N+1}/(N+1)!` is classical. Nothing is claimed as new.

## Batch USIM: prior art (2026-12-05, session 23)

No search was run for this batch: the statement is an instance of HOP-E (prior art above, batches PRP and SIM) at one
model, one time and one site, followed by exact arithmetic and outward rounding. The closed form used as a test oracle,
`u(t, y + n) = e^{i t h₀} (i t p)ⁿ Σ_k (−|p|² t²)^k/(k! (k + n)!)`, is the continuous-time quantum walk on the line
(batch SIM above) with a gauge phase `p/|p|` and an on-site shift `h₀`; it is recalled, not re-read, and is not
proved in the repository. Nothing is claimed as new.

## Batch SPARSE

The source is the sparse-series experiment of PR 41 and its mathematical description in
`experiments/ring-lab/`. The tail uses factorial comparison with a geometric series and the
product error follows by telescoping. The endpoint arithmetic is elementary interval arithmetic.
The independent test reuses OSCINT's HOP-E. No novelty in these estimates is claimed. Checking a
particular detector value leaves the cost and correctness of the sparse algorithm separate.

## Batch ORD

Scaled left inverses and checking the residual are elementary linear algebra.
The signed pair series is the classical integer-order Bessel expansion
([DLMF 10.2.2](https://dlmf.nist.gov/10.2.E2)) with the directed phase
kept in a common complex factor. The error estimate uses the alternating
series test. Agreement of short walks on a periodic lattice follows from
the absence of other reachable images. The comparisons here concern the
explicit conventions of the ring-lab experiment. No new special function,
asymptotic formula or general speed advantage is claimed.
