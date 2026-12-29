# Priority, scope and verification record

Literature pass on 12 December 2026. A claim of priority would require
further work, especially a specialist search in special functions and optics.

### What was already known

- [OscInt T0E′](../../OscInt/Statements/LatticeCubeRoot.lean) gives
  $8(1+\sqrt7)/3$ for the unnormalized finite cosine integral at **all real**
  frequencies. [The older prior-art disclosure](../../docs/prior_art.md)
  already separates lattice sites from fractional interpolation.
- The previous local B3 search (`B3-SHARP/lattice.log`, SHA-256
  `1011a5a48e38a916f4954ba505ebf1e99a9968da3910cae83b81fb82762c6cca`)
  reported approximately $(5.795076136,4.403053993)$ and $5.04957853$.
  It also gave a ball evaluation at a nearby point. This prior lead is
  credited for the candidate. A point or a grid supplies a lower bound.
  The new computation addresses global exclusion, uniqueness and precision.
  The prior log is unnecessary for replay.
- [Landau, 2000](https://doi.org/10.1112/S0024610799008352) and his
  [open survey, especially p. 153](https://ejde.math.txstate.edu/conf-proc/04/l1/landau.pdf)
  give sharp uniform Bessel estimates in the order and the argument.
  [Korotyaev and Møller](https://arxiv.org/abs/1701.03605) apply lattice
  Bessel estimates. Their integer-frequency setting is the relevant
  comparison for genuine discrete sites. Our [integer check](INTEGER.md)
  is a positive control. The real-frequency integral contains an additional
  endpoint contribution.
- [NIST DLMF §10.19(iii)](https://dlmf.nist.gov/10.19#iii) already gives
  transition asymptotics for Bessel functions. [Bhandari and Durganandini](https://arxiv.org/abs/1903.07838)
  describe Airy behavior in quantum walks. [Dunster](https://arxiv.org/abs/2104.01700)
  treats related inhomogeneous special functions and
  [Nemes](https://arxiv.org/abs/1311.2522) gives detailed Anger–Weber asymptotics.
  [Temme](https://ir.cwi.nl/pub/4183/) discusses quadrature on paths chosen
  using asymptotic analysis. Airy scaling, Bessel expansions, complex contour
  deformation, windowing and Gauss quadrature are established methods.
- The [DLMF Anger–Weber definitions](https://dlmf.nist.gov/11.10)
  use particular integration ranges. Shifting the integration range of a
  nonperiodic exponential can change the correction. Formula (1) accounts
  for the two endpoints of this particular interval.

### What to challenge

Searches included the candidate digits 5.04957853, sharp discrete
Schrödinger dispersive constants with real interpolation, finite Fourier
transforms of phase-modulated signals, noninteger Bessel integrals, incomplete
Bessel and Anger–Weber expansions, and higher-order front asymptotics.
I found no direct match for the global real optimizer with this exact phase
and interval, or for the second-order envelope comparison in [LIMITS.md](LIMITS.md).
That is limited negative evidence. Work indexed under diffraction, aperture
theory or sampling could express either result in another convention.
The endpoint identity and the mask in isolation are particularly likely
to have equivalents. No exhaustive bibliographic or patent search was made.

Suggested order for an external review, without relying on the reported numbers

1. Reconstruct the function from the Lean definition. Derive the translated
   endpoint term, check the sign for a half order, and check the large-time
   split without using the argument version of Landau's estimate.
2. Independently search for the worst competing lobe. Audit the interpolation
   constants, every discarded boundary, the fixed-point errors and the local
   Hessian. Change both the mesh and the integral representation.
3. Derive the first Airy correction in the **argument** scaling used here.
   Test whether exchanging maximum and limit is justified, including distance
   to the nearest integer and phase alignment for the continuum.
4. Check the beta moments, contour tails, Cauchy remainder, exact input
   convention and signed complex window against an independent implementation.
   Rebenchmark on isolated hardware with more libraries and optimized compiled
   code before making any wider performance comparison.

### Current practice in AI-assisted discovery

The search also checked recent primary announcements. [OpenAI's October account](https://openai.com/index/building-scientific-understanding-with-academic-communities/)
describes discovery, Lean formalization and specialist collaboration as
separate steps. [Anthropic's November physics report](https://www.anthropic.com/research/claude-black-hole-physics)
describes the role of cross-checks and prior failed attempts. [Google DeepMind's
November quantum algorithms release](https://deepmind.google/blog/finding-faster-quantum-algorithms-with-agents-and-formal-verification/)
links specifications, a library and verified solutions. [Anthropic's December 8
astronomy report](https://www.anthropic.com/research/new-dwarf-planet-hidden-in-public-data)
describes a candidate extracted from public observations. These reports do
not establish a daily rate of verified solutions.

This experiment was drafted and implemented by OpenAI Codex. Both numerical
routes share authorship. The [initial specification](SPEC.md) preceded the
compact checker. The contour, exact error disk, window and second-order
envelopes were developed after that specification. Their validation is
exploratory. No human referee or blind independent agent participated.
The analytic steps, the imported special-function results, and the correctness
of Python and FLINT are outside a Lean trust chain. No statement, proof,
stamp, axiom audit or accepted OscInt certificate is changed by this experiment.
