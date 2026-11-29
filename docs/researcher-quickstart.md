<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Researcher quickstart: from hypothesis to reusable evidence

1. Identify model, units, sign, dimension and normalization; start with [applications](applications.md), [which theorem](which-theorem.md), and [statements](statements.md). Separate asymptotic exponent from computable constant. Match every hypothesis, including amplitude regularity, support and exact quantifiers. A sampled check is not a general proof.
2. Choose a published release or reviewed exact commit; record full commit, Lean/Mathlib pin, registry hash from a trusted source, theorem label/name and model assumptions. See [release notes](release-notes/) and [status](STATUS.md).
3. Lean: follow [downstream guide](downstream.md) and [cookbook](cookbook.md). Numerical: [Python](../python/README.md) or [Rust](../rust/oscint-cert/README.md); current kinds listed in [contract](contract/certificate-v0.md). Only use a numerical evaluator for a supported quantity and valid input. A user-provided constant from an existential theorem is not a certified number.
4. Save exact input bytes, certificate, verdict, exit code, version, trusted registry pin and assumptions. For sweeps, keep unresolved points visible; plot only with clear interval/error semantics. Distinguish L4 theorem from L2 numerical enclosure, L3 paper identification, physical model and experimental data. A numeric verdict is not a hardware validation or human peer review.
5. For a discrepancy: minimize input, record expected and observed statuses, tool versions and pin; use [support](../SUPPORT.md), [security](../SECURITY.md) when appropriate. For mathematical evidence run the documented isolated replay, not an arbitrary `lake build` as a replacement. For potential new kinds/models see [roadmap](ROADMAP.md); proposals not yet accepted are not existing guarantees.

Examples to investigate: lattice dynamics with exact time/site inputs; derivative-based oscillatory integrals when hypothesis checker applies; applications of stationary-phase constants when amplitude hypotheses are independently established. Finite-device comparison and nonlinear scattering are scoped future work; avoid relying on planned results.
