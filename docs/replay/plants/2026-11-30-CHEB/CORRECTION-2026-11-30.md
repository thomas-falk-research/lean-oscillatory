<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Correction (2026-11-30, after the blind pre-proof reviews)

Added by the lead; `README.md` in this directory is the sanity agent's record and is kept as written. The paragraph on M-b says the
factor `1/2` on CHEB-M's radius "is invisible on one-pair stencils: there the leading site error is exactly `e/2`".
That is false as a bound: pre-proof referee A found, exactly, `(|u| − |P|)/e = 0.5220681…` on the one-pair stencil
`S = {±e}`, `h(±e) = (1 ± i)/4`, `y = 0`, `x = −e`, `t = 1/8`, `N = 2`, `M = 16`, and the lead reproduced it
(`review/2026-11-30-CHEB-SPLIT-preproof-answers.md`, finding A1). M-b's outcome (DETECTED, with the three-pair witness
of `README.md`) is unchanged; only the claim that one pair cannot refute it is withdrawn. This note is a separate file so that `SHA256SUMS.txt`, which lists
the files as the agent delivered them, still verifies.
