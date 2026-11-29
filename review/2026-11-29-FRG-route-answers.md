<!--
SPDX-FileCopyrightText: 2026 Thomas Falk III <research@thomas-falk-research.com>

SPDX-License-Identifier: CC-BY-4.0
-->

# Batch FRG: answers to the route referee (2026-11-29, session 18)

Written by the lead, in the lead's words (lessons 46). One fresh-context referee of the lead's model family read the
route `docs/proof-FRG.md`, the blueprint `Blueprint/FiniteRange.lean` and the lead's assembly at 66657ae (launched
about 03:27Z, its own record 03:27:09Z to 03:39:52Z; five `#check`/`#print` probes through the session lock, one of
them a renamed copy of the assembly compiled against the blueprint, axioms the three permitted ones).

**Process record.** The three proof agents were launched at the same time as the route referee and worked in
scratch (lessons 42 allows proof drafts outside the repository while a route referee runs). They finished
(03:38:49Z, 03:39:00Z, 03:39Z) before the referee's report (03:39:52Z), so, as with batch LOC2 in session 17, the
route review was not answered before the parts were written. No part entered the tree before these answers; the
parts were integrated at 03:41Z, after the report was read. None of the referee's findings required a change to a
part.

**Outcome: all eight blueprint propositions TRUE and provable at the pin; the assembly derives the four statements
with nothing circular or vacuous; no FATAL, no MAJOR.**

| ID | Severity | Finding (lead's words) | Answer |
|---|---|---|---|
| m1 | MINOR | The route does not state that F-unique, F-norm and F-taylor need the operator of F-op and a shared "derivative of a solution is `(I • A)(u t)`" lemma. | Accepted. As built: `OscInt.FiniteRangeAux.solution_hasDerivAt` in `OscInt/Front/FiniteRangeDeriv.lean` (agent P1); agent P2 wrote its own copy `TaylorAux.sol_deriv` (briefed so, to run in parallel). Recorded in the route's revision section. |
| m2 | MINOR | The route's t < 0 sketch for F-taylor reflects to the hopping −h, but `TaylorFacts`'s norm hypothesis covers solutions of h only. | Accepted; the part as built does what the referee recommends: the reflected curve's norm bound comes from u's conservation directly, with `HasDerivAt.scomp` and `hasDerivAt_neg`. Route revised. |
| m3 | MINOR | F-conv's "finite expansion of P^k" is the hard way; the eigenvalue recursion of batch LS is shorter. | Accepted; the part as built uses the recursion (`hop_character`, `hopCoef_succ`). Route revised. |
| m4 | MINOR | F-conv is one proposition where batch LS had four, so there are no intermediate interfaces. | Noted. The part was completed as one proposition with four files and named intermediate lemmas (`hopStencil_conv`, `hopStencil_fourier`, `hopKernel_hasSum`); no split needed now. |
| m5 | MINOR | Two names the route cites (`tsum_sum`, `tsum_comm'`) do not exist at the pin, so the route's "every name `#check`ed" sentence was inaccurate. | Accepted (a false check claim in a record, as lessons 66): the revision section corrects it; the names the parts use are in `MathlibNames.lean`, compiled. |
| n1–n4 | NIT | Factor order in `RCLike.inner_apply`; deprecated `ContinuousLinearMap.mul_apply`/`sum_apply`; F-norm needs no real part; prose item 2 of FRG says FRG-K assumes Hermitian "because the route goes through unitarity", but the route goes through the power series. | Noted; n4 is a prose imprecision in `docs/statements.md` item 2, answered here (the Hermitian hypothesis of FRG-K is unused by the proof). |
