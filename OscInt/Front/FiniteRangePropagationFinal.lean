/-
Copyright (c) 2026 Thomas Falk III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Falk III
SPDX-License-Identifier: Apache-2.0
-/
import OscInt.Front.FiniteRangePropagationAssembly
import OscInt.Front.FiniteRangePropagationDelta
import OscInt.Front.FiniteRangePropagationSupp
import OscInt.Front.FiniteRangePropagationMass
import OscInt.Front.FiniteRangePropagationRec
import OscInt.Front.FiniteRangePropagationEnc
import OscInt.Front.FiniteRangePropagationDuhamel

/-! # Batch PRP: the five statements, proved (route `docs/proof-PRP.md`, assembly `FiniteRangePropagationAssembly`) -/

namespace OscInt.API

open OscInt.Statements OscInt.FiniteRangePropagationAux

/-- **PROP-P** Enclosures of `u(t, x)` from the Taylor polynomial of FRG-T. -/
theorem finiteRangeEnclosure : FiniteRangeEnclosureStatement := propP_of P2.encFacts

/-- **PROP-S** Support of the Taylor polynomial of `δ_y` and the all-site bound. -/
theorem finiteRangeSupportBound : FiniteRangeSupportStatement := propS_of P1.deltaFacts P1.suppFacts P2.encFacts

/-- **PROP-U** Perturbation in time and hopping. -/
theorem finiteRangePerturbation : FiniteRangePerturbationStatement := propU_of P3.lipFacts P3.duhamelFacts

/-- **PROP-R** The exact Gaussian-integer recurrence computes the Taylor polynomial. -/
theorem finiteRangeRecurrence : FiniteRangeRecurrenceStatement := propR_of P1.recFacts

/-- **HOP-E** The statement of the certificate kind `hop-entry`. -/
theorem hopEntry : HopEntryStatement := hopE_of P1.deltaFacts P1.recFacts P2.encFacts P1.massFacts

end OscInt.API
