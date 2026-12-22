/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# M13 — The `∂̄`-operator: definitions

**Provenance.** Copied from the companion project MR1655834 (`BerndtssonOrtegaCerda/Defs.lean`, same
author, Apache-2.0).
-/

@[expose] public noncomputable section

open Complex

namespace MOO

/-- The Wirtinger derivative `∂f/∂z̄ = ½ (∂f/∂x + i ∂f/∂y)`. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

end MOO
