/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# M13 — The `∂̄`-operator: definition

`dbar f z` is the Wirtinger derivative `∂f/∂z̄` of a function of one variable, in coordinates. It is
the value at `1` of Tau Ceti's `TauCeti.conjWirtingerDeriv f z` (`dbar_eq_conjWirtingerDeriv`),
whose calculus is used in the proofs.

**Provenance.** The definition is copied from the companion project MR1655834
(`BerndtssonOrtegaCerda/Defs.lean`, same author, Apache-2.0).
-/

@[expose] public noncomputable section

open Complex

namespace MOO

/-- The Wirtinger derivative `∂f/∂z̄ = ½ (∂f/∂x + i ∂f/∂y)`. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

/-- `dbar f z` is the value at `1` of Tau Ceti's conjugate Wirtinger derivative of `f` at `z`. -/
theorem dbar_eq_conjWirtingerDeriv (f : ℂ → ℂ) (z : ℂ) :
    dbar f z = TauCeti.conjWirtingerDeriv f z 1 := by
  simp [dbar, TauCeti.conjWirtingerDeriv_apply]

end MOO
