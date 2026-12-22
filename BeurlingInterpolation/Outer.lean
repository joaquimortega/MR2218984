/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Weight

/-!
# M07 — A holomorphic function with real part close to `ω`

The function `log H = u + i ũ` of p. 3464, where `u` is the Poisson integral of `ω |t|`. We use the
explicit formula `log H z = (2 z / (π i)) ∫₀^∞ ω t / (t² - z²) dt`.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ}

/-- There is a holomorphic function `L = log H` in the upper half-plane with
`|Re L z - ω |z|| ≤ A + B Im z` (p. 3464, where [Bj66, Lemma 1.3.11] is quoted). -/
theorem IsBeurlingWeight.exists_outer (hω : IsBeurlingWeight ω) :
    ∃ (L : ℂ → ℂ) (A B : ℝ), 0 < A ∧ 0 < B ∧ DifferentiableOn ℂ L {z | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → |(L z).re - ω ‖z‖| ≤ A + B * z.im :=
  sorry

end MOO
