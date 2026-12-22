/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.TotalWeight
public import BeurlingInterpolation.Dbar.Solve
public import BeurlingInterpolation.SmoothInterpolant
public import BeurlingInterpolation.Stable

/-!
# M15 — Sufficiency
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- Removable singularities in weighted `L²`: a holomorphic function `u` in a punctured disc with
`∫ |u|² / |z - a|^{2m} < ∞`, `m ≥ 1`, extends holomorphically with a zero of order at least `m`. -/
theorem exists_extension_of_lintegral_lt_top {u : ℂ → ℂ} {a : ℂ} {r : ℝ} {m : ℕ} (hr : 0 < r)
    (hm : m ≠ 0) (hu : DifferentiableOn ℂ u (ball a r \ {a}))
    (hI : ∫⁻ z in ball a r, ENNReal.ofReal (‖u z‖ ^ 2 / ‖z - a‖ ^ (2 * m)) < ∞) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a r) ∧ ∀ z ∈ ball a r \ {a}, u z = (z - a) ^ m * g z :=
  sorry

/-- The `L²` mean-value estimate. -/
theorem norm_sq_le_lintegral_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    ENNReal.ofReal (‖f z‖ ^ 2) ≤
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w in ball z 1, ENNReal.ofReal (‖f w‖ ^ 2) :=
  sorry

/-- Interpolation on the finite subsets of `Λ`, with bounds that do not depend on the subset. -/
theorem exists_interpolant_finset (hω : IsBeurlingWeight ω) (d : LocalData ω X)
    (hII : ConditionII ω X) (α : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : Finset ℂ, ↑F ⊆ X.support → ∀ v : ℂ → ℕ → ℂ,
      (∀ a ∈ F, ∑ l ∈ Finset.range (X.mult a), ‖v a l‖ ≤ Real.exp (α * bigWeight ω a)) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ M * Real.exp (M * bigWeight ω z)) ∧
          ∀ a ∈ F, ∀ l < X.mult a, iteratedDeriv l f a / (l.factorial : ℂ) = v a l :=
  sorry

/-- The sufficiency of the conditions of Theorem 1. -/
theorem isInterpolating_of_conditionI_of_conditionII (hω : IsBeurlingWeight ω)
    (hI : ConditionI (weight ω) X) (hII : ConditionII ω X) : IsInterpolating (weight ω) X :=
  sorry

end MOO
