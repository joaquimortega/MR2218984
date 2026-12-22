/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Dbar.Defs

/-!
# M14 — The smooth interpolating function

The function `F = ∑ p_λ 𝒳(|z - λ|² / δ_λ²)` of p. 3467.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

/-- The smooth interpolating function, for finitely many points `a ∈ F` with separation radii `δ a`,
multiplicities `m a` and values `v a l`. The constant `K` is absolute. -/
theorem exists_smooth_interpolant :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : Finset ℂ) (m : ℂ → ℕ) (δ : ℂ → ℝ) (v : ℂ → ℕ → ℂ),
      (∀ a ∈ F, 0 < δ a ∧ δ a ≤ 1 / 4) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → 4 * max (δ a) (δ b) ≤ ‖a - b‖) →
      ∃ G : ℂ → ℂ, ContDiff ℝ 1 G ∧
        (∀ a ∈ F, ∀ z ∈ closedBall a (δ a), G z = ∑ l ∈ Finset.range (m a), v a l * (z - a) ^ l) ∧
        (∀ z, G z = 0 ∨ ∃ a ∈ F, ‖z - a‖ ≤ 2 * δ a ∧
          ‖G z‖ ≤ ∑ l ∈ Finset.range (m a), ‖v a l‖) ∧
        ∀ z, dbar G z = 0 ∨ ∃ a ∈ F, δ a ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ 2 * δ a ∧
          ‖dbar G z‖ ≤ K / δ a * ∑ l ∈ Finset.range (m a), ‖v a l‖ :=
  sorry

end MOO
