/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Separation
public import BeurlingInterpolation.Regularization
public import BeurlingInterpolation.Potentials

/-!
# M12 — The weight for Hörmander's theorem

For a finite subset `F` of `Λ` we build a function `Φ`, of class `C²` and subharmonic off `F`, with
`Φ ≃ β q` on the annuli `δ_λ ≤ |z - λ| ≤ 2 δ_λ`, `Φ ≤ K β q` everywhere, and a singularity
`m_λ log |z - λ|²` at each `λ ∈ F`. The constants do not depend on `F`. This weight takes care at
once of the three regions `Ω₀`, `Ω₊`, `Ω₋` of the paper.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Laplacian
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- The sum of the potentials of the points `λ ∈ F` with `|Im λ| ≤ ω |λ|` (discs) and
`|Im λ| > ω |λ|` (line), with multiplicities; `ε` is the relative size of the discs. -/
def singularPart (ω : ℝ → ℝ) (X : Variety) (ε : ℝ) (F : Finset ℂ) (z : ℂ) : ℝ :=
  ∑ a ∈ F, X.mult a *
    if ω ‖a‖ < |a.im| then linePot a z else discPot a (ε * bigWeight ω a) z

/-- Lower bound of the Laplacian of the singular part. -/
theorem exists_neg_laplacian_singularPart_le (hω : IsBeurlingWeight ω) (d : LocalData ω X)
    (hII : ConditionII ω X) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ A K : ℝ, 0 < A ∧ 0 < K ∧
      ∀ F : Finset ℂ, ↑F ⊆ X.support → ∀ z ∉ F,
        -Δ (singularPart ω X ε F) z ≤ K * (1 / √(1 + z.im ^ 2) ^ 3) +
          if |z.im| ≤ A * (1 + ω |z.re|) then K / bigWeight ω z else 0 :=
  sorry

/-- Lower bound of the singular part on the annuli (Claims 9 and 11). -/
theorem exists_neg_singularPart_le (hω : IsBeurlingWeight ω) (d : LocalData ω X)
    (hII : ConditionII ω X) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ K : ℝ, 0 < K ∧
      ∀ F : Finset ℂ, ↑F ⊆ X.support → ∀ a ∈ X.support, ∀ z,
        d.δ a ≤ ‖z - a‖ → ‖z - a‖ ≤ 2 * d.δ a →
          -singularPart ω X ε F z ≤ K * bigWeight ω z :=
  sorry

/-- The weight for Hörmander's theorem. -/
theorem exists_total_weight (hω : IsBeurlingWeight ω) (d : LocalData ω X)
    (hII : ConditionII ω X) :
    ∃ β₀ K : ℝ, 0 < β₀ ∧ 0 < K ∧ ∀ β, β₀ ≤ β → ∀ F : Finset ℂ, ↑F ⊆ X.support →
      ∃ Φ : ℂ → ℝ, ContDiffOn ℝ 2 Φ (↑F : Set ℂ)ᶜ ∧ (∀ z ∉ F, 0 ≤ Δ Φ z) ∧
        (∀ z ∉ F, Φ z ≤ K * β * bigWeight ω z) ∧
        (∀ a ∈ F, ∀ z, d.δ a ≤ ‖z - a‖ → ‖z - a‖ ≤ 2 * d.δ a →
          (β - K) * bigWeight ω z ≤ Φ z) ∧
        ∀ a ∈ F, ∃ c : ℝ, ∀ᶠ z in 𝓝[≠] a, Φ z ≤ X.mult a * Real.log (‖z - a‖ ^ 2) + c :=
  sorry

end MOO
