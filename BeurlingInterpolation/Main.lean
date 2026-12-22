/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Carleson
public import BeurlingInterpolation.Sufficiency

/-!
# M16 — Main results: Theorem 1, Theorem A for Beurling weights, `Ê'(ℝ)`
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- **Theorem 1**, p. 3462. Let `p z = |Im z| + ω |z|` be a Beurling weight. A variety
`X = {(λ, m_λ)}` is `A_p`-interpolating if and only if
(i) `N(λ, p(λ), X) ≤ C p(λ)` for all `λ ∈ Λ`, and
(ii) `sup_{x ∈ ℝ} ∑_{λ : |Im λ| > ω |λ|} m_λ |Im λ| / |x - λ|² < ∞`. -/
theorem theorem1 (hω : IsBeurlingWeight ω) (X : Variety) :
    IsInterpolating (weight ω) X ↔ ConditionI (weight ω) X ∧ ConditionII ω X :=
  sorry

/-- The algebra `Ê'(ℝ)` is `A_p` for the weight (1), `p z = |Im z| + log (1 + |z|²)`
(p. 3459). -/
theorem memA_log_iff_memFourierE (f : ℂ → ℂ) :
    MemA (weight fun t ↦ Real.log (1 + t ^ 2)) f ↔ MemFourierE f :=
  sorry

/-- **Theorem 1 for `Ê'(ℝ)`**, the result of the title: the case
`p z = |Im z| + log (1 + |z|²)`. -/
theorem theorem1_fourierE (X : Variety) :
    (∀ v : ℂ → ℕ → ℂ, HasGrowth (weight fun t ↦ Real.log (1 + t ^ 2)) X v →
        ∃ f : ℂ → ℂ, MemFourierE f ∧ Interpolates X v f) ↔
      ConditionI (weight fun t ↦ Real.log (1 + t ^ 2)) X ∧
        ConditionII (fun t ↦ Real.log (1 + t ^ 2)) X :=
  sorry

/-- **Theorem A**, p. 3461, for Beurling weights: `X` is `A_p`-interpolating if and only if there is
`f ∈ A_p` with `X ⊆ 𝒵(f)` and `|f^{(m_λ)}(λ) / m_λ!| ≥ δ e^{-C p(λ)}` for all `λ ∈ Λ`. (The paper
quotes this from [BrLi95], for subharmonic weights; here it is a consequence of Theorem 1.) -/
theorem theoremA (hω : IsBeurlingWeight ω) (X : Variety) :
    IsInterpolating (weight ω) X ↔
      ∃ f : ℂ → ℂ, MemA (weight ω) f ∧
        (∀ a ∈ X.support, (X.mult a : ℕ∞) ≤ analyticOrderAt f a) ∧
        ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ a ∈ X.support, δ * Real.exp (-C * weight ω a) ≤
          ‖iteratedDeriv (X.mult a) f a / ((X.mult a).factorial : ℂ)‖ :=
  sorry

/-- Equivalent weights have the same interpolating varieties (p. 3465). -/
theorem isInterpolating_congr {p p' : ℂ → ℝ} {c c' : ℝ} (hc : 0 < c)
    (h₁ : ∀ z, p z ≤ c * p' z + c') (h₂ : ∀ z, p' z ≤ c * p z + c') :
    IsInterpolating p X ↔ IsInterpolating p' X :=
  sorry

/-- For varieties in a region `|Im z| ≤ c ω |z|`, condition (i) is not affected by replacing `ω`
by `c ω`. -/
theorem ConditionI.const_mul (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) {c : ℝ}
    (hc : 1 ≤ c) (hX : ∀ a ∈ X.support, |a.im| ≤ c * ω ‖a‖) :
    ConditionI (weight fun t ↦ c * ω t) X :=
  sorry

/-- The geometric condition of Ehrenpreis–Malliavin and Squires (p. 3460 and Remark 2): if `Λ` is
contained in a region `|Im z| ≤ C ω |z|`, then `X` is interpolating if and only if condition (i)
holds. -/
theorem isInterpolating_iff_conditionI (hω : IsBeurlingWeight ω)
    (hX : ∃ C : ℝ, ∀ a ∈ X.support, |a.im| ≤ C * ω ‖a‖) :
    IsInterpolating (weight ω) X ↔ ConditionI (weight ω) X :=
  sorry

end MOO
