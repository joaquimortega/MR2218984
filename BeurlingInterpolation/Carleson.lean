/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Necessity
public import BeurlingInterpolation.Outer

/-!
# M08 — Necessity of condition (ii): Proposition 5
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- A peak family of `X` gives one of its reflection. -/
theorem HasPeakFamily.reflect {k : ℂ → ℕ} (h : HasPeakFamily ω X k) :
    HasPeakFamily ω X.reflect fun a ↦ k (conj a) :=
  sorry

/-- Jensen's inequality in the half-plane for a peak family. -/
theorem HasPeakFamily.exists_sum_log_le (hω : IsBeurlingWeight ω) {k : ℂ → ℕ}
    (h : HasPeakFamily ω X k) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, 0 < a.im → ∀ S : Finset ℂ,
      (∀ b ∈ S, b ∈ X.support ∧ 0 < b.im ∧ b ≠ a) →
        k a * Real.log (2 * a.im) + ∑ b ∈ S, X.mult b * Real.log (‖a - conj b‖ / ‖a - b‖) ≤
          C * bigWeight ω a :=
  sorry

/-- A peak family with `k(λ) ≤ m_λ`, together with condition (i), gives condition (ii). -/
theorem HasPeakFamily.conditionII (hω : IsBeurlingWeight ω) {k : ℂ → ℕ}
    (h : HasPeakFamily ω X k) (hk : ∀ a, k a ≤ X.mult a) (hI : ConditionI (weight ω) X) :
    ConditionII ω X :=
  sorry

/-- **Proposition 5**, p. 3463: if `X` is `A_p`-interpolating, there is `C > 0` such that
`∑_{λ' ∈ Λ ∩ ℍ, λ' ≠ λ} m_{λ'} log |(λ - λ') / (λ - λ̄')|⁻¹ ≤ C p(λ)` for all `λ ∈ Λ ∩ ℍ`. (The
paper assumes `Λ ∩ ℝ = ∅`; this is not needed.) -/
theorem proposition5 (hω : IsBeurlingWeight ω) (hX : IsInterpolating (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, 0 < a.im →
      ∑' b : {b : ℂ // 0 < b.im ∧ b ≠ a},
        ENNReal.ofReal (X.mult b * Real.log (‖a - b‖ / ‖a - conj (b : ℂ)‖)⁻¹) ≤
          ENNReal.ofReal (C * weight ω a) :=
  sorry

/-- The necessity of condition (ii) in Theorem 1. -/
theorem IsInterpolating.conditionII (hω : IsBeurlingWeight ω)
    (hX : IsInterpolating (weight ω) X) : ConditionII ω X :=
  sorry

end MOO
