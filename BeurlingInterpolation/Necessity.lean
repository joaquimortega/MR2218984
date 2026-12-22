/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Schwarz
public import BeurlingInterpolation.Stable

/-!
# M06 — Necessity of condition (i): Theorem 4

A *peak family* for `X` consists of entire functions `f_λ z = (z - λ)^{k(λ)} g_λ z`, `λ ∈ Λ`, that
vanish on the rest of `X`, with a uniform bound in `A_p` and with `|g_λ(λ)|` not too small. The
functions of Lemma 3 are peak families, and so is the single function of Theorem A. The conditions
(i) and (ii) of Theorem 1 follow from the existence of such families.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- `X` has a peak family with orders `k`. -/
def HasPeakFamily (ω : ℝ → ℝ) (X : Variety) (k : ℂ → ℕ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ a ∈ X.support, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ z, ‖(z - a) ^ k a * g z‖ ≤ Real.exp (A + B * weight ω z)) ∧
    Real.exp (-(A + B * weight ω a)) ≤ ‖g a‖ ∧
    ∀ b ∈ X.support, b ≠ a → (X.mult b : ℕ∞) ≤ analyticOrderAt g b

/-- The functions `f_λ` of Lemma 3 are a peak family of order `0`. -/
theorem IsInterpolating.hasPeakFamily_zero (hω : IsBeurlingWeight ω)
    (hX : IsInterpolating (weight ω) X) : HasPeakFamily ω X fun _ ↦ 0 :=
  sorry

/-- The functions `g_λ` of Lemma 3 are a peak family of order `m_λ - 1`. -/
theorem IsInterpolating.hasPeakFamily_pred (hω : IsBeurlingWeight ω)
    (hX : IsInterpolating (weight ω) X) : HasPeakFamily ω X fun a ↦ X.mult a - 1 :=
  sorry

/-- A peak family with `m_λ ≤ k(λ) + 1` gives condition (i). -/
theorem HasPeakFamily.conditionI (hω : IsBeurlingWeight ω) {k : ℂ → ℕ}
    (h : HasPeakFamily ω X k) (hk : ∀ a, X.mult a ≤ k a + 1) : ConditionI (weight ω) X :=
  sorry

/-- **Theorem 4**, p. 3463: if `X` is `A_p`-interpolating, then condition (i) of Theorem 1
holds. -/
theorem theorem4 (hω : IsBeurlingWeight ω) (hX : IsInterpolating (weight ω) X) :
    ConditionI (weight ω) X :=
  sorry

end MOO
