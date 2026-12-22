/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Counting

/-!
# M03 — Consequences of condition (i): Lemma 7 and Claim 9

All that the proof of sufficiency uses of condition (i) is collected in the structure
`MOO.LocalData`: the separation radii `δ_λ`, the bound of the number of points in the discs
`D(z, ε q(z))`, and the bound of the logarithmic sum on the annuli `δ_λ ≤ |z - λ| ≤ 2 δ_λ`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- The local information on `X` obtained from condition (i). -/
structure LocalData (ω : ℝ → ℝ) (X : Variety) where
  /-- The constant of all the estimates. -/
  C : ℝ
  /-- The relative size of the discs `D(z, ε q(z))`. -/
  ε : ℝ
  /-- The separation radii `δ_λ`. -/
  δ : ℂ → ℝ
  one_le_C : 1 ≤ C
  ε_pos : 0 < ε
  ε_le_one : ε ≤ 1
  δ_pos : ∀ a, 0 < δ a
  δ_le : ∀ a, δ a ≤ 1 / 4
  mult_le : ∀ a ∈ X.support, X.mult a ≤ C * bigWeight ω a
  /-- `δ_λ` is not smaller than `e^{-C q(λ) / m_λ}`. -/
  mult_mul_log_le : ∀ a ∈ X.support, X.mult a * Real.log (1 / δ a) ≤ C * bigWeight ω a
  /-- The discs `D(λ, 2 δ_λ)` are pairwise disjoint. -/
  separated : ∀ a ∈ X.support, ∀ b ∈ X.support, a ≠ b → 4 * max (δ a) (δ b) ≤ ‖a - b‖
  /-- Lemma 7 (ii). -/
  count_le : ∀ z, X.count z (ε * bigWeight ω z) ≤ C * bigWeight ω z
  /-- The estimate behind Claims 9 and 11. -/
  sum_log_le : ∀ a ∈ X.support, ∀ z, δ a ≤ ‖z - a‖ → ‖z - a‖ ≤ 2 * δ a →
    ∑ w ∈ X.near z (ε * bigWeight ω z), X.mult w * Real.log (bigWeight ω z / ‖w - z‖) ≤
      C * bigWeight ω z

/-- Condition (i) provides the local data. -/
theorem ConditionI.nonempty_localData (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    Nonempty (LocalData ω X) :=
  sorry

/-- **Lemma 7 (i)**, p. 3465: under condition (i), `X` is weakly separated. -/
theorem lemma7_i (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ a ∈ X.support, ∀ b ∈ X.support, a ≠ b →
      2 * δ * max (Real.exp (-C * weight ω a / X.mult a)) (Real.exp (-C * weight ω b / X.mult b)) ≤
        ‖a - b‖ :=
  sorry

/-- **Lemma 7 (ii)**, p. 3465: under condition (i), `n(z, ε p(z), X) ≤ C (1 + p(z))` for all `z`.
(The summand `1` is missing in the paper. It is needed near the origin when `0 ∈ Λ`.) -/
theorem lemma7_ii (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z, X.count z (ε * weight ω z) ≤ C * (1 + weight ω z) :=
  sorry

/-- **Claim 9**, p. 3468, for all `X` satisfying (i): for some separation radii `δ_λ` as in
Lemma 7 (i) and `ε` small, `N(z, ε q(z)) ≤ C q(z)` on the annuli `δ_λ ≤ |z - λ| ≤ 2 δ_λ`, which
contain the support of `∂̄F`. The radii are part of `d`, which exists by
`ConditionI.nonempty_localData`. -/
theorem claim9 (d : LocalData ω X) :
    ∀ a ∈ X.support, ∀ z, d.δ a ≤ ‖z - a‖ → ‖z - a‖ ≤ 2 * d.δ a →
      X.intCount z (d.ε * bigWeight ω z) ≤ d.C * bigWeight ω z :=
  sorry

end MOO
