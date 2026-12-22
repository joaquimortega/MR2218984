/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Weight

/-!
# M02 — Counting functions

`n(z, r)` and `N(z, r)` as finite sums, operations on varieties, and condition (i) in terms of
`q = max 1 p`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

namespace Variety

variable (X : Variety)

theorem mem_support {a : ℂ} : a ∈ X.support ↔ X.mult a ≠ 0 :=
  sorry

theorem finite_support_inter_closedBall (z : ℂ) (r : ℝ) : (X.support ∩ closedBall z r).Finite :=
  sorry

/-- The points of `Λ` in the closed disc `D(z, r)`. -/
def near (z : ℂ) (r : ℝ) : Finset ℂ :=
  (X.finite_support_inter_closedBall z r).toFinset

theorem mem_near {z w : ℂ} {r : ℝ} : w ∈ X.near z r ↔ w ∈ X.support ∧ ‖w - z‖ ≤ r :=
  sorry

theorem count_eq_sum (z : ℂ) (r : ℝ) : X.count z r = ∑ w ∈ X.near z r, (X.mult w : ℝ) :=
  sorry

theorem count_zero (z : ℂ) : X.count z 0 = X.mult z :=
  sorry

theorem count_nonneg (z : ℂ) (r : ℝ) : 0 ≤ X.count z r :=
  sorry

theorem count_le_count {z w : ℂ} {r s : ℝ} (h : closedBall z r ⊆ closedBall w s) :
    X.count z r ≤ X.count w s :=
  sorry

/-- `N(z, r) = ∑_{0 < |w - z| ≤ r} m_w log (r / |w - z|) + m_z log r`. -/
theorem intCount_eq (z : ℂ) {r : ℝ} (hr : 0 < r) :
    X.intCount z r = ∑ w ∈ (X.near z r).erase z, X.mult w * Real.log (r / ‖w - z‖) +
      X.mult z * Real.log r :=
  sorry

/-- The part of `X` in a set `s`. -/
def restrict (s : Set ℂ) : Variety where
  mult := s.indicator X.mult
  finite_inter_closedBall R := (X.finite_inter_closedBall R).subset
    (inter_subset_inter_left _ (by simp))

/-- The reflection of `X` in the real axis. -/
def reflect : Variety where
  mult z := X.mult (starRingEnd ℂ z)
  finite_inter_closedBall R :=
    sorry

/-- `X` with all the multiplicities increased by one. -/
def succ : Variety where
  mult z := if X.mult z = 0 then 0 else X.mult z + 1
  finite_inter_closedBall R := (X.finite_inter_closedBall R).subset fun z hz ↦
    ⟨fun h ↦ hz.1 (by simp [h]), hz.2⟩

end Variety

variable {ω : ℝ → ℝ} {X : Variety}

/-- Condition (i) can be stated with `q = max 1 p` instead of `p`. -/
theorem conditionI_iff_bigWeight (hω : IsBeurlingWeight ω) :
    ConditionI (weight ω) X ↔
      ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, X.intCount a (bigWeight ω a) ≤ C * bigWeight ω a :=
  sorry

/-- Condition (i) in terms of sums. -/
theorem conditionI_iff_sum (hω : IsBeurlingWeight ω) :
    ConditionI (weight ω) X ↔
      ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support,
        ∑ w ∈ (X.near a (bigWeight ω a)).erase a, X.mult w * Real.log (bigWeight ω a / ‖w - a‖) +
          X.mult a * Real.log (bigWeight ω a) ≤ C * bigWeight ω a :=
  sorry

/-- Condition (ii) in terms of finite sums. -/
theorem conditionII_iff (ω : ℝ → ℝ) (X : Variety) :
    ConditionII ω X ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ∀ F : Finset ℂ, (∀ a ∈ F, ω ‖a‖ < |a.im|) →
      ∑ a ∈ F, X.mult a * |a.im| / ‖(x : ℂ) - a‖ ^ 2 ≤ C :=
  sorry

/-- Conditions (i) and (ii) are not affected by increasing the multiplicities by one. -/
theorem ConditionI.succ (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ConditionI (weight ω) X.succ :=
  sorry

theorem ConditionII.succ (h : ConditionII ω X) : ConditionII ω X.succ :=
  sorry

end MOO
