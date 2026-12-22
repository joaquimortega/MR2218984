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

/-- Under condition (i), `m_λ ≤ C q(λ)`. -/
theorem ConditionI.exists_mult_le (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, X.mult a ≤ C * bigWeight ω a := by
  obtain ⟨C, hC, h⟩ := (conditionI_iff_sum hω).1 h
  have hfin := hω.finite_weight_le X 2
  obtain ⟨N, hN⟩ := (hfin.image X.mult).bddAbove
  refine ⟨max (C / Real.log 2) (N + 1), by positivity, fun a ha ↦ ?_⟩
  have hq1 := one_le_bigWeight ω a
  by_cases hq : bigWeight ω a ≤ 2
  · have : X.mult a ≤ N := hN ⟨a, ⟨ha, (weight_le_bigWeight ω a).trans hq⟩, rfl⟩
    have h2 : (X.mult a : ℝ) ≤ N := by exact_mod_cast this
    have h3 := le_max_right (C / Real.log 2) (N + 1 : ℝ)
    nlinarith
  · push Not at hq
    have h1 := h a ha
    have h2 : 0 ≤ ∑ w ∈ (X.near a (bigWeight ω a)).erase a,
        X.mult w * Real.log (bigWeight ω a / ‖w - a‖) := by
      refine Finset.sum_nonneg fun w hw ↦ mul_nonneg (by positivity) (Real.log_nonneg ?_)
      obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
      rw [one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hne))]
      exact ((X.mem_near).1 hw).2
    have hl := Real.log_pos one_lt_two
    have h3 : Real.log 2 ≤ Real.log (bigWeight ω a) := Real.log_le_log two_pos hq.le
    have h4 : X.mult a * Real.log 2 ≤ C * bigWeight ω a :=
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans (by linarith)
    calc (X.mult a : ℝ) ≤ C * bigWeight ω a / Real.log 2 := (le_div_iff₀ hl).2 h4
      _ = C / Real.log 2 * bigWeight ω a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

/-- The points `λ` of a variety with `|Im λ| > ω |λ|` stay away from the real axis. -/
theorem IsBeurlingWeight.exists_le_abs_im (hω : IsBeurlingWeight ω) (X : Variety) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ a ∈ X.support, ω ‖a‖ < |a.im| →
      η ≤ |a.im| ∧ bigWeight ω a ≤ 2 / η * |a.im| := by
  have hfin := (hω.finite_weight_le X 2).inter_of_left {a | ω ‖a‖ < |a.im|}
  have hpos : ∀ a : ℂ, ω ‖a‖ < |a.im| → 0 < |a.im| := fun a h ↦
    (hω.nonneg (norm_nonneg a)).trans_lt h
  obtain ⟨η, h0, h1, h⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ a ∈ {a ∈ X.support | weight ω a ≤ 2} ∩ {a | ω ‖a‖ < |a.im|}, η ≤ |a.im| := by
    rcases Set.eq_empty_or_nonempty ({a ∈ X.support | weight ω a ≤ 2} ∩ {a | ω ‖a‖ < |a.im|})
      with h | h
    · exact ⟨1, one_pos, le_rfl, by simp [h]⟩
    · obtain ⟨b, hb, hmin⟩ := Set.exists_min_image _ (fun a : ℂ ↦ |a.im|) hfin h
      exact ⟨min 1 |b.im|, lt_min one_pos (hpos b hb.2), min_le_left _ _,
        fun a ha ↦ (min_le_right _ _).trans (hmin a ha)⟩
  refine ⟨η, h0, h1, fun a ha hl ↦ ?_⟩
  have hp : weight ω a < 2 * |a.im| := by unfold weight; linarith
  have hη : η ≤ |a.im| := by
    by_cases h2 : weight ω a ≤ 2
    · exact h a ⟨⟨ha, h2⟩, hl⟩
    · linarith [not_le.1 h2]
  have h3 : 1 ≤ 1 / η * |a.im| := by rw [one_div_mul_eq_div, one_le_div h0]; exact hη
  have h4 : |a.im| ≤ 1 / η * |a.im| :=
    le_mul_of_one_le_left (abs_nonneg _) ((one_le_div h0).2 h1)
  have h5 : 2 / η * |a.im| = 2 * (1 / η * |a.im|) := by ring
  exact ⟨hη, by rw [h5]; exact max_le (by linarith) (by linarith)⟩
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
