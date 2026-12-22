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

/-- The two consequences of condition (i) at a point of `Λ`: both summands of `N(λ, q(λ))` are
bounded by `C q(λ)`. -/
private theorem ConditionI.exists_sum_le (hω : IsBeurlingWeight ω)
    (h : ConditionI (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support,
      ∑ w ∈ (X.near a (bigWeight ω a)).erase a, X.mult w * Real.log (bigWeight ω a / ‖w - a‖) ≤
          C * bigWeight ω a ∧
        X.mult a * Real.log (bigWeight ω a) ≤ C * bigWeight ω a := by
  obtain ⟨C, hC, h⟩ := (conditionI_iff_sum hω).1 h
  refine ⟨C, hC, fun a ha ↦ ?_⟩
  have h1 : 0 ≤ ∑ w ∈ (X.near a (bigWeight ω a)).erase a,
      X.mult w * Real.log (bigWeight ω a / ‖w - a‖) := by
    refine Finset.sum_nonneg fun w hw ↦ mul_nonneg (by positivity) (Real.log_nonneg ?_)
    obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
    rw [one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    exact (X.mem_near.1 hw).2
  have h2 : 0 ≤ X.mult a * Real.log (bigWeight ω a) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_bigWeight ω a))
  have := h a ha
  exact ⟨by linarith, by linarith⟩

/-- Two points of `Λ` are at distance at least `e^{-C q(λ) / m_λ}`. -/
private theorem ConditionI.exists_exp_le_norm_sub (hω : IsBeurlingWeight ω)
    (h : ConditionI (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, ∀ b ∈ X.support, a ≠ b →
      Real.exp (-C * bigWeight ω a / X.mult a) ≤ ‖a - b‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := h.exists_sum_le hω
  obtain ⟨K, hK, hKe⟩ := hω.exists_bigWeight_le_mul 1
  refine ⟨C₀ * K, by positivity, fun a ha b hb hab ↦ ?_⟩
  have hqa := one_le_bigWeight ω a
  have hqb := one_le_bigWeight ω b
  have hm : (0 : ℝ) < X.mult a := by
    exact_mod_cast Nat.pos_of_ne_zero (X.mem_support.1 ha)
  rcases le_or_gt 1 ‖a - b‖ with h1 | h1
  · refine le_trans (Real.exp_le_one_iff.2 ?_) h1
    rw [neg_mul, neg_div, neg_nonpos]
    have := bigWeight_pos ω a
    positivity
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hqba : bigWeight ω b ≤ K * bigWeight ω a :=
    hKe b a (by rw [one_mul, norm_sub_rev]; linarith)
  have hmem : a ∈ (X.near b (bigWeight ω b)).erase b :=
    Finset.mem_erase.2 ⟨hab, X.mem_near.2 ⟨ha, by linarith⟩⟩
  have hterm : X.mult a * Real.log (bigWeight ω b / ‖a - b‖) ≤ C₀ * bigWeight ω b := by
    refine le_trans ?_ (h₀ b hb).1
    refine Finset.single_le_sum (f := fun w ↦ (X.mult w : ℝ) *
      Real.log (bigWeight ω b / ‖w - b‖)) (fun w hw ↦ ?_) hmem
    obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
    refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    rw [one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    exact (X.mem_near.1 hw).2
  have hlog : -Real.log ‖a - b‖ ≤ Real.log (bigWeight ω b / ‖a - b‖) := by
    rw [Real.log_div (bigWeight_pos ω b).ne' hpos.ne']
    linarith [Real.log_nonneg hqb]
  rw [← Real.le_log_iff_exp_le hpos, div_le_iff₀ hm]
  have h2 := (mul_le_mul_of_nonneg_left hlog hm.le).trans hterm
  linarith [mul_le_mul_of_nonneg_left hqba hC₀.le]

/-- `n(λ, q(λ) / 2) ≤ C q(λ)` at the points of `Λ`. -/
private theorem ConditionI.exists_count_half_le (hω : IsBeurlingWeight ω)
    (h : ConditionI (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, X.count a (bigWeight ω a / 2) ≤ C * bigWeight ω a := by
  obtain ⟨C₀, hC₀, h₀⟩ := h.exists_sum_le hω
  obtain ⟨C₁, hC₁, h₁⟩ := h.exists_mult_le hω
  have hl := Real.log_pos one_lt_two
  refine ⟨C₀ / Real.log 2 + C₁, by positivity, fun a ha ↦ ?_⟩
  have hq := bigWeight_pos ω a
  set S := (X.near a (bigWeight ω a / 2)).erase a with hS
  have hsub : S ⊆ (X.near a (bigWeight ω a)).erase a := by
    refine Finset.erase_subset_erase _ fun w hw ↦ ?_
    rw [X.mem_near] at hw ⊢
    exact ⟨hw.1, by linarith [hw.2]⟩
  have h2 : (∑ w ∈ S, (X.mult w : ℝ)) * Real.log 2 ≤ C₀ * bigWeight ω a := by
    rw [Finset.sum_mul]
    refine le_trans ?_ (h₀ a ha).1
    refine (Finset.sum_le_sum fun w hw ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ ↦ ?_)
    · obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
      have hpos : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg _)
      rw [le_div_iff₀ hpos]
      linarith [(X.mem_near.1 hw).2]
    · obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
      refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
      rw [one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hne))]
      exact (X.mem_near.1 hw).2
  have hmem : a ∈ X.near a (bigWeight ω a / 2) :=
    X.mem_near.2 ⟨ha, by rw [sub_self, norm_zero]; positivity⟩
  rw [X.count_eq_sum, ← Finset.sum_erase_add _ _ hmem, ← hS, add_mul, div_mul_eq_mul_div]
  exact add_le_add ((le_div_iff₀ hl).2 h2) (h₁ a ha)

/-- Lemma 7 (ii) for `q`, with the radius `ε` explicit in terms of the constants of (e), (f). -/
private theorem count_le_of_count_half_le {C₂ K₁ K₂ ε₁ ε : ℝ} (hC₂ : 0 < C₂)
    (he : ∀ z w : ℂ, ‖z - w‖ ≤ 1 * bigWeight ω w → bigWeight ω z ≤ K₁ * bigWeight ω w)
    (hf : ∀ z w : ℂ, ‖z - w‖ ≤ ε₁ * bigWeight ω w → bigWeight ω w ≤ K₂ * bigWeight ω z)
    (h₂ : ∀ a ∈ X.support, X.count a (bigWeight ω a / 2) ≤ C₂ * bigWeight ω a)
    (hK₁ : 0 ≤ K₁) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hεε : ε ≤ ε₁) (hεK : ε * K₂ ≤ 1 / 4) (z : ℂ) :
    X.count z (ε * bigWeight ω z) ≤ C₂ * K₁ * bigWeight ω z := by
  have hq := bigWeight_pos ω z
  rcases (X.near z (ε * bigWeight ω z)).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [X.count_eq_sum, h0, Finset.sum_empty]
    positivity
  obtain ⟨ha, haz⟩ := X.mem_near.1 ha
  have h1 : bigWeight ω z ≤ K₂ * bigWeight ω a :=
    hf a z (haz.trans (mul_le_mul_of_nonneg_right hεε hq.le))
  have h2 : bigWeight ω a ≤ K₁ * bigWeight ω z :=
    he a z (haz.trans (mul_le_mul_of_nonneg_right hε1 hq.le))
  have h3 : ε * bigWeight ω z ≤ bigWeight ω a / 4 := by
    have := (mul_le_mul_of_nonneg_left h1 hε).trans_eq (mul_assoc _ _ _).symm
    linarith [mul_le_mul_of_nonneg_right hεK (bigWeight_pos ω a).le]
  have h4 : X.count z (ε * bigWeight ω z) ≤ X.count a (bigWeight ω a / 2) := by
    refine X.count_le_count (closedBall_subset_closedBall' ?_)
    rw [dist_comm, dist_eq_norm]
    linarith
  refine h4.trans ((h₂ a ha).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hC₂.le

/-- The logarithmic sum on the annulus `δ ≤ |z - λ| ≤ 2 δ`. -/
private theorem sum_log_le_of_annulus {a z : ℂ} {δ ε K C₀ C₁ C₂ C₃ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hK : 1 ≤ K) (hε : 0 ≤ ε) (hεK : ε * K ≤ 1 / 4)
    (hsep : ∀ w ∈ X.support, w ≠ a → 4 * δ ≤ ‖w - a‖)
    (h1 : δ ≤ ‖z - a‖) (h2 : ‖z - a‖ ≤ 2 * δ)
    (hza : bigWeight ω z ≤ K * bigWeight ω a)
    (hsum : ∑ w ∈ (X.near a (bigWeight ω a)).erase a,
      X.mult w * Real.log (bigWeight ω a / ‖w - a‖) ≤ C₀ * bigWeight ω a)
    (hlogq : X.mult a * Real.log (bigWeight ω a) ≤ C₀ * bigWeight ω a)
    (hm : X.mult a ≤ C₁ * bigWeight ω a)
    (hcount : X.count a (bigWeight ω a / 2) ≤ C₂ * bigWeight ω a)
    (hlogδ : X.mult a * Real.log (1 / δ) ≤ C₃ * bigWeight ω a) :
    ∑ w ∈ X.near z (ε * bigWeight ω z), X.mult w * Real.log (bigWeight ω z / ‖w - z‖) ≤
      (C₁ * Real.log K + C₀ + C₃ + Real.log (2 * K) * C₂ + C₀) * bigWeight ω a := by
  have hqa := one_le_bigWeight ω a
  have hqz := one_le_bigWeight ω z
  set N := X.near z (ε * bigWeight ω z)
  set T : ℂ → ℝ := fun w ↦ X.mult w * Real.log (bigWeight ω z / ‖w - z‖) with hT
  have haz : ‖a - z‖ = ‖z - a‖ := norm_sub_rev _ _
  have hazpos : 0 < ‖a - z‖ := by rw [haz]; exact hδ.trans_le h1
  have hTa0 : 0 ≤ T a := by
    refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    rw [one_le_div hazpos]
    linarith
  have hsplit : ∑ w ∈ N, T w ≤ T a + ∑ w ∈ N.erase a, T w := by
    by_cases h : a ∈ N
    · rw [Finset.add_sum_erase _ _ h]
    · rw [Finset.erase_eq_of_notMem h]
      linarith
  have hTa : T a ≤ (C₁ * Real.log K + C₀ + C₃) * bigWeight ω a := by
    have h3 : Real.log (bigWeight ω z / ‖a - z‖) ≤
        Real.log K + Real.log (bigWeight ω a) + Real.log (1 / δ) := by
      rw [← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity), mul_one_div]
      exact Real.log_le_log (by positivity)
        (div_le_div₀ (by positivity) hza hδ (haz ▸ h1))
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (X.mult a))
    have h5 := mul_le_mul_of_nonneg_right hm (Real.log_nonneg hK)
    simp only [hT]
    linarith
  have hw : ∀ w ∈ N.erase a, w ∈ (X.near a (bigWeight ω a / 2)).erase a ∧
      Real.log (bigWeight ω z / ‖w - z‖) ≤
        Real.log (2 * K) + Real.log (bigWeight ω a / ‖w - a‖) := by
    intro w hw
    obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨hwX, hwz⟩ := X.mem_near.1 hw
    have h4 := hsep w hwX hne
    have h5 : ‖w - a‖ ≤ ‖w - z‖ + ‖z - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h6 : ‖w - a‖ / 2 ≤ ‖w - z‖ := by linarith
    have h7 : ε * bigWeight ω z ≤ bigWeight ω a / 4 := by
      have := (mul_le_mul_of_nonneg_left hza hε).trans_eq (mul_assoc _ _ _).symm
      linarith [mul_le_mul_of_nonneg_right hεK (bigWeight_pos ω a).le]
    have hwa : 0 < ‖w - a‖ := by linarith
    have hwz0 : 0 < ‖w - z‖ := by linarith
    refine ⟨Finset.mem_erase.2 ⟨hne, X.mem_near.2 ⟨hwX, by linarith⟩⟩, ?_⟩
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    refine (div_le_div₀ (by positivity) hza (by positivity) h6).trans_eq ?_
    field_simp
  have hsub : N.erase a ⊆ (X.near a (bigWeight ω a / 2)).erase a := fun w h ↦ (hw w h).1
  have hsub' : (X.near a (bigWeight ω a / 2)).erase a ⊆ (X.near a (bigWeight ω a)).erase a := by
    refine Finset.erase_subset_erase _ fun w h ↦ ?_
    rw [X.mem_near] at h ⊢
    exact ⟨h.1, by linarith [h.2]⟩
  have hm' : ∑ w ∈ N.erase a, (X.mult w : ℝ) ≤ C₂ * bigWeight ω a := by
    refine le_trans ?_ hcount
    rw [X.count_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans (Finset.erase_subset _ _))
      fun _ _ _ ↦ Nat.cast_nonneg _
  have hS : ∑ w ∈ N.erase a, X.mult w * Real.log (bigWeight ω a / ‖w - a‖) ≤
      C₀ * bigWeight ω a := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans hsub') fun w h _ ↦ ?_) hsum
    obtain ⟨hne, h⟩ := Finset.mem_erase.1 h
    refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    rw [one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    exact (X.mem_near.1 h).2
  have hrest : ∑ w ∈ N.erase a, T w ≤
      Real.log (2 * K) * ∑ w ∈ N.erase a, (X.mult w : ℝ) +
        ∑ w ∈ N.erase a, X.mult w * Real.log (bigWeight ω a / ‖w - a‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w h ↦ ?_
    have := mul_le_mul_of_nonneg_left (hw w h).2 (Nat.cast_nonneg (α := ℝ) (X.mult w))
    simp only [hT]
    linarith
  have h2K : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have := mul_le_mul_of_nonneg_left hm' h2K
  linarith

/-- Condition (i) provides the local data. -/
theorem ConditionI.nonempty_localData (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    Nonempty (LocalData ω X) := by
  obtain ⟨C₀, hC₀, h₀⟩ := h.exists_sum_le hω
  obtain ⟨C₁, hC₁, h₁⟩ := h.exists_mult_le hω
  obtain ⟨C₂, hC₂, h₂⟩ := h.exists_count_half_le hω
  obtain ⟨C₄, hC₄, h₄⟩ := h.exists_exp_le_norm_sub hω
  obtain ⟨K₁, hK₁, he⟩ := hω.exists_bigWeight_le_mul 1
  obtain ⟨ε₁, K₂, hε₁, hε₁1, -, hf⟩ := hω.exists_bigWeight_le_mul_of_near
  set K := max K₁ K₂
  have hK1 : 1 ≤ K := hK₁.trans (le_max_left _ _)
  set ε := min ε₁ (1 / (4 * K))
  have hε : 0 < ε := lt_min hε₁ (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans hε₁1
  have hεK : ε * K ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
  set δ : ℂ → ℝ := fun a ↦
    Real.exp (-C₄ * bigWeight ω a / (max (X.mult a) 1 : ℕ)) / 8 with hδdef
  have hδ : ∀ a, 0 < δ a := fun a ↦ by positivity
  have hδ8 : ∀ a, δ a ≤ 1 / 4 := fun a ↦ by
    have : Real.exp (-C₄ * bigWeight ω a / (max (X.mult a) 1 : ℕ)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul, neg_div, neg_nonpos]
      have := bigWeight_pos ω a
      positivity
    simp only [hδdef]
    linarith
  have hmax : ∀ a ∈ X.support, max (X.mult a) 1 = X.mult a := fun a ha ↦
    max_eq_left (Nat.pos_of_ne_zero (X.mem_support.1 ha))
  have hsep : ∀ a ∈ X.support, ∀ b ∈ X.support, a ≠ b → 4 * δ a ≤ ‖a - b‖ := by
    intro a ha b hb hab
    have := h₄ a ha b hb hab
    simp only [hδdef, hmax a ha]
    linarith [Real.exp_pos (-C₄ * bigWeight ω a / X.mult a)]
  have hlogδ : ∀ a ∈ X.support, X.mult a * Real.log (1 / δ a) ≤
      (3 * C₁ + C₄) * bigWeight ω a := by
    intro a ha
    have hm : (X.mult a : ℝ) ≠ 0 := by exact_mod_cast X.mem_support.1 ha
    have h8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      push_cast
      linarith
    have heq : X.mult a * Real.log (1 / δ a) =
        X.mult a * Real.log 8 + C₄ * bigWeight ω a := by
      simp only [hδdef, hmax a ha]
      rw [one_div_div, Real.log_div (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
      field_simp
      ring
    have h3 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) (X.mult a))
    rw [heq]
    linarith [h₁ a ha]
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hl2K : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  set B := C₁ * Real.log K + C₀ + (3 * C₁ + C₄) + Real.log (2 * K) * C₂ + C₀ with hBdef
  have hB : 0 ≤ B := by positivity
  set C := 1 + C₁ + C₂ * K + (3 * C₁ + C₄) + B * K
  have hCK : 0 ≤ C₂ * K := by positivity
  have hBK : 0 ≤ B * K := by positivity
  have hmul : ∀ {c : ℝ}, c ≤ C → ∀ z : ℂ, c * bigWeight ω z ≤ C * bigWeight ω z :=
    fun hc z ↦ mul_le_mul_of_nonneg_right hc (bigWeight_pos ω z).le
  have heK : ∀ z w : ℂ, ‖z - w‖ ≤ 1 * bigWeight ω w → bigWeight ω z ≤ K * bigWeight ω w :=
    fun z w hzw ↦ (he z w hzw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (bigWeight_pos ω w).le)
  have hfK : ∀ z w : ℂ, ‖z - w‖ ≤ ε₁ * bigWeight ω w → bigWeight ω w ≤ K * bigWeight ω z :=
    fun z w hzw ↦ (hf z w hzw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (bigWeight_pos ω z).le)
  refine ⟨
    { C := C, ε := ε, δ := δ, one_le_C := by linarith, ε_pos := hε, ε_le_one := hε1,
      δ_pos := hδ, δ_le := hδ8
      mult_le := fun a ha ↦ (h₁ a ha).trans (hmul (by linarith) a)
      mult_mul_log_le := fun a ha ↦ (hlogδ a ha).trans (hmul (by linarith) a)
      separated := fun a ha b hb hab ↦ ?_
      count_le := fun z ↦ (count_le_of_count_half_le hC₂ heK hfK h₂ (by positivity) hε.le hε1
        (min_le_left _ _) hεK z).trans (hmul (by linarith) z)
      sum_log_le := fun a ha z h1 h2 ↦ ?_ }⟩
  · rcases max_choice (δ a) (δ b) with h | h <;> rw [h]
    · exact hsep a ha b hb hab
    · rw [norm_sub_rev]
      exact hsep b hb a ha hab.symm
  · have hz1 : ‖z - a‖ ≤ 1 := by linarith [hδ8 a]
    have hza : bigWeight ω z ≤ K * bigWeight ω a :=
      heK z a (by linarith [one_le_bigWeight ω a])
    have haz : bigWeight ω a ≤ K * bigWeight ω z :=
      heK a z (by rw [norm_sub_rev]; linarith [one_le_bigWeight ω z])
    refine (sum_log_le_of_annulus (hδ a) (hδ8 a) hK1 hε.le hεK
      (fun w hw hne ↦ by rw [norm_sub_rev]; exact hsep a ha w hw hne.symm) h1 h2 hza
      (h₀ a ha).1 (h₀ a ha).2 (h₁ a ha) (h₂ a ha) (hlogδ a ha)).trans ?_
    rw [← hBdef]
    refine (mul_le_mul_of_nonneg_left haz hB).trans ?_
    rw [← mul_assoc]
    exact hmul (by linarith) z

/-- **Lemma 7 (i)**, p. 3465: under condition (i), `X` is weakly separated. -/
theorem lemma7_i (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ a ∈ X.support, ∀ b ∈ X.support, a ≠ b →
      2 * δ * max (Real.exp (-C * weight ω a / X.mult a)) (Real.exp (-C * weight ω b / X.mult b)) ≤
        ‖a - b‖ := by
  obtain ⟨C, hC, h⟩ := h.exists_exp_le_norm_sub hω
  refine ⟨Real.exp (-C) / 2, C, by positivity, hC, fun a ha b hb hab ↦ ?_⟩
  have key : ∀ a ∈ X.support, ∀ b ∈ X.support, a ≠ b →
      Real.exp (-C) * Real.exp (-C * weight ω a / X.mult a) ≤ ‖a - b‖ := by
    intro a ha b hb hab
    refine le_trans ?_ (h a ha b hb hab)
    rw [← Real.exp_add, Real.exp_le_exp]
    have hm : (1 : ℝ) ≤ X.mult a := by
      exact_mod_cast Nat.pos_of_ne_zero (X.mem_support.1 ha)
    have hm0 : (0 : ℝ) < X.mult a := by linarith
    rw [le_div_iff₀ hm0, add_mul, div_mul_cancel₀ _ hm0.ne']
    have h1 := mul_le_mul_of_nonneg_left (hω.bigWeight_le_one_add a) hC.le
    linarith [mul_le_mul_of_nonneg_left hm hC.le]
  rw [mul_div_cancel₀ _ two_ne_zero, mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  refine max_le (key a ha b hb hab) ?_
  rw [norm_sub_rev]
  exact key b hb a ha hab.symm

/-- **Lemma 7 (ii)**, p. 3465: under condition (i), `n(z, ε p(z), X) ≤ C (1 + p(z))` for all `z`.
(The summand `1` is missing in the paper. It is needed near the origin when `0 ∈ Λ`.) -/
theorem lemma7_ii (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z, X.count z (ε * weight ω z) ≤ C * (1 + weight ω z) := by
  obtain ⟨d⟩ := h.nonempty_localData hω
  have hC : 0 < d.C := zero_lt_one.trans_le d.one_le_C
  refine ⟨d.ε, d.C, d.ε_pos, hC, fun z ↦ ?_⟩
  refine (X.count_le_count (closedBall_subset_closedBall ?_)).trans ((d.count_le z).trans ?_)
  · exact mul_le_mul_of_nonneg_left (weight_le_bigWeight ω z) d.ε_pos.le
  · exact mul_le_mul_of_nonneg_left (hω.bigWeight_le_one_add z) hC.le

/-- **Claim 9**, p. 3468, for all `X` satisfying (i): for some separation radii `δ_λ` as in
Lemma 7 (i) and `ε` small, `N(z, ε q(z)) ≤ C q(z)` on the annuli `δ_λ ≤ |z - λ| ≤ 2 δ_λ`, which
contain the support of `∂̄F`. The radii are part of `d`, which exists by
`ConditionI.nonempty_localData`. -/
theorem claim9 (d : LocalData ω X) :
    ∀ a ∈ X.support, ∀ z, d.δ a ≤ ‖z - a‖ → ‖z - a‖ ≤ 2 * d.δ a →
      X.intCount z (d.ε * bigWeight ω z) ≤ d.C * bigWeight ω z := by
  intro a ha z h1 h2
  have hr : 0 < d.ε * bigWeight ω z := mul_pos d.ε_pos (bigWeight_pos ω z)
  have hz : X.mult z = 0 := by
    by_contra hz
    have hne : z ≠ a := by
      rintro rfl
      rw [sub_self, norm_zero] at h1
      exact (d.δ_pos z).not_ge h1
    have h3 := d.separated z (X.mem_support.2 hz) a ha hne
    linarith [le_max_right (d.δ z) (d.δ a), d.δ_pos a]
  have hzn : z ∉ X.near z (d.ε * bigWeight ω z) := fun h ↦ (X.mem_near.1 h).1 hz
  rw [X.intCount_eq z hr, hz, Nat.cast_zero, zero_mul, add_zero, Finset.erase_eq_of_notMem hzn]
  refine le_trans (Finset.sum_le_sum fun w hw ↦ ?_) (d.sum_log_le a ha z h1 h2)
  have hne : w ≠ z := fun h ↦ hzn (h ▸ hw)
  have hpos : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (bigWeight_pos ω z).le d.ε_le_one) hpos.le

end MOO
