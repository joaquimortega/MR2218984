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

/-- `X` has a peak family with orders `k`: for each `λ ∈ Λ` there is an entire function `g_λ` with
`|(z - λ)^{k(λ)} g_λ z| ≤ e^{A + B p(z)}` and `|g_λ(λ)| ≥ e^{-(A + B p(λ))}` that vanishes to order
at least `m_{λ'}` at the other points `λ'` of `Λ`. The constants `A`, `B` do not depend on `λ`. -/
def HasPeakFamily (ω : ℝ → ℝ) (X : Variety) (k : ℂ → ℕ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ a ∈ X.support, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ z, ‖(z - a) ^ k a * g z‖ ≤ Real.exp (A + B * weight ω z)) ∧
    Real.exp (-(A + B * weight ω a)) ≤ ‖g a‖ ∧
    ∀ b ∈ X.support, b ≠ a → (X.mult b : ℕ∞) ≤ analyticOrderAt g b

/-- Lemma 3 for the weight `p z = |Im z| + ω |z|`, with the bounds written as one exponential. -/
private theorem exists_lemma3_weight (hω : IsBeurlingWeight ω)
    (hX : IsInterpolating (weight ω) X) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ a ∈ X.support, ∃ f g : ℂ → ℂ,
      (Differentiable ℂ f ∧ ∀ z, ‖f z‖ ≤ Real.exp (A + B * weight ω z)) ∧
      (Differentiable ℂ g ∧ ∀ z, ‖g z‖ ≤ Real.exp (A + B * weight ω z)) ∧
      (∀ b ∈ X.support, ∀ l < X.mult b,
        iteratedDeriv l f b / (l.factorial : ℂ) = if b = a ∧ l = 0 then 1 else 0) ∧
      (∀ b ∈ X.support, ∀ l < X.mult b,
        iteratedDeriv l g b / (l.factorial : ℂ) = if b = a ∧ l = X.mult a - 1 then 1 else 0) := by
  have hp : ∀ R : ℝ, BddAbove (weight ω '' closedBall 0 R) := fun R ↦
    ((isCompact_closedBall (0 : ℂ) R).image hω.continuous_weight).bddAbove
  obtain ⟨C, M, hC, h⟩ := lemma3 hp hω.weight_nonneg hX
  have hbound : ∀ z, C * Real.exp (M * weight ω z) ≤
      Real.exp (max (Real.log C) 0 + 1 + (M + 1) * weight ω z) := fun z ↦ by
    have h1 : C * Real.exp (M * weight ω z) = Real.exp (Real.log C + M * weight ω z) := by
      rw [Real.exp_add, Real.exp_log hC]
    rw [h1, Real.exp_le_exp]
    have := le_max_left (Real.log C) 0
    nlinarith [hω.weight_nonneg z]
  refine ⟨max (Real.log C) 0 + 1, M + 1, by positivity, by positivity, fun a ha ↦ ?_⟩
  obtain ⟨f, g, ⟨hf, hfb⟩, ⟨hg, hgb⟩, hfi, hgi⟩ := h a ha
  exact ⟨f, g, ⟨hf, fun z ↦ (hfb z).trans (hbound z)⟩, ⟨hg, fun z ↦ (hgb z).trans (hbound z)⟩,
    hfi, hgi⟩

/-- An entire function whose derivatives of order `< m` vanish at `b` has order at least `m`. -/
private theorem le_analyticOrderAt_of_div_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b : ℂ}
    {m : ℕ} (h : ∀ l < m, iteratedDeriv l f b / (l.factorial : ℂ) = 0) :
    (m : ℕ∞) ≤ analyticOrderAt f b := by
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt b)).2 fun l hl ↦ ?_
  exact (div_eq_zero_iff.1 (h l hl)).resolve_right (Nat.cast_ne_zero.2 l.factorial_ne_zero)

/-- The lower bound in the definition of a peak family, for functions with `g_λ(λ) = 1`. -/
private theorem exp_neg_le_norm_of_eq_one (hω : IsBeurlingWeight ω) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) {g : ℂ → ℂ} {a : ℂ} (h : g a = 1) :
    Real.exp (-(A + B * weight ω a)) ≤ ‖g a‖ := by
  rw [h, norm_one, Real.exp_le_one_iff, neg_nonpos]
  exact add_nonneg hA (mul_nonneg hB (hω.weight_nonneg a))

/-- The functions `f_λ` of Lemma 3 are a peak family of order `0`. -/
theorem IsInterpolating.hasPeakFamily_zero (hω : IsBeurlingWeight ω)
    (hX : IsInterpolating (weight ω) X) : HasPeakFamily ω X fun _ ↦ 0 := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_lemma3_weight hω hX
  refine ⟨A, B, hA, hB, fun a ha ↦ ?_⟩
  obtain ⟨f, -, ⟨hf, hfb⟩, -, hfi, -⟩ := h a ha
  have hfa : f a = 1 := by
    simpa using hfi a ha 0 (X.mult_pos ha)
  refine ⟨f, hf, fun z ↦ by simpa using hfb z, exp_neg_le_norm_of_eq_one hω hA.le hB.le hfa,
    fun b hb hne ↦ le_analyticOrderAt_of_div_eq_zero hf fun l hl ↦ ?_⟩
  rw [hfi b hb l hl, ite_eq_right fun h ↦ hne h.1]

/-- The functions `g_λ` of Lemma 3 are a peak family of order `m_λ - 1`. -/
theorem IsInterpolating.hasPeakFamily_pred (hω : IsBeurlingWeight ω)
    (hX : IsInterpolating (weight ω) X) : HasPeakFamily ω X fun a ↦ X.mult a - 1 := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_lemma3_weight hω hX
  refine ⟨A, B, hA, hB, fun a ha ↦ ?_⟩
  obtain ⟨-, g, -, ⟨hg, hgb⟩, -, hgi⟩ := h a ha
  have hm := X.mult_pos ha
  have hlow : ∀ l < X.mult a - 1, iteratedDeriv l g a = 0 := fun l hl ↦ by
    have := hgi a ha l (by omega)
    rw [ite_eq_right fun h ↦ hl.ne h.2] at this
    exact (div_eq_zero_iff.1 this).resolve_right (Nat.cast_ne_zero.2 l.factorial_ne_zero)
  obtain ⟨G, hG, hgG, hGa, hord⟩ := exists_eq_sub_pow_mul hg a (X.mult a - 1) hlow
  have hGa1 : G a = 1 := by
    rw [hGa, hgi a ha _ (by omega), ite_eq_left ⟨rfl, rfl⟩]
  refine ⟨G, hG, fun z ↦ (hgG z) ▸ hgb z, exp_neg_le_norm_of_eq_one hω hA.le hB.le hGa1,
    fun b hb hne ↦ ?_⟩
  rw [hord b hne]
  exact le_analyticOrderAt_of_div_eq_zero hg fun l hl ↦ by
    rw [hgi b hb l hl, ite_eq_right fun h ↦ hne h.1]

/-- A peak family with `m_λ ≤ k(λ) + 1` gives condition (i). -/
theorem HasPeakFamily.conditionI (hω : IsBeurlingWeight ω) {k : ℂ → ℕ}
    (h : HasPeakFamily ω X k) (hk : ∀ a, X.mult a ≤ k a + 1) : ConditionI (weight ω) X := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  obtain ⟨K, hK, hKq⟩ := hω.exists_bigWeight_le_mul 1
  refine (conditionI_iff_sum hω).2 ⟨2 * A + B * (K + 1) + 1, by positivity, fun a ha ↦ ?_⟩
  obtain ⟨g, hg, hgb, hga, hgo⟩ := h a ha
  set ρ := bigWeight ω a with hρ
  have hρ1 : 1 ≤ ρ := one_le_bigWeight ω a
  have hρ0 : 0 < ρ := bigWeight_pos ω a
  set S := ((X.near a ρ).erase a).filter fun w ↦ ‖w - a‖ < ρ with hS
  have hmem : ∀ w ∈ S, w ∈ X.support ∧ w ≠ a ∧ ‖w - a‖ < ρ := fun w hw ↦ by
    rw [hS, Finset.mem_filter, Finset.mem_erase, X.mem_near] at hw
    exact ⟨hw.1.2.1, hw.1.1, hw.2⟩
  have hg0 : g a ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hga)
  have hbound : ∀ z ∈ ball a ρ, ‖(z - a) ^ k a * g z‖ ≤ Real.exp (A + B * (K * ρ)) := by
    intro z hz
    refine (hgb z).trans (Real.exp_le_exp.2 ?_)
    have h1 : bigWeight ω z ≤ K * ρ := hKq z a (by
      rw [one_mul]; exact (mem_ball_iff_norm.1 hz).le)
    have h2 := (weight_le_bigWeight ω z).trans h1
    gcongr
  have hJ := jensen_disc hρ0 hg.differentiableOn hbound S
    (fun w hw ↦ ⟨mem_ball_iff_norm.2 (hmem w hw).2.2, (hmem w hw).2.1⟩) X.mult
    (fun w hw ↦ hgo w (hmem w hw).1 (hmem w hw).2.1) hg0
  have hlog : -(A + B * ρ) ≤ Real.log ‖g a‖ := by
    have h1 := (Real.le_log_iff_exp_le (norm_pos_iff.2 hg0)).2 hga
    have h2 := mul_le_mul_of_nonneg_left (weight_le_bigWeight ω a) hB.le
    rw [← hρ] at h2
    linarith
  have hsum : ∑ w ∈ (X.near a ρ).erase a, X.mult w * Real.log (ρ / ‖w - a‖) =
      ∑ w ∈ S, X.mult w * Real.log (ρ / ‖w - a‖) := by
    refine (Finset.sum_filter_of_ne fun w hw hne ↦ ?_).symm
    refine lt_of_le_of_ne (X.mem_near.1 (Finset.mem_of_mem_erase hw)).2 fun h ↦ hne ?_
    rw [h, div_self hρ0.ne', Real.log_one, mul_zero]
  have hL0 : 0 ≤ Real.log ρ := Real.log_nonneg hρ1
  have hLρ : Real.log ρ ≤ ρ := Real.log_le_self hρ0.le
  have hmk : (X.mult a : ℝ) * Real.log ρ ≤ k a * Real.log ρ + ρ := by
    have h1 : (X.mult a : ℝ) ≤ k a + 1 := by exact_mod_cast hk a
    nlinarith
  have hA' : 2 * A ≤ 2 * A * ρ := le_mul_of_one_le_right (by positivity) hρ1
  rw [hsum]
  linear_combination hJ + hlog + hmk + hA'

/-- **Theorem 4**, p. 3463: if `X` is `A_p`-interpolating, then condition (i) of Theorem 1
holds. -/
theorem theorem4 (hω : IsBeurlingWeight ω) (hX : IsInterpolating (weight ω) X) :
    ConditionI (weight ω) X :=
  (hX.hasPeakFamily_pred hω).conditionI hω fun a ↦ by omega

end MOO
