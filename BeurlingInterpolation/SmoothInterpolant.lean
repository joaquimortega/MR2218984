/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Dbar.Defs
import BeurlingInterpolation.Dbar.Wirtinger

/-!
# M14 — The smooth interpolating function

The function `F = ∑ p_λ 𝒳(|z - λ|² / δ_λ²)` of p. 3467.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

/-- The cut-off function: it is one on `(-∞, 1]` and zero on `[2, ∞)`. -/
private def cutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - s)

private theorem contDiff_cutoff : ContDiff ℝ 1 cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem cutoff_of_le_one {s : ℝ} (h : s ≤ 1) : cutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem cutoff_of_two_le {s : ℝ} (h : 2 ≤ s) : cutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem abs_cutoff_le_one (s : ℝ) : |cutoff s| ≤ 1 := by
  rw [cutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem mem_Icc_of_deriv_cutoff_ne_zero {s : ℝ} (h : deriv cutoff s ≠ 0) :
    s ∈ Icc (1 : ℝ) 2 := by
  refine ⟨le_of_not_gt fun hs ↦ h ?_, le_of_not_gt fun hs ↦ h ?_⟩
  · have : cutoff =ᶠ[𝓝 s] fun _ ↦ 1 := by
      filter_upwards [Iio_mem_nhds hs] with t ht using cutoff_of_le_one (le_of_lt ht)
    simp [this.deriv_eq]
  · have : cutoff =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hs] with t ht using cutoff_of_two_le (le_of_lt ht)
    simp [this.deriv_eq]

private theorem exists_abs_deriv_cutoff_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, |deriv cutoff s| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_cutoff.continuous_deriv le_rfl).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases h : deriv cutoff s = 0
  · simp [h]
  · exact (hK s (mem_Icc_of_deriv_cutoff_ne_zero h)).trans (le_max_left _ _)

/-- The summand `𝒳(|z - a|² / d²) P(z)`. -/
private def bump (a : ℂ) (d : ℝ) (P : ℂ → ℂ) (z : ℂ) : ℂ :=
  (cutoff (‖z - a‖ ^ 2 / d ^ 2) : ℂ) * P z

private theorem contDiff_radial (a : ℂ) (d : ℝ) :
    ContDiff ℝ 1 fun z : ℂ ↦ cutoff (‖z - a‖ ^ 2 / d ^ 2) :=
  contDiff_cutoff.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)

private theorem contDiff_bump (a : ℂ) (d : ℝ) {P : ℂ → ℂ} (hP : Differentiable ℂ P) :
    ContDiff ℝ 1 (bump a d P) :=
  (ofRealCLM.contDiff.comp (contDiff_radial a d)).mul ((hP.contDiff (n := 1)).restrict_scalars ℝ)

private theorem dbar_bump (a : ℂ) (d : ℝ) {P : ℂ → ℂ} (hP : Differentiable ℂ P) (z : ℂ) :
    dbar (bump a d P) z = (deriv cutoff (‖z - a‖ ^ 2 / d ^ 2) / d ^ 2 : ℝ) * (z - a) * P z := by
  have hg := ((contDiff_cutoff.differentiable one_ne_zero).differentiableAt.hasDerivAt
    (x := ‖z - a‖ ^ 2 / d ^ 2)).comp_hasFDerivAt z
    (((hasFDerivAt_id z).sub_const a).norm_sq.mul_const (d ^ 2)⁻¹)
  have hc := ofRealCLM.hasFDerivAt.comp z hg
  have hPd : HasFDerivAt P ((fderiv ℂ P z).restrictScalars ℝ) z :=
    (hP z).hasFDerivAt.restrictScalars ℝ
  have h : HasFDerivAt (bump a d P) _ z := hc.mul hPd
  have hI : fderiv ℂ P z I = I * fderiv ℂ P z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [dbar, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ofRealCLM_apply, smul_eq_mul, innerSL_apply_apply,
    Complex.inner, ContinuousLinearMap.id_apply, Function.comp_apply, id_eq, hI, nsmul_eq_mul]
  simp only [mul_re, conj_re, one_mul, conj_im, I_re, I_im, zero_mul, mul_neg,
    neg_neg, zero_sub]
  apply Complex.ext <;> simp [div_eq_mul_inv, pow_two] <;> ring

private theorem lt_of_bump_ne_zero {a z : ℂ} {d : ℝ} (hd : 0 < d) {P : ℂ → ℂ}
    (h : bump a d P z ≠ 0) : ‖z - a‖ < 2 * d := by
  by_contra! hc
  refine h ?_
  have : 2 ≤ ‖z - a‖ ^ 2 / d ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (z - a)]
  simp [bump, cutoff_of_two_le this]

private theorem le_of_dbar_bump_ne_zero {a z : ℂ} {d : ℝ} (hd : 0 < d) {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) (h : dbar (bump a d P) z ≠ 0) :
    d ≤ ‖z - a‖ ∧ ‖z - a‖ < 2 * d := by
  have h' : deriv cutoff (‖z - a‖ ^ 2 / d ^ 2) ≠ 0 := fun h0 ↦ h (by simp [dbar_bump a d hP, h0])
  obtain ⟨h1, h2⟩ := mem_Icc_of_deriv_cutoff_ne_zero h'
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  have := norm_nonneg (z - a)
  constructor <;> nlinarith

private theorem norm_sum_pow_le {a z : ℂ} {n : ℕ} {c : ℕ → ℂ} (h : ‖z - a‖ ≤ 1) :
    ‖∑ l ∈ Finset.range n, c l * (z - a) ^ l‖ ≤ ∑ l ∈ Finset.range n, ‖c l‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)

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
  by
  obtain ⟨K, hK, hKd⟩ := exists_abs_deriv_cutoff_le
  refine ⟨2 * K + 1, by positivity, fun F m δ v hδ hsep ↦ ?_⟩
  set P : ℂ → ℂ → ℂ := fun a z ↦ ∑ l ∈ Finset.range (m a), v a l * (z - a) ^ l with hPdef
  have hP : ∀ a, Differentiable ℂ (P a) := fun a ↦ by
    simp only [hPdef]
    fun_prop
  have huniq : ∀ z, ∀ a ∈ F, ∀ b ∈ F, ‖z - a‖ < 2 * δ a → ‖z - b‖ < 2 * δ b → a = b := by
    intro z a ha b hb h1 h2
    by_contra hab
    have h3 := hsep a ha b hb hab
    have h4 : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
      rw [norm_sub_rev z a]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith [le_max_left (δ a) (δ b), le_max_right (δ a) (δ b)]
  have hsmall : ∀ z, ∀ a ∈ F, ‖z - a‖ < 2 * δ a → ‖P a z‖ ≤ ∑ l ∈ Finset.range (m a), ‖v a l‖ :=
    fun z a ha h ↦ norm_sum_pow_le (by linarith [(hδ a ha).right])
  set G : ℂ → ℂ := fun z ↦ ∑ a ∈ F, bump a (δ a) (P a) z with hG
  have hsingle : ∀ z, ∀ a ∈ F, ‖z - a‖ < 2 * δ a → G z = bump a (δ a) (P a) z := by
    intro z a ha h
    refine Finset.sum_eq_single_of_mem a ha fun b hb hba ↦ ?_
    by_contra h0
    exact hba (huniq z b hb a ha (lt_of_bump_ne_zero (hδ b hb).left h0) h)
  have hdbar : ∀ z, dbar G z = ∑ a ∈ F, dbar (bump a (δ a) (P a)) z := by
    intro z
    have h : ∀ a ∈ F, DifferentiableAt ℝ (bump a (δ a) (P a)) z := fun a _ ↦
      ((contDiff_bump a (δ a) (hP a)).differentiable one_ne_zero).differentiableAt
    simp only [dbar, hG, fderiv_fun_sum h, _root_.sum_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  refine ⟨G, ContDiff.sum fun a _ ↦ contDiff_bump a (δ a) (hP a), fun a ha z hz ↦ ?_,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hz
    have hd := (hδ a ha).left
    have h1 : ‖z - a‖ ^ 2 / δ a ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      gcongr
    rw [hsingle z a ha (by linarith), bump, cutoff_of_le_one h1, Complex.ofReal_one, one_mul]
  · refine or_iff_not_imp_left.2 fun h ↦ ?_
    obtain ⟨a, ha, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hlt := lt_of_bump_ne_zero (hδ a ha).left h0
    refine ⟨a, ha, hlt.le, ?_⟩
    rw [hsingle z a ha hlt, bump, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cutoff_le_one _)).trans (hsmall z a ha hlt)
  · refine or_iff_not_imp_left.2 fun h ↦ ?_
    rw [hdbar] at h
    obtain ⟨a, ha, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hd := (hδ a ha).left
    obtain ⟨hge, hlt⟩ := le_of_dbar_bump_ne_zero hd (hP a) h0
    have hone : dbar G z = dbar (bump a (δ a) (P a)) z := by
      rw [hdbar]
      refine Finset.sum_eq_single_of_mem a ha fun b hb hba ↦ ?_
      by_contra h1
      exact hba (huniq z b hb a ha (le_of_dbar_bump_ne_zero (hδ b hb).left (hP b) h1).right hlt)
    refine ⟨a, ha, hge, hlt.le, ?_⟩
    rw [hone, dbar_bump a (δ a) (hP a), norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (pow_pos hd 2)]
    refine mul_le_mul ?_ (hsmall z a ha hlt) (norm_nonneg _) (by positivity)
    calc |deriv cutoff (‖z - a‖ ^ 2 / δ a ^ 2)| / δ a ^ 2 * ‖z - a‖
        ≤ K / δ a ^ 2 * (2 * δ a) := by
          gcongr
          exact hKd _
      _ = 2 * K / δ a := by field_simp
      _ ≤ (2 * K + 1) / δ a := by
          gcongr
          linarith

end MOO
