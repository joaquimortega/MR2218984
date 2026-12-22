/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Wirtinger.Weak
import BeurlingInterpolation.Dbar.Duality
import BeurlingInterpolation.Dbar.Wirtinger
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# M13 — The `∂̄`-operator: Hörmander's `L²`-estimate for `∂̄` on open subsets of `ℂ`

The a-priori inequality `∫_Ω Λ |γ|² e^ψ ≤ ∫_Ω |∂̄γ|² e^ψ` for the test functions `γ` on `Ω`, if
`4 Λ ≤ Δψ` (`setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq`), and the weak solution
of `∂̄U = g` with Hörmander's estimate (`exists_hasWeakConjWirtingerDerivOn_lintegral_le`).

**Provenance.** Adapted from the companion project MR1655834
(`BerndtssonOrtegaCerda/Dbar/Hormander.lean`, same author, Apache-2.0); rewritten with the test
functions of Mathlib and the weak derivatives of Tau Ceti.
-/

public noncomputable section

open MeasureTheory Complex Laplacian TauCeti TopologicalSpace
open scoped ENNReal ComplexConjugate Distributions

namespace MOO

variable {Ω : Opens ℂ} {ψ Λ : ℂ → ℝ}

private theorem continuousOn_ofReal_exp_half (hψ : ContinuousOn ψ Ω) :
    ContinuousOn (fun z ↦ ((Real.exp (ψ z / 2) : ℝ) : ℂ)) Ω :=
  continuous_ofReal.comp_continuousOn (hψ.div_const 2).rexp

private theorem continuousOn_ofReal_sqrt_mul_exp_half (hψ : ContinuousOn ψ Ω)
    (hΛ : ContinuousOn Λ Ω) :
    ContinuousOn (fun z ↦ ((√(Λ z) * Real.exp (ψ z / 2) : ℝ) : ℂ)) Ω :=
  continuous_ofReal.comp_continuousOn (hΛ.sqrt.mul (hψ.div_const 2).rexp)

/-- The **a-priori inequality** `∫_Ω Λ |γ|² e^ψ ≤ ∫_Ω |∂̄γ|² e^ψ` for the test functions `γ` on `Ω`,
if `0 ≤ 4 Λ ≤ Δψ` on `Ω`. The weights are written as `(√Λ e^{ψ/2})²` and `(e^{ψ/2})²`. -/
theorem setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq
    (hψ : ContDiffOn ℝ 2 ψ Ω) (hΛ : ContinuousOn Λ Ω)
    (hΛ0 : ∀ z ∈ Ω, 0 ≤ Λ z) (hΛψ : ∀ z ∈ Ω, 4 * Λ z ≤ Δ ψ z) (γ : 𝓓(Ω, ℂ)) :
    ∫ z in Ω, ‖((√(Λ z) * Real.exp (ψ z / 2) : ℝ) : ℂ) * γ z‖ ^ 2 ≤
      ∫ z in Ω, ‖((Real.exp (ψ z / 2) : ℝ) : ℂ) * conjWirtingerDeriv γ z 1‖ ^ 2 := by
  set A : ℂ → ℂ := fun w ↦ γ w * conj (conjWirtingerDeriv γ w 1) * Real.exp (ψ w)
  set B : ℂ → ℂ := fun w ↦ γ w * conj (wirtingerDeriv γ w 1 +
    γ w * wirtingerDeriv (fun y ↦ (ψ y : ℂ)) w 1) * Real.exp (ψ w)
  have hγ : ContDiff ℝ 2 γ := γ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hγ1 : ContDiffOn ℝ 1 γ Ω := (hγ.of_le one_le_two).contDiffOn
  have hE : ContDiffOn ℝ 1 (fun w ↦ (Real.exp (ψ w) : ℂ)) Ω :=
    ofRealCLM.contDiff.comp_contDiffOn (hψ.of_le one_le_two).exp
  have hA : ContDiffOn ℝ 1 A Ω := (hγ1.mul (conjCLE.contDiff.comp_contDiffOn
    (hγ.contDiffOn.conjWirtingerDeriv_apply_of_isOpen Ω.isOpen le_rfl 1))).mul hE
  have hB : ContDiffOn ℝ 1 B Ω := (hγ1.mul (conjCLE.contDiff.comp_contDiffOn
    ((hγ.contDiffOn.wirtingerDeriv_apply_of_isOpen Ω.isOpen le_rfl 1).add
      (hγ1.mul ((ofRealCLM.contDiff.comp_contDiffOn hψ).wirtingerDeriv_apply_of_isOpen
        Ω.isOpen le_rfl 1))))).mul hE
  have hs (h k : ℂ → ℂ) : tsupport (fun w ↦ γ w * h w * k w) ⊆ tsupport γ :=
    tsupport_mul_subset_left.trans tsupport_mul_subset_left
  have hsc (h k : ℂ → ℂ) : HasCompactSupport (fun w ↦ γ w * h w * k w) :=
    γ.hasCompactSupport.mono' ((subset_tsupport _).trans (hs h k))
  obtain ⟨iA, hA0⟩ := setIntegral_conjWirtingerDeriv_eq_zero Ω.isOpen hA (hsc _ _)
    ((hs _ _).trans γ.tsupport_subset)
  obtain ⟨iB, hB0⟩ := setIntegral_wirtingerDeriv_eq_zero Ω.isOpen hB (hsc _ _)
    ((hs _ _).trans γ.tsupport_subset)
  have h0 : ∫ z in Ω, (conjWirtingerDeriv A z 1 - wirtingerDeriv B z 1).re = 0 := by
    have := integral_re (𝕜 := ℂ) (iA.sub iB)
    simp only [Pi.sub_apply, RCLike.re_eq_complex_re] at this
    rw [this, integral_sub iA iB, hA0, hB0]
    simp
  have i₁ : IntegrableOn (fun z ↦ ‖((Real.exp (ψ z / 2) : ℝ) : ℂ) *
      conjWirtingerDeriv γ z 1‖ ^ 2) Ω :=
    (memLp_two_mul_conjWirtingerDeriv (continuousOn_ofReal_exp_half hψ.continuousOn)
      γ).integrable_norm_pow two_ne_zero
  have i₂ : IntegrableOn (fun z ↦ ‖((√(Λ z) * Real.exp (ψ z / 2) : ℝ) : ℂ) * γ z‖ ^ 2) Ω :=
    (memLp_two_mul_testFunction (continuousOn_ofReal_sqrt_mul_exp_half hψ.continuousOn hΛ)
      γ).integrable_norm_pow two_ne_zero
  rw [← sub_nonneg, ← integral_sub i₁ i₂, ← h0]
  refine setIntegral_mono_on (iA.sub iB).re (i₁.sub i₂) Ω.isOpen.measurableSet fun z hz ↦ ?_
  rw [conjWirtingerDeriv_sub_wirtingerDeriv_eq (hψ.contDiffAt (Ω.isOpen.mem_nhds hz)) hγ.contDiffAt,
    ofReal_re]
  have e : Real.exp (ψ z / 2) ^ 2 = Real.exp (ψ z) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  simp only [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, e, Real.sq_sqrt (hΛ0 z hz)]
  have h1 := mul_le_mul_of_nonneg_right (hΛψ z hz) (by positivity : 0 ≤ ‖γ z‖ ^ 2 * Real.exp (ψ z))
  have h2 : 0 ≤ ‖wirtingerDeriv γ z 1 + γ z * wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z 1‖ ^ 2 *
    Real.exp (ψ z) := by positivity
  linarith

/-- **Hörmander's theorem** in dimension one: if `0 < 4 Λ ≤ Δψ` on `Ω` and
`∫_Ω |g|² e^{-ψ} / Λ < ∞`, then `∂̄U = g` has a weak solution on `Ω` with
`∫_Ω |U|² e^{-ψ} ≤ ∫_Ω |g|² e^{-ψ} / Λ`. -/
theorem exists_hasWeakConjWirtingerDerivOn_lintegral_le (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z) (hΛψ : ∀ z ∈ Ω, 4 * Λ z ≤ Δ ψ z) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ U : ℂ → ℂ, ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) ∧
      HasWeakConjWirtingerDerivOn volume Ω U g := by
  have hm : MeasurableSet (Ω : Set ℂ) := Ω.isOpen.measurableSet
  have ha := continuousOn_ofReal_exp_half hψ.continuousOn
  have hb := continuousOn_ofReal_sqrt_mul_exp_half hψ.continuousOn hΛ
  have hb0 : ∀ z ∈ Ω, ((√(Λ z) * Real.exp (ψ z / 2) : ℝ) : ℂ) ≠ 0 := fun z hz ↦
    ofReal_ne_zero.2 (mul_pos (Real.sqrt_pos.2 (hΛ0 z hz)) (Real.exp_pos _)).ne'
  have e (z : ℂ) : Real.exp (-ψ z) = (Real.exp (ψ z / 2) ^ 2)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  set f : ℂ → ℂ := fun z ↦ ((√(Λ z) * Real.exp (ψ z / 2) : ℝ) : ℂ)⁻¹ * g z
  have hfm : AEStronglyMeasurable f (volume.restrict Ω) :=
    ((hb.inv₀ hb0).aestronglyMeasurable hm).mul hg
  have hf2 : ∫⁻ z in Ω, ‖f z‖ₑ ^ 2 =
      ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) / Λ z) := by
    refine setLIntegral_congr_fun hm fun z hz ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [f, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, e,
      Real.sq_sqrt (hΛ0 z hz).le]
    congr 1
    ring
  have hf : MemLp f 2 (volume.restrict Ω) := by
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm one_le_two]
    rw [← hf2, ← eLpNorm_two_sq_eq_lintegral hfm] at hI
    exact (ENNReal.pow_lt_top_iff.1 hI).resolve_right two_ne_zero
  obtain ⟨u, hu, huf, hw⟩ := exists_hasWeakConjWirtingerDerivOn_of_eLpNorm_le ha hb (fun γ ↦ by
    have h₁ := memLp_two_mul_conjWirtingerDeriv ha γ
    have h₂ := memLp_two_mul_testFunction hb γ
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq_eq_lintegral
      h₂.aestronglyMeasurable, eLpNorm_two_sq_eq_lintegral h₁.aestronglyMeasurable,
      ← h₂.ofReal_integral_norm_sq_eq_lintegral_enorm,
      ← h₁.ofReal_integral_norm_sq_eq_lintegral_enorm]
    exact ENNReal.ofReal_le_ofReal (setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq
      hψ hΛ (fun z hz ↦ (hΛ0 z hz).le) hΛψ γ)) hf
  refine ⟨_, ?_, hw.congr_ae_deriv ?_⟩
  · rw [← hf2, ← eLpNorm_two_sq_eq_lintegral hfm]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left huf 2)
    rw [eLpNorm_two_sq_eq_lintegral hu.aestronglyMeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm (u z), ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, e]
    congr 1
    field_simp
  · filter_upwards [ae_restrict_mem hm] with z hz
    simp only [f]
    rw [mul_inv_cancel_left₀ (hb0 z hz)]

end MOO
