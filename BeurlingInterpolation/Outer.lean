/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Weight
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# M07 — A holomorphic function with real part close to `ω`

The function `log H = u + i ũ` of p. 3464, where `u` is the Poisson integral of `ω |t|`. We use the
explicit formula `log H z = (2 z / (π i)) ∫₀^∞ ω t / (t² - z²) dt`.

## Implementation notes

`L` is Tau Ceti's Schwarz integral `(1 / (π i)) ∫_ℝ (1 / (t - z) - t / (1 + t²)) ω |t| dt`, whose
real part is the Poisson integral of `ω |t|`. The estimate is made in the variable of integration,
with the Poisson kernel `Im z / (π |t - z|²)`; the factor `1 / π`, omitted in the paper, is kept.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate Real

namespace MOO

open TauCeti

variable {ω : ℝ → ℝ}

/-- `t ↦ ω |t| / (1 + t²)` is integrable on the line. -/
private theorem integrable_comp_abs_div (hω : IsBeurlingWeight ω) :
    Integrable fun t : ℝ ↦ ω |t| / (1 + t ^ 2) := by
  have := TauCeti.MeasureTheory.integrable_comp_abs (μ := volume) hω.integrableOn
  simpa only [sq_abs] using this

/-- The Poisson integral of `ω |t - x|` at `x + i y` grows at most linearly in `y`. -/
private theorem exists_integral_poisson_le (hω : IsBeurlingWeight ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℝ, 0 < y →
      Integrable (fun t ↦ upperHalfPlanePoissonKernel (x + y * I) t * ω |t - x|) ∧
      ∫ t, upperHalfPlanePoissonKernel (x + y * I) t * ω |t - x| ≤ ω 1 + B * y := by
  set J := ∫ s : ℝ, ω |s| / (1 + s ^ 2) with hJ
  have hω0 : ∀ s : ℝ, 0 ≤ ω |s| := fun s ↦ hω.nonneg (abs_nonneg s)
  have hJ0 : 0 ≤ J := integral_nonneg fun s ↦ div_nonneg (hω0 s) (by positivity)
  have hω1 : 0 ≤ ω 1 := hω.nonneg zero_le_one
  have hcont : Continuous fun s : ℝ ↦ ω |s| :=
    hω.continuousOn.comp_continuous continuous_abs fun s ↦ abs_nonneg s
  refine ⟨2 / π * J, by positivity, fun x y hy ↦ ?_⟩
  set k : ℝ → ℝ := fun s ↦ y / (π * (s ^ 2 + y ^ 2)) * ω |s| with hk
  set g : ℝ → ℝ := fun s ↦ ω 1 * (y / (π * (s ^ 2 + y ^ 2))) +
    2 / π * y * (ω |s| / (1 + s ^ 2)) with hg
  have hP : ∀ s : ℝ, upperHalfPlanePoissonKernel (0 + y * I) s = y / (π * (s ^ 2 + y ^ 2)) := by
    intro s
    simpa using upperHalfPlanePoissonKernel_add_mul_I_eq 0 y s
  have hPint : ∫ s : ℝ, y / (π * (s ^ 2 + y ^ 2)) = 1 := by
    simp_rw [← hP]
    exact integral_upperHalfPlanePoissonKernel (by simpa using hy)
  have hPi : Integrable fun s : ℝ ↦ y / (π * (s ^ 2 + y ^ 2)) :=
    Integrable.of_integral_ne_zero (by rw [hPint]; exact one_ne_zero)
  have hgi : Integrable g :=
    (hPi.const_mul (ω 1)).add ((integrable_comp_abs_div hω).const_mul (2 / π * y))
  have hkg : ∀ s, k s ≤ g s := by
    intro s
    have hQ : 0 ≤ y / (π * (s ^ 2 + y ^ 2)) := by positivity
    have hR : 0 ≤ 2 / π * y * (ω |s| / (1 + s ^ 2)) :=
      mul_nonneg (by positivity) (div_nonneg (hω0 s) (by positivity))
    rcases le_or_gt |s| 1 with hs | hs
    · have := mul_le_mul_of_nonneg_left
        (hω.monotoneOn (abs_nonneg s) (zero_le_one' ℝ) hs) hQ
      simp only [hk, hg]
      linarith
    · have hs2 : 1 < s ^ 2 := (one_lt_sq_iff_one_lt_abs s).2 hs
      have h1 : y / (π * (s ^ 2 + y ^ 2)) ≤ 2 / π * y / (1 + s ^ 2) := by
        rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ π * y * (s ^ 2 - 1 + 2 * y ^ 2) :=
          mul_nonneg (by positivity) (by nlinarith)
        linear_combination this
      have h2 := mul_le_mul_of_nonneg_right h1 (hω0 s)
      have h3 : 0 ≤ ω 1 * (y / (π * (s ^ 2 + y ^ 2))) := mul_nonneg hω1 hQ
      simp only [hk, hg]
      linear_combination h2 + h3
  have hk0 : ∀ s, 0 ≤ k s := fun s ↦ mul_nonneg (by positivity) (hω0 s)
  have hki : Integrable k := by
    refine hgi.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun s ↦ ?_)
    · exact (continuous_const.div (by fun_prop) fun s ↦ by positivity).mul hcont
    · rw [Real.norm_of_nonneg (hk0 s)]
      exact hkg s
  have hshift : (fun t ↦ upperHalfPlanePoissonKernel (x + y * I) t * ω |t - x|) =
      fun t ↦ k (t - x) := by
    funext t
    rw [upperHalfPlanePoissonKernel_add_mul_I_eq]
  rw [hshift]
  refine ⟨hki.comp_sub_right x, ?_⟩
  rw [integral_sub_right_eq_self k x]
  refine (integral_mono hki hgi hkg).trans_eq ?_
  rw [integral_add (hPi.const_mul _) ((integrable_comp_abs_div hω).const_mul _),
    integral_const_mul, integral_const_mul, hPint, ← hJ]
  ring

/-- There is a holomorphic function `L = log H` in the upper half-plane with
`|Re L z - ω |z|| ≤ A + B Im z` (p. 3464, where [Bj66, Lemma 1.3.11] is quoted). -/
theorem IsBeurlingWeight.exists_outer (hω : IsBeurlingWeight ω) :
    ∃ (L : ℂ → ℂ) (A B : ℝ), 0 < A ∧ 0 < B ∧ DifferentiableOn ℂ L {z | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → |(L z).re - ω ‖z‖| ≤ A + B * z.im := by
  obtain ⟨D, hD⟩ := hω.exists_subadditive
  obtain ⟨C₁, hC₁, h₁⟩ := hω.exists_le_mul_add one_pos
  obtain ⟨B, hB, hP⟩ := exists_integral_poisson_le hω
  have hD0 : 0 ≤ D := by
    have := hD 0 0 le_rfl le_rfl
    rw [add_zero, hω.map_zero] at this
    linarith
  have hω1 : 0 ≤ ω 1 := hω.nonneg zero_le_one
  have hquasi : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ b + c → ω a ≤ ω b + ω c + D :=
    fun a b c ha hb hc h ↦ (hω.monotoneOn ha (add_nonneg hb hc) h).trans (hD b c hb hc)
  have hh : Integrable (fun t : ℝ ↦ ω |t|) upperHalfPlanePoissonMeasure := by
    rw [integrable_upperHalfPlanePoissonMeasure_iff_integrable_smul]
    simpa only [smul_eq_mul, inv_mul_eq_div] using integrable_comp_abs_div hω
  refine ⟨upperHalfPlaneSchwarzIntegralFun fun t ↦ (ω |t| : ℂ), 2 * D + ω 1 + C₁ + 1, B + 2,
    by positivity, by positivity,
    differentiableOn_upperHalfPlaneSchwarzIntegralFun hh.ofReal, fun z hz ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hP z.re z.im hz
  rw [re_add_im] at hint hle
  set P := upperHalfPlanePoissonKernel z with hPdef
  have hPint : ∫ t, P t = 1 := integral_upperHalfPlanePoissonKernel hz
  have hPi : Integrable P := Integrable.of_integral_ne_zero (by rw [hPint]; exact one_ne_zero)
  have hP0 : ∀ t, 0 ≤ P t := by
    intro t
    rw [hPdef, upperHalfPlanePoissonKernel_eq]
    exact div_nonneg hz.le (mul_nonneg Real.pi_pos.le (normSq_nonneg _))
  have hPω : Integrable fun t ↦ P t * ω |t| :=
    integrable_upperHalfPlanePoissonKernel_smul hh z
  have hre : (upperHalfPlaneSchwarzIntegralFun (fun t ↦ (ω |t| : ℂ)) z).re =
      ∫ t, P t * ω |t| := by
    rw [re_upperHalfPlaneSchwarzIntegralFun hh,
      re_upperHalfPlanePoissonIntegralFun (h := fun t ↦ (ω |t| : ℂ)) hh.ofReal]
    simp only [ofReal_re, P]
  have hdiff : abs ((∫ t, P t * ω |t|) - ω |z.re|) ≤ D + ω 1 + B * z.im := by
    have e : (∫ t, P t * ω |t|) - ω |z.re| = ∫ t, (P t * ω |t| - P t * ω |z.re|) := by
      rw [integral_sub hPω (hPi.mul_const _), integral_mul_const, hPint, one_mul]
    have hbound : ∀ t, ‖P t * ω |t| - P t * ω |z.re|‖ ≤ P t * ω |t - z.re| + P t * D := by
      intro t
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hP0 t), ← mul_add, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨?_, ?_⟩) (hP0 t)
      · have := hquasi |t| |z.re| |t - z.re| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
          (by linarith [abs_sub_abs_le_abs_sub t z.re])
        linarith
      · have := hquasi |z.re| |t| |t - z.re| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
          (by linarith [abs_sub_abs_le_abs_sub z.re t, abs_sub_comm t z.re])
        linarith
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hint.add (hPi.mul_const D))
      (ae_of_all _ hbound)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hint (hPi.mul_const D), integral_mul_const, hPint, one_mul]
    linarith
  have hmod : abs (ω |z.re| - ω ‖z‖) ≤ z.im + C₁ + D := by
    have hy : ω z.im ≤ z.im + C₁ := by simpa using h₁ z.im hz.le
    have h2 := hω.monotoneOn (abs_nonneg z.re) (norm_nonneg z) (abs_re_le_norm z)
    have h3 := hquasi ‖z‖ |z.re| z.im (norm_nonneg _) (abs_nonneg _) hz.le
      (by simpa [abs_of_pos hz] using norm_le_abs_re_add_abs_im z)
    rw [abs_sub_le_iff]
    constructor <;> linarith
  rw [hre]
  refine (abs_sub_le _ (ω |z.re|) _).trans ?_
  linarith [hz.le]

end MOO
