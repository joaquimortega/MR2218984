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
  simpa only [sq_abs] using
    TauCeti.MeasureTheory.integrable_comp_abs (μ := volume) hω.integrableOn

/-- `ω |t|` is integrable for the Poisson measure `dt / (1 + t²)`, by condition (d). -/
private theorem integrable_comp_abs (hω : IsBeurlingWeight ω) :
    Integrable (fun t : ℝ ↦ ω |t|) upperHalfPlanePoissonMeasure := by
  rw [integrable_upperHalfPlanePoissonMeasure_iff_integrable_smul]
  simpa only [smul_eq_mul, inv_mul_eq_div] using integrable_comp_abs_div hω

/-- Pointwise bound of the integrand of the Poisson integral of `ω |s|` at `i y`: `ω |s| ≤ ω 1` if
`|s| ≤ 1`, and the Poisson kernel is at most `(2 / π) y / (1 + s²)` if `|s| ≥ 1`. -/
private theorem poissonKernel_mul_le (hω : IsBeurlingWeight ω) {y : ℝ} (hy : 0 < y) (s : ℝ) :
    upperHalfPlanePoissonKernel ((0 : ℝ) + y * I) s * ω |s| ≤
      ω 1 * upperHalfPlanePoissonKernel ((0 : ℝ) + y * I) s +
        2 / π * y * (ω |s| / (1 + s ^ 2)) := by
  rw [upperHalfPlanePoissonKernel_add_mul_I_eq, sub_zero]
  have hω0 : 0 ≤ ω |s| := hω.nonneg (abs_nonneg s)
  have hQ : 0 ≤ y / (π * (s ^ 2 + y ^ 2)) := by positivity
  rcases le_or_gt |s| 1 with hs | hs
  · have h1 := mul_le_mul_of_nonneg_left (hω.monotoneOn (abs_nonneg s) (zero_le_one' ℝ) hs) hQ
    have h2 : 0 ≤ 2 / π * y * (ω |s| / (1 + s ^ 2)) := by positivity
    linarith
  · have hs2 : 1 < s ^ 2 := (one_lt_sq_iff_one_lt_abs s).2 hs
    have h1 : y / (π * (s ^ 2 + y ^ 2)) ≤ 2 / π * y / (1 + s ^ 2) := by
      rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ π * y * (s ^ 2 - 1 + 2 * y ^ 2) := mul_nonneg (by positivity) (by nlinarith)
      linear_combination this
    have h2 := mul_le_mul_of_nonneg_right h1 hω0
    have h3 : 0 ≤ ω 1 * (y / (π * (s ^ 2 + y ^ 2))) := mul_nonneg (hω.nonneg zero_le_one) hQ
    linear_combination h2 + h3

/-- The Poisson integral of `ω |t - x|` at `x + i y` grows at most linearly in `y`. -/
private theorem exists_integral_poisson_le (hω : IsBeurlingWeight ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℝ, 0 < y →
      Integrable (fun t ↦ upperHalfPlanePoissonKernel (x + y * I) t * ω |t - x|) ∧
      ∫ t, upperHalfPlanePoissonKernel (x + y * I) t * ω |t - x| ≤ ω 1 + B * y := by
  have hJ := integrable_comp_abs_div hω
  have hJ0 : 0 ≤ ∫ s : ℝ, ω |s| / (1 + s ^ 2) :=
    integral_nonneg fun s ↦ div_nonneg (hω.nonneg (abs_nonneg s)) (by positivity)
  refine ⟨2 / π * ∫ s : ℝ, ω |s| / (1 + s ^ 2), by positivity, fun x y hy ↦ ?_⟩
  set k : ℝ → ℝ := fun s ↦ upperHalfPlanePoissonKernel ((0 : ℝ) + y * I) s * ω |s|
  have hki : Integrable k :=
    integrable_upperHalfPlanePoissonKernel_smul (integrable_comp_abs hω) _
  have hPi := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel ((0 : ℝ) + y * I)
  have hshift : (fun t ↦ upperHalfPlanePoissonKernel (x + y * I) t * ω |t - x|) =
      fun t ↦ k (t - x) := by
    funext t
    simp only [k, upperHalfPlanePoissonKernel_add_mul_I_eq, sub_zero]
  rw [hshift]
  refine ⟨hki.comp_sub_right x, ?_⟩
  rw [integral_sub_right_eq_self k x]
  refine (integral_mono hki ((hPi.const_mul (ω 1)).add (hJ.const_mul (2 / π * y)))
    (poissonKernel_mul_le hω hy)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hPi.const_mul _) (hJ.const_mul _), integral_const_mul, integral_const_mul,
    integral_upperHalfPlanePoissonKernel (by simpa using hy)]
  ring

/-- The Poisson integral of `ω |t|` at `z` differs from `ω |Re z|` by at most `A + B Im z`. -/
private theorem exists_abs_integral_poisson_sub_le (hω : IsBeurlingWeight ω) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z : ℂ, 0 < z.im →
      |(∫ t, upperHalfPlanePoissonKernel z t * ω |t|) - ω (|z.re|)| ≤ A + B * z.im := by
  obtain ⟨D, hD0, hD⟩ := hω.exists_le_add_add
  obtain ⟨B, hB, hP⟩ := exists_integral_poisson_le hω
  refine ⟨D + ω 1, B, add_nonneg hD0 (hω.nonneg zero_le_one), hB, fun z hz ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hP z.re z.im hz
  rw [re_add_im] at hint hle
  set P := upperHalfPlanePoissonKernel z
  have hPint : ∫ t, P t = 1 := integral_upperHalfPlanePoissonKernel hz
  have hPi : Integrable P := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
  have hP0 : ∀ t, 0 ≤ P t := upperHalfPlanePoissonKernel_nonneg hz.le
  have hPω : Integrable fun t ↦ P t * ω |t| :=
    integrable_upperHalfPlanePoissonKernel_smul (integrable_comp_abs hω) z
  have e : (∫ t, P t * ω |t|) - ω |z.re| = ∫ t, (P t * ω |t| - P t * ω |z.re|) := by
    rw [integral_sub hPω (hPi.mul_const _), integral_mul_const, hPint, one_mul]
  have hbound : ∀ t, ‖P t * ω |t| - P t * ω |z.re|‖ ≤ P t * ω |t - z.re| + P t * D := by
    intro t
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hP0 t), ← mul_add, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨?_, ?_⟩) (hP0 t)
    · linarith [hD |t| |z.re| |t - z.re| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
        (by linarith [abs_sub_abs_le_abs_sub t z.re])]
    · linarith [hD |z.re| |t| |t - z.re| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
        (by linarith [abs_sub_abs_le_abs_sub z.re t, abs_sub_comm t z.re])]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hint.add (hPi.mul_const D)) (ae_of_all _ hbound)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hint (hPi.mul_const D), integral_mul_const, hPint, one_mul]
  linarith

/-- There is a holomorphic function `L = log H` in the upper half-plane with
`|Re L z - ω |z|| ≤ A + B Im z` (p. 3464, where [Bj66, Lemma 1.3.11] is quoted). -/
theorem IsBeurlingWeight.exists_outer (hω : IsBeurlingWeight ω) :
    ∃ (L : ℂ → ℂ) (A B : ℝ), 0 < A ∧ 0 < B ∧ DifferentiableOn ℂ L {z | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → |(L z).re - ω ‖z‖| ≤ A + B * z.im := by
  obtain ⟨D, hD0, hD⟩ := hω.exists_le_add_add
  obtain ⟨C₁, hC₁, h₁⟩ := hω.exists_le_mul_add one_pos
  obtain ⟨A, B, hA, hB, hP⟩ := exists_abs_integral_poisson_sub_le hω
  have hh := integrable_comp_abs hω
  refine ⟨upperHalfPlaneSchwarzIntegralFun fun t ↦ (ω |t| : ℂ), A + D + C₁ + 1, B + 1,
    by positivity, by positivity,
    differentiableOn_upperHalfPlaneSchwarzIntegralFun hh.ofReal, fun z hz ↦ ?_⟩
  have hre : (upperHalfPlaneSchwarzIntegralFun (fun t ↦ (ω |t| : ℂ)) z).re =
      ∫ t, upperHalfPlanePoissonKernel z t * ω |t| := by
    rw [re_upperHalfPlaneSchwarzIntegralFun hh,
      re_upperHalfPlanePoissonIntegralFun (h := fun t ↦ (ω |t| : ℂ)) hh.ofReal]
    simp only [ofReal_re]
  have hmod : abs (ω |z.re| - ω ‖z‖) ≤ z.im + C₁ + D := by
    have h2 := hω.monotoneOn (abs_nonneg z.re) (norm_nonneg z) (abs_re_le_norm z)
    have h3 := hD ‖z‖ |z.re| z.im (norm_nonneg _) (abs_nonneg _) hz.le
      (by simpa [abs_of_pos hz] using norm_le_abs_re_add_abs_im z)
    rw [abs_sub_le_iff]
    constructor <;> linarith [h₁ z.im hz.le]
  rw [hre]
  refine (abs_sub_le _ (ω |z.re|) _).trans ?_
  linarith [hP z hz]

end MOO
