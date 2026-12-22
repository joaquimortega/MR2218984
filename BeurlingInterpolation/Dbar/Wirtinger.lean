/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Dbar.Defs

/-!
# M13 — The `∂̄`-operator: Wirtinger calculus and integration by parts

**Provenance.** Copied, with the unused lemmas removed, from the companion project MR1655834
(`BerndtssonOrtegaCerda/Calculus/Wirtinger.lean`, same author, Apache-2.0).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MOO

/-- `∂f/∂z = ½ (∂f/∂x − i ∂f/∂y)`. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

/-- The complexification of a real function. -/
def cplx (φ : ℂ → ℝ) : ℂ → ℂ := fun z ↦ (φ z : ℂ)

theorem dbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w + g w) z = dbar f z + dbar g z := by
  simp only [dbar, fderiv_fun_add hf hg, _root_.add_apply]; ring

theorem dbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z + f z * dbar g z := by
  simp only [dbar, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

theorem dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w * g w) z = dz f z * g z + f z * dz g z := by
  simp only [dz, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

theorem dbar_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ c * f w) z = c * dbar f z := by
  simp only [dbar, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]; ring

theorem fderiv_conj_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun w ↦ conj (f w)) z v = conj (fderiv ℝ f z v) := by
  have h : HasFDerivAt (fun w ↦ conj (f w))
      ((conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    (conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  simp

theorem dbar_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ conj (f w)) z = conj (dz f z) := by
  simp only [dbar, dz, fderiv_conj_apply hf, map_mul, map_sub, conj_I, map_div₀, map_one,
    map_ofNat]
  ring

theorem dz_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ conj (f w)) z = conj (dbar f z) := by
  simp only [dbar, dz, fderiv_conj_apply hf, map_mul, map_add, conj_I, map_div₀, map_one,
    map_ofNat]
  ring

/-- The real derivative of `cplx φ` is the complexification of that of `φ` (unconditionally:
both sides vanish when `φ` is not differentiable). -/
theorem fderiv_cplx (φ : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ (cplx φ) z = ofRealCLM.comp (fderiv ℝ φ z) := by
  by_cases hφ : DifferentiableAt ℝ φ z
  · exact (ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  · have h : ¬ DifferentiableAt ℝ (cplx φ) z := by
      intro h
      apply hφ
      have := (reCLM.differentiableAt (x := cplx φ z)).comp z h
      simpa [Function.comp_def, cplx] using this
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hφ]
    simp

theorem dbar_cplx_eq_conj_dz (φ : ℂ → ℝ) (z : ℂ) : dbar (cplx φ) z = conj (dz (cplx φ) z) := by
  simp only [dbar, dz, fderiv_cplx, ContinuousLinearMap.comp_apply, ofRealCLM_apply, map_mul,
    map_sub, conj_I, map_div₀, map_one, map_ofNat, conj_ofReal]
  ring

theorem dbar_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dbar f z := by
  simp only [dbar, hf.hasFDerivAt.cexp.fderiv, _root_.smul_apply, smul_eq_mul]; ring

theorem continuousOn_lap {φ : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    ContinuousOn (lap φ) Ω := by
  have h1 : ContinuousOn (iteratedFDeriv ℝ 2 φ) Ω := by
    have := hφ.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hΩ.uniqueDiffOn
    exact this.congr (fun x hx ↦ (iteratedFDerivWithin_of_isOpen 2 hΩ hx).symm)
  have : lap φ = fun x ↦ (1 / 4 : ℝ) *
      (iteratedFDeriv ℝ 2 φ x ![1, 1] + iteratedFDeriv ℝ 2 φ x ![I, I]) := by
    ext x
    simp only [lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  rw [this]
  have hc : ∀ m : Fin 2 → ℂ, ContinuousOn (fun x ↦ iteratedFDeriv ℝ 2 φ x m) Ω := fun m ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ m).continuous.comp_continuousOn h1
  exact continuousOn_const.mul ((hc _).add (hc _))


theorem dz_cexp' {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dz f z := by
  simp only [dz, hf.hasFDerivAt.cexp.fderiv, _root_.smul_apply, smul_eq_mul]; ring

/-! ### Second-order Wirtinger calculus -/

section SecondOrder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of `w ↦ Df(w) u` in the direction `v` is `D²f(z)(v, u)`. -/
theorem fderiv_fderiv_apply_const {f : ℂ → F} {z : ℂ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (u v : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w u) z v = fderiv ℝ (fderiv ℝ f) z v u := by
  rw [fderiv_clm_apply hf (differentiableAt_const u)]
  simp

end SecondOrder

theorem differentiableAt_dz {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    DifferentiableAt ℝ (dz f) z := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  exact (h1.sub (hI.const_mul I)).const_mul _

theorem fderiv_dbar_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (v : ℂ) :
    fderiv ℝ (dbar f) z v = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ f) z v 1 + I * fderiv ℝ (fderiv ℝ f) z v I) := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1 + I * fderiv ℝ f w I) z :=
    h1.add (hI.const_mul I)
  have : dbar f = fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w 1 + I * fderiv ℝ f w I) := rfl
  rw [this, fderiv_const_mul h2, fderiv_fun_add h1 (hI.const_mul I),
    fderiv_const_mul hI]
  simp [fderiv_fderiv_apply_const hf]
  ring

theorem fderiv_dz_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (v : ℂ) :
    fderiv ℝ (dz f) z v = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ f) z v 1 - I * fderiv ℝ (fderiv ℝ f) z v I) := by
  have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1) z :=
    hf.clm_apply (differentiableAt_const _)
  have hI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w I) z :=
    hf.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w 1 - I * fderiv ℝ f w I) z :=
    h1.sub (hI.const_mul I)
  have : dz f = fun w ↦ (1 / 2 : ℂ) * (fderiv ℝ f w 1 - I * fderiv ℝ f w I) := rfl
  rw [this, fderiv_const_mul h2, fderiv_fun_sub h1 (hI.const_mul I),
    fderiv_const_mul hI]
  simp [fderiv_fderiv_apply_const hf]

theorem differentiableAt_fderiv_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℂ → F} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- `∂∂̄ f = ¼ Δ_std f` for complex-valued `C²` functions. -/
theorem dz_dbar_eq_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dbar f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z := by
  have hd := differentiableAt_fderiv_of_contDiffAt hf
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [dz, fderiv_dbar_apply hd]
  linear_combination (1 / 4 * I) * hs 1 I - (1 / 4 * fderiv ℝ (fderiv ℝ f) z I I) * I_sq

/-- `∂̄∂ f = ¼ Δ_std f` for complex-valued `C²` functions. -/
theorem dbar_dz_eq_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dbar (dz f) z = (1 / 4 : ℂ) * Laplacian.laplacian f z := by
  have hd := differentiableAt_fderiv_of_contDiffAt hf
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [dbar, fderiv_dz_apply hd]
  linear_combination (-(1 / 4) * I) * hs 1 I - (1 / 4 * fderiv ℝ (fderiv ℝ f) z I I) * I_sq

theorem contDiffAt_cplx {n : WithTop ℕ∞} {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ n φ z) :
    ContDiffAt ℝ n (cplx φ) z :=
  ofRealCLM.contDiff.contDiffAt.comp z hφ

/-- The (standard) Laplacian commutes with complexification. -/
theorem laplacian_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    Laplacian.laplacian (cplx φ) z = (Laplacian.laplacian φ z : ℂ) := by
  have : cplx φ = ofRealCLM ∘ φ := rfl
  rw [this, hφ.laplacian_CLM_comp_left]
  simp

theorem dbar_dz_cplx {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) :
    dbar (dz (cplx φ)) z = (lap φ z : ℂ) := by
  rw [dbar_dz_eq_laplacian (contDiffAt_cplx hφ), laplacian_cplx hφ, lap]
  push_cast; ring

/-! ### Radial functions -/

theorem dz_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  simp only [dz, h.fderiv_eq]

theorem dbar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  simp only [dbar, h.fderiv_eq]

/-! ### Regularity and support of Wirtinger derivatives -/

/-- `∂̄u` is continuous on an open set where `u` is `C¹`. -/
theorem continuousOn_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (dbar u) Ω := by
  have h := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z 1) Ω := h.clm_apply continuousOn_const
  have hI : ContinuousOn (fun z ↦ fderiv ℝ u z I) Ω := h.clm_apply continuousOn_const
  exact continuousOn_const.mul (h1.add (continuousOn_const.mul hI))

theorem continuousOn_dz {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (dz u) Ω := by
  have h := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have h1 : ContinuousOn (fun z ↦ fderiv ℝ u z 1) Ω := h.clm_apply continuousOn_const
  have hI : ContinuousOn (fun z ↦ fderiv ℝ u z I) Ω := h.clm_apply continuousOn_const
  exact continuousOn_const.mul (h1.sub (continuousOn_const.mul hI))

theorem contDiff_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dbar f) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z 1) := h.clm_apply contDiff_const
  have hI : ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z I) := h.clm_apply contDiff_const
  exact contDiff_const.mul (h1.add (contDiff_const.mul hI))

theorem contDiff_dz {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (dz f) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z 1) := h.clm_apply contDiff_const
  have hI : ContDiff ℝ 1 (fun z ↦ fderiv ℝ f z I) := h.clm_apply contDiff_const
  exact contDiff_const.mul (h1.sub (contDiff_const.mul hI))

/-- `∂̄f` is compactly supported when `f` is. -/
theorem hasCompactSupport_dbar {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (dbar f) := by
  refine (hf.fderiv (𝕜 := ℝ)).mono ?_
  intro z hz
  rw [Function.mem_support] at hz ⊢
  contrapose hz
  simp [dbar, hz]

theorem hasCompactSupport_dz {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (dz f) := by
  refine (hf.fderiv (𝕜 := ℝ)).mono ?_
  intro z hz
  rw [Function.mem_support] at hz ⊢
  contrapose hz
  simp [dz, hz]

/-! ### Integration by parts -/

/-- A function continuous on an open set `Ω`, times a continuous function whose topological support
lies in `Ω`, is continuous on all of `ℂ`. -/
theorem continuous_mul_of_tsupport_subset {Ω : Set ℂ} (hΩ : IsOpen Ω) {h β : ℂ → ℂ}
    (hh : ContinuousOn h Ω) (hβ : Continuous β) (hs : tsupport β ⊆ Ω) :
    Continuous (fun x ↦ h x * β x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact (hh.continuousAt (hΩ.mem_nhds hx)).mul hβ.continuousAt
  · have hx' : x ∉ tsupport β := fun h' ↦ hx (hs h')
    rw [notMem_tsupport_iff_eventuallyEq] at hx'
    have : (fun _ ↦ (0 : ℂ)) =ᶠ[𝓝 x] fun x ↦ h x * β x := by
      filter_upwards [hx'] with y hy
      simp [hy]
    exact continuousAt_const.congr this

theorem integrable_mul_of_tsupport_subset {Ω : Set ℂ} (hΩ : IsOpen Ω) {h β : ℂ → ℂ}
    (hh : ContinuousOn h Ω) (hβ : Continuous β) (hc : HasCompactSupport β)
    (hs : tsupport β ⊆ Ω) : Integrable (fun x ↦ h x * β x) :=
  (continuous_mul_of_tsupport_subset hΩ hh hβ hs).integrable_of_hasCompactSupport
    (hc.mul_left (f := h))

/-- Integration by parts in a fixed real direction `v`. -/
theorem integral_mul_fderiv_eq_neg {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ω) (v : ℂ) :
    ∫ z, u z * fderiv ℝ α z v = -∫ z, fderiv ℝ u z v * α z := by
  have hdu : ContinuousOn (fun z ↦ fderiv ℝ u z v) Ω :=
    (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hdα : Continuous (fun z ↦ fderiv ℝ α z v) :=
    (hα.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact integrable_mul_of_tsupport_subset hΩ hdu hα.continuous hc hs
  · exact integrable_mul_of_tsupport_subset hΩ hu.continuousOn hdα (hc.fderiv_apply (𝕜 := ℝ) v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  · exact integrable_mul_of_tsupport_subset hΩ hu.continuousOn hα.continuous hc hs
  · intro x hx
    exact (hu.differentiableOn one_ne_zero x (hs hx)).differentiableAt (hΩ.mem_nhds (hs hx))
  · intro x _
    exact hα.differentiable one_ne_zero x

/-- Integration by parts for a combination `a ∂_x + b ∂_y`. -/
theorem integral_mul_comb_eq_neg {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ Ω) (a b : ℂ) :
    ∫ z, u z * (a * fderiv ℝ α z 1 + b * fderiv ℝ α z I) =
      -∫ z, (a * fderiv ℝ u z 1 + b * fderiv ℝ u z I) * α z := by
  have hdu : ∀ v, ContinuousOn (fun z ↦ fderiv ℝ u z v) Ω := fun v ↦
    (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hdα : ∀ v, Continuous (fun z ↦ fderiv ℝ α z v) := fun v ↦
    (hα.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i : ∀ v, Integrable (fun z ↦ u z * fderiv ℝ α z v) := fun v ↦
    integrable_mul_of_tsupport_subset hΩ hu.continuousOn (hdα v) (hc.fderiv_apply (𝕜 := ℝ) v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have j : ∀ v, Integrable (fun z ↦ fderiv ℝ u z v * α z) := fun v ↦
    integrable_mul_of_tsupport_subset hΩ (hdu v) hα.continuous hc hs
  calc ∫ z, u z * (a * fderiv ℝ α z 1 + b * fderiv ℝ α z I)
      = ∫ z, (a * (u z * fderiv ℝ α z 1) + b * (u z * fderiv ℝ α z I)) := by
        congr 1; ext z; ring
    _ = a * (∫ z, u z * fderiv ℝ α z 1) + b * (∫ z, u z * fderiv ℝ α z I) := by
        rw [integral_add ((i 1).const_mul a) ((i I).const_mul b), integral_const_mul,
          integral_const_mul]
    _ = -(a * (∫ z, fderiv ℝ u z 1 * α z) + b * (∫ z, fderiv ℝ u z I * α z)) := by
        rw [integral_mul_fderiv_eq_neg hΩ hu hα hc hs 1,
          integral_mul_fderiv_eq_neg hΩ hu hα hc hs I]
        ring
    _ = -∫ z, (a * fderiv ℝ u z 1 + b * fderiv ℝ u z I) * α z := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((j 1).const_mul a) ((j I).const_mul b)]
        congr 2; ext z; ring

theorem integral_mul_dbar' {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    ∫ z, u z * dbar α z = -∫ z, dbar u z * α z := by
  have h := integral_mul_comb_eq_neg hΩ hu hα hc hs (1 / 2) (1 / 2 * I)
  have e1 : (fun z ↦ u z * dbar α z) =
      fun z ↦ u z * ((1 / 2) * fderiv ℝ α z 1 + (1 / 2 * I) * fderiv ℝ α z I) := by
    ext z; simp only [dbar]; ring
  have e2 : (fun z ↦ dbar u z * α z) =
      fun z ↦ ((1 / 2) * fderiv ℝ u z 1 + (1 / 2 * I) * fderiv ℝ u z I) * α z := by
    ext z; simp only [dbar]; ring
  rw [e1, e2]
  exact h

theorem integral_mul_dz' {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    ∫ z, u z * dz α z = -∫ z, dz u z * α z := by
  have h := integral_mul_comb_eq_neg hΩ hu hα hc hs (1 / 2) (-(1 / 2) * I)
  have e1 : (fun z ↦ u z * dz α z) =
      fun z ↦ u z * ((1 / 2) * fderiv ℝ α z 1 + (-(1 / 2) * I) * fderiv ℝ α z I) := by
    ext z; simp only [dz]; ring
  have e2 : (fun z ↦ dz u z * α z) =
      fun z ↦ ((1 / 2) * fderiv ℝ u z 1 + (-(1 / 2) * I) * fderiv ℝ u z I) * α z := by
    ext z; simp only [dz]; ring
  rw [e1, e2]
  exact h

theorem integral_dbar_eq_zero {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    ∫ z, dbar A z = 0 := by
  have h := integral_mul_dbar' isOpen_univ (u := fun _ ↦ (1 : ℂ)) contDiffOn_const hA hc
    (subset_univ _)
  simpa [dbar] using h

theorem integral_dz_eq_zero {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) :
    ∫ z, dz A z = 0 := by
  have h := integral_mul_dz' isOpen_univ (u := fun _ ↦ (1 : ℂ)) contDiffOn_const hA hc
    (subset_univ _)
  simpa [dz] using h

theorem integral_mul_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {u α : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ Ω) :
    ∫ z, u z * dbar α z = -∫ z, dbar u z * α z :=
  integral_mul_dbar' hΩ hu hα hc hs

theorem isWeakDbarSol_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) : IsWeakDbarSol Ω u (dbar u) := by
  refine ⟨hu.continuousOn.locallyIntegrableOn hΩ.measurableSet,
    (continuousOn_dbar hΩ hu).locallyIntegrableOn hΩ.measurableSet, ?_⟩
  intro α hα hc hs
  exact integral_mul_dbar hΩ hu (hα.of_le (by exact_mod_cast le_top)) hc hs

/-! ### The key identity (W14) -/

theorem differentiableAt_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun w ↦ conj (f w)) z :=
  ((conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt).differentiableAt

/-- `∂/∂z` of `exp ∘ f`. -/
theorem dz_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w ↦ Complex.exp (f w)) z = Complex.exp (f z) * dz f z :=
  dz_cexp' hf

/-- The Wirtinger derivatives commute on `C²` functions. -/
theorem dz_dbar_comm {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dbar f) z = dbar (dz f) z := by
  rw [dz_dbar_eq_laplacian hf, dbar_dz_eq_laplacian hf]

end MOO
