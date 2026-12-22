/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# M09 — Computing Laplacians in the plane

Mathlib's Laplacian `Δ` of functions `ℂ → ℝ` in terms of the partial derivatives, and the explicit
Laplacians used for the weight.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter Laplacian
open scoped ENNReal Topology ComplexConjugate

namespace MOO

/-- The second derivative along a line, read off from the derivative of the first one. -/
private theorem hasDerivAt_line {f : ℂ → ℝ} {c v z : ℂ} {t₀ a : ℝ} {g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f z) (hz : c + t₀ * v = z)
    (h : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun x : ℝ ↦ f (c + x * v)) (g t) t)
    (h' : HasDerivAt g a t₀) :
    fderiv ℝ (fderiv ℝ f) z v v = a := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ c + (x : ℂ) * v) v t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    exact ((h1.mul_const v).const_add c).congr_deriv (one_mul v)
  have hcont : Tendsto (fun x : ℝ ↦ c + (x : ℂ) * v) (𝓝 t₀) (𝓝 z) := by
    rw [← hz]
    exact (hγ t₀).continuousAt
  have hev : g =ᶠ[𝓝 t₀] fun t : ℝ ↦ fderiv ℝ f (c + t * v) v := by
    filter_upwards [h, hcont.eventually (hf.eventually (by simp))] with t ht hft
    have hd : HasFDerivAt f (fderiv ℝ f (c + t * v)) (c + t * v) :=
      (hft.differentiableAt two_ne_zero).hasFDerivAt
    exact ht.unique (hd.comp_hasDerivAt t (hγ t))
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (c + t₀ * v) := by
    have h3 : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [hz]
    exact h3.hasFDerivAt
  have h4 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (c + t * v))
      (fderiv ℝ (fderiv ℝ f) z v) t₀ := h2.comp_hasDerivAt t₀ (hγ t₀)
  have h5 := h4.clm_apply (hasDerivAt_const t₀ v)
  rw [map_zero, add_zero] at h5
  exact (h5.congr_of_eventuallyEq hev).unique h'

/-- The Laplacian as the sum of the second derivatives along the axes. -/
theorem laplacian_eq_add_of_hasDerivAt {f : ℂ → ℝ} {z : ℂ} {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffAt ℝ 2 f z)
    (h₁ : ∀ᶠ t in 𝓝 z.re, HasDerivAt (fun x : ℝ ↦ f (x + z.im * I)) (f₁ t) t)
    (h₁' : HasDerivAt f₁ a z.re)
    (h₂ : ∀ᶠ t in 𝓝 z.im, HasDerivAt (fun y : ℝ ↦ f (z.re + y * I)) (f₂ t) t)
    (h₂' : HasDerivAt f₂ b z.im) :
    Δ f z = a + b := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  congr 1
  · refine hasDerivAt_line (c := z.im * I) (t₀ := z.re) hf (by simp [add_comm]) ?_ h₁'
    simpa only [mul_one, add_comm] using h₁
  · exact hasDerivAt_line (c := z.re) (t₀ := z.im) hf (re_add_im z) h₂ h₂'

/-- The Laplacian of a finite sum. -/
theorem laplacian_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) :
    Δ (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, Δ (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    rw [← ih hf.2]
    exact hf.1.laplacian_add (ContDiffAt.sum hf.2)

/-- `Δ log |z - a|² = 0` off `a`. -/
theorem laplacian_log_norm_sub_sq {a z : ℂ} (hz : z ≠ a) :
    Δ (fun w : ℂ ↦ Real.log (‖w - a‖ ^ 2)) z = 0 := by
  have h : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖w - a‖) z :=
    AnalyticAt.harmonicAt_log_norm (f := fun w ↦ w - a) (by fun_prop) (sub_ne_zero.2 hz)
  have h2 := (h.const_smul (c := (2 : ℝ))).2.self_of_nhds
  simpa [Real.log_pow, Pi.smul_def] using h2

/-- `Δ log (1 + |z|²) = 4 / (1 + |z|²)²`. -/
theorem laplacian_log_one_add_norm_sq (z : ℂ) :
    Δ (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) z = 4 / (1 + ‖z‖ ^ 2) ^ 2 := by
  have hsq : ∀ x y : ℝ, ‖(x : ℂ) + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
    rw [Complex.sq_norm, normSq_add_mul_I]
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    conv_lhs => rw [← re_add_im z]
    exact hsq _ _
  have key : ∀ c t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.log (1 + (x ^ 2 + c ^ 2)))
      (2 * t / (1 + (t ^ 2 + c ^ 2))) t := fun c t ↦ by
    have h := (((hasDerivAt_pow 2 t).add_const (c ^ 2)).const_add 1).log (by positivity)
    simpa using h
  have key' : ∀ c t : ℝ, HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + (x ^ 2 + c ^ 2)))
      ((2 * (1 + (t ^ 2 + c ^ 2)) - 2 * t * (2 * t)) / (1 + (t ^ 2 + c ^ 2)) ^ 2) t := fun c t ↦ by
    have h := ((hasDerivAt_id t).const_mul 2).div
      (((hasDerivAt_pow 2 t).add_const (c ^ 2)).const_add 1) (by positivity)
    simpa [Pi.div_def] using h
  have hf : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) z :=
    (contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt).log (by positivity)
  rw [laplacian_eq_add_of_hasDerivAt hf (f₁ := fun x ↦ 2 * x / (1 + (x ^ 2 + z.im ^ 2)))
    (f₂ := fun y ↦ 2 * y / (1 + (y ^ 2 + z.re ^ 2)))
    (.of_forall fun t ↦ by simpa only [hsq] using key z.im t) (key' _ _)
    (.of_forall fun t ↦ by simpa only [hsq, add_comm (z.re ^ 2)] using key z.re t) (key' _ _), hz]
  have h0 : (1 + (z.re ^ 2 + z.im ^ 2)) ≠ 0 := by positivity
  rw [add_comm (z.im ^ 2)]
  field_simp
  ring

theorem contDiff_sqrt_one_add_im_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n fun w : ℂ ↦ √(1 + w.im ^ 2) :=
  (contDiff_const.add (imCLM.contDiff.pow 2)).sqrt fun w ↦ by
    change 1 + w.im ^ 2 ≠ 0
    positivity

/-- `Δ √(1 + y²) = (1 + y²)^{-3/2}`. -/
theorem laplacian_sqrt_one_add_im_sq (z : ℂ) :
    Δ (fun w : ℂ ↦ √(1 + w.im ^ 2)) z = 1 / √(1 + z.im ^ 2) ^ 3 := by
  have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t ↦ by positivity
  have key : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 2)) (t / √(1 + t ^ 2)) t := fun t ↦ by
    have h := ((hasDerivAt_pow 2 t).const_add 1).sqrt (hpos t).ne'
    refine h.congr_deriv ?_
    have := Real.sqrt_pos.2 (hpos t)
    field_simp
    ring
  have key' : HasDerivAt (fun y : ℝ ↦ y / √(1 + y ^ 2)) (1 / √(1 + z.im ^ 2) ^ 3) z.im := by
    have hs := Real.sqrt_pos.2 (hpos z.im)
    refine ((hasDerivAt_id z.im).div (key z.im) hs.ne').congr_deriv ?_
    have h2 := Real.sq_sqrt (hpos z.im).le
    simp only [id_eq]
    field_simp
    linear_combination h2
  rw [laplacian_eq_add_of_hasDerivAt contDiff_sqrt_one_add_im_sq.contDiffAt (f₁ := fun _ ↦ 0)
      (a := 0) (.of_forall fun t ↦ by
      simpa using hasDerivAt_const t (√(1 + z.im ^ 2))) (hasDerivAt_const _ _)
    (.of_forall fun t ↦ by simpa using key t) key', zero_add]

/-- Gluing two differentiable functions of a real variable at a point `c` where their values and
their derivatives agree. -/
theorem hasDerivAt_ite_le {g h : ℝ → ℝ} {g' h' c s : ℝ} (hg : s ≤ c → HasDerivAt g g' s)
    (hh : c ≤ s → HasDerivAt h h' s) (h0 : g c = h c) (h1 : s = c → g' = h') :
    HasDerivAt (fun x ↦ if x ≤ c then g x else h x) (if s ≤ c then g' else h') s := by
  rcases lt_trichotomy s c with hs | hs | hs
  · rw [ite_eq_left hs.le]
    refine (hg hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with x hx
    exact ite_eq_left (le_of_lt hx)
  · subst hs
    rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (fun x ↦ if x ≤ s then g x else h x) g' (Iic s) s :=
      (hg le_rfl).hasDerivWithinAt.congr (fun x hx ↦ ite_eq_left hx) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (fun x ↦ if x ≤ s then g x else h x) g' (Ici s) s := by
      rw [h1 rfl]
      refine (hh le_rfl).hasDerivWithinAt.congr (fun x hx ↦ ?_) (by simp [h0])
      rcases (mem_Ici.1 hx).eq_or_lt with rfl | hlt
      · simp [h0]
      · exact ite_eq_right (not_le.2 hlt)
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [ite_eq_right (not_le.2 hs)]
    refine (hh hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact ite_eq_right (not_le.2 hx)

end MOO
