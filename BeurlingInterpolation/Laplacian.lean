/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# M09 — Computing Laplacians in the plane

Mathlib's Laplacian `Δ` of functions `ℂ → ℝ` in terms of the partial derivatives, and the explicit
Laplacians used for the weight. At the end there are three lemmas on functions of a real variable
that are needed to differentiate the profiles of the weight twice.

## Implementation notes

The radial functions are treated with `ContDiffAt.laplacian_comp_norm_sq` of Tau Ceti, the others
with `laplacian_eq_add_of_hasDerivAt`, where the partial derivatives are given as `HasDerivAt`
statements along the horizontal and the vertical line through the point.
-/

public noncomputable section

open Complex Set Filter Laplacian
open scoped Topology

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
  have h0 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hF : ContDiffAt ℝ 2 (fun s : ℝ ↦ Real.log (1 + s)) (‖z‖ ^ 2) :=
    (contDiffAt_const.add contDiffAt_id).log h0.ne'
  have h1 : (deriv fun s : ℝ ↦ Real.log (1 + s)) = fun s ↦ (1 + s)⁻¹ := by
    funext s
    rw [deriv_comp_const_add, Real.deriv_log]
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1 / (1 + ‖z‖ ^ 2) ^ 2) (‖z‖ ^ 2) :=
    ((hasDerivAt_id _).const_add 1).inv h0.ne'
  rw [hF.laplacian_comp_norm_sq, h1, h2.deriv, finrank_real_complex]
  field_simp
  ring

/-- The function `√(1 + y²)` of `z = x + i y` is smooth. -/
theorem contDiff_sqrt_one_add_im_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n fun w : ℂ ↦ √(1 + w.im ^ 2) :=
  (contDiff_const.add (imCLM.contDiff.pow 2)).sqrt fun w ↦ by
    change 1 + w.im ^ 2 ≠ 0
    positivity

/-- The derivative of `x ↦ √(c + x²)`. -/
theorem hasDerivAt_sqrt_const_add_sq {c x : ℝ} (h : 0 < c + x ^ 2) :
    HasDerivAt (fun x : ℝ ↦ √(c + x ^ 2)) (x / √(c + x ^ 2)) x := by
  refine (((hasDerivAt_pow 2 x).const_add c).sqrt h.ne').congr_deriv ?_
  have := Real.sqrt_pos.2 h
  field_simp
  ring

/-- The second derivative of `x ↦ √(c + x²)`. -/
theorem hasDerivAt_div_sqrt_const_add_sq {c x : ℝ} (h : 0 < c + x ^ 2) :
    HasDerivAt (fun x : ℝ ↦ x / √(c + x ^ 2)) (c / √(c + x ^ 2) ^ 3) x := by
  have hs := Real.sqrt_pos.2 h
  refine ((hasDerivAt_id x).div (hasDerivAt_sqrt_const_add_sq h) hs.ne').congr_deriv ?_
  have h2 := Real.sq_sqrt h.le
  simp only [id_eq]
  field_simp
  linear_combination h2

/-- `Δ √(1 + y²) = (1 + y²)^{-3/2}`. -/
theorem laplacian_sqrt_one_add_im_sq (z : ℂ) :
    Δ (fun w : ℂ ↦ √(1 + w.im ^ 2)) z = 1 / √(1 + z.im ^ 2) ^ 3 := by
  have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t ↦ by positivity
  rw [laplacian_eq_add_of_hasDerivAt contDiff_sqrt_one_add_im_sq.contDiffAt (f₁ := fun _ ↦ 0)
      (a := 0) (.of_forall fun t ↦ by
      simpa using hasDerivAt_const t (√(1 + z.im ^ 2))) (hasDerivAt_const _ _)
    (.of_forall fun t ↦ by simpa using hasDerivAt_sqrt_const_add_sq (hpos t))
    (hasDerivAt_div_sqrt_const_add_sq (hpos z.im)), zero_add]

/-- A function on an open subset of `ℝ` with a continuous second derivative is of class `C²`. -/
theorem contDiffOn_two_of_hasDerivAt {f f' f'' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hc : ContinuousOn f'' s) : ContDiffOn ℝ 2 f s := by
  have h1 : ContDiffOn ℝ 1 f' s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun x hx ↦ (hf' x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (hc.congr fun x hx ↦ (hf' x hx).deriv)⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, by simp,
    h1.congr fun x hx ↦ (hf x hx).deriv⟩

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
