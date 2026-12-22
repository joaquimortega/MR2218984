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

/-- The Laplacian as the sum of the second derivatives along the axes. -/
theorem laplacian_eq_add_of_hasDerivAt {f : ℂ → ℝ} {z : ℂ} {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffAt ℝ 2 f z)
    (h₁ : ∀ᶠ t in 𝓝 z.re, HasDerivAt (fun x : ℝ ↦ f (x + z.im * I)) (f₁ t) t)
    (h₁' : HasDerivAt f₁ a z.re)
    (h₂ : ∀ᶠ t in 𝓝 z.im, HasDerivAt (fun y : ℝ ↦ f (z.re + y * I)) (f₂ t) t)
    (h₂' : HasDerivAt f₂ b z.im) :
    Δ f z = a + b :=
  sorry

/-- The Laplacian of a finite sum. -/
theorem laplacian_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) :
    Δ (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, Δ (f i) z :=
  sorry

/-- `Δ log |z - a|² = 0` off `a`. -/
theorem laplacian_log_norm_sub_sq {a z : ℂ} (hz : z ≠ a) :
    Δ (fun w : ℂ ↦ Real.log (‖w - a‖ ^ 2)) z = 0 :=
  sorry

/-- `Δ log (1 + |z|²) = 4 / (1 + |z|²)²`. -/
theorem laplacian_log_one_add_norm_sq (z : ℂ) :
    Δ (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) z = 4 / (1 + ‖z‖ ^ 2) ^ 2 :=
  sorry

theorem contDiff_sqrt_one_add_im_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n fun w : ℂ ↦ √(1 + w.im ^ 2) :=
  sorry

/-- `Δ √(1 + y²) = (1 + y²)^{-3/2}`. -/
theorem laplacian_sqrt_one_add_im_sq (z : ℂ) :
    Δ (fun w : ℂ ↦ √(1 + w.im ^ 2)) z = 1 / √(1 + z.im ^ 2) ^ 3 :=
  sorry

end MOO
