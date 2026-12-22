/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Weight
public import BeurlingInterpolation.Laplacian

/-!
# M10 — The regularized weight: Lemma 8

The paper builds a subharmonic weight equivalent to `p` with a partition of the line into intervals
of length `ω(x_n)` and a convolution at the scale `10 ω(x_n)`. We use an explicit function instead:
`Q (x + i y) = R x θ (y / R x)`, where `R` is a `C²` function comparable to `1 + ω |x|` with
`R R'' ≥ -2`, and `θ` is an even convex `C²` function with `θ u = |u|` for `|u| ≥ 1`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Laplacian
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ}

/-- A smooth radius `R x`, comparable to `1 + ω |x|`, as large as wanted, with `R R'' ≥ -2`. -/
theorem IsBeurlingWeight.exists_radius (hω : IsBeurlingWeight ω) {A : ℝ} (hA : 1 ≤ A) :
    ∃ R : ℝ → ℝ, ContDiff ℝ 2 R ∧ (∀ x, A * (1 + ω |x|) ≤ R x) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x, R x ≤ C * (1 + ω |x|)) ∧ ∀ x, -2 ≤ R x * deriv (deriv R) x :=
  sorry

/-- The profile `θ u = (3 + 6 u² - u⁴) / 8` for `|u| ≤ 1`, `θ u = |u|` for `|u| ≥ 1`. -/
def profile (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (3 + 6 * u ^ 2 - u ^ 4) / 8 else |u|

theorem abs_le_profile (u : ℝ) : |u| ≤ profile u :=
  sorry

theorem profile_le (u : ℝ) : profile u ≤ |u| + 3 / 8 :=
  sorry

theorem three_eighths_le_profile (u : ℝ) : 3 / 8 ≤ profile u :=
  sorry

theorem contDiff_profile : ContDiff ℝ 2 profile :=
  sorry

/-- For a positive `C²` function `R` with `R R'' ≥ -2`, the function `R x θ (y / R x)` is
subharmonic, and its Laplacian is at least `(3 / (4 R)) (1 - y² / R²)₊`. -/
theorem le_laplacian_mul_profile {R : ℝ → ℝ} (hR : ContDiff ℝ 2 R) (hpos : ∀ x, 0 < R x)
    (h : ∀ x, -2 ≤ R x * deriv (deriv R) x) (z : ℂ) :
    3 / (4 * R z.re) * max (1 - (z.im / R z.re) ^ 2) 0 ≤
      Δ (fun w : ℂ ↦ R w.re * profile (w.im / R w.re)) z :=
  sorry

/-- The regularized weight `Q`: a `C²` subharmonic function comparable to `q = max 1 p`, with
`Δ Q ≥ c / q` in the region `|Im z| ≤ A (1 + ω |Re z|)`. -/
theorem IsBeurlingWeight.exists_regularization (hω : IsBeurlingWeight ω) (A : ℝ) :
    ∃ (Q : ℂ → ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ContDiff ℝ 2 Q ∧ (∀ z, 0 ≤ Δ Q z) ∧
      (∀ z, c * bigWeight ω z ≤ Q z) ∧ (∀ z, Q z ≤ C * bigWeight ω z) ∧
      ∀ z, |z.im| ≤ A * (1 + ω |z.re|) → c / bigWeight ω z ≤ Δ Q z :=
  sorry

/-- **Lemma 8**, p. 3465, corrected: there is a `C²` subharmonic function `P` with
`P ≃ 1 + p` and `1 / P ≲ Δ P` in the region `|Im z| ≤ c ω |z|` (`c = 2` in the paper). The paper
prints `P ≃ p`; the function built there does not satisfy this near the origin, where `p` vanishes,
and for some `ω` no function does. -/
theorem lemma8 (hω : IsBeurlingWeight ω) (c : ℝ) :
    ∃ (P : ℂ → ℝ) (C κ : ℝ), 0 < C ∧ 0 < κ ∧ ContDiff ℝ 2 P ∧ (∀ z, 0 ≤ Δ P z) ∧
      (∀ z, C⁻¹ * (1 + weight ω z) ≤ P z ∧ P z ≤ C * (1 + weight ω z)) ∧
      ∀ z, |z.im| ≤ c * ω ‖z‖ → κ / P z ≤ Δ P z :=
  sorry

end MOO
