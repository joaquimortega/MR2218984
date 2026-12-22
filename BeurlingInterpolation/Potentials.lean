/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Laplacian

/-!
# M11 — The singular potentials

* `discPot a ρ`, for the points with `|Im λ| ≤ ω |λ|`: `log (|z - a|² / ρ²)` corrected to be zero
  off `D(a, ρ)`. It replaces the difference between `log |z - λ|²` and its mean of p. 3467.
* `linePot a`, for the points with `|Im λ| > ω |λ|`: a smooth version of the Green function
  `log |(z - λ) / (z - λ̄)|²`, extended to the whole plane. The negative part of its Laplacian is
  concentrated near the real axis, and it is controlled by the Poisson kernel at `λ`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Laplacian
open scoped ENNReal Topology ComplexConjugate

namespace MOO

/-- With `s = |z - a|² / ρ²`: `log s - (s - 1) + (s - 1)² / 2` if `s < 1`, and `0` otherwise. -/
def discPot (a : ℂ) (ρ : ℝ) (z : ℂ) : ℝ :=
  if ‖z - a‖ < ρ then Real.log (‖z - a‖ ^ 2 / ρ ^ 2) - (‖z - a‖ ^ 2 / ρ ^ 2 - 1) +
    (‖z - a‖ ^ 2 / ρ ^ 2 - 1) ^ 2 / 2 else 0

section discPot

variable {a z : ℂ} {ρ : ℝ}

theorem contDiffOn_discPot (hρ : 0 < ρ) : ContDiffOn ℝ 2 (discPot a ρ) {a}ᶜ :=
  sorry

theorem laplacian_discPot (hρ : 0 < ρ) (hz : z ≠ a) :
    Δ (discPot a ρ) z = -(8 / ρ ^ 2) * max (1 - ‖z - a‖ ^ 2 / ρ ^ 2) 0 :=
  sorry

theorem discPot_nonpos (hρ : 0 < ρ) (hz : z ≠ a) : discPot a ρ z ≤ 0 :=
  sorry

theorem discPot_eq_zero (h : ρ ≤ ‖z - a‖) : discPot a ρ z = 0 :=
  sorry

theorem neg_discPot_le (hz : z ≠ a) (h : ‖z - a‖ < ρ) :
    -discPot a ρ z ≤ 2 * Real.log (ρ / ‖z - a‖) :=
  sorry

/-- The behaviour of `discPot` at its pole. -/
theorem discPot_le_log (hz : z ≠ a) (h : ‖z - a‖ < ρ) :
    discPot a ρ z ≤ Real.log (‖z - a‖ ^ 2) - Real.log (ρ ^ 2) + 3 / 2 :=
  sorry

end discPot

/-- The denominator of `linePot`: `(x - Re a)² + (√(1 + y²) + |Im a|)² - 1`, which is equal to
`|z - a|² + 2 (Im a) y + 2 |Im a| √(1 + y²)`. -/
def lineDen (a z : ℂ) : ℝ :=
  (z.re - a.re) ^ 2 + (√(1 + z.im ^ 2) + |a.im|) ^ 2 - 1

/-- The smooth Green function `log |z - a|² - log (lineDen a z)`. -/
def linePot (a z : ℂ) : ℝ :=
  Real.log (‖z - a‖ ^ 2) - Real.log (lineDen a z)

section linePot

variable {a z : ℂ}

theorem lineDen_eq (a z : ℂ) :
    lineDen a z = ‖z - a‖ ^ 2 + 2 * a.im * z.im + 2 * |a.im| * √(1 + z.im ^ 2) :=
  sorry

/-- `|z - ā|² ≤ lineDen a z` and `|z - a|² ≤ lineDen a z`: the denominator is at least
`(x - Re a)² + (|y| + |Im a|)²`. -/
theorem le_lineDen (a z : ℂ) : (z.re - a.re) ^ 2 + (|z.im| + |a.im|) ^ 2 ≤ lineDen a z :=
  sorry

theorem lineDen_pos (ha : a.im ≠ 0) (z : ℂ) : 0 < lineDen a z :=
  sorry

theorem contDiffOn_linePot (ha : a.im ≠ 0) : ContDiffOn ℝ 2 (linePot a) {a}ᶜ :=
  sorry

theorem laplacian_linePot (ha : a.im ≠ 0) (hz : z ≠ a) :
    Δ (linePot a) z = -(2 * |a.im| / (√(1 + z.im ^ 2) ^ 3 * lineDen a z) +
      8 * |a.im| / (√(1 + z.im ^ 2) * lineDen a z ^ 2) +
      4 * |a.im| ^ 2 / (√(1 + z.im ^ 2) ^ 2 * lineDen a z ^ 2)) :=
  sorry

/-- The Laplacian of `linePot a` is controlled by the Poisson kernel at `a`. -/
theorem neg_laplacian_linePot_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (ha : η ≤ |a.im|)
    (hz : z ≠ a) :
    -Δ (linePot a) z ≤
      14 / η ^ 2 * (|a.im| / ‖(z.re : ℂ) - a‖ ^ 2) * (1 / √(1 + z.im ^ 2) ^ 3) :=
  sorry

theorem linePot_nonpos (ha : a.im ≠ 0) (hz : z ≠ a) : linePot a z ≤ 0 :=
  sorry

theorem neg_linePot_le (ha : a.im ≠ 0) (hz : z ≠ a) :
    -linePot a z ≤ Real.log (1 + 4 * |a.im| * √(1 + z.im ^ 2) / ‖z - a‖ ^ 2) :=
  sorry

/-- The behaviour of `linePot` at its pole. -/
theorem linePot_le_log (ha : a.im ≠ 0) (hz : z ≠ a) :
    linePot a z ≤ Real.log (‖z - a‖ ^ 2) - Real.log (a.im ^ 2) :=
  sorry

end linePot

end MOO
