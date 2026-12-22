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

## Implementation notes

`discPot` is the composition of a `C²` profile on `(0, ∞)` with `|z - a|² / ρ²`; its first two
derivatives are written with `min s 1`, which makes their continuity at `s = 1` evident.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Laplacian
open scoped ENNReal Topology ComplexConjugate

namespace MOO

/-- With `s = |z - a|² / ρ²`: `log s - (s - 1) + (s - 1)² / 2` if `s < 1`, and `0` otherwise. -/
def discPot (a : ℂ) (ρ : ℝ) (z : ℂ) : ℝ :=
  if ‖z - a‖ < ρ then Real.log (‖z - a‖ ^ 2 / ρ ^ 2) - (‖z - a‖ ^ 2 / ρ ^ 2 - 1) +
    (‖z - a‖ ^ 2 / ρ ^ 2 - 1) ^ 2 / 2 else 0

/-- The profile of `discPot`, as a function of `s = |z - a|² / ρ²`. -/
private noncomputable def discProfile (s : ℝ) : ℝ :=
  if s ≤ 1 then Real.log s - (s - 1) + (s - 1) ^ 2 / 2 else 0

private theorem hasDerivAt_discProfile {s : ℝ} (hs : 0 < s) :
    HasDerivAt discProfile ((1 - min s 1) ^ 2 / min s 1) s := by
  have h : HasDerivAt discProfile (if s ≤ 1 then s⁻¹ - 1 + (s - 1) else 0) s := by
    refine hasDerivAt_ite_le (g := fun x ↦ Real.log x - (x - 1) + (x - 1) ^ 2 / 2)
      (h := fun _ ↦ 0) (fun _ ↦ ?_) (fun _ ↦ hasDerivAt_const s 0) (by simp) fun h ↦ by simp [h]
    have h1 := (hasDerivAt_id s).sub_const 1
    refine (((Real.hasDerivAt_log hs.ne').sub h1).add ((h1.pow 2).div_const 2)).congr_deriv ?_
    simp
  refine h.congr_deriv ?_
  split_ifs with h1
  · rw [min_eq_left h1]
    field_simp
    ring
  · simp [min_eq_right (le_of_not_ge h1)]

private theorem hasDerivAt_discProfile' {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ (1 - min x 1) ^ 2 / min x 1) (1 - 1 / min s 1 ^ 2) s := by
  have h : HasDerivAt (fun x : ℝ ↦ if x ≤ 1 then (1 - x) ^ 2 / x else 0)
      (if s ≤ 1 then 1 - 1 / s ^ 2 else 0) s := by
    refine hasDerivAt_ite_le (g := fun x : ℝ ↦ (1 - x) ^ 2 / x) (h := fun _ ↦ 0)
      (fun _ ↦ ?_) (fun _ ↦ hasDerivAt_const s 0) (by simp) fun h ↦ by simp [h]
    refine ((((hasDerivAt_id s).const_sub 1).pow 2).div (hasDerivAt_id s) hs.ne').congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]
    field_simp
    ring
  have e : (fun x : ℝ ↦ (1 - min x 1) ^ 2 / min x 1) =
      fun x : ℝ ↦ if x ≤ 1 then (1 - x) ^ 2 / x else 0 := by
    funext x
    split_ifs with h1
    · rw [min_eq_left h1]
    · simp [min_eq_right (le_of_not_ge h1)]
  rw [e]
  refine h.congr_deriv ?_
  split_ifs with h1
  · rw [min_eq_left h1]
  · simp [min_eq_right (le_of_not_ge h1)]

private theorem contDiffOn_discProfile : ContDiffOn ℝ 2 discProfile (Ioi 0) := by
  have hmin : ∀ x ∈ Ioi (0 : ℝ), min x 1 ≠ 0 := fun x hx ↦ (lt_min hx one_pos).ne'
  have h1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ (1 - min x 1) ^ 2 / min x 1) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (hasDerivAt_discProfile' hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.2 ?_⟩
    refine ContinuousOn.congr (f := fun x : ℝ ↦ 1 - 1 / min x 1 ^ 2) ?_
      fun x hx ↦ (hasDerivAt_discProfile' hx).deriv
    exact continuousOn_const.sub (continuousOn_const.div
      ((continuous_id.min continuous_const).pow 2).continuousOn fun x hx ↦
        pow_ne_zero 2 (hmin x hx))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun x hx ↦ (hasDerivAt_discProfile hx).differentiableAt.differentiableWithinAt,
    by simp, h1.congr fun x hx ↦ (hasDerivAt_discProfile hx).deriv⟩

private theorem discProfile_nonpos {s : ℝ} (hs : 0 < s) : discProfile s ≤ 0 := by
  rcases le_or_gt s 1 with h1 | h1
  · have hmono : MonotoneOn discProfile (Ioi 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
        (contDiffOn_discProfile.continuousOn)
        (f' := fun x ↦ (1 - min x 1) ^ 2 / min x 1) (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Ioi] at hx
        exact (hasDerivAt_discProfile hx).hasDerivWithinAt
      · rw [interior_Ioi] at hx
        exact div_nonneg (sq_nonneg _) (lt_min hx one_pos).le
    have h0 : discProfile 1 = 0 := by simp [discProfile]
    exact h0 ▸ hmono hs (mem_Ioi.2 one_pos) h1
  · exact (ite_eq_right (not_le.2 h1)).le

private theorem discPot_eq {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    discPot a ρ = fun z ↦ discProfile (‖z - a‖ ^ 2 / ρ ^ 2) := by
  funext z
  have hiff : ‖z - a‖ ^ 2 / ρ ^ 2 < 1 ↔ ‖z - a‖ < ρ := by
    rw [div_lt_one (pow_pos hρ 2), pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero]
  unfold discPot discProfile
  by_cases h : ‖z - a‖ < ρ
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h).le]
  · rw [ite_eq_right h]
    split_ifs with h1
    · have : ‖z - a‖ ^ 2 / ρ ^ 2 = 1 := le_antisymm h1 (not_lt.1 (mt hiff.1 h))
      simp [this]
    · rfl

private theorem contDiff_normSq_div (a : ℂ) (ρ : ℝ) :
    ContDiff ℝ 2 fun z : ℂ ↦ ‖z - a‖ ^ 2 / ρ ^ 2 :=
  ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _

private theorem normSq_sub_pos {a z : ℂ} (hz : z ≠ a) : 0 < ‖z - a‖ ^ 2 :=
  pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hz)) 2

private theorem normSq_sub_eq (a : ℂ) (x y : ℝ) :
    ‖(x : ℂ) + y * I - a‖ ^ 2 = (x - a.re) ^ 2 + (y - a.im) ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp [sq]

section discPot

variable {a z : ℂ} {ρ : ℝ}

theorem contDiffOn_discPot (hρ : 0 < ρ) : ContDiffOn ℝ 2 (discPot a ρ) {a}ᶜ := by
  rw [discPot_eq hρ]
  exact contDiffOn_discProfile.comp (contDiff_normSq_div a ρ).contDiffOn fun z hz ↦
    div_pos (normSq_sub_pos hz) (pow_pos hρ 2)

theorem laplacian_discPot (hρ : 0 < ρ) (hz : z ≠ a) :
    Δ (discPot a ρ) z = -(8 / ρ ^ 2) * max (1 - ‖z - a‖ ^ 2 / ρ ^ 2) 0 := by
  have hf : ContDiffAt ℝ 2 (discPot a ρ) z :=
    (contDiffOn_discPot hρ).contDiffAt (isOpen_compl_singleton.mem_nhds hz)
  rw [discPot_eq hρ] at hf ⊢
  have hρ2 := pow_pos hρ 2
  set S : ℝ → ℝ → ℝ := fun x y ↦ ((x - a.re) ^ 2 + (y - a.im) ^ 2) / ρ ^ 2 with hS
  have hSz : ‖z - a‖ ^ 2 / ρ ^ 2 = S z.re z.im := by
    conv_lhs => rw [← re_add_im z, normSq_sub_eq]
  have hSpos : 0 < S z.re z.im := hSz ▸ div_pos (normSq_sub_pos hz) hρ2
  have hsq : ∀ c t : ℝ, HasDerivAt (fun x : ℝ ↦ (x - c) ^ 2) (2 * (t - c)) t := fun c t ↦ by
    simpa using ((hasDerivAt_id t).sub_const c).fun_pow 2
  have hx : ∀ t, HasDerivAt (fun x ↦ S x z.im) (2 * (t - a.re) / ρ ^ 2) t := fun t ↦
    ((hsq _ t).add_const _).div_const _
  have hy : ∀ t, HasDerivAt (fun y ↦ S z.re y) (2 * (t - a.im) / ρ ^ 2) t := fun t ↦
    ((hsq _ t).const_add _).div_const _
  have hlin : ∀ c t : ℝ, HasDerivAt (fun x : ℝ ↦ 2 * (x - c) / ρ ^ 2) (2 / ρ ^ 2) t :=
    fun c t ↦ by simpa using (((hasDerivAt_id t).sub_const c).const_mul 2).div_const (ρ ^ 2)
  have main : ∀ (g : ℝ → ℝ) (c t₀ : ℝ), 0 < g t₀ →
      (∀ t, HasDerivAt g (2 * (t - c) / ρ ^ 2) t) →
      (∀ᶠ t in 𝓝 t₀, HasDerivAt (fun x ↦ discProfile (g x))
        ((1 - min (g t) 1) ^ 2 / min (g t) 1 * (2 * (t - c) / ρ ^ 2)) t) ∧
      HasDerivAt (fun t ↦ (1 - min (g t) 1) ^ 2 / min (g t) 1 * (2 * (t - c) / ρ ^ 2))
        ((1 - 1 / min (g t₀) 1 ^ 2) * (2 * (t₀ - c) / ρ ^ 2) * (2 * (t₀ - c) / ρ ^ 2)
          + (1 - min (g t₀) 1) ^ 2 / min (g t₀) 1 * (2 / ρ ^ 2)) t₀ := by
    intro g c t₀ h0 hg
    constructor
    · filter_upwards [(hg t₀).continuousAt.eventually (Ioi_mem_nhds h0)] with t ht
      exact (hasDerivAt_discProfile ht).comp t (hg t)
    · exact ((hasDerivAt_discProfile' h0).comp t₀ (hg t₀)).mul (hlin c t₀)
  have mx := main (fun x ↦ S x z.im) a.re z.re hSpos hx
  have my := main (fun y ↦ S z.re y) a.im z.im hSpos hy
  have ex : (fun x : ℝ ↦ discProfile (‖(x : ℂ) + z.im * I - a‖ ^ 2 / ρ ^ 2)) =
      fun x ↦ discProfile (S x z.im) := by simp only [normSq_sub_eq, hS]
  have ey : (fun y : ℝ ↦ discProfile (‖(z.re : ℂ) + y * I - a‖ ^ 2 / ρ ^ 2)) =
      fun y ↦ discProfile (S z.re y) := by simp only [normSq_sub_eq, hS]
  rw [laplacian_eq_add_of_hasDerivAt hf (ex ▸ mx.1) mx.2 (ey ▸ my.1) my.2, hSz]
  have key : (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 = ρ ^ 2 * S z.re z.im := by
    rw [hS]; field_simp
  rcases le_or_gt (S z.re z.im) 1 with h1 | h1
  · rw [min_eq_left h1, max_eq_left (sub_nonneg.2 h1)]
    set s := S z.re z.im
    have hs0 : s ≠ 0 := hSpos.ne'
    have e : ∀ X Y : ℝ, (1 - 1 / s ^ 2) * (2 * X / ρ ^ 2) * (2 * X / ρ ^ 2)
        + (1 - s) ^ 2 / s * (2 / ρ ^ 2)
        + ((1 - 1 / s ^ 2) * (2 * Y / ρ ^ 2) * (2 * Y / ρ ^ 2) + (1 - s) ^ 2 / s * (2 / ρ ^ 2))
        = 4 * (1 - 1 / s ^ 2) * (X ^ 2 + Y ^ 2) / ρ ^ 4 + 4 * ((1 - s) ^ 2 / s) / ρ ^ 2 :=
      fun X Y ↦ by ring
    rw [e, key]
    field_simp
    ring
  · rw [min_eq_right h1.le, max_eq_right (sub_nonpos.2 h1.le)]
    ring

theorem discPot_nonpos (ρ : ℝ) (hz : z ≠ a) : discPot a ρ z ≤ 0 := by
  rcases lt_or_ge 0 ρ with hρ | hρ
  · rw [discPot_eq hρ]
    exact discProfile_nonpos (div_pos (normSq_sub_pos hz) (pow_pos hρ 2))
  · exact (ite_eq_right (not_lt.2 (hρ.trans (norm_nonneg _)))).le

theorem discPot_eq_zero (h : ρ ≤ ‖z - a‖) : discPot a ρ z = 0 :=
  ite_eq_right (not_lt.2 h)

theorem neg_discPot_le (h : ‖z - a‖ < ρ) :
    -discPot a ρ z ≤ 2 * Real.log (ρ / ‖z - a‖) := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt h
  rcases eq_or_ne z a with rfl | hz
  · simp [discPot, hρ]
    norm_num
  have hn := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have h1 : ‖z - a‖ ^ 2 / ρ ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hρ 2)]
    exact pow_le_pow_left₀ hn.le h.le 2
  have h2 : Real.log (‖z - a‖ ^ 2 / ρ ^ 2) = -(2 * Real.log (ρ / ‖z - a‖)) := by
    rw [← div_pow, Real.log_pow, Real.log_div hn.ne' hρ.ne', Real.log_div hρ.ne' hn.ne']
    push_cast
    ring
  rw [discPot, ite_eq_left h, ← neg_neg (2 * Real.log _), ← h2]
  nlinarith [sq_nonneg (‖z - a‖ ^ 2 / ρ ^ 2 - 1)]

/-- The behaviour of `discPot` at its pole. -/
theorem discPot_le_log (hz : z ≠ a) (h : ‖z - a‖ < ρ) :
    discPot a ρ z ≤ Real.log (‖z - a‖ ^ 2) - Real.log (ρ ^ 2) + 3 / 2 := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt h
  have h1 : ‖z - a‖ ^ 2 / ρ ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hρ 2)]
    exact pow_le_pow_left₀ (norm_nonneg _) h.le 2
  have h0 : 0 ≤ ‖z - a‖ ^ 2 / ρ ^ 2 := by positivity
  rw [discPot, ite_eq_left h, ← Real.log_div (normSq_sub_pos hz).ne' (pow_pos hρ 2).ne']
  nlinarith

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
    lineDen a z = ‖z - a‖ ^ 2 + 2 * a.im * z.im + 2 * |a.im| * √(1 + z.im ^ 2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + z.im ^ 2 by positivity)
  rw [lineDen, Complex.sq_norm, normSq_apply, sub_re, sub_im]
  linear_combination hs + sq_abs a.im

private theorem abs_le_sqrt_one_add_sq (y : ℝ) : |y| ≤ √(1 + y ^ 2) :=
  Real.abs_le_sqrt (by linarith)

theorem norm_sub_sq_le_lineDen (a z : ℂ) : ‖z - a‖ ^ 2 ≤ lineDen a z := by
  have h1 : -(a.im * z.im) ≤ |a.im| * √(1 + z.im ^ 2) :=
    (neg_le_abs _).trans <| (abs_mul _ _).le.trans <|
      mul_le_mul_of_nonneg_left (abs_le_sqrt_one_add_sq _) (abs_nonneg _)
  rw [lineDen_eq]
  linarith

/-- The denominator is at least `(x - Re a)² + (|y| + |Im a|)²`; in particular it is at least
`|z - ā|²`. -/
theorem le_lineDen (a z : ℂ) : (z.re - a.re) ^ 2 + (|z.im| + |a.im|) ^ 2 ≤ lineDen a z := by
  have h1 : |a.im| * |z.im| ≤ |a.im| * √(1 + z.im ^ 2) :=
    mul_le_mul_of_nonneg_left (abs_le_sqrt_one_add_sq _) (abs_nonneg _)
  have hs := Real.sq_sqrt (show 0 ≤ 1 + z.im ^ 2 by positivity)
  rw [lineDen]
  nlinarith [sq_abs z.im]

theorem lineDen_pos (ha : a.im ≠ 0) (z : ℂ) : 0 < lineDen a z := by
  refine lt_of_lt_of_le ?_ (le_lineDen a z)
  have : 0 < |z.im| + |a.im| := by
    have := abs_pos.2 ha
    positivity
  positivity

private theorem lineDen_pos_of_ne (hz : z ≠ a) : 0 < lineDen a z :=
  (normSq_sub_pos hz).trans_le (norm_sub_sq_le_lineDen a z)

private theorem contDiff_lineDen (a : ℂ) : ContDiff ℝ 2 (lineDen a) :=
  (((reCLM.contDiff.sub contDiff_const).pow 2).add
    ((contDiff_sqrt_one_add_im_sq.add contDiff_const).pow 2)).sub contDiff_const

private theorem contDiffAt_log_normSq_sub (hz : z ≠ a) :
    ContDiffAt ℝ 2 (fun w ↦ Real.log (‖w - a‖ ^ 2)) z :=
  ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).log (normSq_sub_pos hz).ne'

theorem contDiffOn_linePot (a : ℂ) : ContDiffOn ℝ 2 (linePot a) {a}ᶜ := fun _ hz ↦
  ((contDiffAt_log_normSq_sub hz).sub
    ((contDiff_lineDen a).contDiffAt.log (lineDen_pos_of_ne hz).ne')).contDiffWithinAt

private theorem laplacian_log_lineDen (hz : z ≠ a) :
    Δ (fun w ↦ Real.log (lineDen a w)) z =
      2 * |a.im| / (√(1 + z.im ^ 2) ^ 3 * lineDen a z) +
      8 * |a.im| / (√(1 + z.im ^ 2) * lineDen a z ^ 2) +
      4 * |a.im| ^ 2 / (√(1 + z.im ^ 2) ^ 2 * lineDen a z ^ 2) := by
  have hD := lineDen_pos_of_ne hz
  have hf : ContDiffAt ℝ 2 (fun w ↦ Real.log (lineDen a w)) z :=
    (contDiff_lineDen a).contDiffAt.log hD.ne'
  set η := |a.im| with hη
  set S : ℝ → ℝ → ℝ := fun x y ↦ (x - a.re) ^ 2 + (√(1 + y ^ 2) + η) ^ 2 - 1 with hS
  have hSz : lineDen a z = S z.re z.im := rfl
  have hSpos : 0 < S z.re z.im := hSz ▸ hD
  have hs : ∀ t : ℝ, 0 < √(1 + t ^ 2) := fun t ↦ Real.sqrt_pos.2 (by positivity)
  have hsqrt : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 2)) (t / √(1 + t ^ 2)) t := fun t ↦ by
    have h := ((hasDerivAt_pow 2 t).const_add 1).sqrt (show 1 + t ^ 2 ≠ 0 by positivity)
    refine h.congr_deriv ?_
    have := hs t
    field_simp
    ring
  have hx : ∀ t, HasDerivAt (fun x ↦ S x z.im) (2 * (t - a.re)) t := fun t ↦ by
    have h := (((hasDerivAt_id t).sub_const a.re).fun_pow 2).add_const
      ((√(1 + z.im ^ 2) + η) ^ 2)
    exact (h.sub_const 1).congr_deriv (by simp)
  have hy : ∀ t, HasDerivAt (fun y ↦ S z.re y)
      (2 * (√(1 + t ^ 2) + η) * (t / √(1 + t ^ 2))) t := fun t ↦ by
    have h := (((hsqrt t).add_const η).fun_pow 2).const_add ((z.re - a.re) ^ 2)
    exact (h.sub_const 1).congr_deriv (by ring)
  have hxx : HasDerivAt (fun x ↦ 2 * (x - a.re)) 2 z.re := by
    simpa using ((hasDerivAt_id z.re).sub_const a.re).const_mul 2
  have hyy : HasDerivAt (fun y ↦ 2 * (√(1 + y ^ 2) + η) * (y / √(1 + y ^ 2)))
      (2 + 2 * η / √(1 + z.im ^ 2) ^ 3) z.im := by
    have h0 := (hs z.im).ne'
    have h := (((hsqrt z.im).add_const η).const_mul 2).mul
      ((hasDerivAt_id z.im).div (hsqrt z.im) h0)
    refine h.congr_deriv ?_
    have h2 := Real.sq_sqrt (show 0 ≤ 1 + z.im ^ 2 by positivity)
    simp only [id_eq, Pi.div_apply]
    field_simp
    linear_combination η * h2
  have main : ∀ (g g' : ℝ → ℝ) (g'' t₀ : ℝ), 0 < g t₀ → (∀ t, HasDerivAt g (g' t) t) →
      HasDerivAt g' g'' t₀ →
      (∀ᶠ t in 𝓝 t₀, HasDerivAt (fun x ↦ Real.log (g x)) (g' t / g t) t) ∧
      HasDerivAt (fun t ↦ g' t / g t) ((g'' * g t₀ - g' t₀ * g' t₀) / g t₀ ^ 2) t₀ := by
    intro g g' g'' t₀ h0 hg hg'
    refine ⟨?_, hg'.div (hg t₀) h0.ne'⟩
    filter_upwards [(hg t₀).continuousAt.eventually (Ioi_mem_nhds h0)] with t ht
    exact (hg t).log (ne_of_gt ht)
  have mx := main (fun x ↦ S x z.im) _ _ z.re hSpos hx hxx
  have my := main (fun y ↦ S z.re y) _ _ z.im hSpos hy hyy
  have ex : (fun x : ℝ ↦ Real.log (lineDen a (x + z.im * I))) =
      fun x ↦ Real.log (S x z.im) := by simp [lineDen, hS, hη]
  have ey : (fun y : ℝ ↦ Real.log (lineDen a (z.re + y * I))) =
      fun y ↦ Real.log (S z.re y) := by simp [lineDen, hS, hη]
  rw [laplacian_eq_add_of_hasDerivAt hf (ex ▸ mx.1) mx.2 (ey ▸ my.1) my.2, hSz]
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + z.im ^ 2 by positivity)
  have key : S z.re z.im = (z.re - a.re) ^ 2 + (√(1 + z.im ^ 2) + η) ^ 2 - 1 := rfl
  have h0 := (hs z.im).ne'
  have hS0 := hSpos.ne'
  set s := √(1 + z.im ^ 2)
  set D := S z.re z.im
  have hy2 : z.im ^ 2 = s ^ 2 - 1 := by linarith
  field_simp
  rw [show z.im ^ 2 = s ^ 2 - 1 from hy2, key]
  ring

theorem laplacian_linePot (hz : z ≠ a) :
    Δ (linePot a) z = -(2 * |a.im| / (√(1 + z.im ^ 2) ^ 3 * lineDen a z) +
      8 * |a.im| / (√(1 + z.im ^ 2) * lineDen a z ^ 2) +
      4 * |a.im| ^ 2 / (√(1 + z.im ^ 2) ^ 2 * lineDen a z ^ 2)) := by
  have h1 : ContDiffAt ℝ 2 (linePot a) z :=
    (contDiffOn_linePot a).contDiffAt (isOpen_compl_singleton.mem_nhds hz)
  have h2 : ContDiffAt ℝ 2 (fun w ↦ Real.log (lineDen a w)) z :=
    (contDiff_lineDen a).contDiffAt.log (lineDen_pos_of_ne hz).ne'
  have h := h1.laplacian_add h2
  have e : linePot a + (fun w ↦ Real.log (lineDen a w)) = fun w ↦ Real.log (‖w - a‖ ^ 2) := by
    funext w
    simp [linePot]
  rw [e, laplacian_log_norm_sub_sq hz, laplacian_log_lineDen hz] at h
  linarith

/-- The Laplacian of `linePot a` is controlled by the Poisson kernel at `a`. -/
theorem neg_laplacian_linePot_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (ha : η ≤ |a.im|)
    (hz : z ≠ a) :
    -Δ (linePot a) z ≤
      14 / η ^ 2 * (|a.im| / ‖(z.re : ℂ) - a‖ ^ 2) * (1 / √(1 + z.im ^ 2) ^ 3) := by
  rw [laplacian_linePot hz, neg_neg]
  have hN : ‖(z.re : ℂ) - a‖ ^ 2 = (z.re - a.re) ^ 2 + |a.im| ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, sq_abs]
    simp [sq]
  have hD := le_lineDen a z
  set b := |a.im|
  set y := |z.im|
  set D := lineDen a z
  set s := √(1 + z.im ^ 2) with hs
  have hb0 : 0 < b := hη.trans_le ha
  have hy0 : 0 ≤ y := abs_nonneg _
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsy : s ≤ 1 + y := by
    rw [hs, Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs z.im]
  have hηs : η * s ≤ y + b :=
    (mul_le_mul_of_nonneg_left hsy hη.le).trans (by nlinarith)
  have hN0 : 0 < ‖(z.re : ℂ) - a‖ ^ 2 := by rw [hN]; positivity
  have hND : ‖(z.re : ℂ) - a‖ ^ 2 ≤ D := by
    rw [hN]
    nlinarith
  set N := ‖(z.re : ℂ) - a‖ ^ 2
  have hD0 : 0 < D := hN0.trans_le hND
  have hyb : (y + b) ^ 2 ≤ D := by nlinarith [sq_nonneg (z.re - a.re)]
  have h1 : b / D ≤ b / N := div_le_div_of_nonneg_left hb0.le hN0 hND
  have h2 : 1 / D ≤ 1 / (η ^ 2 * s ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ hyb)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hηs 2
  have h3 : b / D ≤ 1 / (η * s) := by
    rw [div_le_div_iff₀ hD0 (by positivity), one_mul]
    refine le_trans ?_ hyb
    rw [sq]
    exact mul_le_mul (le_add_of_nonneg_left hy0) hηs (by positivity) (by positivity)
  set P := b / N
  have : 0 ≤ P := by positivity
  have t1 : 2 * b / (s ^ 3 * D) ≤ 2 * P / s ^ 3 := by
    rw [show 2 * b / (s ^ 3 * D) = 2 * (b / D) / s ^ 3 by field_simp]
    gcongr
  have t2 : 8 * b / (s * D ^ 2) ≤ 8 / η ^ 2 * P / s ^ 3 := by
    rw [show 8 * b / (s * D ^ 2) = 8 * (b / D) * (1 / D) / s by field_simp,
      show 8 / η ^ 2 * P / s ^ 3 = 8 * P * (1 / (η ^ 2 * s ^ 2)) / s by field_simp]
    gcongr
  have t3 : 4 * b ^ 2 / (s ^ 2 * D ^ 2) ≤ 4 / η * P / s ^ 3 := by
    rw [show 4 * b ^ 2 / (s ^ 2 * D ^ 2) = 4 * (b / D) * (b / D) / s ^ 2 by field_simp,
      show 4 / η * P / s ^ 3 = 4 * P * (1 / (η * s)) / s ^ 2 by field_simp]
    gcongr
  have hc : 2 + 8 / η ^ 2 + 4 / η ≤ 14 / η ^ 2 := by
    rw [← sub_nonneg, show 14 / η ^ 2 - (2 + 8 / η ^ 2 + 4 / η) = (6 - 2 * η ^ 2 - 4 * η) / η ^ 2 by
      field_simp; ring]
    exact div_nonneg (by nlinarith) (sq_nonneg _)
  calc _ ≤ 2 * P / s ^ 3 + 8 / η ^ 2 * P / s ^ 3 + 4 / η * P / s ^ 3 :=
        add_le_add (add_le_add t1 t2) t3
    _ = (2 + 8 / η ^ 2 + 4 / η) * P * (1 / s ^ 3) := by ring
    _ ≤ 14 / η ^ 2 * P * (1 / s ^ 3) := by gcongr

theorem linePot_nonpos (hz : z ≠ a) : linePot a z ≤ 0 :=
  sub_nonpos.2 (Real.log_le_log (normSq_sub_pos hz) (norm_sub_sq_le_lineDen a z))

theorem neg_linePot_le (hz : z ≠ a) :
    -linePot a z ≤ Real.log (1 + 4 * |a.im| * √(1 + z.im ^ 2) / ‖z - a‖ ^ 2) := by
  have hn := normSq_sub_pos hz
  have hD := lineDen_pos_of_ne hz
  have h1 : a.im * z.im ≤ |a.im| * √(1 + z.im ^ 2) :=
    (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
      mul_le_mul_of_nonneg_left (abs_le_sqrt_one_add_sq _) (abs_nonneg _)
  rw [linePot, neg_sub, ← Real.log_div hD.ne' hn.ne']
  refine Real.log_le_log (div_pos hD hn) ?_
  rw [one_add_div hn.ne', div_le_div_iff_of_pos_right hn, lineDen_eq]
  linarith

/-- The behaviour of `linePot` at its pole. -/
theorem linePot_le_log (ha : a.im ≠ 0) (z : ℂ) :
    linePot a z ≤ Real.log (‖z - a‖ ^ 2) - Real.log (a.im ^ 2) := by
  have h : a.im ^ 2 ≤ lineDen a z := by
    have h3 := le_lineDen a z
    have h4 : |a.im| ^ 2 ≤ (|z.im| + |a.im|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) 2
    rw [sq_abs] at h4
    nlinarith [sq_nonneg (z.re - a.re)]
  exact sub_le_sub_left (Real.log_le_log (by positivity) h) _

end linePot

end MOO
