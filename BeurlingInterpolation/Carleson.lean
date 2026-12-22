/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Necessity
import BeurlingInterpolation.Outer
import BeurlingInterpolation.Schwarz
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Data.Fintype.Lattice

/-!
# M08 — Necessity of condition (ii): Proposition 5

Jensen's inequality in the half-plane, applied to the functions of a peak family multiplied by a
power of `1 / H` and by an exponential, bounds the sums of the Green function of the half-plane over
the points of `X` (Proposition 5). At the points with `|Im λ| > ω |λ|` this gives condition (ii).

## Main results

* `MOO.HasPeakFamily.exists_sum_log_le`: Jensen's inequality in the half-plane for a peak family.
* `MOO.HasPeakFamily.conditionII`: a peak family gives condition (ii).
* `MOO.proposition5`: Proposition 5 of the paper.

## Implementation notes

The lower half-plane is reduced to the upper one with the reflection `X.reflect`. The orders of the
zeros of `z ↦ conj (g (conj z))` are compared through the factorization `g z = (z - b)^m u z` at a
zero `b`, not through the derivatives of that function.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- The order of a zero is preserved by `g ↦ conj ∘ g ∘ conj`. -/
private theorem le_analyticOrderAt_conj_conj {g : ℂ → ℂ} {b : ℂ} {m : ℕ}
    (hg : AnalyticAt ℂ g (conj b)) (h : (m : ℕ∞) ≤ analyticOrderAt g (conj b)) :
    (m : ℕ∞) ≤ analyticOrderAt (conj ∘ g ∘ conj) b := by
  obtain ⟨u, hu, hgu⟩ := (natCast_le_analyticOrderAt hg).1 h
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 b) (𝓝 (conj b)) := continuous_conj.continuousAt
  have key : ∀ f : ℂ → ℂ, AnalyticAt ℂ f (conj b) → AnalyticAt ℂ (conj ∘ f ∘ conj) b :=
    fun f hf ↦ by simpa only [Complex.star_def, conj_conj] using hf.star_star
  refine (natCast_le_analyticOrderAt (key g hg)).2 ⟨_, key u hu, ?_⟩
  filter_upwards [hc.eventually hgu] with z hz
  simp [hz]

/-- A peak family of `X`, with orders `k`, gives one of its reflection, with orders `k ∘ conj`: the
functions `z ↦ conj (g_λ (conj z))`. -/
theorem HasPeakFamily.reflect {k : ℂ → ℕ} (h : HasPeakFamily ω X k) :
    HasPeakFamily ω X.reflect fun a ↦ k (conj a) := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  refine ⟨A, B, hA, hB, fun a ha ↦ ?_⟩
  obtain ⟨g, hg, hgb, hga, hgo⟩ := h (conj a) ha
  have hg' : Differentiable ℂ (conj ∘ g ∘ conj) := fun z ↦ by
    simpa using (hg (conj z)).conj_conj
  refine ⟨_, hg', fun z ↦ ?_, ?_, fun b hb hne ↦ ?_⟩
  · have h1 : (z - a) ^ k (conj a) * (conj ∘ g ∘ conj) z =
        conj ((conj z - conj a) ^ k (conj a) * g (conj z)) := by simp
    rw [h1, norm_conj, ← weight_conj ω z]
    exact hgb (conj z)
  · rw [Function.comp_apply, Function.comp_apply, norm_conj, ← weight_conj ω a]
    exact hga
  · exact le_analyticOrderAt_conj_conj (hg.analyticAt _)
      (hgo (conj b) hb fun h ↦ hne (star_injective h))

/-- Jensen's inequality in the half-plane for a peak family: if `λ ∈ Λ ∩ ℍ`, then
`k(λ) log (2 Im λ) + ∑_{λ' ∈ S} m_{λ'} log (|λ - λ̄'| / |λ - λ'|) ≤ C q(λ)` for all finite sets
`S` of other points of `Λ ∩ ℍ`, with `C` independent of `λ` and `S`. -/
theorem HasPeakFamily.exists_sum_log_le (hω : IsBeurlingWeight ω) {k : ℂ → ℕ}
    (h : HasPeakFamily ω X k) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, 0 < a.im → ∀ S : Finset ℂ,
      (∀ b ∈ S, b ∈ X.support ∧ 0 < b.im ∧ b ≠ a) →
        k a * Real.log (2 * a.im) + ∑ b ∈ S, X.mult b * Real.log (‖a - conj b‖ / ‖a - b‖) ≤
          C * bigWeight ω a := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  obtain ⟨L, A', B', hA', hB', hL, hLb⟩ := hω.exists_outer
  set M₁ : ℝ := B + B * B' with hM₁
  have : 0 < M₁ := by positivity
  refine ⟨2 * A + 2 * B * A' + (2 * B + M₁ + B * B'), by positivity, fun a ha haim S hS ↦ ?_⟩
  obtain ⟨g, hg, hgb, hga, hgo⟩ := h a ha
  set E : ℂ → ℂ := fun z ↦ cexp (I * M₁ * z - B * L z) with hE
  have hopen : IsOpen {z : ℂ | 0 < z.im} := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hEd : DifferentiableOn ℂ E {z | 0 < z.im} :=
    ((differentiableOn_id.const_mul _).sub (hL.const_mul _)).cexp
  have hEn : ∀ z, ‖E z‖ = Real.exp (-(M₁ * z.im) - B * (L z).re) := fun z ↦ by
    simp [hE, norm_exp]
  have hGM : ∀ z : ℂ, 0 < z.im → ‖(z - a) ^ k a * (g z * E z)‖ ≤ Real.exp (A + B * A') := by
    intro z hz
    rw [← mul_assoc, norm_mul, hEn]
    refine (mul_le_mul_of_nonneg_right (hgb z) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, weight, abs_of_pos hz]
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 (hLb z hz)).1 hB.le
    rw [hM₁]
    linear_combination h1
  have hg0 : g a ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hga)
  have hJ := jensen_halfPlane (g := fun z ↦ g z * E z) haim
    (hg.differentiableOn.mul hEd) hGM S (fun b hb ↦ (hS b hb).2) X.mult
    (fun b hb ↦ by
      have hEa : AnalyticAt ℂ E b := hEd.analyticAt (hopen.mem_nhds (hS b hb).2.1)
      have h0 : analyticOrderAt E b = 0 := hEa.analyticOrderAt_eq_zero.2 (Complex.exp_ne_zero _)
      rw [← Pi.mul_def, analyticOrderAt_mul (hg.analyticAt b) hEa, h0, add_zero]
      exact hgo b (hS b hb).1 (hS b hb).2.2)
    (mul_ne_zero hg0 (Complex.exp_ne_zero _))
  have hlog : -(A + B * weight ω a) + (-(M₁ * a.im) - B * (L a).re) ≤
      Real.log ‖g a * E a‖ := by
    have h1 := (Real.le_log_iff_exp_le (norm_pos_iff.2 hg0)).2 hga
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hg0) (by rw [hEn]; positivity), hEn,
      Real.log_exp]
    linarith
  have hq1 := one_le_bigWeight ω a
  have hpq := weight_le_bigWeight ω a
  have hηq : a.im ≤ bigWeight ω a := (le_abs_self _).trans (hω.abs_im_le_bigWeight a)
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 (hLb a haim)).2 hB.le
  have h2 := mul_le_mul_of_nonneg_left hpq hB.le
  have h3 := mul_le_mul_of_nonneg_left (apply_norm_le_bigWeight ω a) hB.le
  have h4 := mul_le_mul_of_nonneg_left hηq (show 0 ≤ M₁ + B * B' by positivity)
  have h5 : 2 * A + 2 * B * A' ≤ (2 * A + 2 * B * A') * bigWeight ω a :=
    le_mul_of_one_le_right (by positivity) hq1
  linear_combination hJ + hlog + h1 + h2 + h3 + h4 + h5

/-- The Poisson kernel of the upper half-plane is bounded by the Green function:
`4 Im b / |a - b̄|² ≤ (2 / Im a) log (|a - b̄| / |a - b|)`, from `1 - t ≤ log (1 / t)`. -/
private theorem four_mul_im_div_le_log {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hne : b ≠ a) :
    4 * b.im / ‖a - conj b‖ ^ 2 ≤ 2 / a.im * Real.log (‖a - conj b‖ / ‖a - b‖) := by
  have hd : 0 < ‖a - conj b‖ := norm_pos_iff.2 (sub_conj_ne_zero ha hb)
  have hn : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have hlog := Real.log_le_sub_one_of_pos (pow_pos (div_pos hn hd) 2)
  rw [Real.log_pow, ← inv_div ‖a - conj b‖, Real.log_inv, inv_div, div_pow] at hlog
  have h1 : 4 * a.im * b.im / ‖a - conj b‖ ^ 2 =
      1 - ‖a - b‖ ^ 2 / ‖a - conj b‖ ^ 2 := by
    rw [← sub_eq_iff_eq_add'.2 (norm_sub_conj_sq a b), sub_div, div_self (pow_ne_zero _ hd.ne')]
  have h2 : 4 * b.im / ‖a - conj b‖ ^ 2 = 4 * a.im * b.im / ‖a - conj b‖ ^ 2 / a.im := by
    field_simp
  rw [h2, div_mul_eq_mul_div]
  gcongr
  push_cast at hlog
  linarith

/-- If `a`, `b` are in the upper half-plane and `a` is at least as close to `x ∈ ℝ` as `b`, then
`Im b / |x - b|² ≤ 4 Im b / |a - b̄|²`, since `|a - b̄| ≤ 2 |x - b|`. -/
private theorem im_div_sq_le {x : ℝ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (h : ‖(x : ℂ) - a‖ ≤ ‖(x : ℂ) - b‖) :
    b.im / ‖(x : ℂ) - b‖ ^ 2 ≤ 4 * b.im / ‖a - conj b‖ ^ 2 := by
  have hd : 0 < ‖a - conj b‖ := norm_pos_iff.2 (sub_conj_ne_zero ha hb)
  have h1 : ‖a - conj b‖ ≤ 2 * ‖(x : ℂ) - b‖ := by
    have h2 := norm_sub_le_norm_sub_add_norm_sub a (x : ℂ) (conj b)
    rw [norm_sub_rev a (x : ℂ), norm_ofReal_sub_conj] at h2
    linarith
  have hxb : 0 < ‖(x : ℂ) - b‖ := by linarith
  rw [div_le_div_iff₀ (pow_pos hxb 2) (pow_pos hd 2)]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h1 2) hb.le]

/-- The points `b ≠ a` of the sum in condition (ii), with `a` in the place of `x`: they are bounded
with Jensen's inequality `hJ` for the function of the peak family at `a`. -/
private theorem sum_im_div_sq_le {C C₁ η : ℝ} (hC : 0 < C) (hC₁ : 0 < C₁) (hη : 0 < η) {a : ℂ}
    {k : ℕ} (hηa : η ≤ a.im) (hquot : bigWeight ω a / a.im ≤ 2 / η) (hk : k ≤ C₁ * bigWeight ω a)
    {S : Finset ℂ} (hS : ∀ b ∈ S, 0 < b.im ∧ b ≠ a)
    (hJ : k * Real.log (2 * a.im) + ∑ b ∈ S, X.mult b * Real.log (‖a - conj b‖ / ‖a - b‖) ≤
      C * bigWeight ω a) :
    ∑ b ∈ S, X.mult b * (4 * b.im / ‖a - conj b‖ ^ 2) ≤ 4 / η * (C + C₁ * |Real.log η|) := by
  have ha : 0 < a.im := hη.trans_le hηa
  have h1 : ∑ b ∈ S, X.mult b * (4 * b.im / ‖a - conj b‖ ^ 2) ≤
      2 / a.im * ∑ b ∈ S, X.mult b * Real.log (‖a - conj b‖ / ‖a - b‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (four_mul_im_div_le_log ha (hS b hb).1 (hS b hb).2) (Nat.cast_nonneg _)
  have h2 : -(k * Real.log (2 * a.im)) ≤ C₁ * |Real.log η| * bigWeight ω a := by
    have h3 : -Real.log (2 * a.im) ≤ |Real.log η| :=
      (neg_le_neg (Real.log_le_log hη (by linarith))).trans (neg_le_abs _)
    rw [← mul_neg, mul_right_comm]
    exact (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  have h4 : ∑ b ∈ S, X.mult b * Real.log (‖a - conj b‖ / ‖a - b‖) ≤
      (C + C₁ * |Real.log η|) * bigWeight ω a := by linear_combination hJ + h2
  calc _ ≤ 2 / a.im * ((C + C₁ * |Real.log η|) * bigWeight ω a) :=
        h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = 2 * (C + C₁ * |Real.log η|) * (bigWeight ω a / a.im) := by ring
    _ ≤ 2 * (C + C₁ * |Real.log η|) * (2 / η) := by gcongr
    _ = _ := by ring

/-- Condition (ii) for the points of the upper half-plane. The point `x` is replaced by the point
`a` of `F` nearest to it, and then Jensen's inequality is applied at `a`. -/
private theorem exists_sum_upper_le (hω : IsBeurlingWeight ω) {k : ℂ → ℕ}
    (h : HasPeakFamily ω X k) (hk : ∀ a, k a ≤ X.mult a) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hm : ∀ a ∈ X.support, X.mult a ≤ C₁ * bigWeight ω a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ∀ F : Finset ℂ, (∀ b ∈ F, b ∈ X.support ∧ ω ‖b‖ < b.im) →
      ∑ b ∈ F, X.mult b * b.im / ‖(x : ℂ) - b‖ ^ 2 ≤ C := by
  obtain ⟨η, hη, -, hηX⟩ := hω.exists_le_abs_im X
  obtain ⟨C, hC, hJ⟩ := h.exists_sum_log_le hω
  set D : ℝ := C₁ * (2 / η) + 4 / η * (C + C₁ * |Real.log η|) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D, hD0, fun x F hF ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simpa using hD0.le
  obtain ⟨a, haF, hmin⟩ := F.exists_min_image (fun b ↦ ‖(x : ℂ) - b‖) hne
  have himpos : ∀ b ∈ F, 0 < b.im := fun b hb ↦
    (hω.nonneg (norm_nonneg b)).trans_lt (hF b hb).2
  have haim := himpos a haF
  have haX := (hF a haF).1
  obtain ⟨hηa, hqa⟩ := hηX a haX (by rw [abs_of_pos haim]; exact (hF a haF).2)
  rw [abs_of_pos haim] at hηa hqa
  have hquot : bigWeight ω a / a.im ≤ 2 / η := (div_le_iff₀ haim).2 hqa
  have hfar : ∀ b ∈ F, X.mult b * b.im / ‖(x : ℂ) - b‖ ^ 2 ≤
      X.mult b * (4 * b.im / ‖a - conj b‖ ^ 2) := fun b hb ↦ by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (im_div_sq_le haim (himpos b hb) (hmin b hb))
      (Nat.cast_nonneg _)
  have hself : X.mult a * (4 * a.im / ‖a - conj a‖ ^ 2) ≤ C₁ * (2 / η) := by
    have h1 : 4 * a.im / ‖a - conj a‖ ^ 2 = 1 / a.im := by
      rw [norm_sub_conj_sq, sub_self, norm_zero]
      field_simp
      ring
    rw [h1, mul_one_div]
    refine (div_le_div_of_nonneg_right (hm a haX) haim.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hquot hC₁.le
  have hS : ∀ b ∈ F.erase a, b ∈ X.support ∧ 0 < b.im ∧ b ≠ a := fun b hb ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hb
    exact ⟨(hF b h2).1, himpos b h2, h1⟩
  have hrest := sum_im_div_sq_le hC hC₁ hη hηa hquot ((Nat.cast_le.2 (hk a)).trans (hm a haX))
    (fun b hb ↦ (hS b hb).2) (hJ a haX haim (F.erase a) hS)
  refine (Finset.sum_le_sum hfar).trans ?_
  rw [← Finset.add_sum_erase F _ haF, hD]
  exact add_le_add hself hrest

/-- A peak family with `k(λ) ≤ m_λ`, together with condition (i), gives condition (ii). -/
theorem HasPeakFamily.conditionII (hω : IsBeurlingWeight ω) {k : ℂ → ℕ}
    (h : HasPeakFamily ω X k) (hk : ∀ a, k a ≤ X.mult a) (hI : ConditionI (weight ω) X) :
    ConditionII ω X := by
  classical
  obtain ⟨C₁, hC₁, hm⟩ := hI.exists_mult_le hω
  obtain ⟨D, hD, h1⟩ := exists_sum_upper_le hω h hk hC₁ hm
  obtain ⟨E, hE, h2⟩ := exists_sum_upper_le (X := X.reflect) hω h.reflect (fun a ↦ hk (conj a))
    hC₁ fun a ha ↦ by
      rw [← bigWeight_conj]
      exact hm (conj a) ha
  refine (conditionII_iff ω X).2 ⟨D + E, by positivity, fun x F hF ↦ ?_⟩
  set f : ℂ → ℝ := fun a ↦ X.mult a * |a.im| / ‖(x : ℂ) - a‖ ^ 2 with hf
  set G := F.filter fun a ↦ a ∈ X.support with hG
  have hFG : ∑ a ∈ F, f a = ∑ a ∈ G, f a := by
    refine (Finset.sum_filter_of_ne fun a _ hne ↦ ?_).symm
    refine X.mem_support.2 fun h0 ↦ hne ?_
    simp [hf, h0]
  have hGmem : ∀ a ∈ G, a ∈ X.support ∧ ω ‖a‖ < |a.im| := fun a ha ↦ by
    rw [hG, Finset.mem_filter] at ha
    exact ⟨ha.2, hF a ha.1⟩
  have hupper : ∑ a ∈ G with 0 < a.im, f a ≤ D := by
    have hmem : ∀ b ∈ G.filter (fun a ↦ 0 < a.im), b ∈ X.support ∧ ω ‖b‖ < b.im := by
      intro b hb
      rw [Finset.mem_filter] at hb
      have := hGmem b hb.1
      rw [abs_of_pos hb.2] at this
      exact this
    refine le_of_eq_of_le (Finset.sum_congr rfl fun b hb ↦ ?_) (h1 x _ hmem)
    simp only [hf, abs_of_pos (Finset.mem_filter.1 hb).2]
  have hlower : ∑ a ∈ G with ¬0 < a.im, f a ≤ E := by
    set H := (G.filter fun a ↦ ¬0 < a.im).image conj with hH
    have hmem : ∀ b ∈ H, b ∈ X.reflect.support ∧ ω ‖b‖ < b.im := by
      rw [hH, Finset.forall_mem_image]
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨haX, haω⟩ := hGmem a ha.1
      have him : a.im ≤ 0 := not_lt.1 ha.2
      rw [abs_of_nonpos him] at haω
      refine ⟨?_, by rwa [norm_conj, conj_im]⟩
      change X.mult (conj (conj a)) ≠ 0
      rwa [conj_conj]
    refine le_of_eq_of_le ?_ (h2 x H hmem)
    rw [hH, Finset.sum_image (starRingEnd ℂ).injective.injOn]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    change _ = (X.mult (conj (conj a)) : ℝ) * (conj a).im / _
    simp only [hf, abs_of_nonpos (not_lt.1 (Finset.mem_filter.1 ha).2), conj_conj, conj_im,
      norm_ofReal_sub_conj]
  rw [hFG, ← Finset.sum_filter_add_sum_filter_not G fun a ↦ 0 < a.im]
  exact add_le_add hupper hlower

/-- **Proposition 5**, p. 3463: if `X` is `A_p`-interpolating, there is `C > 0` such that
`∑_{λ' ∈ Λ ∩ ℍ, λ' ≠ λ} m_{λ'} log |(λ - λ') / (λ - λ̄')|⁻¹ ≤ C p(λ)` for all `λ ∈ Λ ∩ ℍ`. (The
paper assumes `Λ ∩ ℝ = ∅`; this is not needed.) -/
theorem proposition5 (hω : IsBeurlingWeight ω) (hX : IsInterpolating (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, 0 < a.im →
      ∑' b : {b : ℂ // 0 < b.im ∧ b ≠ a},
        ENNReal.ofReal (X.mult b * Real.log (‖a - b‖ / ‖a - conj (b : ℂ)‖)⁻¹) ≤
          ENNReal.ofReal (C * weight ω a) := by
  classical
  have hfam := hX.hasPeakFamily_zero hω
  obtain ⟨C, hC, hJ⟩ := hfam.exists_sum_log_le hω
  -- `p` is bounded below on `Λ ∩ ℍ`
  obtain ⟨δ, hδ, hδ1, hδp⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ a ∈ X.support, 0 < a.im → δ ≤ weight ω a := by
    have := (hω.finite_weight_le X 1).to_subtype
    obtain ⟨c, hc, h⟩ := TauCeti.Finite.exists_pos_forall_le_of_pos
      fun a : {a ∈ X.support | weight ω a ≤ 1} ↦ weight ω a
    refine ⟨min 1 c, lt_min one_pos hc, min_le_left _ _, fun a ha haim ↦ ?_⟩
    rcases le_total (weight ω a) 1 with hle | hle
    · exact (min_le_right _ _).trans (h ⟨a, ha, hle⟩
        (add_pos_of_pos_of_nonneg (abs_pos.2 haim.ne') (hω.nonneg (norm_nonneg a))))
    · exact (min_le_left _ _).trans hle
  refine ⟨C / δ, div_pos hC hδ, fun a ha haim ↦ ?_⟩
  have hq : bigWeight ω a ≤ weight ω a / δ := by
    have h1 := hδp a ha haim
    refine max_le ((one_le_div hδ).2 h1) ((le_div_iff₀ hδ).2 ?_)
    exact mul_le_of_le_one_right (hδ.le.trans h1) hδ1
  set f : ℂ → ℝ := fun b ↦ X.mult b * Real.log (‖a - b‖ / ‖a - conj b‖)⁻¹ with hf
  have hf0 : ∀ b : ℂ, 0 < b.im → 0 ≤ f b := fun b hb ↦ by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rw [Real.log_inv, neg_nonneg]
    refine Real.log_nonpos (by positivity) (div_le_one_of_le₀ ?_ (norm_nonneg _))
    simpa only [dist_eq_norm] using TauCeti.dist_le_dist_conj_of_im_nonneg haim.le hb.le
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  refine le_of_eq_of_le (ENNReal.ofReal_sum_of_nonneg (s := F) (f := fun b ↦ f b.val)
    fun b _ ↦ hf0 b.val b.property.1).symm (ENNReal.ofReal_le_ofReal ?_)
  set S := (F.map (Function.Embedding.subtype _)).filter fun b ↦ b ∈ X.support with hS
  have hFS : ∑ b ∈ F, f b.val = ∑ b ∈ S, f b := by
    have h1 : ∑ b ∈ F, f b.val = ∑ b ∈ F.map (Function.Embedding.subtype _), f b := by
      rw [Finset.sum_map]; rfl
    rw [h1, hS]
    refine (Finset.sum_filter_of_ne fun b _ hne ↦ ?_).symm
    refine X.mem_support.2 fun h0 ↦ hne ?_
    simp [hf, h0]
  have hSmem : ∀ b ∈ S, b ∈ X.support ∧ 0 < b.im ∧ b ≠ a := fun b hb ↦ by
    rw [hS, Finset.mem_filter, Finset.mem_map] at hb
    obtain ⟨⟨c, -, rfl⟩, h2⟩ := hb
    exact ⟨h2, c.property⟩
  have h2 := hJ a ha haim S hSmem
  simp only [Nat.cast_zero, zero_mul, zero_add] at h2
  have h3 : ∑ b ∈ S, f b = ∑ b ∈ S, X.mult b * Real.log (‖a - conj b‖ / ‖a - b‖) :=
    Finset.sum_congr rfl fun b _ ↦ by simp only [hf, inv_div]
  rw [hFS, h3, div_mul_eq_mul_div, mul_div_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left hq hC.le)

/-- The necessity of condition (ii) in Theorem 1. -/
theorem IsInterpolating.conditionII (hω : IsBeurlingWeight ω)
    (hX : IsInterpolating (weight ω) X) : ConditionII ω X :=
  (hX.hasPeakFamily_zero hω).conditionII hω (fun _ ↦ Nat.zero_le _) (theorem4 hω hX)

end MOO
