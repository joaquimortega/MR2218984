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

## Implementation notes

The means `X⁻¹ ∫₀^X` of the proof are written as `∫₀^1 f (s X) ds`, which makes them continuous
everywhere and monotone without any differentiation. The function `ω` is extended to the negative
half-line by `ω 0`.

-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Laplacian
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ}

/-- The mean of `f` on the segment from `0` to `X`. -/
private noncomputable def segmentMean (f : ℝ → ℝ) (X : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, f (s * X)

private theorem continuous_segmentMean {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (segmentMean f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop : Continuous (Function.uncurry fun X s : ℝ ↦ f (s * X))) 0 1

private theorem hasDerivAt_segmentMean {f : ℝ → ℝ} (hf : Continuous f) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (segmentMean f) ((f X - segmentMean f X) / X) X := by
  have h : ∀ Y : ℝ, Y * segmentMean f Y = ∫ t in (0 : ℝ)..Y, f t := fun Y ↦ by
    simp [segmentMean]
  --.smul_integral_comp_mul_right (a := 0) (b := 1) f Y
  have h1 : HasDerivAt (fun Y ↦ (∫ t in (0 : ℝ)..Y, f t) / Y)
      ((f X * X - (∫ t in (0 : ℝ)..X, f t) * 1) / X ^ 2) X :=
    (hf.integral_hasStrictDerivAt 0 X).hasDerivAt.div (hasDerivAt_id X) hX.ne'
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hX] with Y hY
    rw [← h Y, mul_div_cancel_left₀ _ (ne_of_gt hY)]
  · rw [← h X]
    have := hX.ne'
    field_simp

private theorem segmentMean_mono {f : ℝ → ℝ} (hf : Continuous f) (hm : MonotoneOn f (Ici 0))
    {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) : segmentMean f X ≤ segmentMean f Y := by
  refine intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun s ↦ f (s * X)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s ↦ f (s * Y)).intervalIntegrable _ _) fun s hs ↦ ?_
  exact hm (mul_nonneg hs.1 hX) (mul_nonneg hs.1 (hX.trans hXY))
    (mul_le_mul_of_nonneg_left hXY hs.1)

private theorem segmentMean_le {f : ℝ → ℝ} (hf : Continuous f) (hm : MonotoneOn f (Ici 0))
    {X : ℝ} (hX : 0 ≤ X) : segmentMean f X ≤ f X := by
  have h : segmentMean f X ≤ ∫ _ in (0 : ℝ)..1, f X := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun s ↦ f (s * X)).intervalIntegrable _ _)
      intervalIntegrable_const fun s hs ↦ ?_
    exact hm (mul_nonneg hs.1 hX) hX (mul_le_of_le_one_left hX hs.2)
  simpa using h

private theorem half_le_segmentMean {f : ℝ → ℝ} (hf : Continuous f) (hm : MonotoneOn f (Ici 0))
    (h0 : ∀ t, 0 ≤ t → 0 ≤ f t) {X : ℝ} (hX : 0 ≤ X) : f (X / 2) / 2 ≤ segmentMean f X := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ f (s * X)) volume a b := fun a b ↦
    (by fun_prop : Continuous fun s ↦ f (s * X)).intervalIntegrable _ _
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2), f (s * X) :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦ h0 _ (mul_nonneg hs.1 hX)
  have h2 : ∫ _ in (1 / 2 : ℝ)..1, f (X / 2) ≤ ∫ s in (1 / 2 : ℝ)..1, f (s * X) := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hi _ _)
      fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_trans (by norm_num) hs.1
    refine hm (mem_Ici.2 (by positivity)) (mul_nonneg hs0 hX) ?_
    have := mul_le_mul_of_nonneg_right hs.1 hX
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1)
  rw [segmentMean, ← h3]
  linarith

/-- The twice averaged `ω`: a minorant of `ω` of class `C²` on `(0, ∞)`, with the same growth and
with a second derivative bounded below by `-2 ω Y / Y²`. -/
private theorem exists_double_mean (hω : IsBeurlingWeight ω) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ω (s + t) ≤ ω s + ω t + D) :
    ∃ W V V' : ℝ → ℝ, ContinuousOn V (Ioi 0) ∧ ContinuousOn V' (Ioi 0) ∧
      ∀ Y, 0 < Y → HasDerivAt W (V Y) Y ∧ HasDerivAt V (V' Y) Y ∧ 0 ≤ V Y ∧
        -(2 * ω Y) / Y ^ 2 ≤ V' Y ∧ W Y ≤ ω Y ∧ 1 + ω Y ≤ (16 + 3 * D) * (1 + W Y) := by
  set g : ℝ → ℝ := fun t ↦ ω (max t 0) with hg
  have hgc : Continuous g := hω.continuousOn.comp_continuous (continuous_id.max continuous_const)
    fun t ↦ le_max_right t 0
  have hgω : ∀ t, 0 ≤ t → g t = ω t := fun t ht ↦ by simp [hg, ht]
  have hgm : MonotoneOn g (Ici 0) := fun s hs t ht hst ↦ by
    rw [hgω s hs, hgω t ht]
    exact hω.monotoneOn hs ht hst
  have hg0 : ∀ t, 0 ≤ t → 0 ≤ g t := fun t ht ↦ hgω t ht ▸ hω.nonneg ht
  set W₁ := segmentMean g with hW₁
  set W₂ := segmentMean W₁
  have hW₁c : Continuous W₁ := continuous_segmentMean hgc
  have hW₂c : Continuous W₂ := continuous_segmentMean hW₁c
  have hW₁m : MonotoneOn W₁ (Ici 0) := fun s hs t _ hst ↦ segmentMean_mono hgc hgm hs hst
  have hW₁0 : ∀ t, 0 ≤ t → 0 ≤ W₁ t := fun t ht ↦
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hg0 _ (mul_nonneg hs.1 ht)
  have hW₂0 : ∀ t, 0 ≤ t → 0 ≤ W₂ t := fun t ht ↦
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hW₁0 _ (mul_nonneg hs.1 ht)
  have hW₁le : ∀ X, 0 ≤ X → W₁ X ≤ ω X := fun X hX ↦ hgω X hX ▸ segmentMean_le hgc hgm hX
  have hW₂le : ∀ X, 0 ≤ X → W₂ X ≤ W₁ X := fun X hX ↦ segmentMean_le hW₁c hW₁m hX
  have hhalf : ∀ X, 0 ≤ X → ω X ≤ 2 * ω (X / 2) + D := fun X hX ↦ by
    have := hD (X / 2) (X / 2) (by positivity) (by positivity)
    rw [add_halves] at this
    linarith
  have hlow : ∀ X, 0 ≤ X → 1 + ω X ≤ (16 + 3 * D) * (1 + W₂ X) := fun X hX ↦ by
    have hX2 : 0 ≤ X / 2 := by positivity
    have h1 : g (X / 2 / 2) / 2 ≤ W₁ (X / 2) := half_le_segmentMean hgc hgm hg0 hX2
    have h2 : W₁ (X / 2) / 2 ≤ W₂ X := half_le_segmentMean hW₁c hW₁m hW₁0 hX
    rw [hgω _ (by positivity)] at h1
    have h3 := hhalf X hX
    have h4 := hhalf _ hX2
    nlinarith [mul_nonneg hD0 (hW₂0 X hX), hW₂0 X hX]
  set V : ℝ → ℝ := fun Y ↦ (W₁ Y - W₂ Y) / Y with hV
  set V' : ℝ → ℝ := fun Y ↦ (g Y - 3 * W₁ Y + 2 * W₂ Y) / Y ^ 2 with hV'
  have hW₂d : ∀ Y, 0 < Y → HasDerivAt W₂ (V Y) Y := fun Y hY ↦ hasDerivAt_segmentMean hW₁c hY
  have hVd : ∀ Y, 0 < Y → HasDerivAt V (V' Y) Y := fun Y hY ↦ by
    have h := ((hasDerivAt_segmentMean hgc hY).sub (hW₂d Y hY)).div (hasDerivAt_id Y) hY.ne'
    refine h.congr_deriv ?_
    have := hY.ne'
    simp only [hV, hV', ← hW₁, id_eq, Pi.sub_apply]
    field_simp
    ring
  have hne : ∀ Y ∈ Ioi (0 : ℝ), Y ≠ 0 := fun Y hY ↦ ne_of_gt hY
  have hVc : ContinuousOn V (Ioi 0) :=
    (hW₁c.sub hW₂c).continuousOn.div continuousOn_id hne
  have hV'c : ContinuousOn V' (Ioi 0) :=
    ((hgc.sub (continuous_const.mul hW₁c)).add (continuous_const.mul hW₂c)).continuousOn.div
      (continuousOn_id.pow 2) fun Y hY ↦ pow_ne_zero 2 (hne Y hY)
  refine ⟨W₂, V, V', hVc, hV'c, fun Y hY ↦ ⟨hW₂d Y hY, hVd Y hY,
    div_nonneg (sub_nonneg.2 (hW₂le _ hY.le)) hY.le, ?_,
    (hW₂le _ hY.le).trans (hW₁le _ hY.le), hlow _ hY.le⟩⟩
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [hgω _ hY.le]
  linarith [hW₁le _ hY.le, hW₂0 _ hY.le]

/-- Composing with `x ↦ √(T² + x²)` keeps the lower bound of the second derivative. -/
private theorem exists_deriv_comp_sqrt {W V V' : ℝ → ℝ}
    (hVc : ContinuousOn V (Ioi 0)) (hV'c : ContinuousOn V' (Ioi 0))
    (hW : ∀ Y, 0 < Y → HasDerivAt W (V Y) Y) (hV : ∀ Y, 0 < Y → HasDerivAt V (V' Y) Y)
    (hV0 : ∀ Y, 0 < Y → 0 ≤ V Y) {T : ℝ} (hT0 : 0 < T) {m : ℝ → ℝ} (hm : ∀ Y, 0 < Y → m Y ≤ 0)
    (hmV : ∀ Y, 0 < Y → m Y ≤ V' Y) :
    ContDiff ℝ 2 (fun x ↦ W (√(T ^ 2 + x ^ 2))) ∧
      ∀ x, m (√(T ^ 2 + x ^ 2)) ≤ deriv (deriv fun x ↦ W (√(T ^ 2 + x ^ 2))) x := by
  set X : ℝ → ℝ := fun x ↦ √(T ^ 2 + x ^ 2) with hX
  have hsq : ∀ x, 0 < T ^ 2 + x ^ 2 := fun x ↦ by positivity
  have hX0 : ∀ x, 0 < X x := fun x ↦ Real.sqrt_pos.2 (hsq x)
  have hXsq : ∀ x, X x ^ 2 = T ^ 2 + x ^ 2 := fun x ↦ Real.sq_sqrt (hsq x).le
  have hXx : ∀ x, |x| ≤ X x := fun x ↦ Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hXd : ∀ x, HasDerivAt X (x / X x) x := fun x ↦ by
    refine (((hasDerivAt_pow 2 x).const_add (T ^ 2)).sqrt (hsq x).ne').congr_deriv ?_
    have := (hX0 x).ne'
    simp only [hX] at this ⊢
    field_simp
    ring
  set R : ℝ → ℝ := fun x ↦ W (X x)
  set R' : ℝ → ℝ := fun x ↦ V (X x) * (x / X x)
  set R'' : ℝ → ℝ := fun x ↦
    V' (X x) * (x / X x) * (x / X x) + V (X x) * (T ^ 2 / X x ^ 3) with hR''
  have hRd : ∀ x, HasDerivAt R (R' x) x := fun x ↦ (hW _ (hX0 x)).comp x (hXd x)
  have hRd' : ∀ x, HasDerivAt R' (R'' x) x := fun x ↦ by
    have hq : HasDerivAt (fun x ↦ x / X x) (T ^ 2 / X x ^ 3) x := by
      refine ((hasDerivAt_id x).div (hXd x) (hX0 x).ne').congr_deriv ?_
      have := (hX0 x).ne'
      simp only [id_eq]
      field_simp
      linear_combination hXsq x
    exact ((hV _ (hX0 x)).comp x (hXd x)).mul hq
  have hd1 : deriv R = R' := funext fun x ↦ (hRd x).deriv
  have hd2 : deriv R' = R'' := funext fun x ↦ (hRd' x).deriv
  have hXc : Continuous X := by fun_prop
  have hR''c : Continuous R'' := by
    have hX0' : ∀ x, X x ≠ 0 := fun x ↦ (hX0 x).ne'
    have h1 : Continuous fun x ↦ V (X x) := hVc.comp_continuous hXc hX0
    have h2 : Continuous fun x ↦ V' (X x) := hV'c.comp_continuous hXc hX0
    have h3 : Continuous fun x ↦ x / X x := continuous_id.div hXc hX0'
    exact ((h2.mul h3).mul h3).add
      (h1.mul (continuous_const.div (hXc.pow 3) fun x ↦ pow_ne_zero 3 (hX0' x)))
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hd1]
    refine ⟨fun x ↦ (hRd x).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv, hd2]
    exact ⟨fun x ↦ (hRd' x).differentiableAt, hR''c⟩
  · rw [hd1, hd2]
    have hY := hX0 x
    have hxX : (x / X x) * (x / X x) ≤ 1 := by
      have : |x / X x| ≤ 1 := by
        rw [abs_div, abs_of_pos hY, div_le_one hY]
        exact hXx x
      rw [← abs_mul_abs_self]
      exact (mul_le_mul this this (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h2 : m (X x) ≤ V' (X x) * ((x / X x) * (x / X x)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hmV _ hY) (mul_self_nonneg _))
      nlinarith [mul_le_mul_of_nonpos_left hxX (hm _ hY)]
    have h3 : 0 ≤ V (X x) * (T ^ 2 / X x ^ 3) := mul_nonneg (hV0 _ hY) (by positivity)
    change m (X x) ≤ R'' x
    simp only [hR'']
    rw [mul_assoc (V' (X x))]
    linarith

/-- A smooth radius `R x`, comparable to `1 + ω |x|`, as large as wanted, with `R R'' ≥ -2`. -/
theorem IsBeurlingWeight.exists_radius (hω : IsBeurlingWeight ω) {A : ℝ} (hA : 1 ≤ A) :
    ∃ R : ℝ → ℝ, ContDiff ℝ 2 R ∧ (∀ x, A * (1 + ω |x|) ≤ R x) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x, R x ≤ C * (1 + ω |x|)) ∧ ∀ x, -2 ≤ R x * deriv (deriv R) x := by
  obtain ⟨D, hD⟩ := hω.exists_subadditive
  have hD0 : 0 ≤ D := by
    have := hD 0 0 le_rfl le_rfl
    simp only [add_zero, hω.map_zero] at this
    linarith
  obtain ⟨W, V, V', hVc, hV'c, h⟩ := exists_double_mean hω hD0 hD
  set A' := (16 + 3 * D) * A with hA'
  have hA'1 : 1 ≤ A' := one_le_mul_of_one_le_of_one_le (by linarith) hA
  have hA'0 : 0 < A' := one_pos.trans_le hA'1
  obtain ⟨C₀, hC₀, hsmall⟩ := hω.exists_le_mul_add (η := 1 / (2 * A')) (by positivity)
  set T := 2 * A' * (C₀ + 1)
  have hT0 : 0 < T := by positivity
  have hm : ∀ Y, 0 < Y → -(2 * ω Y) / Y ^ 2 ≤ 0 := fun Y hY ↦
    div_nonpos_of_nonpos_of_nonneg (by linarith [hω.nonneg hY.le]) (sq_nonneg _)
  obtain ⟨hc, hdd⟩ := exists_deriv_comp_sqrt hVc hV'c (fun Y hY ↦ (h Y hY).1)
    (fun Y hY ↦ (h Y hY).2.1) (fun Y hY ↦ (h Y hY).2.2.1) hT0 hm fun Y hY ↦ (h Y hY).2.2.2.1
  set X : ℝ → ℝ := fun x ↦ √(T ^ 2 + x ^ 2)
  have hsq : ∀ x, 0 < T ^ 2 + x ^ 2 := fun x ↦ by positivity
  have hX0 : ∀ x, 0 < X x := fun x ↦ Real.sqrt_pos.2 (hsq x)
  have hXx : ∀ x, |x| ≤ X x := fun x ↦ Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hXT : ∀ x, T ≤ X x := fun x ↦ Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hXle : ∀ x, X x ≤ T + |x| := fun x ↦ by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    nlinarith [sq_abs x, mul_nonneg hT0.le (abs_nonneg x)]
  set R : ℝ → ℝ := fun x ↦ A' * (1 + W (X x)) with hR
  have hR2 : ContDiff ℝ 2 R := contDiff_const.mul (contDiff_const.add hc)
  have hd2 : ∀ x, deriv (deriv R) x = A' * deriv (deriv fun x ↦ W (X x)) x := fun x ↦ by
    have h1 : deriv R = fun y ↦ A' * deriv (fun x ↦ W (X x)) y := funext fun y ↦ by
      simp only [hR, deriv_const_mul_field', deriv_const_add']
    rw [h1, deriv_const_mul_field']
  have hRlow : ∀ x, A * (1 + ω (X x)) ≤ R x := fun x ↦ by
    have := mul_le_mul_of_nonneg_left (h _ (hX0 x)).2.2.2.2.2 (zero_le_one.trans hA)
    exact this.trans_eq (by simp only [hR, hA']; ring)
  have hRup : ∀ x, R x ≤ A' * (1 + ω (X x)) := fun x ↦
    mul_le_mul_of_nonneg_left (by linarith [(h _ (hX0 x)).2.2.2.2.1]) hA'0.le
  refine ⟨R, hR2, fun x ↦ ?_, ⟨A' * (1 + ω T + D), ?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hA)) (hRlow x)
    linarith [hω.monotoneOn (abs_nonneg x) (hX0 x).le (hXx x)]
  · have := hω.nonneg hT0.le
    positivity
  · have h1 : ω (X x) ≤ ω T + ω |x| + D :=
      (hω.monotoneOn (hX0 x).le (add_nonneg hT0.le (abs_nonneg x)) (hXle x)).trans
        (hD _ _ hT0.le (abs_nonneg x))
    have h2 := hω.nonneg hT0.le
    have h3 := hω.nonneg (abs_nonneg x)
    refine (hRup x).trans ?_
    rw [mul_assoc A']
    refine mul_le_mul_of_nonneg_left ?_ hA'0.le
    nlinarith [mul_nonneg (add_nonneg h2 hD0) h3]
  · have hY := hX0 x
    have hω0 := hω.nonneg hY.le
    have hsm : A' * (1 + ω (X x)) ≤ X x := by
      have h1 := mul_le_mul_of_nonneg_left (hsmall _ hY.le) hA'0.le
      have h2 : A' * (1 / (2 * A') * X x) = X x / 2 := by field_simp
      have h3 := hXT x
      rw [mul_add, h2] at h1
      nlinarith
    have hR''low : A' * (-(2 * ω (X x)) / X x ^ 2) ≤ deriv (deriv R) x := by
      rw [hd2]
      exact mul_le_mul_of_nonneg_left (hdd x) hA'0.le
    have hR0 : 0 ≤ R x :=
      le_trans (mul_nonneg (zero_le_one.trans hA) (by linarith)) (hRlow x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hR''low hR0)
    have h1 : R x * (A' * ω (X x)) ≤ X x ^ 2 := by
      rw [sq]
      refine mul_le_mul ((hRup x).trans hsm) (le_trans ?_ hsm)
        (mul_nonneg hA'0.le hω0) hY.le
      exact mul_le_mul_of_nonneg_left (by linarith) hA'0.le
    rw [show R x * (A' * (-(2 * ω (X x)) / X x ^ 2)) =
      -(2 * (R x * (A' * ω (X x)) / X x ^ 2)) by ring]
    have h2 : R x * (A' * ω (X x)) / X x ^ 2 ≤ 1 := (div_le_one (pow_pos hY 2)).2 h1
    linarith

/-- The profile `θ u = (3 + 6 u² - u⁴) / 8` for `|u| ≤ 1`, `θ u = |u|` for `|u| ≥ 1`. -/
def profile (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (3 + 6 * u ^ 2 - u ^ 4) / 8 else |u|

theorem abs_le_profile (u : ℝ) : |u| ≤ profile u := by
  unfold profile
  split_ifs with h
  · have := abs_nonneg u
    have e : (3 + 6 * u ^ 2 - u ^ 4) / 8 - |u| = (1 - |u|) ^ 3 * (3 + |u|) / 8 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← sq_abs u]
      ring
    have : 0 ≤ (1 - |u|) ^ 3 * (3 + |u|) / 8 := by
      have := pow_nonneg (sub_nonneg.2 h) 3
      positivity
    linarith
  · exact le_rfl

theorem profile_le (u : ℝ) : profile u ≤ |u| + 3 / 8 := by
  unfold profile
  split_ifs with h
  · have h0 := abs_nonneg u
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← sq_abs u]
    have h1 : 6 * |u| - |u| ^ 3 ≤ 8 := by nlinarith [pow_nonneg h0 3]
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · linarith

theorem three_eighths_le_profile (u : ℝ) : 3 / 8 ≤ profile u := by
  unfold profile
  split_ifs with h
  · have h1 : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).2 h
    nlinarith [sq_nonneg u]
  · linarith [not_le.1 h]

/-- The first derivative of `profile`. -/
private noncomputable def profileDeriv (u : ℝ) : ℝ :=
  if u ≤ -1 then -1 else if u ≤ 1 then (3 * u - u ^ 3) / 2 else 1

private theorem profile_eq :
    profile = fun u ↦ if u ≤ -1 then -u else
      if u ≤ 1 then (3 + 6 * u ^ 2 - u ^ 4) / 8 else u := by
  funext u
  unfold profile
  by_cases h1 : u ≤ -1
  · rw [ite_eq_left h1]
    split_ifs with h
    · have : u = -1 := le_antisymm h1 (abs_le.1 h).1
      norm_num [this]
    · exact abs_of_nonpos (by linarith)
  · rw [ite_eq_right h1]
    have h1' := (not_le.1 h1).le
    by_cases h2 : u ≤ 1
    · rw [ite_eq_left h2, ite_eq_left (abs_le.2 ⟨h1', h2⟩)]
    · rw [ite_eq_right h2, ite_eq_right fun h ↦ h2 (abs_le.1 h).2]
      exact abs_of_nonneg (by linarith [not_le.1 h2])

private theorem hasDerivAt_profile (u : ℝ) : HasDerivAt profile (profileDeriv u) u := by
  rw [profile_eq]
  have hin : ∀ x : ℝ, HasDerivAt (fun x ↦ if x ≤ 1 then (3 + 6 * x ^ 2 - x ^ 4) / 8 else x)
      (if x ≤ 1 then (3 * x - x ^ 3) / 2 else 1) x := fun x ↦ by
    refine hasDerivAt_ite_le (g := fun x : ℝ ↦ (3 + 6 * x ^ 2 - x ^ 4) / 8) (h := fun x ↦ x)
      (fun _ ↦ ?_) (fun _ ↦ hasDerivAt_id x) (by norm_num) fun h ↦ by norm_num [h]
    refine (((((hasDerivAt_pow 2 x).const_mul 6).const_add 3).sub
      (hasDerivAt_pow 4 x)).div_const 8).congr_deriv ?_
    norm_num
    ring
  exact hasDerivAt_ite_le (g := fun x : ℝ ↦ -x) (fun _ ↦ (hasDerivAt_id u).neg) (fun _ ↦ hin u)
    (by norm_num) fun h ↦ by norm_num [h]

private theorem hasDerivAt_profileDeriv (u : ℝ) :
    HasDerivAt profileDeriv (3 / 2 * max (1 - u ^ 2) 0) u := by
  have hin : ∀ x : ℝ, HasDerivAt (fun x ↦ if x ≤ 1 then (3 * x - x ^ 3) / 2 else 1)
      (if x ≤ 1 then (3 - 3 * x ^ 2) / 2 else 0) x := fun x ↦ by
    refine hasDerivAt_ite_le (g := fun x : ℝ ↦ (3 * x - x ^ 3) / 2) (h := fun _ ↦ 1)
      (fun _ ↦ ?_) (fun _ ↦ hasDerivAt_const x 1) (by norm_num) fun h ↦ by norm_num [h]
    refine ((((hasDerivAt_id x).const_mul 3).sub (hasDerivAt_pow 3 x)).div_const 2).congr_deriv ?_
    norm_num
  have h : HasDerivAt profileDeriv
      (if u ≤ -1 then 0 else if u ≤ 1 then (3 - 3 * u ^ 2) / 2 else 0) u :=
    hasDerivAt_ite_le (g := fun _ : ℝ ↦ (-1 : ℝ)) (fun _ ↦ hasDerivAt_const u _)
      (fun _ ↦ hin u) (by norm_num) fun h ↦ by norm_num [h]
  refine h.congr_deriv ?_
  split_ifs with h1 h2
  · rw [max_eq_right (by nlinarith), mul_zero]
  · rw [max_eq_left (by nlinarith [not_le.1 h1])]
    ring
  · rw [max_eq_right (by nlinarith [not_le.1 h2]), mul_zero]

theorem contDiff_profile : ContDiff ℝ 2 profile := by
  have h1 : deriv profile = profileDeriv := funext fun u ↦ (hasDerivAt_profile u).deriv
  have h2 : deriv profileDeriv = fun u ↦ 3 / 2 * max (1 - u ^ 2) 0 :=
    funext fun u ↦ (hasDerivAt_profileDeriv u).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv, h1]
  refine ⟨fun u ↦ (hasDerivAt_profile u).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv, h2]
  exact ⟨fun u ↦ (hasDerivAt_profileDeriv u).differentiableAt,
    continuous_const.mul ((continuous_const.sub (continuous_pow 2)).max continuous_const)⟩

/-- `θ u - u θ' u = (3 / 8) (1 - u²)₊²`. -/
private theorem profile_sub_mul_deriv (u : ℝ) :
    profile u - u * profileDeriv u = 3 / 8 * max (1 - u ^ 2) 0 ^ 2 := by
  simp only [profile_eq, profileDeriv]
  split_ifs with h1 h2
  · rw [max_eq_right (by nlinarith)]
    ring
  · rw [max_eq_left (by nlinarith [not_le.1 h1])]
    ring
  · rw [max_eq_right (by nlinarith [not_le.1 h2])]
    ring

/-- For a positive `C²` function `R` with `R R'' ≥ -2`, the function `R x θ (y / R x)` is
subharmonic, and its Laplacian is at least `(3 / (4 R)) (1 - y² / R²)₊`. -/
theorem le_laplacian_mul_profile {R : ℝ → ℝ} (hR : ContDiff ℝ 2 R) (hpos : ∀ x, 0 < R x)
    (h : ∀ x, -2 ≤ R x * deriv (deriv R) x) (z : ℂ) :
    3 / (4 * R z.re) * max (1 - (z.im / R z.re) ^ 2) 0 ≤
      Δ (fun w : ℂ ↦ R w.re * profile (w.im / R w.re)) z := by
  have hf : ContDiffAt ℝ 2 (fun w : ℂ ↦ R w.re * profile (w.im / R w.re)) z := by
    have h1 : ContDiff ℝ 2 fun w : ℂ ↦ R w.re := hR.comp reCLM.contDiff
    exact (h1.mul (contDiff_profile.comp (imCLM.contDiff.div h1 fun w ↦ (hpos _).ne'))).contDiffAt
  set R' := deriv R with hR'
  set R'' := deriv R' with hR''
  have hRd : ∀ x, HasDerivAt R (R' x) x := fun x ↦
    (hR.differentiable two_ne_zero x).hasDerivAt
  have hR1 : ContDiff ℝ 1 R' := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hR
    exact hR.2.2
  have hRd' : ∀ x, HasDerivAt R' (R'' x) x := fun x ↦
    (hR1.differentiable one_ne_zero x).hasDerivAt
  set u : ℝ → ℝ := fun x ↦ z.im / R x with hu
  have hud : ∀ x, HasDerivAt u (-(u x * R' x / R x)) x := fun x ↦ by
    refine ((hasDerivAt_const x z.im).div (hRd x) (hpos x).ne').congr_deriv ?_
    have := (hpos x).ne'
    simp only [hu]
    field_simp
    ring
  have hx : ∀ x, HasDerivAt (fun x ↦ R x * profile (z.im / R x))
      (R' x * (profile (u x) - u x * profileDeriv (u x))) x := fun x ↦ by
    refine ((hRd x).mul ((hasDerivAt_profile _).comp x (hud x))).congr_deriv ?_
    have := (hpos x).ne'
    simp only [Function.comp_apply, hu]
    field_simp
    ring
  have hxx : HasDerivAt (fun x ↦ R' x * (profile (u x) - u x * profileDeriv (u x)))
      (R'' z.re * (profile (u z.re) - u z.re * profileDeriv (u z.re)) +
        3 / 2 * max (1 - u z.re ^ 2) 0 * u z.re ^ 2 * R' z.re ^ 2 / R z.re) z.re := by
    have h1 := (hasDerivAt_profile _).comp z.re (hud z.re)
    have h2 := (hud z.re).mul ((hasDerivAt_profileDeriv _).comp z.re (hud z.re))
    refine ((hRd' z.re).mul (h1.sub h2)).congr_deriv ?_
    have := (hpos z.re).ne'
    simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring
  have hy : ∀ y, HasDerivAt (fun y ↦ R z.re * profile (y / R z.re))
      (profileDeriv (y / R z.re)) y := fun y ↦ by
    refine (((hasDerivAt_profile _).comp y ((hasDerivAt_id y).div_const (R z.re))).const_mul
      (R z.re)).congr_deriv ?_
    have := (hpos z.re).ne'
    simp only [id_eq]
    field_simp
  have hyy : HasDerivAt (fun y ↦ profileDeriv (y / R z.re))
      (3 / 2 * max (1 - (z.im / R z.re) ^ 2) 0 * (1 / R z.re)) z.im :=
    (hasDerivAt_profileDeriv _).comp z.im ((hasDerivAt_id z.im).div_const (R z.re))
  have ex : (fun x : ℝ ↦ R ((x : ℂ) + z.im * I).re * profile (((x : ℂ) + z.im * I).im /
      R ((x : ℂ) + z.im * I).re)) = fun x ↦ R x * profile (z.im / R x) := by simp
  have ey : (fun y : ℝ ↦ R ((z.re : ℂ) + y * I).re * profile (((z.re : ℂ) + y * I).im /
      R ((z.re : ℂ) + y * I).re)) = fun y ↦ R z.re * profile (y / R z.re) := by simp
  rw [laplacian_eq_add_of_hasDerivAt hf (ex ▸ .of_forall hx) hxx (ey ▸ .of_forall hy) hyy,
    profile_sub_mul_deriv]
  change 3 / (4 * R z.re) * max (1 - u z.re ^ 2) 0 ≤ _
  rw [show z.im / R z.re = u z.re from rfl]
  set m := max (1 - u z.re ^ 2) 0
  have : 0 ≤ m := le_max_right _ _
  have hm1 : m ≤ 1 := max_le (by nlinarith) zero_le_one
  have hr := hpos z.re
  have h1 : -2 / R z.re ≤ R'' z.re := by
    rw [div_le_iff₀ hr, mul_comm]
    exact h z.re
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 3 / 8 * m ^ 2 by positivity)
  have h3 : 0 ≤ 3 / 2 * m * u z.re ^ 2 * R' z.re ^ 2 / R z.re := by positivity
  have h4 : 3 / (4 * R z.re) * m ≤
      -2 / R z.re * (3 / 8 * m ^ 2) + 3 / 2 * m * (1 / R z.re) := by
    rw [← sub_nonneg, show -2 / R z.re * (3 / 8 * m ^ 2) + 3 / 2 * m * (1 / R z.re)
      - 3 / (4 * R z.re) * m = 3 * m * (1 - m) / (4 * R z.re) by field_simp; ring]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hm1)) (by positivity)
  linarith

/-- The regularized weight `Q`: a `C²` subharmonic function comparable to `q = max 1 p`, with
`Δ Q ≥ c / q` in the region `|Im z| ≤ A (1 + ω |Re z|)`. -/
theorem IsBeurlingWeight.exists_regularization (hω : IsBeurlingWeight ω) (A : ℝ) :
    ∃ (Q : ℂ → ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ContDiff ℝ 2 Q ∧ (∀ z, 0 ≤ Δ Q z) ∧
      (∀ z, c * bigWeight ω z ≤ Q z) ∧ (∀ z, Q z ≤ C * bigWeight ω z) ∧
      ∀ z, |z.im| ≤ A * (1 + ω |z.re|) → c / bigWeight ω z ≤ Δ Q z := by
  obtain ⟨R, hR, hRlow, ⟨C, hC, hRup⟩, hR2⟩ :=
    hω.exists_radius (le_max_right (2 * A) 1)
  obtain ⟨D, hD⟩ := hω.exists_subadditive
  obtain ⟨C₁, hC₁, hsmall⟩ := hω.exists_le_mul_add (η := 1) one_pos
  have hD0 : 0 ≤ D := by
    have := hD 0 0 le_rfl le_rfl
    simp only [add_zero, hω.map_zero] at this
    linarith
  have hω1 : ∀ x : ℝ, 1 ≤ 1 + ω |x| := fun x ↦
    le_add_of_nonneg_right (hω.nonneg (abs_nonneg x))
  have hR1 : ∀ x, 1 + ω |x| ≤ R x := fun x ↦
    (le_mul_of_one_le_left (zero_le_one.trans (hω1 x)) (le_max_right _ _)).trans (hRlow x)
  have hpos : ∀ x, 0 < R x := fun x ↦ one_pos.trans_le ((hω1 x).trans (hR1 x))
  set Q : ℂ → ℝ := fun w ↦ R w.re * profile (w.im / R w.re)
  have hQc : ContDiff ℝ 2 Q := by
    have h1 : ContDiff ℝ 2 fun w : ℂ ↦ R w.re := hR.comp reCLM.contDiff
    exact h1.mul (contDiff_profile.comp (imCLM.contDiff.div h1 fun w ↦ (hpos _).ne'))
  have habs : ∀ z : ℂ, R z.re * |z.im / R z.re| = |z.im| := fun z ↦ by
    rw [abs_div, abs_of_pos (hpos _), mul_div_cancel₀ _ (hpos z.re).ne']
  have hQim : ∀ z, |z.im| ≤ Q z := fun z ↦
    (habs z).symm.trans_le (mul_le_mul_of_nonneg_left (abs_le_profile _) (hpos _).le)
  have hQR : ∀ z, 3 / 8 * R z.re ≤ Q z := fun z ↦ by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (three_eighths_le_profile _) (hpos _).le
  have hQup : ∀ z, Q z ≤ |z.im| + 3 / 8 * R z.re := fun z ↦ by
    refine (mul_le_mul_of_nonneg_left (profile_le _) (hpos _).le).trans_eq ?_
    rw [mul_add, habs, mul_comm (R z.re)]
  set K := 8 / 3 + 2 + 8 / 3 * (C₁ + D) with hK
  have hK0 : 0 < K := by positivity
  have hlow : ∀ z, K⁻¹ * bigWeight ω z ≤ Q z := fun z ↦ by
    rw [inv_mul_le_iff₀ hK0]
    have h1 : ω ‖z‖ ≤ ω |z.re| + ω |z.im| + D :=
      (hω.monotoneOn (norm_nonneg z) (mem_Ici.2 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        (norm_le_abs_re_add_abs_im z)).trans (hD _ _ (abs_nonneg _) (abs_nonneg _))
    have h2 := hsmall _ (abs_nonneg z.im)
    have h3 := hω.bigWeight_le_one_add z
    rw [weight] at h3
    have h4 := hQim z
    have h5 : 1 + ω |z.re| ≤ 8 / 3 * Q z := by linarith [hQR z, hR1 z.re]
    have h6 : 1 ≤ 8 / 3 * Q z := (hω1 _).trans h5
    have h7 := mul_le_mul_of_nonneg_left h6 (add_nonneg hC₁ hD0)
    rw [hK]
    linarith
  have hRq : ∀ z, R z.re ≤ 2 * C * bigWeight ω z := fun z ↦ by
    have h1 : ω |z.re| ≤ ω ‖z‖ :=
      hω.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (norm_nonneg z)) (abs_re_le_norm z)
    have h2 : ω ‖z‖ ≤ bigWeight ω z :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans (weight_le_bigWeight ω z)
    have h3 := one_le_bigWeight ω z
    refine (hRup _).trans ?_
    rw [mul_comm 2 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  set C₂ := 1 + C with hC₂
  have hup : ∀ z, Q z ≤ C₂ * bigWeight ω z := fun z ↦ by
    have h1 := hω.abs_im_le_bigWeight z
    have h2 := hRq z
    have h3 := mul_nonneg hC.le (zero_le_one.trans (one_le_bigWeight ω z))
    have := hQup z
    rw [hC₂]
    linarith
  have hlap : ∀ z : ℂ, 3 / (4 * R z.re) * max (1 - (z.im / R z.re) ^ 2) 0 ≤ Δ Q z :=
    le_laplacian_mul_profile hR hpos hR2
  set c := min K⁻¹ (9 / (32 * C))
  have hc0 : 0 < c := lt_min (inv_pos.2 hK0) (by positivity)
  refine ⟨Q, c, C₂, hc0, by positivity, hQc, fun z ↦ ?_, fun z ↦ ?_, hup, fun z hz ↦ ?_⟩
  · refine le_trans (mul_nonneg ?_ (le_max_right _ _)) (hlap z)
    have := hpos z.re
    positivity
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (zero_le_one.trans (one_le_bigWeight ω z))).trans (hlow z)
  · have hr := hpos z.re
    have hq := bigWeight_pos ω z
    have h1 : |z.im| ≤ R z.re / 2 := by
      have h2 := mul_le_mul_of_nonneg_right (le_max_left (2 * A) 1)
        (zero_le_one.trans (hω1 z.re))
      linarith [hRlow z.re]
    have h2 : (z.im / R z.re) ^ 2 ≤ 1 / 4 := by
      have h3 : |z.im / R z.re| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
        linarith
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h4
      exact h4.trans_eq (by norm_num)
    have h5 : 3 / 4 ≤ max (1 - (z.im / R z.re) ^ 2) 0 := le_max_of_le_left (by linarith)
    refine le_trans ?_ (hlap z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by positivity))
    refine (div_le_div_of_nonneg_right (min_le_right _ _) hq.le).trans ?_
    rw [show 3 / (4 * R z.re) * (3 / 4) = 9 / (16 * R z.re) by field_simp; ring, div_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith [hRq z]

/-- **Lemma 8**, p. 3465, corrected: there is a `C²` subharmonic function `P` with
`P ≃ 1 + p` and `1 / P ≲ Δ P` in the region `|Im z| ≤ c ω |z|` (`c = 2` in the paper). The paper
prints `P ≃ p`; the function built there does not satisfy this near the origin, where `p` vanishes,
and for some `ω` no function does. -/
theorem lemma8 (hω : IsBeurlingWeight ω) (c : ℝ) :
    ∃ (P : ℂ → ℝ) (C κ : ℝ), 0 < C ∧ 0 < κ ∧ ContDiff ℝ 2 P ∧ (∀ z, 0 ≤ Δ P z) ∧
      (∀ z, C⁻¹ * (1 + weight ω z) ≤ P z ∧ P z ≤ C * (1 + weight ω z)) ∧
      ∀ z, |z.im| ≤ c * ω ‖z‖ → κ / P z ≤ Δ P z := by
  obtain ⟨D, hD⟩ := hω.exists_subadditive
  have hD0 : 0 ≤ D := by
    have := hD 0 0 le_rfl le_rfl
    simp only [add_zero, hω.map_zero] at this
    linarith
  set η := 1 / (2 * (|c| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C₁, hC₁, hsmall⟩ := hω.exists_le_mul_add hη0
  obtain ⟨Q, c₁, C₂, hc₁, hC₂, hQc, hsub, hlow, hup, hlap⟩ :=
    hω.exists_regularization (2 * |c| * (1 + C₁ + D))
  have hC : 0 < max (2 / c₁) C₂ := lt_max_of_lt_right hC₂
  refine ⟨Q, max (2 / c₁) C₂, c₁ ^ 2, hC, pow_pos hc₁ 2, hQc, hsub, fun z ↦ ⟨?_, ?_⟩,
    fun z hz ↦ ?_⟩
  · have h1 : 1 + weight ω z ≤ 2 * bigWeight ω z := by
      linarith [one_le_bigWeight ω z, weight_le_bigWeight ω z]
    have h2 : (max (2 / c₁) C₂)⁻¹ ≤ c₁ / 2 := by
      exact (inv_anti₀ (div_pos two_pos hc₁) (le_max_left _ _)).trans_eq (inv_div _ _)
    have h3 := mul_le_mul h2 h1 (by linarith [hω.weight_nonneg z]) (by positivity)
    linarith [hlow z]
  · exact (hup z).trans (mul_le_mul (le_max_right _ _) (hω.bigWeight_le_one_add z)
      (zero_le_one.trans (one_le_bigWeight ω z)) hC.le)
  · have hA : |z.im| ≤ 2 * |c| * (1 + C₁ + D) * (1 + ω |z.re|) := by
      have h1 : ω ‖z‖ ≤ ω |z.re| + ω |z.im| + D :=
        (hω.monotoneOn (norm_nonneg z) (mem_Ici.2 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          (norm_le_abs_re_add_abs_im z)).trans (hD _ _ (abs_nonneg _) (abs_nonneg _))
      have h2 := hsmall _ (abs_nonneg z.im)
      have h3 : |z.im| ≤ |c| * (ω |z.re| + (η * |z.im| + C₁) + D) :=
        hz.trans <| (mul_le_mul_of_nonneg_right (le_abs_self c)
          (hω.nonneg (norm_nonneg z))).trans <|
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
      have h4 : |c| * η ≤ 1 / 2 := by
        rw [hη, mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg z.im)
      have h6 := hω.nonneg (abs_nonneg z.re)
      have h7 : ω |z.re| + C₁ + D ≤ (1 + C₁ + D) * (1 + ω |z.re|) := by
        nlinarith [mul_nonneg (add_nonneg hC₁ hD0) h6]
      have h8 := mul_le_mul_of_nonneg_left h7 (abs_nonneg c)
      nlinarith
    have hq := bigWeight_pos ω z
    have hQ0 : 0 < Q z := (mul_pos hc₁ hq).trans_le (hlow z)
    refine le_trans ?_ (hlap z hA)
    rw [div_le_div_iff₀ hQ0 hq, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlow z) hc₁.le

end MOO
