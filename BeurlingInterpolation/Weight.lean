/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Defs

/-!
# M01 — Beurling weights

The elementary properties of `ω` and of `p z = |Im z| + ω |z|` (pp. 3460–3462): the properties (a),
(b), (e), (f), (g) of the paper, in the corrected form of `NOTEBOOK.md`, and the examples.

We work with `q = max 1 p` (`MOO.bigWeight`). It has the same growth as `p`, and it satisfies (e)
and (f) everywhere, while `p` fails to do so near the origin.

## Implementation notes

The integrability condition (d) for the examples `log (1 + t²)` and `t ^ γ` is checked by
domination by a power of `1 + t²` on the whole half-line, without splitting it at `1`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ}

/-- The weight `q = max 1 p`, where `p z = |Im z| + ω |z|`. -/
def bigWeight (ω : ℝ → ℝ) (z : ℂ) : ℝ :=
  max 1 (weight ω z)

/-- `1 ≤ q z`. -/
theorem one_le_bigWeight (ω : ℝ → ℝ) (z : ℂ) : 1 ≤ bigWeight ω z :=
  le_max_left _ _

/-- `0 < q z`. -/
theorem bigWeight_pos (ω : ℝ → ℝ) (z : ℂ) : 0 < bigWeight ω z :=
  zero_lt_one.trans_le (one_le_bigWeight ω z)

/-- `p z ≤ q z`. -/
theorem weight_le_bigWeight (ω : ℝ → ℝ) (z : ℂ) : weight ω z ≤ bigWeight ω z :=
  le_max_right _ _

/-- `ω |z| ≤ p z`. -/
theorem apply_norm_le_weight (ω : ℝ → ℝ) (z : ℂ) : ω ‖z‖ ≤ weight ω z :=
  le_add_of_nonneg_left (abs_nonneg _)

/-- `ω |z| ≤ q z`. -/
theorem apply_norm_le_bigWeight (ω : ℝ → ℝ) (z : ℂ) : ω ‖z‖ ≤ bigWeight ω z :=
  (apply_norm_le_weight ω z).trans (weight_le_bigWeight ω z)

/-- `p z̄ = p z`. -/
theorem weight_conj (ω : ℝ → ℝ) (z : ℂ) : weight ω (conj z) = weight ω z := by
  simp [weight]

/-- `q z̄ = q z`. -/
theorem bigWeight_conj (ω : ℝ → ℝ) (z : ℂ) : bigWeight ω (conj z) = bigWeight ω z := by
  simp [bigWeight, weight_conj]

namespace IsBeurlingWeight

/-- `ω` is nonnegative on `[0, ∞)`. -/
theorem nonneg (hω : IsBeurlingWeight ω) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t := by
  have := hω.monotoneOn self_mem_Ici ht ht
  rwa [hω.map_zero] at this

/-- `ω` is increasing and subadditive up to a constant `D ≥ 0`, in one inequality:
`ω s ≤ ω t + ω u + D` if `s ≤ t + u`. -/
theorem exists_le_add_add (hω : IsBeurlingWeight ω) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ s t u : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u → s ≤ t + u → ω s ≤ ω t + ω u + D := by
  obtain ⟨D, hD⟩ := hω.exists_subadditive
  refine ⟨D, ?_, fun s t u hs ht hu h ↦
    (hω.monotoneOn hs (add_nonneg ht hu) h).trans (hD t u ht hu)⟩
  simpa [hω.map_zero] using hD 0 0 le_rfl le_rfl

/-- `ω t = o(t)`, a consequence of condition (d): for each `η > 0` there is `C ≥ 0` with
`ω t ≤ η t + C` for all `t ≥ 0`. -/
theorem exists_le_mul_add (hω : IsBeurlingWeight ω) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ω t ≤ η * t + C := by
  set f : ℝ → ℝ := fun t ↦ ω t / (1 + t ^ 2)
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun a b ha hab ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hω.integrableOn.mono_set fun t ht ↦ ha.trans_lt ht.1)
  have hF := intervalIntegral_tendsto_integral_Ioi 0 hω.integrableOn tendsto_id
  have hsub := (hF.comp (tendsto_id.const_mul_atTop two_pos)).sub hF
  rw [sub_self] at hsub
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hsub.eventually_le_const (by positivity : (0 : ℝ) < η / 5))
  set T := max T₀ 1
  have hTpos : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨ω T, hω.nonneg hTpos.le, fun t ht ↦ ?_⟩
  rcases le_total t T with htT | hTt
  · have := hω.monotoneOn ht hTpos.le htT
    nlinarith
  have ht0 : 0 < t := hTpos.trans_le hTt
  have h1 : 1 ≤ t := (le_max_right _ _).trans hTt
  have h2t : t ≤ 2 * t := by linarith
  have hup : ∫ x in t..2 * t, f x ≤ η / 5 := by
    rw [← intervalIntegral.integral_interval_sub_left (hint 0 (2 * t) le_rfl (by linarith))
      (hint 0 t le_rfl ht0.le)]
    exact hT₀ t ((le_max_left _ _).trans hTt)
  have hlow : ∫ _ in t..2 * t, ω t / (5 * t ^ 2) ≤ ∫ x in t..2 * t, f x := by
    refine intervalIntegral.integral_mono_on h2t intervalIntegrable_const
      (hint _ _ ht0.le h2t) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := ht0.le.trans hx.1
    have hmono := hω.monotoneOn ht0.le hx0 hx.1
    have hsq : 1 + x ^ 2 ≤ 5 * t ^ 2 := by nlinarith [hx.2]
    exact div_le_div₀ (hω.nonneg hx0) hmono (by positivity) hsq
  have hval : ∫ _ in t..2 * t, ω t / (5 * t ^ 2) = ω t / (5 * t) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  have h := hval ▸ hlow.trans hup
  rw [div_le_iff₀ (by positivity)] at h
  have := hω.nonneg hTpos.le
  linarith

/-- `ω t → ∞` as `t → ∞`, by condition (c). -/
theorem tendsto_atTop (hω : IsBeurlingWeight ω) : Tendsto ω atTop atTop := by
  obtain ⟨C, hC⟩ := hω.exists_log_le
  set C' := max C 1
  have hC'pos : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
  have h : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / C') atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).atTop_div_const
      hC'pos
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [div_le_iff₀' hC'pos]
  exact (hC t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω.nonneg (zero_lt_one.trans ht).le))

/-- `0 ≤ p z`. -/
theorem weight_nonneg (hω : IsBeurlingWeight ω) (z : ℂ) : 0 ≤ weight ω z :=
  add_nonneg (abs_nonneg _) (hω.nonneg (norm_nonneg _))

/-- `|Im z| ≤ q z`. -/
theorem abs_im_le_bigWeight (hω : IsBeurlingWeight ω) (z : ℂ) : |z.im| ≤ bigWeight ω z :=
  (le_add_of_nonneg_right (hω.nonneg (norm_nonneg _))).trans (weight_le_bigWeight ω z)

/-- `q z ≤ 1 + p z`. -/
theorem bigWeight_le_one_add (hω : IsBeurlingWeight ω) (z : ℂ) : bigWeight ω z ≤ 1 + weight ω z :=
  max_le (le_add_of_nonneg_right (hω.weight_nonneg z)) (le_add_of_nonneg_left zero_le_one)

/-- `p` is continuous. -/
theorem continuous_weight (hω : IsBeurlingWeight ω) : Continuous (weight ω) :=
  (continuous_abs.comp continuous_im).add
    (hω.continuousOn.comp_continuous continuous_norm fun z ↦ norm_nonneg z)

/-- `q` is continuous. -/
theorem continuous_bigWeight (hω : IsBeurlingWeight ω) : Continuous (bigWeight ω) :=
  continuous_const.max hω.continuous_weight

/-- `p` is Lipschitz at large scale: `p z ≤ p w + K (1 + |z - w|)`. -/
private theorem exists_weight_le_add (hω : IsBeurlingWeight ω) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z w, weight ω z ≤ weight ω w + K * (1 + ‖z - w‖) := by
  obtain ⟨D, hD0, hD⟩ := hω.exists_le_add_add
  obtain ⟨K₀, hK₀, h₀⟩ := hω.exists_le_mul_add one_pos
  refine ⟨2 + K₀ + D, by linarith, fun z w ↦ ?_⟩
  have hd : 0 ≤ ‖z - w‖ := norm_nonneg _
  have him : |z.im| ≤ |w.im| + ‖z - w‖ := by
    have h1 := abs_im_le_norm (z - w)
    rw [sub_im] at h1
    linarith [abs_sub_abs_le_abs_sub z.im w.im]
  have hn : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by linarith [norm_sub_norm_le z w]
  have hsub := hD ‖z‖ ‖w‖ ‖z - w‖ (norm_nonneg _) (norm_nonneg _) hd hn
  have hle := h₀ ‖z - w‖ hd
  have : 0 ≤ (K₀ + D) * ‖z - w‖ := mul_nonneg (add_nonneg hK₀ hD0) hd
  unfold weight
  linarith

/-- `q` is Lipschitz at large scale: `q z ≤ q w + K (1 + |z - w|)`. The comparisons (b), (e) and
(f) follow from this. -/
theorem exists_bigWeight_le_add (hω : IsBeurlingWeight ω) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z w, bigWeight ω z ≤ bigWeight ω w + K * (1 + ‖z - w‖) := by
  obtain ⟨K, hK, h⟩ := hω.exists_weight_le_add
  refine ⟨K, hK, fun z w ↦ max_le ?_ ?_⟩
  · have : 0 ≤ K * (1 + ‖z - w‖) := mul_nonneg (by linarith) (by positivity)
    linarith [one_le_bigWeight ω w]
  · linarith [h z w, weight_le_bigWeight ω w]

/-- Property (e) for `q`: `q z ≤ K q w` if `|z - w| ≤ c q w`, with `K = K(c)`. -/
theorem exists_bigWeight_le_mul (hω : IsBeurlingWeight ω) (c : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z w, ‖z - w‖ ≤ c * bigWeight ω w → bigWeight ω z ≤ K * bigWeight ω w := by
  obtain ⟨K, hK, h⟩ := hω.exists_bigWeight_le_add
  have hKc : 0 ≤ K * |c| := mul_nonneg (by linarith) (abs_nonneg _)
  refine ⟨1 + K + K * |c|, by linarith, fun z w hzw ↦ ?_⟩
  have hq := one_le_bigWeight ω w
  have hd : ‖z - w‖ ≤ |c| * bigWeight ω w :=
    hzw.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (bigWeight_pos ω w).le)
  have h1 := mul_le_mul_of_nonneg_left hd (zero_le_one.trans hK)
  have h2 := mul_le_mul_of_nonneg_left hq (zero_le_one.trans hK)
  linarith [h z w]

/-- Property (f) for `q`: there is `ε > 0` such that `q w ≤ K q z` if `|z - w| ≤ ε q w`. -/
theorem exists_bigWeight_le_mul_of_near (hω : IsBeurlingWeight ω) :
    ∃ ε K : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ K ∧
      ∀ z w, ‖z - w‖ ≤ ε * bigWeight ω w → bigWeight ω w ≤ K * bigWeight ω z := by
  obtain ⟨K, hK, h⟩ := hω.exists_bigWeight_le_add
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨1 / (2 * K), 2 + 2 * K, by positivity, ?_, by linarith, fun z w hzw ↦ ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hzw hK0.le
  have h2 : K * (1 / (2 * K) * bigWeight ω w) = bigWeight ω w / 2 := by field_simp
  have h3 := h w z
  rw [norm_sub_rev] at h3
  have h4 := mul_le_mul_of_nonneg_left (one_le_bigWeight ω z) hK0.le
  linarith

/-- Property (a) for `q`: `log (1 + |z|²) ≤ C q z`. -/
theorem exists_log_le_bigWeight (hω : IsBeurlingWeight ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, Real.log (1 + ‖z‖ ^ 2) ≤ C * bigWeight ω z := by
  obtain ⟨C, hC⟩ := hω.exists_log_le
  have hC' : 0 ≤ max C 1 := zero_le_one.trans (le_max_right _ _)
  refine ⟨2 * max C 1 + 1, by linarith, fun z ↦ ?_⟩
  have hr := norm_nonneg z
  have hq := one_le_bigWeight ω z
  have hCq : 0 ≤ max C 1 * bigWeight ω z := mul_nonneg hC' (bigWeight_pos ω z).le
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖z‖ ^ 2)
    nlinarith
  have hlog : Real.log (1 + ‖z‖ ^ 2) ≤ 2 * Real.log (1 + ‖z‖) := by
    have := Real.log_le_log (by positivity) (by nlinarith : 1 + ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h2 := (hC _ h1).trans
    (mul_le_mul (le_max_left C 1) (apply_norm_le_bigWeight ω z) (hω.nonneg hr) hC')
  nlinarith

/-- The sublevel sets of `p` contain finitely many points of a variety. -/
theorem finite_weight_le (hω : IsBeurlingWeight ω) (X : Variety) (T : ℝ) :
    {a ∈ X.support | weight ω a ≤ T}.Finite := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hω.tendsto_atTop.eventually_gt_atTop T)
  refine (X.finite_inter_closedBall R).subset fun a ha ↦ ⟨ha.1, ?_⟩
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact ((hR ‖a‖ (not_le.1 h).le).trans_le (apply_norm_le_weight ω a)).not_ge ha.2

/-- A multiple of `ω` defines a Beurling weight too. -/
theorem const_mul (hω : IsBeurlingWeight ω) {c : ℝ} (hc : 0 < c) :
    IsBeurlingWeight fun t ↦ c * ω t := by
  obtain ⟨D, hD⟩ := hω.exists_subadditive
  obtain ⟨C, hC⟩ := hω.exists_log_le
  refine ⟨continuousOn_const.mul hω.continuousOn, fun s hs t ht hst ↦
    mul_le_mul_of_nonneg_left (hω.monotoneOn hs ht hst) hc.le, by simp [hω.map_zero],
    ⟨c * D, fun s t hs ht ↦ ?_⟩, ⟨C / c, fun t ht ↦ ?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hD s t hs ht) hc.le
    linarith
  · rw [show C / c * (c * ω t) = C * ω t by field_simp]
    exact hC t ht
  · simp only [mul_div_assoc]
    exact hω.integrableOn.const_mul c

/-- Property (b), p. 3460: `p(ζ) ≤ C p(z) + D` if `|ζ - z| ≤ 1`. -/
theorem property_b (hω : IsBeurlingWeight ω) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ z ζ : ℂ, ‖ζ - z‖ ≤ 1 → weight ω ζ ≤ C * weight ω z + D := by
  obtain ⟨K, hK, h⟩ := hω.exists_weight_le_add
  refine ⟨1, 2 * K, one_pos, by linarith, fun z ζ hz ↦ ?_⟩
  have := mul_le_mul_of_nonneg_left hz (zero_le_one.trans hK)
  linarith [h ζ z]

/-- Property (e), p. 3461, corrected: for each `c > 0` there is `C > 0` with `p(ζ) ≤ C (1 + p(z))`
if `|ζ - z| ≤ c p(z)`. Without the summand `1` it fails near the origin, for instance for
`ω t = √t`. -/
theorem property_e (hω : IsBeurlingWeight ω) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ζ : ℂ, ‖ζ - z‖ ≤ c * weight ω z → weight ω ζ ≤ C * (1 + weight ω z) := by
  obtain ⟨K, hK, h⟩ := hω.exists_weight_le_add
  have hKc : 0 ≤ K * c := mul_nonneg (by linarith) hc.le
  refine ⟨1 + K + K * c, by linarith, fun z ζ hz ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hz (zero_le_one.trans hK)
  have hp := hω.weight_nonneg z
  have h2 : 0 ≤ K * weight ω z := mul_nonneg (by linarith) hp
  linarith [h ζ z]

/-- Property (f), p. 3462, for `1 + p` (it fails for `p` near the origin):
`1 + p(ζ) ≤ (1 + η) (1 + p(z))` if `|z - ζ| ≤ ε (1 + p(ζ))`, with `ε = ε(η)` small. -/
theorem property_f (hω : IsBeurlingWeight ω) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ζ z : ℂ, ‖z - ζ‖ ≤ ε * (1 + weight ω ζ) →
      1 + weight ω ζ ≤ (1 + η) * (1 + weight ω z) := by
  obtain ⟨K, hK, h⟩ := hω.exists_weight_le_add
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  set κ := η / (4 * (1 + η)) with hκ
  have hκ0 : 0 < κ := by positivity
  set T := K / κ with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hω.tendsto_atTop.eventually_ge_atTop T)
  have huc := (isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous
    hω.continuous_weight.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff_le.1 huc η hη
  refine ⟨min (κ / K) (min δ 1 / T), lt_min (by positivity)
    (div_pos (lt_min hδ one_pos) hT0), fun ζ z hz ↦ ?_⟩
  have hPζ : 0 ≤ 1 + weight ω ζ := by linarith [hω.weight_nonneg ζ]
  have hPz : 1 ≤ 1 + weight ω z := by linarith [hω.weight_nonneg z]
  rcases le_or_gt T (1 + weight ω ζ) with hcase | hcase
  · have h1 := h ζ z
    rw [norm_sub_rev] at h1
    have h2 : K * ‖z - ζ‖ ≤ κ * (1 + weight ω ζ) := by
      refine (mul_le_mul_of_nonneg_left (hz.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hPζ)) hK0.le).trans_eq ?_
      field_simp
    have h3 : K ≤ κ * (1 + weight ω ζ) := by
      rw [hT, div_le_iff₀' hκ0] at hcase
      exact hcase
    have h4 : (1 + η) * (1 - 2 * κ) = 1 + η / 2 := by
      rw [hκ]
      field_simp
      ring
    have h5 : (1 + weight ω ζ) * (1 - 2 * κ) ≤ 1 + weight ω z := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 + η)
    have h7 : 0 ≤ η / 2 * (1 + weight ω ζ) := mul_nonneg (by linarith) hPζ
    linear_combination h6 + h7 - (1 + weight ω ζ) * h4
  · have hζR : ‖ζ‖ < R := by
      by_contra hcon
      have h1 := hR ‖ζ‖ (not_lt.1 hcon)
      linarith [apply_norm_le_weight ω ζ]
    have hd : ‖z - ζ‖ ≤ min δ 1 := by
      refine (hz.trans (mul_le_mul (min_le_right _ _) hcase.le hPζ
        (div_nonneg (le_min hδ.le zero_le_one) hT0.le))).trans_eq ?_
      field_simp
    have hzR : ‖z‖ ≤ R + 1 := by
      linarith [norm_sub_norm_le z ζ, hd.trans (min_le_right _ _)]
    have h1 := hδ' ζ (mem_closedBall_zero_iff.2 (by linarith)) z (mem_closedBall_zero_iff.2 hzR)
      (by rw [dist_comm, dist_eq_norm]; exact hd.trans (min_le_left _ _))
    rw [Real.dist_eq] at h1
    have h2 := (le_abs_self _).trans h1
    have h3 := mul_le_mul_of_nonneg_left hPz hη.le
    linarith

/-- Property (g), p. 3462: `ω` does not oscillate much. For `x` large, `ω x / 2 ≤ ω y ≤ 2 ω x` if
`|y - x| < C ω x`. -/
theorem property_g (hω : IsBeurlingWeight ω) {C : ℝ} (hC : 0 < C) :
    ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → ∀ y, |y - x| < C * ω x → ω x / 2 ≤ ω y ∧ ω y ≤ 2 * ω x := by
  obtain ⟨D, -, hD⟩ := hω.exists_le_add_add
  obtain ⟨C₁, -, h₁⟩ := hω.exists_le_mul_add (η := 1 / (4 * C)) (by positivity)
  obtain ⟨C₂, -, h₂⟩ := hω.exists_le_mul_add (η := 1 / (2 * C)) (by positivity)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (hω.tendsto_atTop.eventually_ge_atTop (4 * (C₁ + D)))
  refine ⟨max (max x₁ (2 * C * C₂)) 0, fun x hx y hy ↦ ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨hxx₁, hxC⟩, hx0⟩ := hx
  have hωx := hω.nonneg hx0
  have hbig := hx₁ x hxx₁
  have hCω : 0 ≤ C * ω x := mul_nonneg hC.le hωx
  have hCωx : C * ω x ≤ x := by
    have h := mul_le_mul_of_nonneg_left (h₂ x hx0) hC.le
    have e : C * (1 / (2 * C) * x + C₂) = x / 2 + C * C₂ := by field_simp
    linarith
  have hsmall : ω (C * ω x) ≤ ω x / 4 + C₁ := by
    refine (h₁ _ hCω).trans_eq ?_
    field_simp
  have hy0 : 0 ≤ y := by linarith [(abs_lt.1 hy).1]
  constructor
  · linarith [hD x y (C * ω x) hx0 hy0 hCω (by linarith [(abs_lt.1 hy).1])]
  · linarith [hD y x (C * ω x) hy0 hx0 hCω (by linarith [(abs_lt.1 hy).2])]

end IsBeurlingWeight

/-! ### Examples (p. 3461) -/

/-- `ω t = log (1 + t²)`, the function of the algebra `Ê'(ℝ)`, defines a Beurling weight. -/
theorem isBeurlingWeight_log_one_add_sq : IsBeurlingWeight fun t ↦ Real.log (1 + t ^ 2) := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.log (1 + t ^ 2)) (Ici 0) := fun s hs t _ hst ↦
    Real.log_le_log (by positivity) (by have : (0 : ℝ) ≤ s := hs; gcongr)
  refine ⟨(Continuous.log (by fun_prop) fun t ↦ by positivity).continuousOn, hmono, by simp,
    ⟨Real.log 2, fun s t _ _ ↦ ?_⟩, ⟨1, fun t ht ↦ ?_⟩, ?_⟩
  · rw [← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    nlinarith [sq_nonneg (s - t), sq_nonneg (s * t)]
  · rw [one_mul]
    exact Real.log_le_log (by linarith) (by nlinarith)
  · have h : Integrable fun t : ℝ ↦ 4 * (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
      (integrable_rpow_neg_one_add_norm_sq (by norm_num)).const_mul 4
    refine h.integrableOn.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ ?_)
    have hP : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hlog : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (by nlinarith)
    rw [Real.norm_of_nonneg (div_nonneg hlog hP.le), Real.norm_eq_abs, sq_abs, div_le_iff₀ hP]
    refine (Real.log_le_rpow_div hP.le (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add_one hP.ne']
    norm_num
    ring

/-- The function `log (1 + t²)` is not subadditive, contrary to what p. 3461 suggests. -/
theorem not_subadditive_log_one_add_sq :
    ¬ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      Real.log (1 + (s + t) ^ 2) ≤ Real.log (1 + s ^ 2) + Real.log (1 + t ^ 2) := by
  intro h
  have h1 := h 1 1 zero_le_one zero_le_one
  norm_num at h1
  rw [← Real.log_mul (by norm_num) (by norm_num),
    Real.log_le_log_iff (by norm_num) (by norm_num)] at h1
  norm_num at h1

/-- `ω t = t^γ`, `0 < γ < 1`, defines a Beurling weight. -/
theorem isBeurlingWeight_rpow {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    IsBeurlingWeight fun t ↦ t ^ γ := by
  refine ⟨(Real.continuous_rpow_const h0.le).continuousOn,
    fun s hs t _ hst ↦ Real.rpow_le_rpow hs hst h0.le, Real.zero_rpow h0.ne',
    ⟨0, fun s t hs ht ↦ ?_⟩, ⟨2 ^ γ / γ, fun t ht ↦ ?_⟩, ?_⟩
  · rw [add_zero]
    exact Real.rpow_add_le_add_rpow hs ht h0.le h1.le
  · have ht0 : 0 ≤ t := by linarith
    refine (Real.log_le_rpow_div (by linarith : 0 ≤ 1 + t) h0).trans ?_
    rw [div_mul_eq_mul_div, ← Real.mul_rpow zero_le_two ht0]
    gcongr
    linarith
  · have h : Integrable fun t : ℝ ↦ (1 + ‖t‖ ^ 2) ^ (-(2 - γ) / 2) :=
      integrable_rpow_neg_one_add_norm_sq (by rw [Module.finrank_self, Nat.cast_one]; linarith)
    refine h.integrableOn.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
    have hP : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hP.le), Real.norm_eq_abs,
      sq_abs, div_le_iff₀ hP, ← Real.rpow_add_one hP.ne']
    have e : t ^ γ = (t ^ 2) ^ (γ / 2) := by
      rw [← Real.rpow_natCast_mul ht.le]
      ring_nf
    rw [e, show -(2 - γ) / 2 + 1 = γ / 2 by ring]
    exact Real.rpow_le_rpow (sq_nonneg t) (by linarith) (by linarith)

end MOO
