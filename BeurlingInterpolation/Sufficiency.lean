/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.TotalWeight
public import BeurlingInterpolation.Dbar.Solve
public import BeurlingInterpolation.SmoothInterpolant
public import BeurlingInterpolation.Stable
import TauCeti.Analysis.Complex.JensenFormula

/-!
# M15 — Sufficiency

Conditions (i) and (ii) of Theorem 1 imply that `X` is `A_p`-interpolating
(`isInterpolating_of_conditionI_of_conditionII`). For a finite subset `F` of `Λ` the smooth
interpolating function `G` of M14 is corrected to `G - U`, where `∂̄U = ∂̄G` is solved with the
weight `Φ + 2 log (1 + |z|²)` and `Φ` is the total weight of M12. The singularities of `Φ` force `U`
to vanish at `F` to the right order, and the bounds do not depend on `F`, so that a normal family
argument gives the interpolation on the whole of `Λ`.

## Implementation notes

In the proofs `H = G - U` is the unknown: it is holomorphic off `F`, and `∫ |G - H|² e^{-ψ} < ∞`
is all that is used of `U`. That `H` extends to an entire function with the right Taylor polynomials
at `F` is deduced from a removable singularity theorem for weighted `L²`
(`exists_extension_of_lintegral_lt_top`).
-/

public noncomputable section

open Set MeasureTheory Metric Filter Laplacian
open scoped ENNReal Topology

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- The `L²` mean-value estimate on a disc of radius `r`. -/
theorem pi_mul_norm_sq_le {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z r)) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖f z‖ ^ 2) ≤
      ∫⁻ w in ball z r, ENNReal.ofReal (‖f w‖ ^ 2) := by
  have h := hf.norm_rpow_le_setAverage_ball hr (p := 2) (by norm_num)
  simp only [Real.rpow_two] at h
  have hc : ContinuousOn (fun w ↦ ‖f w‖ ^ 2) (closedBall z r) := (hf.continuousOn.norm.pow 2)
  have hi : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (ball z r) :=
    (hc.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hv : volume.real (ball z r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball]
    simp [ENNReal.toReal_ofReal hr.le, mul_comm]
  rw [setAverage_eq, hv, smul_eq_mul] at h
  have hp : 0 < Real.pi * r ^ 2 := by positivity
  calc Real.pi * r ^ 2 * ‖f z‖ ^ 2 ≤ Real.pi * r ^ 2 * ((Real.pi * r ^ 2)⁻¹ * _) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- The `L²` mean-value estimate on discs of radius one. -/
theorem norm_sq_le_lintegral_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    ENNReal.ofReal (‖f z‖ ^ 2) ≤
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w in ball z 1, ENNReal.ofReal (‖f w‖ ^ 2) := by
  have h := pi_mul_norm_sq_le (z := z) one_pos (fun w _ ↦ hf.analyticAt w)
  calc _ = ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (Real.pi * 1 ^ 2 * ‖f z‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    _ ≤ _ := by gcongr

/-- The mean-value estimate for a function that is holomorphic in a punctured disc, with the weight
`1 / |w - a|²`. -/
private theorem pi_mul_norm_sq_le_lintegral_div {U : ℂ → ℂ} {a z : ℂ} {r : ℝ}
    (hU : DifferentiableOn ℂ U (ball a r \ {a})) (h0 : 0 < ‖z - a‖) (hz : ‖z - a‖ < r / 2) :
    ENNReal.ofReal (Real.pi * (‖z - a‖ / 2) ^ 2 * ‖U z‖ ^ 2) ≤
      ENNReal.ofReal ((3 * ‖z - a‖ / 2) ^ 2) *
        ∫⁻ w in ball a (2 * ‖z - a‖), ENNReal.ofReal (‖U w‖ ^ 2 / ‖w - a‖ ^ 2) := by
  set t := ‖z - a‖
  have hdist : ∀ w ∈ closedBall z (t / 2), t / 2 ≤ ‖w - a‖ ∧ ‖w - a‖ ≤ 3 * t / 2 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_le_norm_sub_add_norm_sub z w a
    have h2 := norm_sub_le_norm_sub_add_norm_sub w z a
    rw [norm_sub_rev z w] at h1
    exact ⟨by linarith, by linarith⟩
  have han : AnalyticOnNhd ℂ U (closedBall z (t / 2)) := by
    refine (hU.analyticOnNhd (isOpen_ball.sdiff isClosed_singleton)).mono fun w hw ↦ ?_
    have h := hdist w hw
    refine ⟨by rw [mem_ball, dist_eq_norm]; linarith, fun h0 ↦ ?_⟩
    rw [mem_singleton_iff] at h0
    rw [h0, sub_self, norm_zero] at h
    linarith [h.1]
  refine (pi_mul_norm_sq_le (by positivity) han).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_).trans
    (lintegral_mono_set fun w hw ↦ ?_)
  · have h := hdist w (ball_subset_closedBall hw)
    have h0 : 0 < ‖w - a‖ := lt_of_lt_of_le (by positivity) h.1
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc ‖U w‖ ^ 2 = ‖w - a‖ ^ 2 * (‖U w‖ ^ 2 / ‖w - a‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr; exact h.2
  · have h := hdist w (ball_subset_closedBall hw)
    rw [mem_ball, dist_eq_norm]
    linarith

/-- A holomorphic `U` in a punctured disc with `∫ |U|² / |z - a|² < ∞` tends to `0` at `a`. -/
private theorem tendsto_zero_of_lintegral_div_lt_top {U : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hU : DifferentiableOn ℂ U (ball a r \ {a}))
    (hI : ∫⁻ z in ball a r, ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - a‖ ^ 2) < ∞) :
    Tendsto U (𝓝[≠] a) (𝓝 0) := by
  set g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (‖U w‖ ^ 2 / ‖w - a‖ ^ 2)
  have hvol : Tendsto (fun t : ℝ ↦ volume (ball a (2 * t))) (𝓝[>] 0) (𝓝 0) := by
    simp only [Complex.volume_ball]
    have h : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (2 * t)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2
      simpa using ENNReal.tendsto_ofReal (this.mono_left nhdsWithin_le_nhds)
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := 2) h)
      (Or.inr ENNReal.coe_ne_top)
  have hJ : Tendsto (fun t : ℝ ↦ ∫⁻ w in ball a (2 * t), g w ∂volume.restrict (ball a r))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_setLIntegral_zero hI.ne (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hvol (fun _ ↦ zero_le) fun _ ↦ Measure.restrict_apply_le _ _)
  have hn : Tendsto (fun z ↦ ‖z - a‖) (𝓝[≠] a) (𝓝[>] 0) := tendsto_norm_sub_self_nhdsNE a
  have hlim : Tendsto (fun z ↦ 9 / Real.pi *
      (∫⁻ w in ball a (2 * ‖z - a‖), g w ∂volume.restrict (ball a r)).toReal)
      (𝓝[≠] a) (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hJ.comp hn)).const_mul
      (9 / Real.pi)
    simpa [Function.comp_def] using this
  have hsq : Tendsto (fun z ↦ ‖U z‖ ^ 2) (𝓝[≠] a) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ hlim
    have hsmall : ∀ᶠ z in 𝓝[≠] a, ‖z - a‖ < r / 2 :=
      (hn.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
    filter_upwards [hsmall, hn.eventually self_mem_nhdsWithin] with z hz (ht : 0 < ‖z - a‖)
    have hsub : ball a (2 * ‖z - a‖) ⊆ ball a r := ball_subset_ball (by linarith)
    rw [Measure.restrict_restrict_of_subset hsub]
    have hfin : ∫⁻ w in ball a (2 * ‖z - a‖), g w ≠ ∞ :=
      ((lintegral_mono_set hsub).trans_lt hI).ne
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      (pi_mul_norm_sq_le_lintegral_div hU ht hz)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    refine le_of_mul_le_mul_left ?_ (show 0 < ‖z - a‖ ^ 2 / 4 by positivity)
    linear_combination h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- Removable singularities in weighted `L²`: a holomorphic function `u` in a punctured disc with
`∫ |u|² / |z - a|^{2m} < ∞`, `m ≥ 1`, extends holomorphically with a zero of order at least `m`. -/
theorem exists_extension_of_lintegral_lt_top {u : ℂ → ℂ} {a : ℂ} {r : ℝ} {m : ℕ} (hr : 0 < r)
    (hm : m ≠ 0) (hu : DifferentiableOn ℂ u (ball a r \ {a}))
    (hI : ∫⁻ z in ball a r, ENNReal.ofReal (‖u z‖ ^ 2 / ‖z - a‖ ^ (2 * m)) < ∞) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a r) ∧
      ∀ z ∈ ball a r \ {a}, u z = (z - a) ^ m * g z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set U : ℂ → ℂ := fun z ↦ u z / (z - a) ^ k with hUd
  have hU : DifferentiableOn ℂ U (ball a r \ {a}) :=
    hu.div (by fun_prop) fun z hz ↦ pow_ne_zero _ (sub_ne_zero.2 hz.2)
  have h0 : Tendsto U (𝓝[≠] a) (𝓝 0) := by
    refine tendsto_zero_of_lintegral_div_lt_top hr hU
      (lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) hI)
    simp only [hUd, norm_div, norm_pow, div_pow, div_div, ← pow_mul, ← pow_add]
    congr 3
    omega
  set V := Function.update U a 0
  have hVc : ContinuousAt V a := continuousAt_update_same.2 h0
  have hVd : DifferentiableOn ℂ V (ball a r \ {a}) :=
    hU.congr fun z hz ↦ Function.update_of_ne (by simpa using hz.2) _ _
  have hV' := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds a hr)).1 ⟨hVd, hVc⟩
  refine ⟨dslope V a, (Complex.differentiableOn_dslope (ball_mem_nhds a hr)).2 hV', fun z hz ↦ ?_⟩
  have hza : z ≠ a := by simpa using hz.2
  have h1 := sub_smul_dslope V a z
  rw [show V a = 0 from Function.update_self .., sub_zero, smul_eq_mul,
    show V z = U z from Function.update_of_ne hza _ _] at h1
  rw [pow_succ, mul_assoc, h1]
  exact (mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 hza))).symm

/-- `(1 + |z|²)^{-2}` is integrable in the plane. -/
private theorem integrable_inv_one_add_norm_sq_sq :
    Integrable fun z : ℂ ↦ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
    (by rw [Complex.finrank_real_complex]; norm_num)
  refine h.congr (.of_forall fun z ↦ ?_)
  have h0 : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by positivity
  simp only
  rw [show (-4 / 2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h0, Real.rpow_natCast]

/-- `e^{-2 C q} ≤ (1 + |z|²)^{-2}` if `log (1 + |z|²) ≤ C q`. -/
private theorem exp_le_inv_one_add_norm_sq_sq {z : ℂ} {t : ℝ}
    (h : Real.log (1 + ‖z‖ ^ 2) * 2 ≤ -t) : Real.exp t ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
  have h0 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [← Real.exp_log (inv_pos.2 (pow_pos h0 2)), Real.exp_le_exp, Real.log_inv, Real.log_pow]
  push_cast
  linarith

/-- Step 1: the smooth interpolating function and its bounds. -/
private theorem exists_smooth_step (hω : IsBeurlingWeight ω) (d : LocalData ω X) (α : ℝ) :
    ∃ K₃ KG : ℝ, 0 < K₃ ∧ ∀ F : Finset ℂ, ↑F ⊆ X.support → ∀ v : ℂ → ℕ → ℂ,
      (∀ a ∈ F, ∑ l ∈ Finset.range (X.mult a), ‖v a l‖ ≤ Real.exp (α * bigWeight ω a)) →
        ∃ G : ℂ → ℂ, ContDiff ℝ 1 G ∧
          (∀ a ∈ F, ∀ z ∈ closedBall a (d.δ a),
            G z = ∑ l ∈ Finset.range (X.mult a), v a l * (z - a) ^ l) ∧
          (∀ z, ‖G z‖ ^ 2 ≤ Real.exp (K₃ * bigWeight ω z)) ∧
          ∀ z, dbar G z = 0 ∨ (∃ a ∈ F, d.δ a ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ 2 * d.δ a) ∧
            ‖dbar G z‖ ^ 2 ≤ KG ^ 2 * Real.exp (K₃ * bigWeight ω z) := by
  obtain ⟨KG, hKG, hsm⟩ := exists_smooth_interpolant
  obtain ⟨K₁, hK₁, hq⟩ := hω.exists_bigWeight_le_mul 1
  have hC := d.one_le_C
  have hC' : 0 < d.C + |α| := by have := abs_nonneg α; linarith
  refine ⟨2 * K₁ * (d.C + |α|), KG, by have : 0 < K₁ := (by linarith); positivity,
    fun F hF v hv ↦ ?_⟩
  obtain ⟨G, hG, hGP, hGz, hGd⟩ := hsm F X.mult d.δ v (fun a _ ↦ ⟨d.δ_pos a, d.δ_le a⟩)
    fun a ha b hb hab ↦ d.separated a (hF ha) b (hF hb) hab
  have hnear : ∀ a z, ‖z - a‖ ≤ 2 * d.δ a → bigWeight ω a ≤ K₁ * bigWeight ω z := by
    intro a z h
    refine hq a z ?_
    rw [norm_sub_rev, one_mul]
    linarith [d.δ_le a, one_le_bigWeight ω z]
  have hsum : ∀ a ∈ F, ∑ l ∈ Finset.range (X.mult a), ‖v a l‖ ≤
      Real.exp (|α| * bigWeight ω a) := fun a ha ↦ (hv a ha).trans <| Real.exp_le_exp.2 <|
    mul_le_mul_of_nonneg_right (le_abs_self α) (bigWeight_pos ω a).le
  have hsq : ∀ z : ℂ, Real.exp (K₁ * (d.C + |α|) * bigWeight ω z) ^ 2 =
      Real.exp (2 * K₁ * (d.C + |α|) * bigWeight ω z) := fun z ↦ by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  refine ⟨G, hG, hGP, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [← hsq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    obtain h | ⟨a, ha, haz, h⟩ := hGz z
    · rw [h, norm_zero]; positivity
    refine h.trans ((hsum a ha).trans (Real.exp_le_exp.2 ?_))
    have h1 := mul_le_mul_of_nonneg_left (hnear a z haz) (abs_nonneg α)
    have h2 : 0 ≤ K₁ * d.C * bigWeight ω z :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (bigWeight_pos ω z).le
    linear_combination h1 + h2
  · obtain h | ⟨a, ha, h1, h2, h⟩ := hGd z
    · exact .inl h
    refine .inr ⟨⟨a, ha, h1, h2⟩, ?_⟩
    rw [← hsq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (h.trans ?_) 2
    have hδ := d.δ_pos a
    have hm : (1 : ℝ) ≤ X.mult a := by
      exact_mod_cast X.mult_pos (hF ha)
    have hlog : 0 ≤ Real.log (1 / d.δ a) :=
      Real.log_nonneg ((one_le_div hδ).2 (by linarith [d.δ_le a]))
    have hinv : 1 / d.δ a ≤ Real.exp (d.C * bigWeight ω a) := by
      rw [← Real.exp_log (one_div_pos.2 hδ), Real.exp_le_exp]
      exact (le_mul_of_one_le_left hlog hm).trans (d.mult_mul_log_le a (hF ha))
    calc KG / d.δ a * ∑ l ∈ Finset.range (X.mult a), ‖v a l‖
        = KG * (1 / d.δ a * ∑ l ∈ Finset.range (X.mult a), ‖v a l‖) := by ring
      _ ≤ KG * (Real.exp (d.C * bigWeight ω a) * Real.exp (|α| * bigWeight ω a)) := by
          gcongr
          exact hsum a ha
      _ ≤ KG * Real.exp (K₁ * (d.C + |α|) * bigWeight ω z) := by
          rw [← Real.exp_add]
          gcongr
          have := mul_le_mul_of_nonneg_left (hnear a z h2) hC'.le
          linear_combination this

/-- Steps 2 and 3: Hörmander's theorem with the weight `Φ + 2 log (1 + |z|²)`. -/
private theorem exists_holomorphic_step {F : Finset ℂ} {Φ : ℂ → ℝ} {G : ℂ → ℂ} {KG : ℝ}
    (hΦ : ContDiffOn ℝ 2 Φ (↑F : Set ℂ)ᶜ) (hΔ : ∀ z ∉ F, 0 ≤ Δ Φ z) (hG : ContDiff ℝ 1 G)
    (hd : ∀ z, dbar G z = 0 ∨ ‖dbar G z‖ ^ 2 * Real.exp (-Φ z) ≤
      KG ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (↑F : Set ℂ)ᶜ ∧
      ∫⁻ z in (↑F : Set ℂ)ᶜ, ENNReal.ofReal
          (‖G z - H z‖ ^ 2 * Real.exp (-(Φ z + 2 * Real.log (1 + ‖z‖ ^ 2)))) ≤
        ENNReal.ofReal (KG ^ 2 / 2 * ∫ z : ℂ, ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) := by
  set ℓ : ℂ → ℝ := fun z ↦ Real.log (1 + ‖z‖ ^ 2) with hℓ
  have hpos : ∀ z : ℂ, (0 : ℝ) < 1 + ‖z‖ ^ 2 := fun z ↦ by positivity
  have hℓc : ContDiff ℝ 2 ℓ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun z ↦ (hpos z).ne'
  have hΩ : IsOpen ((↑F : Set ℂ)ᶜ) := F.finite_toSet.isClosed.isOpen_compl
  set ψ : ℂ → ℝ := Φ + (ℓ + ℓ) with hψd
  have hψe : ∀ z, ψ z = Φ z + 2 * Real.log (1 + ‖z‖ ^ 2) := fun z ↦ by
    simp only [hψd, hℓ, Pi.add_apply]; ring
  set Λ : ℂ → ℝ := fun z ↦ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ with hΛ
  have hΛ0 : ∀ z, 0 < Λ z := fun z ↦ by have := hpos z; positivity
  have hΛc : Continuous Λ :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) fun z ↦ (pow_pos (hpos z) 2).ne')
  have hψc : ContDiffOn ℝ 2 ψ (↑F : Set ℂ)ᶜ := hΦ.add (hℓc.add hℓc).contDiffOn
  have hΛψ : ∀ z ∈ (↑F : Set ℂ)ᶜ, 4 * Λ z ≤ Δ ψ z := by
    intro z hz
    have h1 : ContDiffAt ℝ 2 Φ z := hΦ.contDiffAt (hΩ.mem_nhds hz)
    have h2 : ContDiffAt ℝ 2 ℓ z := hℓc.contDiffAt
    have e1 : Δ ψ z = Δ Φ z + Δ (ℓ + ℓ) z := h1.laplacian_add (h2.add h2)
    have e2 : Δ ℓ z = 4 / (1 + ‖z‖ ^ 2) ^ 2 := laplacian_log_one_add_norm_sq z
    rw [e1, h2.laplacian_add h2, e2, hΛ]
    have := hΔ z (by simpa using hz)
    simp only [div_eq_mul_inv]
    linarith
  have hb : ∀ z, ‖dbar G z‖ ^ 2 * Real.exp (-ψ z) / Λ z ≤
      KG ^ 2 / 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    intro z
    have h0 := hpos z
    obtain h | h := hd z
    · rw [h, norm_zero, zero_pow two_ne_zero, zero_mul, zero_div]; positivity
    have he : Real.exp (-ψ z) = Real.exp (-Φ z) * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
      rw [hψe, neg_add, Real.exp_add, ← Real.log_rpow h0, Real.exp_neg (Real.log _),
        Real.exp_log (Real.rpow_pos_of_pos h0 _), Real.rpow_two]
    have : ‖dbar G z‖ ^ 2 * Real.exp (-ψ z) / Λ z = ‖dbar G z‖ ^ 2 * Real.exp (-Φ z) / 2 := by
      rw [he, hΛ]; field_simp
    rw [this]
    linear_combination h / 2
  have hle : ∫⁻ z in (↑F : Set ℂ)ᶜ,
        ENNReal.ofReal (‖dbar G z‖ ^ 2 * Real.exp (-ψ z) / Λ z) ≤
      ENNReal.ofReal (KG ^ 2 / 2 * ∫ z : ℂ, ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      (integrable_inv_one_add_norm_sq_sq.const_mul _)
      (.of_forall fun z ↦ by have := hpos z; positivity)]
    exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hb z)
  obtain ⟨H, hH, h⟩ := exists_holomorphic_lintegral_sub_le hΩ hψc hΛc.continuousOn
    (fun z _ ↦ hΛ0 z) hΛψ hG (hle.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨H, hH, by simpa only [hψe] using h.trans hle⟩

/-- Step 4: the singularity of the weight forces `H - P` to vanish to order `m` at `a`. -/
private theorem exists_zero_step {F : Finset ℂ} {a : ℂ} {m : ℕ} (hm : m ≠ 0) {G H P : ℂ → ℂ}
    {ψ : ℂ → ℝ} {c : ℝ} (hP : Differentiable ℂ P) (hG : ∀ᶠ z in 𝓝 a, G z = P z)
    (hH : DifferentiableOn ℂ H (↑F : Set ℂ)ᶜ)
    (hψ : ∀ᶠ z in 𝓝[≠] a, ψ z ≤ m * Real.log (‖z - a‖ ^ 2) + c)
    (hI : ∫⁻ z in (↑F : Set ℂ)ᶜ, ENNReal.ofReal (‖G z - H z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    ∃ (g : ℂ → ℂ) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ g (ball a r) ∧
      ∀ z ∈ ball a r, z ≠ a → z ∉ F ∧ H z - P z = (z - a) ^ m * g z := by
  have hF : ∀ᶠ z in 𝓝 a, z ∉ (↑F : Set ℂ) \ {a} :=
    (F.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  rw [eventually_nhdsWithin_iff] at hψ
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hG.and (hψ.and hF))
  have hnF : ∀ z ∈ ball a r \ {a}, z ∈ (↑F : Set ℂ)ᶜ := fun z hz h0 ↦
    (h z hz.1).2.2 ⟨h0, hz.2⟩
  have hu : DifferentiableOn ℂ (fun z ↦ H z - P z) (ball a r \ {a}) :=
    (hH.mono hnF).sub hP.differentiableOn
  have hint : ∫⁻ z in ball a r, ENNReal.ofReal (‖H z - P z‖ ^ 2 / ‖z - a‖ ^ (2 * m)) < ∞ := by
    have hb : ∀ᵐ z ∂volume.restrict (ball a r),
        ENNReal.ofReal (‖H z - P z‖ ^ 2 / ‖z - a‖ ^ (2 * m)) ≤ ENNReal.ofReal (Real.exp c) *
          (↑F : Set ℂ)ᶜ.indicator
            (fun w ↦ ENNReal.ofReal (‖G w - H w‖ ^ 2 * Real.exp (-ψ w))) z := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (Measure.ae_ne volume a)] with z hz hza
      have h0 : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
      rw [indicator_of_mem (hnF z ⟨hz, hza⟩), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        (h z hz).1, norm_sub_rev (P z)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : Real.exp (ψ z) ≤ ‖z - a‖ ^ (2 * m) * Real.exp c := by
        refine (Real.exp_le_exp.2 ((h z hz).2.1 hza)).trans_eq ?_
        rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity), ← pow_mul]
      rw [div_le_iff₀ (by positivity), Real.exp_neg]
      have h2 : 1 ≤ Real.exp c * (Real.exp (ψ z))⁻¹ * ‖z - a‖ ^ (2 * m) := by
        rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), mul_comm (Real.exp c)]
        exact h1
      exact (le_mul_of_one_le_right (sq_nonneg ‖H z - P z‖) h2).trans_eq (by ring)
    refine (lintegral_mono_ae hb).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    rwa [lintegral_indicator F.finite_toSet.isClosed.isOpen_compl.measurableSet]
  obtain ⟨g, hg, he⟩ := exists_extension_of_lintegral_lt_top hr hm hu hint
  exact ⟨g, r, hr, hg, fun z hz hza ↦ ⟨hnF z ⟨hz, hza⟩, he z ⟨hz, hza⟩⟩⟩

/-- The Taylor coefficients at `a` of a polynomial in `z - a`, up to a term of order `m`. -/
private theorem iteratedDeriv_sum_add_pow_mul {a : ℂ} {m l : ℕ} {w : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g a) (hl : l < m) :
    iteratedDeriv l (fun z ↦ (∑ j ∈ Finset.range m, w j * (z - a) ^ j) + (z - a) ^ m * g z) a /
      (l.factorial : ℂ) = w l := by
  have hP : ContDiffAt ℂ l (fun z ↦ ∑ j ∈ Finset.range m, w j * (z - a) ^ j) a := by fun_prop
  have hR : AnalyticAt ℂ (fun z ↦ (z - a) ^ m * g z) a := by fun_prop
  have h0 : iteratedDeriv l (fun z ↦ (z - a) ^ m * g z) a = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).1
      ((natCast_le_analyticOrderAt hR).2 ⟨g, hg, .of_forall fun _ ↦ rfl⟩) l hl
  have hj : ∀ j, iteratedDeriv l (fun z ↦ w j * (z - a) ^ j) a =
      if l = j then w j * l.factorial else 0 := by
    intro j
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const l (fun z : ℂ ↦ z ^ j) a]
    simp only [sub_self, iteratedDeriv_fun_pow_zero]
    split_ifs with h
    · rw [h]
    · simp
  rw [iteratedDeriv_fun_add hP hR.contDiffAt, h0, add_zero,
    iteratedDeriv_fun_sum fun j _ ↦ by fun_prop]
  simp only [hj, Finset.sum_ite_eq, Finset.mem_range, ite_eq_left hl]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 l.factorial_ne_zero)

/-- Step 4, continued: the function `H`, completed by the values at the points of `F`, is entire and
solves the interpolation problem on `F`. -/
private theorem exists_entire_step {F : Finset ℂ} {m : ℂ → ℕ} {H : ℂ → ℂ} {v : ℂ → ℕ → ℂ}
    (hm : ∀ a ∈ F, m a ≠ 0) (hH : DifferentiableOn ℂ H (↑F : Set ℂ)ᶜ)
    (h : ∀ a ∈ F, ∃ (g : ℂ → ℂ) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ g (ball a r) ∧
      ∀ z ∈ ball a r, z ≠ a → z ∉ F ∧
        H z - ∑ l ∈ Finset.range (m a), v a l * (z - a) ^ l = (z - a) ^ m a * g z) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z ∉ F, f z = H z) ∧
      ∀ a ∈ F, ∀ l < m a, iteratedDeriv l f a / (l.factorial : ℂ) = v a l := by
  classical
  set f : ℂ → ℂ := fun z ↦ if z ∈ F then v z 0 else H z with hf
  have hfH : ∀ z ∉ F, f z = H z := fun z hz ↦ ite_eq_right hz
  have hloc : ∀ a ∈ F, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      f =ᶠ[𝓝 a] fun z ↦ (∑ l ∈ Finset.range (m a), v a l * (z - a) ^ l) +
        (z - a) ^ m a * g z := by
    intro a ha
    obtain ⟨g, r, hr, hg, he⟩ := h a ha
    refine ⟨g, hg.analyticAt (ball_mem_nhds a hr), ?_⟩
    filter_upwards [ball_mem_nhds a hr] with z hz
    by_cases hza : z = a
    · subst hza
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero (hm z ha)))
        fun j _ hj ↦ by rw [sub_self, zero_pow hj, mul_zero]]
      simp [hf, ha, zero_pow (hm z ha)]
    · obtain ⟨hzF, he⟩ := he z hz hza
      rw [hfH z hzF, ← he, add_sub_cancel]
  refine ⟨f, fun z ↦ ?_, hfH, fun a ha l hl ↦ ?_⟩
  · by_cases hz : z ∈ F
    · obtain ⟨g, hg, he⟩ := hloc z hz
      refine (DifferentiableAt.congr_of_eventuallyEq ?_ he)
      have := hg.differentiableAt
      fun_prop
    · have hΩ : (↑F : Set ℂ)ᶜ ∈ 𝓝 z := F.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
      refine (hH.differentiableAt hΩ).congr_of_eventuallyEq ?_
      filter_upwards [hΩ] with w hw using hfH w hw
  · obtain ⟨g, hg, he⟩ := hloc a ha
    rw [he.iteratedDeriv_eq l]
    exact iteratedDeriv_sum_add_pow_mul hg hl

/-- Step 5: growth of an entire function from a weighted `L²` bound of its distance to `G`. -/
private theorem norm_le_step {q ψ : ℂ → ℝ} {f G H : ℂ → ℂ} {F : Finset ℂ}
    {K₁ K₆ J : ℝ} (hf : Differentiable ℂ f) (hfH : ∀ z ∉ F, f z = H z)
    (hJ : 0 ≤ J) (hK₆ : 0 ≤ K₆) (hq : ∀ z w, ‖w - z‖ ≤ 1 → q w ≤ K₁ * q z)
    (hGq : ∀ z, ‖G z‖ ^ 2 * Real.exp (-(K₆ * q z)) ≤ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹)
    (hψq : ∀ z ∉ F, ψ z ≤ K₆ * q z)
    (hI : ∫⁻ z in (↑F : Set ℂ)ᶜ, ENNReal.ofReal (‖G z - H z‖ ^ 2 * Real.exp (-ψ z)) ≤
      ENNReal.ofReal J) (z : ℂ) :
    ‖f z‖ ≤ √(Real.pi⁻¹ * (2 * (∫ z : ℂ, ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) + 2 * J)) *
      Real.exp (K₆ * K₁ / 2 * q z) := by
  set I := ∫ z : ℂ, ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ with hId
  have : 0 ≤ I := integral_nonneg fun z ↦ by positivity
  set w : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * Real.exp (-(K₆ * q z)) with hw
  have hΩm : MeasurableSet ((↑F : Set ℂ)ᶜ) := F.finite_toSet.isClosed.isOpen_compl.measurableSet
  have hGm : Measurable fun z : ℂ ↦ ENNReal.ofReal (2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) := by fun_prop
  have hint : ∫⁻ z, ENNReal.ofReal (w z) ≤ ENNReal.ofReal (2 * I + 2 * J) := by
    have hb : ∀ᵐ z, ENNReal.ofReal (w z) ≤ ENNReal.ofReal (2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹) +
        ENNReal.ofReal 2 * (↑F : Set ℂ)ᶜ.indicator
          (fun z ↦ ENNReal.ofReal (‖G z - H z‖ ^ 2 * Real.exp (-ψ z))) z := by
      filter_upwards [F.finite_toSet.countable.ae_notMem volume] with z hz
      rw [indicator_of_mem (mem_compl hz), ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖f z‖ ^ 2 ≤ 2 * ‖G z‖ ^ 2 + 2 * ‖G z - H z‖ ^ 2 := by
        have h := norm_sub_le (G z) (G z - H z)
        rw [sub_sub_cancel] at h
        rw [hfH z hz]
        nlinarith [norm_nonneg (H z), sq_nonneg (‖G z‖ - ‖G z - H z‖)]
      have h2 : Real.exp (-(K₆ * q z)) ≤ Real.exp (-ψ z) :=
        Real.exp_le_exp.2 (neg_le_neg (hψq z hz))
      calc w z ≤ (2 * ‖G z‖ ^ 2 + 2 * ‖G z - H z‖ ^ 2) * Real.exp (-(K₆ * q z)) := by
            simp only [hw]; gcongr
        _ = 2 * (‖G z‖ ^ 2 * Real.exp (-(K₆ * q z))) +
            2 * (‖G z - H z‖ ^ 2 * Real.exp (-(K₆ * q z))) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hGq z) zero_le_two)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) zero_le_two)
    refine (lintegral_mono_ae hb).trans ?_
    rw [lintegral_add_left hGm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator hΩm, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2) (q := J) zero_le_two]
    refine add_le_add (le_of_eq ?_) (by gcongr)
    rw [hId, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      (integrable_inv_one_add_norm_sq_sq.const_mul _) (.of_forall fun z ↦ by positivity)]
  have hball : ∫⁻ y in ball z 1, ENNReal.ofReal (‖f y‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp (K₆ * K₁ * q z) * (2 * I + 2 * J)) := by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine le_trans ?_ (mul_le_mul_right hint _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mem_ball, dist_eq_norm] at hy
    have h1 : K₆ * q y ≤ K₆ * K₁ * q z := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hq z y hy.le) hK₆
    have h2 : 1 ≤ Real.exp (K₆ * K₁ * q z) * Real.exp (-(K₆ * q y)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    exact (le_mul_of_one_le_right (sq_nonneg ‖f y‖) h2).trans_eq (by rw [hw]; ring)
  have h := (norm_sq_le_lintegral_ball hf z).trans (mul_le_mul_right hball _)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have he : Real.exp (K₆ * K₁ / 2 * q z) ^ 2 = Real.exp (K₆ * K₁ * q z) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), he]
  exact h.trans_eq (by ring)

/-- Interpolation on the finite subsets of `Λ`, with bounds that do not depend on the subset. -/
theorem exists_interpolant_finset (hω : IsBeurlingWeight ω) (d : LocalData ω X)
    (hII : ConditionII ω X) (α : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : Finset ℂ, ↑F ⊆ X.support → ∀ v : ℂ → ℕ → ℂ,
      (∀ a ∈ F, ∑ l ∈ Finset.range (X.mult a), ‖v a l‖ ≤ Real.exp (α * bigWeight ω a)) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ M * Real.exp (M * bigWeight ω z)) ∧
          ∀ a ∈ F, ∀ l < X.mult a, iteratedDeriv l f a / (l.factorial : ℂ) = v a l := by
  obtain ⟨K₃, KG, hK₃, hS⟩ := exists_smooth_step hω d α
  obtain ⟨β₀, K, _, _, hW⟩ := exists_total_weight hω d hII
  obtain ⟨Ca, hCa, hlog⟩ := hω.exists_log_le_bigWeight
  obtain ⟨K₁, _, hq⟩ := hω.exists_bigWeight_le_mul 1
  set β := max β₀ (K + K₃ + 2 * Ca)
  set K₆ := max (K * β + 2 * Ca) (K₃ + 2 * Ca)
  have hK₆ : 0 < K₆ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set I := ∫ z : ℂ, ((1 + ‖z‖ ^ 2) ^ 2)⁻¹
  have : 0 ≤ I := integral_nonneg fun z ↦ by positivity
  set J := KG ^ 2 / 2 * I
  have hJ : 0 ≤ J := by positivity
  set A := √(Real.pi⁻¹ * (2 * I + 2 * J))
  set B := K₆ * K₁ / 2
  refine ⟨max 1 (max A B), lt_max_of_lt_left one_pos, fun F hF v hv ↦ ?_⟩
  obtain ⟨G, hG, hGP, hGb, hGd⟩ := hS F hF v hv
  obtain ⟨Φ, hΦ, hΔ, hΦle, hΦge, hΦsing⟩ := hW β (le_max_left _ _) F hF
  have hq0 := bigWeight_pos ω
  have hd : ∀ z, dbar G z = 0 ∨ ‖dbar G z‖ ^ 2 * Real.exp (-Φ z) ≤
      KG ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    intro z
    obtain h | ⟨⟨a, ha, h1, h2⟩, h⟩ := hGd z
    · exact .inl h
    refine .inr ?_
    refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    refine exp_le_inv_one_add_norm_sq_sq ?_
    have h3 := hΦge a ha z h1 h2
    have h4 : (K₃ + 2 * Ca) * bigWeight ω z ≤ (β - K) * bigWeight ω z := by
      have : K + K₃ + 2 * Ca ≤ β := le_max_right _ _
      exact mul_le_mul_of_nonneg_right (by linarith) (hq0 z).le
    linarith [hlog z]
  obtain ⟨H, hH, hHI⟩ := exists_holomorphic_step hΦ hΔ hG hd
  have hm : ∀ a ∈ F, X.mult a ≠ 0 := fun a ha ↦ (X.mult_pos (hF ha)).ne'
  obtain ⟨f, hf, hfH, hfv⟩ := exists_entire_step (m := X.mult) (v := v) hm hH fun a ha ↦ by
    obtain ⟨c, hc⟩ := hΦsing a ha
    have hℓ : Continuous fun z : ℂ ↦ 2 * Real.log (1 + ‖z‖ ^ 2) :=
      continuous_const.mul (Continuous.log (by fun_prop) fun z ↦ by positivity)
    refine exists_zero_step (G := G) (ψ := fun z ↦ Φ z + 2 * Real.log (1 + ‖z‖ ^ 2))
      (c := c + (2 * Real.log (1 + ‖a‖ ^ 2) + 1)) (hm a ha) (by fun_prop) ?_ hH ?_
      (hHI.trans_lt ENNReal.ofReal_lt_top)
    · filter_upwards [closedBall_mem_nhds a (d.δ_pos a)] with z hz using hGP a ha z hz
    · have h1 : ∀ᶠ z in 𝓝 a, 2 * Real.log (1 + ‖z‖ ^ 2) <
          2 * Real.log (1 + ‖a‖ ^ 2) + 1 := hℓ.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [hc, h1.filter_mono nhdsWithin_le_nhds] with z h2 h3
      linarith
  refine ⟨f, hf, fun z ↦ ?_, hfv⟩
  have h := norm_le_step (q := bigWeight ω) (K₁ := K₁) (K₆ := K₆) hf hfH hJ hK₆.le
    (fun z w h ↦ hq w z (h.trans (by rw [one_mul]; exact one_le_bigWeight ω z)))
    (fun z ↦ ?_) (fun z hz ↦ ?_) hHI z
  · refine h.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        (le_max_right _ _)) (hq0 z).le)) (Real.exp_nonneg _)
      (zero_le_one.trans (le_max_left _ _)))
  · refine (mul_le_mul_of_nonneg_right (hGb z) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine exp_le_inv_one_add_norm_sq_sq ?_
    have : (K₃ + 2 * Ca) * bigWeight ω z ≤ K₆ * bigWeight ω z :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hq0 z).le
    linarith [hlog z]
  · have : (K * β + 2 * Ca) * bigWeight ω z ≤ K₆ * bigWeight ω z :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hq0 z).le
    linarith [hΦle z hz, hlog z]

/-- The sufficiency of the conditions of Theorem 1. -/
theorem isInterpolating_of_conditionI_of_conditionII (hω : IsBeurlingWeight ω)
    (hI : ConditionI (weight ω) X) (hII : ConditionII ω X) : IsInterpolating (weight ω) X := by
  obtain ⟨d⟩ := hI.nonempty_localData hω
  intro v ⟨α, C, hα, hv⟩
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  obtain ⟨M, hM, hfin⟩ := exists_interpolant_finset hω d hII (α + Real.log C')
  have hsum : ∀ a ∈ X.support, ∑ l ∈ Finset.range (X.mult a), ‖v a l‖ ≤
      Real.exp ((α + Real.log C') * bigWeight ω a) := by
    intro a ha
    have h := hv a ha
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_nonneg _)).trans ?_)
    rw [← hC', ← Real.exp_log (zero_lt_one.trans_le hC'1), ← Real.exp_add, Real.exp_le_exp,
      Real.log_exp]
    have h1 := mul_le_mul_of_nonneg_left (weight_le_bigWeight ω a) hα.le
    have h2 := le_mul_of_one_le_right (Real.log_nonneg hC'1) (one_le_bigWeight ω a)
    linarith
  have hBb : ∀ R : ℝ, BddAbove
      ((fun z ↦ M * Real.exp (M * bigWeight ω z)) '' closedBall 0 R) := fun R ↦ by
    have := hω.continuous_bigWeight
    exact (isCompact_closedBall 0 R).bddAbove_image (by fun_prop)
  obtain ⟨f, hf, hfb, hfv⟩ := exists_interpolates_of_finset hBb fun F hF ↦
    hfin F hF v fun a ha ↦ hsum a (hF ha)
  refine ⟨f, ⟨hf, 2 * M, M, by positivity, hM, fun z ↦ (hfb z).trans ?_⟩, hfv⟩
  have hMe : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  refine (mul_le_mul_of_nonneg_right hMe (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left (hω.bigWeight_le_one_add z) hM.le
  linarith

end MOO
