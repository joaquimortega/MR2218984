/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.TotalWeight
public import BeurlingInterpolation.Sufficiency
public import BeurlingInterpolation.Carleson

/-!
# M18 — Complements: the algebra `A_p`, Remark 6, Claim 11

Statements of the paper that are not needed for Theorem 1 with the present proof.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ} {p : ℂ → ℝ} {X : Variety} {f : ℂ → ℂ}

/-- `|z - b̄|² = |z - b|² + 4 (Im z) (Im b)`. -/
private theorem sq_norm_sub_conj (z b : ℂ) :
    ‖z - conj b‖ ^ 2 = ‖z - b‖ ^ 2 + 4 * z.im * b.im := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im]
  ring

private theorem norm_sub_le_norm_sub_conj {z b : ℂ} (hz : 0 ≤ z.im) (hb : 0 ≤ b.im) :
    ‖z - b‖ ≤ ‖z - conj b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [sq_norm_sub_conj]
  have := mul_nonneg hz hb
  linarith

/-- Beurling weights satisfy (a) and (b), p. 3460. -/
theorem IsBeurlingWeight.isWeight (hω : IsBeurlingWeight ω) : IsWeight (weight ω) := by
  refine ⟨hω.continuous_weight.measurable, hω.weight_nonneg, ?_, hω.property_b⟩
  obtain ⟨C, hC, h⟩ := hω.exists_log_le_bigWeight
  refine ⟨C, C, hC, hC, fun z ↦ (h z).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (hω.bigWeight_le_one_add z) hC.le
  linarith

/-- By (a), `A_p` contains the polynomials (p. 3460). -/
theorem IsWeight.memA_polynomial (hp : IsWeight p) (P : Polynomial ℂ) :
    MemA p fun z ↦ P.eval z := by
  obtain ⟨C, D, hC, hD, hlog⟩ := hp.exists_log_le
  set n := P.natDegree
  set S := ∑ i ∈ Finset.range (n + 1), ‖P.coeff i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨P.differentiable, S * 2 ^ n + 1 + n * D, n * C + 1, by positivity, by positivity,
    fun z ↦ ?_⟩
  have h1 : ‖P.eval z‖ ≤ S * (1 + ‖z‖) ^ n := by
    rw [P.eval_eq_sum_range, hS, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have h2 : 1 + ‖z‖ ≤ 2 * Real.exp (C * p z + D) := by
    have h3 : 1 + ‖z‖ ^ 2 ≤ Real.exp (C * p z + D) :=
      (Real.log_le_iff_le_exp (by positivity)).1 (hlog z)
    nlinarith [sq_nonneg (‖z‖ - 1)]
  have h4 : S * 2 ^ n ≤ Real.exp (S * 2 ^ n + 1) :=
    (le_add_of_nonneg_right zero_le_one).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc ‖P.eval z‖ ≤ S * (2 * Real.exp (C * p z + D)) ^ n :=
        h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 n) hS0)
    _ = S * 2 ^ n * Real.exp (n * D + n * C * p z) := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc S,
          show (n : ℝ) * (C * p z + D) = n * D + n * C * p z by ring]
    _ ≤ Real.exp (S * 2 ^ n + 1) * Real.exp (n * D + (n * C + 1) * p z) := by
        refine mul_le_mul h4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        have := hp.nonneg z
        linarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- By (b), `A_p` is closed under differentiation (p. 3460). -/
theorem MemA.deriv (hp : IsWeight p) (hf : MemA p f) : MemA p (deriv f) := by
  obtain ⟨hd, A, B, hA, hB, hle⟩ := hf
  obtain ⟨C, D, hC, hD, hb⟩ := hp.exists_le_of_near
  have han : AnalyticOnNhd ℂ f univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  refine ⟨fun z ↦ (han.deriv z (mem_univ z)).differentiableAt, A + B * D, B * C,
    by positivity, by positivity, fun z ↦ ?_⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) one_pos hd.diffContOnCl
    (C := Real.exp (A + B * D + B * C * p z)) fun ζ hζ ↦ by
      refine (hle ζ).trans (Real.exp_le_exp.2 ?_)
      have h1 := mul_le_mul_of_nonneg_left (hb z ζ (mem_sphere_iff_norm.1 hζ).le) hB.le
      linarith
  rwa [div_one] at h

/-- For `f ∈ A_p` there are `α, C > 0` with `∑_l |f^{(l)}(z) / l!| ≤ C e^{α p(z)}` (p. 3461). -/
theorem MemA.exists_tsum_le (hp : IsWeight p) (hf : MemA p f) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z,
      ∑' l : ℕ, ENNReal.ofReal ‖iteratedDeriv l f z / (l.factorial : ℂ)‖ ≤
        ENNReal.ofReal (C * Real.exp (α * p z)) := by
  obtain ⟨hd, A, B, -, hB, hle⟩ := hf
  obtain ⟨C, D, hC, -, hb⟩ := hp.exists_le_of_near
  set E := A + B * (C * D + D) with hE
  refine ⟨B * C ^ 2, 2 * Real.exp E, by positivity, by positivity, fun z ↦ ?_⟩
  set M := Real.exp (E + B * C ^ 2 * p z) with hM
  have hsphere : ∀ ζ ∈ sphere z 2, ‖f ζ‖ ≤ M := by
    intro ζ hζ
    rw [mem_sphere_iff_norm] at hζ
    have hhalf : ‖(ζ - z) / 2‖ = 1 := by
      rw [norm_div, hζ, RCLike.norm_ofNat, div_self two_ne_zero]
    have h1 : p ((z + ζ) / 2) ≤ C * p z + D :=
      hb z _ (by rw [show (z + ζ) / 2 - z = (ζ - z) / 2 by ring, hhalf])
    have h2 : p ζ ≤ C * p ((z + ζ) / 2) + D :=
      hb _ ζ (by rw [show ζ - (z + ζ) / 2 = (ζ - z) / 2 by ring, hhalf])
    have h3 := h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left h1 hC.le) D)
    have h4 := mul_le_mul_of_nonneg_left h3 hB.le
    exact (hle ζ).trans (Real.exp_le_exp.2 (by rw [hE]; linarith))
  have hterm : ∀ l : ℕ, ‖iteratedDeriv l f z / (l.factorial : ℂ)‖ ≤ M * (1 / 2) ^ l := by
    intro l
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l two_pos
      hd.diffContOnCl hsphere
    have hl : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
    rw [norm_div, RCLike.norm_natCast, div_le_iff₀ hl]
    refine h.trans_eq ?_
    rw [div_pow, one_pow]
    ring
  have hsum : Summable fun l : ℕ ↦ M * (1 / 2 : ℝ) ^ l := summable_geometric_two.mul_left M
  have hs : Summable fun l : ℕ ↦ ‖iteratedDeriv l f z / (l.factorial : ℂ)‖ :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
  refine ENNReal.ofReal_le_ofReal ((hs.tsum_le_tsum hterm hsum).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_two, hM, Real.exp_add]
  ring

/-- `A_p` is the union of the spaces `A²_{p,α}` (p. 3460). -/
theorem memA_iff_exists_lintegral_lt_top (hp : IsWeight p) (hf : Differentiable ℂ f) :
    MemA p f ↔ ∃ α : ℝ, 0 < α ∧ ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * p z)) < ∞ := by
  constructor
  · rintro ⟨-, A, B, -, hB, hle⟩
    obtain ⟨C, D, hC, _, hlog⟩ := hp.exists_log_le
    refine ⟨2 * B + 2 * C, by positivity, ?_⟩
    have hint : Integrable fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2) :=
      integrable_rpow_neg_one_add_norm_sq (by rw [Complex.finrank_real_complex]; norm_num)
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_)
      (hint.const_mul (Real.exp (2 * A + 2 * D))).lintegral_lt_top
    have h1 : ‖f z‖ ^ 2 ≤ Real.exp (2 * (A + B * p z)) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hle z) 2).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [hlog z]
  · rintro ⟨α, hα, hI⟩
    obtain ⟨C, D, hC, hD, hb⟩ := hp.exists_le_of_near
    set I := ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * p z)) with hIdef
    set M := Real.pi⁻¹ * I.toReal with hM
    have hM0 : 0 ≤ M := by positivity
    refine ⟨hf, M + α * D / 2 + 1, α * C / 2, by positivity, by positivity, fun z ↦ ?_⟩
    set x := α * (C * p z + D) with hx
    have h1 : ∫⁻ w in ball z 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤
        ENNReal.ofReal (Real.exp x) * I := by
      rw [hIdef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_)
        (setLIntegral_le_lintegral _ _)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ?_)
      have h2 := mul_le_mul_of_nonneg_left (hb z w (mem_ball_iff_norm.1 hw).le) hα.le
      rw [hx]
      linarith
    have h3 : ‖f z‖ ^ 2 ≤ M * Real.exp x := by
      have h := (norm_sq_le_lintegral_ball hf z).trans (mul_le_mul_right h1 _)
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne)) h
      rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (Real.exp_pos _).le] at h'
      exact h'.trans_eq (by rw [hM]; ring)
    have h4 : ‖f z‖ ≤ (M + 1) * Real.exp (x / 2) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h3.trans ?_)
      rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ x two_ne_zero]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    refine h4.trans ((mul_le_mul_of_nonneg_right (Real.add_one_le_exp M)
      (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp, hx]
    linarith

/-- **Remark 6**, p. 3463: `∑_λ m_λ log |(z - λ) / (z - λ̄)|⁻¹ = ∫₀¹ n_ℍ(z, t) / t dt`, where
`n_ℍ(z, t)` is the number of points of `Λ ∩ ℍ` in the pseudohyperbolic disc
`|(z - ζ) / (z - ζ̄)| < t`. -/
theorem remark6 (X : Variety) {z : ℂ} (hz : 0 < z.im) (hzX : z ∉ X.support) :
    ∑' a : {a : ℂ // 0 < a.im},
        ENNReal.ofReal (X.mult a * Real.log (‖z - a‖ / ‖z - conj (a : ℂ)‖)⁻¹) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        (∑' a : {a : ℂ // 0 < a.im ∧ ‖z - a‖ / ‖z - conj a‖ < t}, (X.mult a : ℝ≥0∞)) /
          ENNReal.ofReal t := by
  have hcount : Countable X.support := by
    have h : X.support = ⋃ n : ℕ, X.support ∩ closedBall 0 n := by
      rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
    have : X.support.Countable := by
      rw [h]
      exact countable_iUnion fun n ↦ (X.finite_inter_closedBall n).countable
    exact this.to_subtype
  have hrestrict : ∀ (P : ℂ → Prop) (g : ℂ → ℝ≥0∞), (∀ a, X.mult a = 0 → g a = 0) →
      ∑' a : {a : ℂ // P a}, g a = ∑' a : X.support, {a | P a}.indicator g a := by
    intro P g hg
    refine (tsum_subtype {a | P a} g).trans (tsum_subtype_eq_of_support_subset ?_).symm
    intro a ha hm
    refine ha (indicator_apply_eq_zero.2 fun _ ↦ hg a hm)
  rw [hrestrict (fun a ↦ 0 < a.im) (fun a ↦ ENNReal.ofReal
    (X.mult a * Real.log (‖z - a‖ / ‖z - conj a‖)⁻¹)) fun a ha ↦ by simp [ha]]
  have hR : ∀ t : ℝ,
      (∑' a : {a : ℂ // 0 < a.im ∧ ‖z - a‖ / ‖z - conj a‖ < t}, (X.mult a : ℝ≥0∞)) /
          ENNReal.ofReal t =
        ∑' a : X.support, {a : ℂ | 0 < a.im ∧ ‖z - a‖ / ‖z - conj a‖ < t}.indicator
          (fun a ↦ (X.mult a : ℝ≥0∞)) a / ENNReal.ofReal t := by
    intro t
    rw [hrestrict (fun a ↦ 0 < a.im ∧ ‖z - a‖ / ‖z - conj a‖ < t) (fun a ↦ (X.mult a : ℝ≥0∞))
      fun a ha ↦ by simp [ha]]
    simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
  simp only [hR]
  have hmeas : ∀ a : ℂ, Measurable fun t : ℝ ↦
      {a : ℂ | 0 < a.im ∧ ‖z - a‖ / ‖z - conj a‖ < t}.indicator
        (fun a ↦ (X.mult a : ℝ≥0∞)) a / ENNReal.ofReal t := by
    intro a
    refine Measurable.div ?_ ENNReal.measurable_ofReal
    simp only [indicator_apply, mem_ofPred_eq]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const measurable_id)
  rw [lintegral_tsum fun a : X.support ↦ (hmeas a).aemeasurable]
  refine tsum_congr fun ⟨a, ha⟩ ↦ ?_
  by_cases him : 0 < a.im
  swap
  · simp [him]
  set ρ := ‖z - a‖ / ‖z - conj a‖
  have hza : z ≠ a := fun h ↦ hzX (h ▸ ha)
  have hnum : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have hlt : ‖z - a‖ < ‖z - conj a‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [sq_norm_sub_conj]
    have := mul_pos hz him
    linarith
  have hρ0 : 0 < ρ := div_pos hnum (hnum.trans hlt)
  have hρ1 : ρ < 1 := (div_lt_one (hnum.trans hlt)).2 hlt
  have hfun : (fun t : ℝ ↦ {a : ℂ | 0 < a.im ∧ ‖z - a‖ / ‖z - conj a‖ < t}.indicator
        (fun a ↦ (X.mult a : ℝ≥0∞)) a / ENNReal.ofReal t) =
      (Ioi ρ).indicator fun t ↦ (X.mult a : ℝ≥0∞) * ENNReal.ofReal t⁻¹ := by
    funext t
    by_cases ht : ρ < t
    · rw [indicator_of_mem (show a ∈ {a : ℂ | 0 < a.im ∧ ‖z - a‖ / ‖z - conj a‖ < t} from
        ⟨him, ht⟩), indicator_of_mem (mem_Ioi.2 ht), ENNReal.ofReal_inv_of_pos (hρ0.trans ht),
        div_eq_mul_inv]
    · rw [indicator_of_notMem (show a ∉ {a : ℂ | 0 < a.im ∧ ‖z - a‖ / ‖z - conj a‖ < t} from
        fun h : 0 < a.im ∧ ρ < t ↦ ht h.2),
        indicator_of_notMem (show t ∉ Ioi ρ from ht), ENNReal.zero_div]
  have hint : ∫⁻ t in Ioo ρ 1, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log ρ⁻¹) := by
    have hi : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Icc ρ 1) :=
      (continuousOn_inv₀.mono fun t (ht : t ∈ Icc ρ 1) ↦ (hρ0.trans_le ht.1).ne').integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        inv_nonneg.2 (hρ0.trans ht.1).le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ1.le,
      integral_inv_of_pos hρ0 one_pos, one_div]
  have hIoo : Ioi ρ ∩ Ioo 0 1 = Ioo ρ 1 := by
    ext t
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hρ0.trans h.1, h.2⟩⟩
  rw [indicator_of_mem (show a ∈ {a : ℂ | 0 < a.im} from him), hfun,
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hIoo,
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), hint,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Remark 6**, p. 3463: the inequality of Proposition 5 as a lower bound of the Blaschke product
`B_λ` of `X₊ \ {(λ, m_λ)}` at `λ`. The product over finite subsets is enough, since the constant
does not depend on the subset. -/
theorem exists_le_blaschke_prod (hω : IsBeurlingWeight ω) (hX : IsInterpolating (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, 0 < a.im → ∀ F : Finset ℂ,
      (∀ b ∈ F, b ∈ X.support ∧ 0 < b.im ∧ b ≠ a) →
        Real.exp (-C * weight ω a) ≤ ∏ b ∈ F, (‖a - b‖ / ‖a - conj b‖) ^ X.mult b := by
  obtain ⟨C, hC, h⟩ := proposition5 hω hX
  refine ⟨C, hC, fun a ha him F hF ↦ ?_⟩
  have hratio : ∀ b ∈ F, 0 < ‖a - b‖ / ‖a - conj b‖ ∧ ‖a - b‖ / ‖a - conj b‖ ≤ 1 := by
    intro b hb
    obtain ⟨-, hbim, hne⟩ := hF b hb
    have hnum : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    have hle := norm_sub_le_norm_sub_conj him.le hbim.le
    exact ⟨div_pos hnum (hnum.trans_le hle), (div_le_one (hnum.trans_le hle)).2 hle⟩
  set g : ℂ → ℝ := fun b ↦ X.mult b * Real.log (‖a - b‖ / ‖a - conj b‖)⁻¹ with hg
  have hg0 : ∀ b ∈ F, 0 ≤ g b := by
    intro b hb
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rw [Real.log_inv, neg_nonneg]
    exact Real.log_nonpos (hratio b hb).1.le (hratio b hb).2
  have hsum : ∑ b ∈ F, g b ≤ C * weight ω a := by
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (hω.weight_nonneg a))).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg hg0]
    refine le_trans ?_ (h a ha him)
    rw [← Finset.sum_subtype_of_mem (fun b ↦ ENNReal.ofReal (g b))
      (p := fun b : ℂ ↦ 0 < b.im ∧ b ≠ a) fun b hb ↦ (hF b hb).2]
    exact sum_le_tsum _
  have hprod : ∏ b ∈ F, (‖a - b‖ / ‖a - conj b‖) ^ X.mult b = Real.exp (-∑ b ∈ F, g b) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [hg]
    simp only [Real.log_inv, mul_neg, neg_neg]
    rw [Real.exp_natCast_mul, Real.exp_log (hratio b hb).1]
  rw [hprod, Real.exp_le_exp, neg_mul]
  exact neg_le_neg hsum

/-- The pseudohyperbolic disc of p. 3464 is the disc with centre
`Re z + i ((1 + t²) / (1 - t²)) Im z` and radius `(2 t / (1 - t²)) Im z`. -/
theorem setOf_pseudohyperbolic_lt {z : ℂ} (hz : 0 < z.im) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    {ζ : ℂ | 0 < ζ.im ∧ ‖z - ζ‖ / ‖z - conj ζ‖ < t} =
      ball (z.re + ((1 + t ^ 2) / (1 - t ^ 2) * z.im : ℝ) * I) (2 * t / (1 - t ^ 2) * z.im) := by
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  set k := (1 + t ^ 2) / (1 - t ^ 2) with hk
  set r := 2 * t / (1 - t ^ 2) with hr
  have hr0 : 0 < r := div_pos (by positivity) ht2
  have hR : 0 < r * z.im := mul_pos hr0 hz
  set c : ℂ := z.re + (k * z.im : ℝ) * I with hc
  have hcre : c.re = z.re := by simp [hc]
  have hcim : c.im = k * z.im := by
    rw [hc, add_im, ofReal_im, im_ofReal_mul, I_im, zero_add, mul_one]
  have hkey : ∀ ζ : ℂ, ‖z - ζ‖ ^ 2 - (t * ‖z - conj ζ‖) ^ 2 =
      (1 - t ^ 2) * (‖ζ - c‖ ^ 2 - (r * z.im) ^ 2) := by
    intro ζ
    rw [mul_pow]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im, hcre, hcim, hk, hr]
    field_simp
    ring
  have hiff : ∀ ζ : ℂ, 0 < ζ.im → (‖z - ζ‖ / ‖z - conj ζ‖ < t ↔ ‖ζ - c‖ < r * z.im) := by
    intro ζ hζ
    have hden : 0 < ‖z - conj ζ‖ := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
      have := congrArg Complex.im h
      rw [conj_im] at this
      linarith
    rw [div_lt_iff₀ hden, ← pow_lt_pow_iff_left₀ (norm_nonneg _) (mul_nonneg h0.le hden.le)
      two_ne_zero, ← pow_lt_pow_iff_left₀ (norm_nonneg (ζ - c)) hR.le two_ne_zero, ← sub_neg,
      hkey, ← sub_neg (a := ‖ζ - c‖ ^ 2)]
    exact ⟨fun h ↦ neg_of_mul_neg_right h ht2.le, fun h ↦ mul_neg_of_pos_of_neg ht2 h⟩
  ext ζ
  rw [mem_ofPred_eq, mem_ball_iff_norm]
  refine ⟨fun h ↦ (hiff ζ h.1).1 h.2, fun h ↦ ?_⟩
  have hζ : 0 < ζ.im := by
    have h1 := (abs_lt.1 ((abs_im_le_norm (ζ - c)).trans_lt h)).1
    rw [sub_im, hcim] at h1
    have h2 : 0 < k - r := by
      rw [hk, hr, ← sub_div]
      exact div_pos (by nlinarith) ht2
    have h3 := mul_pos h2 hz
    linarith
  exact ⟨hζ, (hiff ζ hζ).2 h⟩

/-- **Claim 11**, p. 3470: under the conditions of Theorem 1, the Blaschke product `B` of `X₊`
satisfies `|B z| ≥ e^{-C q(z)}` on the circles `|z - λ| = δ_λ`. The product over finite subsets is
enough, since `C` does not depend on the subset. -/
theorem claim11 (hω : IsBeurlingWeight ω) (d : LocalData ω X) (hII : ConditionII ω X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, ∀ z, 0 ≤ z.im → ‖z - a‖ = d.δ a → ∀ F : Finset ℂ,
      (∀ b ∈ F, b ∈ X.support ∧ ω ‖b‖ < b.im) →
        Real.exp (-C * bigWeight ω z) ≤ ∏ b ∈ F, (‖z - b‖ / ‖z - conj b‖) ^ X.mult b := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_neg_singularPart_le hω d hII
  obtain ⟨K, hK, hsing⟩ := h ε₀ hε₀ le_rfl
  refine ⟨K, hK, fun a ha z hz hza F hF ↦ ?_⟩
  have hbim : ∀ b ∈ F, 0 < b.im := fun b hb ↦
    (hω.nonneg (norm_nonneg b)).trans_lt (hF b hb).2
  have hfacts : ∀ b ∈ F, 0 < ‖z - b‖ / ‖z - conj b‖ ∧
      linePot b z ≤ 2 * Real.log (‖z - b‖ / ‖z - conj b‖) := by
    intro b hb
    have hzb : z ≠ b := by
      intro h
      rcases eq_or_ne b a with hab | hab
      · rw [h, hab, sub_self, norm_zero] at hza
        exact (d.δ_pos a).ne hza
      · have h1 := d.separated a ha b (hF b hb).1 hab.symm
        rw [norm_sub_rev, ← h, hza] at h1
        linarith [le_max_left (d.δ a) (d.δ z), d.δ_pos a]
    have hzb' : z ≠ conj b := by
      intro h
      have := congrArg Complex.im h
      rw [conj_im] at this
      linarith [hbim b hb]
    have hnum : 0 < ‖z - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hzb)
    have hden : 0 < ‖z - conj b‖ := norm_pos_iff.2 (sub_ne_zero.2 hzb')
    refine ⟨div_pos hnum hden, ?_⟩
    have hle : ‖z - conj b‖ ^ 2 ≤ lineDen b z := by
      refine le_trans ?_ (le_lineDen b z)
      rw [abs_of_nonneg hz, abs_of_pos (hbim b hb), Complex.sq_norm, normSq_apply]
      simp only [sub_re, sub_im, conj_re, conj_im, sub_neg_eq_add, ← sq]
      exact le_rfl
    have hlog := Real.log_le_log (pow_pos hden 2) hle
    rw [Real.log_pow] at hlog
    rw [linePot, Real.log_div hnum.ne' hden.ne', Real.log_pow]
    push_cast at hlog ⊢
    linarith
  have h1 := hsing F (fun b hb ↦ (hF b hb).1) a ha z hza.ge (by linarith [d.δ_pos a])
  have h2 : singularPart ω X ε₀ F z ≤
      2 * ∑ b ∈ F, X.mult b * Real.log (‖z - b‖ / ‖z - conj b‖) := by
    rw [singularPart, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rw [ite_eq_left (by rw [abs_of_pos (hbim b hb)]; exact (hF b hb).2), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hfacts b hb).2 (Nat.cast_nonneg _)
  have hprod : ∏ b ∈ F, (‖z - b‖ / ‖z - conj b‖) ^ X.mult b =
      Real.exp (∑ b ∈ F, X.mult b * Real.log (‖z - b‖ / ‖z - conj b‖)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [Real.exp_natCast_mul, Real.exp_log (hfacts b hb).1]
  rw [hprod, Real.exp_le_exp, neg_mul]
  have h3 := mul_pos hK (bigWeight_pos ω z)
  linarith

end MOO
