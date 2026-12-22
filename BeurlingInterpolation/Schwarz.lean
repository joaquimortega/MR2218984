/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Analytic.ExtractZeros
public import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# M04 — Jensen-type inequalities from the Schwarz lemma

The paper applies Jensen's formula in a disc (Theorem 4) and in the half-plane (Proposition 5). Only
the inequality for finitely many zeros is needed, and it is the Schwarz lemma with several zeros.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

/-- Division of an entire function by a power: if `f` vanishes at `a` to order `k`, then
`f z = (z - a)^k g z`, `g a` is the `k`-th Taylor coefficient of `f`, and the zeros of `f` and `g`
off `a` are the same. -/
theorem exists_eq_sub_pow_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (k : ℕ)
    (h : ∀ l < k, iteratedDeriv l f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, f z = (z - a) ^ k * g z) ∧
      g a = iteratedDeriv k f a / (k.factorial : ℂ) ∧
      ∀ b, b ≠ a → analyticOrderAt g b = analyticOrderAt f b := by
  have hfa : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  obtain ⟨g, hg, hfg⟩ := hfa.exists_eq_prod_pow_smul {a} (fun _ ↦ k) (by
    simpa using (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hfa a (mem_univ _))).2 h)
  simp only [Finset.prod_singleton, smul_eq_mul] at hfg
  refine ⟨g, fun z ↦ (hg z (mem_univ _)).differentiableAt, hfg, ?_, fun b hb ↦ ?_⟩
  · have := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul k 0 (a := a) (h := g)
      (hg a (mem_univ _)).contDiffAt
    simp only [smul_eq_mul, add_zero] at this
    rw [show f = fun z ↦ (z - a) ^ k * g z from funext hfg, div_eq_inv_mul]
    simpa using this.symm
  · have hp : analyticOrderAt (fun z ↦ (z - a) ^ k) b = 0 :=
      analyticOrderAt_eq_zero.2 (.inr (pow_ne_zero _ (sub_ne_zero.2 hb)))
    rw [show f = (fun z ↦ (z - a) ^ k) * g from funext hfg,
      analyticOrderAt_mul (by fun_prop) (hg b (mem_univ _)), hp, zero_add]

/-- The factor `b z = |z|^k ∏ (|z - a| / |1 - ā z|)^{m a}` equals one on the unit circle. -/
private theorem norm_sub_div_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖z - a‖ / ‖1 - conj a * z‖ = 1 := by
  have h1 : conj z * z = 1 := by rw [Complex.conj_mul', hz]; norm_num
  have h2 : conj z * (z - a) = conj (1 - conj a * z) := by
    rw [map_sub, map_one, map_mul, conj_conj, mul_sub, h1, mul_comm a]
  have h3 : ‖z - a‖ = ‖1 - conj a * z‖ := by
    have := congrArg norm h2
    rwa [norm_mul, norm_conj, hz, one_mul, norm_conj] at this
  have h4 : z - a ≠ 0 := by
    refine sub_ne_zero.2 fun h ↦ ?_
    rw [h] at hz
    exact ha.ne hz
  rw [← h3, div_self (norm_ne_zero_iff.2 h4)]

private theorem one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  refine sub_ne_zero.2 fun h ↦ ?_
  have h1 := congrArg norm h
  rw [norm_one, norm_mul, norm_conj] at h1
  have h2 : ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  linarith

/-- Maximum principle for `H` when `b ‖H‖ ≤ M` in the disc and `b` is continuous up to the circle,
where it equals one. -/
private theorem norm_apply_zero_le_of_mul_le {H : ℂ → ℂ} {b : ℂ → ℝ} {M : ℝ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hb : ContinuousOn b (closedBall 0 1))
    (hb1 : ∀ z : ℂ, ‖z‖ = 1 → b z = 1) (hbH : ∀ z ∈ ball (0 : ℂ) 1, b z * ‖H z‖ ≤ M)
    (hM : 0 ≤ M) : ‖H 0‖ ≤ M := by
  suffices h : ∀ θ < (1 : ℝ), θ * ‖H 0‖ ≤ M by
    have ht : Tendsto (fun θ : ℝ ↦ θ * ‖H 0‖) (𝓝[<] 1) (𝓝 (1 * ‖H 0‖)) :=
      (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
    rw [one_mul] at ht
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall h)
  intro θ hθ
  rcases le_or_gt θ 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg _)).trans hM
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hb) (1 - θ) (by linarith)
  set r : ℝ := max (1 - δ / 2) (1 / 2)
  have hr0 : 0 < r := lt_of_lt_of_le one_half_pos (le_max_right _ _)
  have hr1 : r < 1 := max_lt (by linarith) (by norm_num)
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hbound : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖H z‖ ≤ M / θ := by
    intro z hz
    rw [frontier_ball _ hr0.ne', mem_sphere_zero_iff_norm] at hz
    set w : ℂ := z / r with hw
    have hw1 : ‖w‖ = 1 := by
      rw [hw, norm_div, hz, norm_real, Real.norm_of_nonneg hr0.le, div_self hr0.ne']
    have hzw : z = r * w := by
      rw [hw, mul_div_cancel₀]
      exact_mod_cast hr0.ne'
    have hdist : dist z w < δ := by
      have : z - w = ((r - 1 : ℝ) : ℂ) * w := by rw [hzw]; push_cast; ring
      rw [dist_eq_norm, this, norm_mul, norm_real, hw1, mul_one, Real.norm_of_nonpos (by linarith)]
      have := le_max_left (1 - δ / 2) (1 / 2)
      linarith
    have h1 := hu z (by simp [hz, hr1.le]) w (by simp [hw1]) hdist
    rw [hb1 w hw1, Real.dist_eq, abs_lt] at h1
    have h2 := hbH z (hsub (by simp [hz]))
    rw [le_div_iff₀ h0, mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith [h1.1]) (norm_nonneg _)).trans h2
  have hd : DiffContOnCl ℂ H (ball 0 r) :=
    (hH.mono (by rwa [closure_ball _ hr0.ne'])).diffContOnCl
  have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hbound
    (subset_closure (mem_ball_self hr0))
  rwa [le_div_iff₀ h0, mul_comm] at this

/-- The Schwarz lemma with several zeros in the unit disc. -/
theorem norm_apply_zero_le_mul_prod {g : ℂ → ℂ} {M : ℝ} {k : ℕ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ k * g z‖ ≤ M)
    (S : Finset ℂ) (hS : ∀ a ∈ S, a ∈ ball (0 : ℂ) 1 ∧ a ≠ 0) (m : ℂ → ℕ)
    (hm : ∀ a ∈ S, (m a : ℕ∞) ≤ analyticOrderAt g a) :
    ‖g 0‖ ≤ M * ∏ a ∈ S, ‖a‖ ^ m a := by
  obtain ⟨h, hh, hgh⟩ := (hg.analyticOnNhd isOpen_ball).exists_eq_prod_pow_smul S m hm
  simp only [smul_eq_mul] at hgh
  have hS1 : ∀ a ∈ S, ‖a‖ < 1 := fun a ha ↦ mem_ball_zero_iff.1 (hS a ha).1
  set H : ℂ → ℂ := fun z ↦ h z * ∏ a ∈ S, (1 - conj a * z) ^ m a with hH
  set b : ℂ → ℝ := fun z ↦ ‖z‖ ^ k * ∏ a ∈ S, (‖z - a‖ / ‖1 - conj a * z‖) ^ m a with hb
  have hHd : DifferentiableOn ℂ H (ball 0 1) := by
    refine hh.differentiableOn.mul ?_
    fun_prop
  have hbc : ContinuousOn b (closedBall 0 1) := by
    refine (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ k).continuousOn.mul
      (continuousOn_finsetProd _ fun a ha ↦ ContinuousOn.pow ?_ _)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ norm_ne_zero_iff.2 ?_
    exact one_sub_conj_mul_ne_zero (hS1 a ha) (mem_closedBall_zero_iff.1 hz)
  have hb1 : ∀ z : ℂ, ‖z‖ = 1 → b z = 1 := fun z hz ↦ by
    have : ∏ a ∈ S, (‖z - a‖ / ‖1 - conj a * z‖) ^ m a = 1 :=
      Finset.prod_eq_one fun a ha ↦ by rw [norm_sub_div_eq_one (hS1 a ha) hz, one_pow]
    simp only [hb, hz, one_pow, this, mul_one]
  have hbH : ∀ z ∈ ball (0 : ℂ) 1, b z * ‖H z‖ ≤ M := fun z hz ↦ by
    refine le_of_eq_of_le ?_ (hM z hz)
    have : (∏ a ∈ S, (‖z - a‖ / ‖1 - conj a * z‖) ^ m a) * ∏ a ∈ S, ‖1 - conj a * z‖ ^ m a =
        ∏ a ∈ S, ‖z - a‖ ^ m a := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have := norm_ne_zero_iff.2
        (one_sub_conj_mul_ne_zero (hS1 a ha) (mem_ball_zero_iff.1 hz).le)
      rw [← mul_pow, div_mul_cancel₀ _ this]
    simp only [hb, hH, hgh z, norm_mul, norm_prod, norm_pow]
    rw [← this]
    ring
  have key : ‖H 0‖ ≤ M := norm_apply_zero_le_of_mul_le hHd hbc hb1 hbH
    ((norm_nonneg _).trans (hM 0 (mem_ball_self one_pos)))
  have h0 : g 0 = (∏ a ∈ S, (0 - a) ^ m a) * H 0 := by simp [hgh 0, hH]
  rw [h0, norm_mul, norm_prod, mul_comm]
  simp only [zero_sub, norm_pow, norm_neg]
  exact mul_le_mul_of_nonneg_right key (by positivity)

/-- The logarithm of an inequality of the form given by the Schwarz lemma. -/
private theorem log_add_sum_le {x M : ℝ} (hx : 0 < x) (S : Finset ℂ) (m : ℂ → ℕ) (r : ℂ → ℝ)
    (hr : ∀ a ∈ S, 0 < r a) (h : x ≤ Real.exp M * ∏ a ∈ S, r a ^ m a) :
    Real.log x + ∑ a ∈ S, m a * Real.log (r a)⁻¹ ≤ M := by
  have hpos : ∀ a ∈ S, r a ^ m a ≠ 0 := fun a ha ↦ (pow_pos (hr a ha) _).ne'
  have := Real.log_le_log hx h
  rw [Real.log_mul (Real.exp_ne_zero _) (Finset.prod_ne_zero_iff.2 hpos), Real.log_exp,
    Real.log_prod hpos] at this
  simp only [Real.log_pow] at this
  simp only [Real.log_inv, mul_neg, Finset.sum_neg_distrib]
  linarith

/-- Jensen's inequality in the disc `D(c, ρ)`, for a function with a zero of order `k` at the
centre and zeros of order `m a` at the points `a ∈ S`. -/
theorem jensen_disc {g : ℂ → ℂ} {c : ℂ} {ρ M : ℝ} {k : ℕ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball c ρ))
    (hM : ∀ z ∈ ball c ρ, ‖(z - c) ^ k * g z‖ ≤ Real.exp M)
    (S : Finset ℂ) (hS : ∀ a ∈ S, a ∈ ball c ρ ∧ a ≠ c) (m : ℂ → ℕ)
    (hm : ∀ a ∈ S, (m a : ℕ∞) ≤ analyticOrderAt g a) (h0 : g c ≠ 0) :
    Real.log ‖g c‖ + k * Real.log ρ + ∑ a ∈ S, m a * Real.log (ρ / ‖a - c‖) ≤ M := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set φ : ℂ → ℂ := fun w ↦ c + ρ * w with hφ
  set ψ : ℂ → ℂ := fun a ↦ (a - c) / ρ with hψ
  have hφψ : ∀ a, φ (ψ a) = a := fun a ↦ by
    simp only [hφ, hψ, mul_div_cancel₀ _ hρ', add_sub_cancel]
  have hψn : ∀ a, ‖ψ a‖ = ‖a - c‖ / ρ := fun a ↦ by
    rw [hψ, norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have hmaps : MapsTo φ (ball 0 1) (ball c ρ) := fun w hw ↦ by
    rw [mem_ball_iff_norm, hφ, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hw)
  set G : ℂ → ℂ := fun w ↦ (ρ : ℂ) ^ k * g (φ w) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) :=
    (hg.comp (by fun_prop : Differentiable ℂ φ).differentiableOn hmaps).const_mul _
  have hGM : ∀ w ∈ ball (0 : ℂ) 1, ‖w ^ k * G w‖ ≤ Real.exp M := fun w hw ↦ by
    have : w ^ k * G w = (φ w - c) ^ k * g (φ w) := by
      simp only [hG, hφ, add_sub_cancel_left, mul_pow]; ring
    rw [this]
    exact hM _ (hmaps hw)
  have hinj : InjOn ψ S := fun a _ b _ h ↦ by rw [← hφψ a, ← hφψ b, h]
  have hS' : ∀ b ∈ S.image ψ, b ∈ ball (0 : ℂ) 1 ∧ b ≠ 0 := by
    simp only [Finset.forall_mem_image]
    refine fun a ha ↦ ⟨?_, div_ne_zero (sub_ne_zero.2 (hS a ha).2) hρ'⟩
    rw [mem_ball_zero_iff, hψn, div_lt_one hρ]
    exact mem_ball_iff_norm.1 (hS a ha).1
  have hm' : ∀ b ∈ S.image ψ, (m (φ b) : ℕ∞) ≤ analyticOrderAt G b := by
    simp only [Finset.forall_mem_image]
    intro a ha
    rw [hφψ]
    have hga : AnalyticAt ℂ g (φ (ψ a)) := by
      rw [hφψ]; exact hg.analyticAt (isOpen_ball.mem_nhds (hS a ha).1)
    have hφa : AnalyticAt ℂ φ (ψ a) := (by fun_prop : Differentiable ℂ φ).analyticAt _
    have hd : deriv φ (ψ a) ≠ 0 := by
      have : HasDerivAt φ ρ (ψ a) :=
        (((hasDerivAt_id (ψ a)).const_mul (ρ : ℂ)).const_add c).congr_deriv (mul_one _)
      rwa [this.deriv]
    have h1 : analyticOrderAt G (ψ a) = analyticOrderAt g a := by
      have h2 : G = (fun _ ↦ (ρ : ℂ) ^ k) * (g ∘ φ) := rfl
      have h3 : analyticOrderAt (fun _ : ℂ ↦ (ρ : ℂ) ^ k) (ψ a) = 0 :=
        analyticOrderAt_eq_zero.2 (.inr (pow_ne_zero _ hρ'))
      rw [h2, analyticOrderAt_mul (f := fun _ ↦ (ρ : ℂ) ^ k) analyticAt_const (hga.comp hφa),
        h3, zero_add,
        analyticOrderAt_comp_of_deriv_ne_zero hφa hd, hφψ]
    rw [h1]
    exact hm a ha
  have key := norm_apply_zero_le_mul_prod hGd hGM (S.image ψ) hS' (fun b ↦ m (φ b)) hm'
  rw [Finset.prod_image hinj] at key
  simp only [hφψ] at key
  have hG0 : ‖G 0‖ = ρ ^ k * ‖g c‖ := by
    simp [hG, hφ, abs_of_pos hρ]
  rw [hG0] at key
  have hgc : 0 < ‖g c‖ := norm_pos_iff.2 h0
  have := log_add_sum_le (mul_pos (pow_pos hρ k) hgc) S m (fun a ↦ ‖ψ a‖)
    (fun a ha ↦ norm_pos_iff.2 (hS' _ (Finset.mem_image_of_mem _ ha)).2) key
  rw [Real.log_mul (pow_ne_zero _ hρ.ne') hgc.ne', Real.log_pow] at this
  simp only [hψn, inv_div] at this
  linarith

/-- Jensen's inequality in the upper half-plane. The numbers `log (|c - ā| / |c - a|)` are the
values of the Green function with pole `c`. -/
theorem jensen_halfPlane {g : ℂ → ℂ} {c : ℂ} {M : ℝ} {k : ℕ} (hc : 0 < c.im)
    (hg : DifferentiableOn ℂ g {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 < z.im → ‖(z - c) ^ k * g z‖ ≤ Real.exp M)
    (S : Finset ℂ) (hS : ∀ a ∈ S, 0 < a.im ∧ a ≠ c) (m : ℂ → ℕ)
    (hm : ∀ a ∈ S, (m a : ℕ∞) ≤ analyticOrderAt g a) (h0 : g c ≠ 0) :
    Real.log ‖g c‖ + k * Real.log (2 * c.im) +
      ∑ a ∈ S, m a * Real.log (‖c - conj a‖ / ‖c - a‖) ≤ M := by
  set η : ℝ := c.im with hη
  set τ : ℂ := 2 * I * η with hτ
  have hτ0 : τ ≠ 0 := by
    have : (η : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    simp [hτ, this]
  have hcc : c - conj c = τ := by
    rw [Complex.sub_conj, hτ]; push_cast; ring
  have hτn : ‖τ‖ = 2 * η := by simp [hτ, abs_of_pos hc]
  -- the Cayley map and its inverse
  set φ : ℂ → ℂ := fun w ↦ c + τ * w / (1 - w) with hφ
  set ψ : ℂ → ℂ := fun a ↦ (a - c) / (a - conj c) with hψ
  have h1w : ∀ w ∈ ball (0 : ℂ) 1, 1 - w ≠ 0 := fun w hw h ↦ by
    rw [← sub_eq_zero.1 h, mem_ball_zero_iff, norm_one] at hw
    exact lt_irrefl _ hw
  have hac : ∀ a : ℂ, 0 < a.im → a - conj c ≠ 0 := fun a ha h ↦ by
    have := congrArg Complex.im h
    simp only [sub_im, conj_im, sub_neg_eq_add, zero_im] at this
    linarith
  have hφψ : ∀ a, 0 < a.im → φ (ψ a) = a := fun a ha ↦ by
    have h1 := hac a ha
    have h2 : 1 - ψ a = τ / (a - conj c) := by
      rw [hψ, one_sub_div h1, ← hcc]; ring
    simp only [hφ]
    rw [h2]
    simp only [hψ]
    field_simp
    ring
  have hψ1 : ∀ a : ℂ, 0 < a.im → ‖ψ a‖ < 1 := fun a ha ↦ by
    rw [hψ, norm_div, div_lt_one (norm_pos_iff.2 (hac a ha)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
    nlinarith [mul_pos ha hc]
  have hmaps : MapsTo φ (ball 0 1) {z | 0 < z.im} := fun w hw ↦ by
    have h1 := h1w w hw
    have hn : 0 < normSq (1 - w) := normSq_pos.2 h1
    have hw1 : normSq w < 1 := by
      rw [← Complex.sq_norm]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) two_ne_zero
    have : (φ w).im = η * (1 - normSq w) / normSq (1 - w) := by
      rw [eq_div_iff hn.ne']
      simp only [hφ, hτ, add_im, div_im, mul_re, mul_im, sub_re, sub_im, one_re, one_im, I_re,
        I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, ← hη]
      field_simp
      simp only [normSq_apply, sub_re, sub_im, one_re, one_im]
      ring
    change 0 < (φ w).im
    rw [this]
    exact div_pos (mul_pos hc (by linarith)) hn
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := fun w hw ↦ by
    have := h1w w hw
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  have hfac : DifferentiableOn ℂ (fun w ↦ (τ / (1 - w)) ^ k) (ball 0 1) := fun w hw ↦ by
    have := h1w w hw
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  set G : ℂ → ℂ := fun w ↦ (τ / (1 - w)) ^ k * g (φ w) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) := hfac.mul (hg.comp hφd hmaps)
  have hGM : ∀ w ∈ ball (0 : ℂ) 1, ‖w ^ k * G w‖ ≤ Real.exp M := fun w hw ↦ by
    have : w ^ k * G w = (φ w - c) ^ k * g (φ w) := by
      have : φ w - c = w * (τ / (1 - w)) := by simp only [hφ]; ring
      rw [this, mul_pow, mul_assoc]
    rw [this]
    exact hM _ (hmaps hw)
  have hinj : InjOn ψ S := fun a ha b hb h ↦ by
    rw [← hφψ a (hS a ha).1, ← hφψ b (hS b hb).1, h]
  have hS' : ∀ b ∈ S.image ψ, b ∈ ball (0 : ℂ) 1 ∧ b ≠ 0 := by
    simp only [Finset.forall_mem_image]
    exact fun a ha ↦ ⟨mem_ball_zero_iff.2 (hψ1 a (hS a ha).1),
      div_ne_zero (sub_ne_zero.2 (hS a ha).2) (hac a (hS a ha).1)⟩
  have hm' : ∀ b ∈ S.image ψ, (m (φ b) : ℕ∞) ≤ analyticOrderAt G b := by
    simp only [Finset.forall_mem_image]
    intro a ha
    have haim := (hS a ha).1
    rw [hφψ a haim]
    have hb : ψ a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hψ1 a haim)
    have h1 := h1w _ hb
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    have hga : AnalyticAt ℂ g (φ (ψ a)) := hg.analyticAt (hopen.mem_nhds (hmaps hb))
    have hφa : AnalyticAt ℂ φ (ψ a) := hφd.analyticAt (isOpen_ball.mem_nhds hb)
    have hfa : AnalyticAt ℂ (fun w ↦ (τ / (1 - w)) ^ k) (ψ a) :=
      hfac.analyticAt (isOpen_ball.mem_nhds hb)
    have hd : deriv φ (ψ a) ≠ 0 := by
      have : HasDerivAt φ (τ / (1 - ψ a) ^ 2) (ψ a) := by
        have := (((hasDerivAt_id (ψ a)).const_mul τ).div
          ((hasDerivAt_id (ψ a)).const_sub 1) h1).const_add c
        exact this.congr_deriv (by simp only [id_eq]; ring)
      rw [this.deriv]
      exact div_ne_zero hτ0 (pow_ne_zero _ h1)
    have h2 : analyticOrderAt G (ψ a) = analyticOrderAt g a := by
      have h3 : G = (fun w ↦ (τ / (1 - w)) ^ k) * (g ∘ φ) := rfl
      have h4 : analyticOrderAt (fun w ↦ (τ / (1 - w)) ^ k) (ψ a) = 0 :=
        hfa.analyticOrderAt_eq_zero.2 (pow_ne_zero _ (div_ne_zero hτ0 h1))
      rw [h3, analyticOrderAt_mul hfa (hga.comp hφa), h4, zero_add,
        analyticOrderAt_comp_of_deriv_ne_zero hφa hd, hφψ a haim]
    rw [h2]
    exact hm a ha
  have key := norm_apply_zero_le_mul_prod hGd hGM (S.image ψ) hS' (fun b ↦ m (φ b)) hm'
  rw [Finset.prod_image hinj,
    Finset.prod_congr rfl (g := fun a ↦ ‖ψ a‖ ^ m a) fun a ha ↦ by rw [hφψ a (hS a ha).1]] at key
  have hG0 : ‖G 0‖ = (2 * η) ^ k * ‖g c‖ := by simp [hG, hφ, hτn]
  rw [hG0] at key
  have hgc : 0 < ‖g c‖ := norm_pos_iff.2 h0
  have h2η : 0 < 2 * η := by linarith
  have := log_add_sum_le (mul_pos (pow_pos h2η k) hgc) S m (fun a ↦ ‖ψ a‖)
    (fun a ha ↦ norm_pos_iff.2 (hS' _ (Finset.mem_image_of_mem _ ha)).2) key
  rw [Real.log_mul (pow_ne_zero _ h2η.ne') hgc.ne', Real.log_pow] at this
  have hψn : ∀ a : ℂ, ‖ψ a‖⁻¹ = ‖c - conj a‖ / ‖c - a‖ := fun a ↦ by
    have h1 : ‖a - conj c‖ = ‖c - conj a‖ := by
      rw [← norm_conj, map_sub, conj_conj, norm_sub_rev]
    rw [hψ, norm_div, inv_div, h1, norm_sub_rev a c]
  simp only [hψn] at this
  linarith

end MOO
