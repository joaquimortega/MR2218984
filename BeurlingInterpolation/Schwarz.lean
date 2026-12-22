/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

/-!
# M04 — Jensen-type inequalities from the Schwarz lemma

The paper applies Jensen's formula in a disc (Theorem 4) and in the half-plane (Proposition 5). Only
the inequality for finitely many zeros is needed, and it is the Schwarz lemma with several zeros.

## Main results

* `MOO.exists_eq_sub_pow_mul`: division of an entire function by a power of `z - a`.
* `MOO.norm_apply_zero_le_mul_prod`: the Schwarz lemma with several zeros in the unit disc.
* `MOO.jensen_disc`, `MOO.jensen_halfPlane`: Jensen's inequality in a disc and in the upper
  half-plane.

## Implementation notes

The Schwarz lemma is the maximum principle for the quotient by a finite product of the Blaschke
factors of Tau Ceti. The two inequalities of Jensen type are instances of the private lemma
`jensen_of_conformal`, which transports the Schwarz lemma by a conformal map of the disc.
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
  · have := TauCeti.iteratedDeriv_pow_sub_smul_self (n := k) (hg a (mem_univ _)).contDiffAt
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    rw [show f = fun z ↦ (z - a) ^ k * g z from funext hfg, this,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]
  · have hp : analyticOrderAt (fun z ↦ (z - a) ^ k) b = 0 :=
      analyticOrderAt_eq_zero.2 (.inr (pow_ne_zero _ (sub_ne_zero.2 hb)))
    rw [show f = (fun z ↦ (z - a) ^ k) * g from funext hfg,
      analyticOrderAt_mul (by fun_prop) (hg b (mem_univ _)), hp, zero_add]

/-! ### Points of the upper half-plane and their conjugates -/

/-- `|z - b̄|² = |z - b|² + 4 (Im z) (Im b)`. -/
theorem norm_sub_conj_sq (z b : ℂ) : ‖z - conj b‖ ^ 2 = ‖z - b‖ ^ 2 + 4 * z.im * b.im := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im]
  ring

/-- `|z - b̄| = |b - z̄|`. -/
theorem norm_sub_conj_comm (z b : ℂ) : ‖z - conj b‖ = ‖b - conj z‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_conj_comm, dist_comm]

/-- `|x - b̄| = |x - b|` for `x` real. -/
theorem norm_ofReal_sub_conj (x : ℝ) (b : ℂ) : ‖(x : ℂ) - conj b‖ = ‖(x : ℂ) - b‖ := by
  rw [← dist_eq_norm, ← dist_conj_comm, conj_ofReal, dist_eq_norm]

/-- The points of the open upper half-plane are different from their conjugates: `z - b̄ ≠ 0`. -/
theorem sub_conj_ne_zero {z b : ℂ} (hz : 0 < z.im) (hb : 0 < b.im) : z - conj b ≠ 0 :=
  UpperHalfPlane.coe_sub_conj_ne_zero ⟨b, hb⟩ ⟨z, hz⟩

/-! ### The Schwarz lemma with several zeros -/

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
  set b : ℂ → ℝ := fun z ↦ ‖z‖ ^ k * ∏ a ∈ S, ‖TauCeti.blaschkeFactor a z‖ ^ m a with hb
  have hHd : DifferentiableOn ℂ H (ball 0 1) := by
    refine hh.differentiableOn.mul ?_
    fun_prop
  have hbc : ContinuousOn b (closedBall 0 1) :=
    (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ k).continuousOn.mul
      (continuousOn_finsetProd _ fun a _ ↦
        (TauCeti.analyticOnNhd_blaschkeFactor a).continuousOn.norm.pow _)
  have hb1 : ∀ z : ℂ, ‖z‖ = 1 → b z = 1 := fun z hz ↦ by
    have : ∏ a ∈ S, ‖TauCeti.blaschkeFactor a z‖ ^ m a = 1 := Finset.prod_eq_one fun a ha ↦ by
      rw [TauCeti.norm_blaschkeFactor_eq_one (hS1 a ha).le hz, one_pow]
    simp only [hb, hz, one_pow, this, mul_one]
  have hbH : ∀ z ∈ ball (0 : ℂ) 1, b z * ‖H z‖ ≤ M := fun z hz ↦ by
    refine le_of_eq_of_le ?_ (hM z hz)
    have : (∏ a ∈ S, ‖TauCeti.blaschkeFactor a z‖ ^ m a) * ∏ a ∈ S, ‖1 - conj a * z‖ ^ m a =
        ∏ a ∈ S, ‖z - a‖ ^ m a := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hne := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.1 hz).le (hS1 a ha)
      rw [← mul_pow, ← norm_mul, TauCeti.blaschkeFactor_of_norm_lt_one (hS1 a ha),
        div_mul_cancel₀ _ hne]
    simp only [hb, hH, hgh z, norm_mul, norm_prod, norm_pow]
    rw [← this]
    ring
  have key : ‖H 0‖ ≤ M := norm_apply_zero_le_of_mul_le hHd hbc hb1 hbH
    ((norm_nonneg _).trans (hM 0 (mem_ball_self one_pos)))
  have h0 : g 0 = (∏ a ∈ S, (0 - a) ^ m a) * H 0 := by simp [hgh 0, hH]
  rw [h0, norm_mul, norm_prod, mul_comm]
  simp only [zero_sub, norm_pow, norm_neg]
  exact mul_le_mul_of_nonneg_right key (by positivity)

/-! ### Jensen's inequality -/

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

/-- Jensen's inequality for a domain `U` that is the image of the unit disc under a conformal map
`φ w = c + w h w` with inverse `ψ`: the Schwarz lemma for `h ^ k * (g ∘ φ)`. The terms
`log |ψ a|⁻¹` are the values at `c` of the Green function of `U` with pole `a`. -/
private theorem jensen_of_conformal {U : Set ℂ} (hU : IsOpen U) {ψ h g : ℂ → ℂ} {c : ℂ} {M : ℝ}
    {k : ℕ} (hh : DifferentiableOn ℂ h (ball 0 1)) (hh0 : ∀ w ∈ ball (0 : ℂ) 1, h w ≠ 0)
    (hφU : ∀ w ∈ ball (0 : ℂ) 1, c + w * h w ∈ U)
    (hψ : DifferentiableOn ℂ ψ U) (hψU : MapsTo ψ U (ball 0 1))
    (hφψ : ∀ z ∈ U, c + ψ z * h (ψ z) = z)
    (hg : DifferentiableOn ℂ g U) (hM : ∀ z ∈ U, ‖(z - c) ^ k * g z‖ ≤ Real.exp M)
    (S : Finset ℂ) (hS : ∀ a ∈ S, a ∈ U ∧ a ≠ c) (m : ℂ → ℕ)
    (hm : ∀ a ∈ S, (m a : ℕ∞) ≤ analyticOrderAt g a) (h0 : g c ≠ 0) :
    Real.log ‖g c‖ + k * Real.log ‖h 0‖ + ∑ a ∈ S, m a * Real.log ‖ψ a‖⁻¹ ≤ M := by
  set φ : ℂ → ℂ := fun w ↦ c + w * h w with hφ
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := (differentiableOn_id.mul hh).const_add c
  set G : ℂ → ℂ := (fun w ↦ h w ^ k) * (g ∘ φ) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) := (hh.fun_pow k).mul (hg.comp hφd hφU)
  have hGM : ∀ w ∈ ball (0 : ℂ) 1, ‖w ^ k * G w‖ ≤ Real.exp M := fun w hw ↦ by
    have : w ^ k * G w = (φ w - c) ^ k * g (φ w) := by
      simp only [hG, hφ, Pi.mul_apply, Function.comp_apply, add_sub_cancel_left, mul_pow, mul_assoc]
    rw [this]
    exact hM _ (hφU w hw)
  have hinj : InjOn ψ S := fun a ha b hb h ↦ by
    rw [← hφψ a (hS a ha).1, ← hφψ b (hS b hb).1, h]
  have hψ0 : ∀ a ∈ S, ψ a ≠ 0 := fun a ha h ↦ (hS a ha).2 (by
    rw [← hφψ a (hS a ha).1, h, zero_mul, add_zero])
  have hm' : ∀ b ∈ S.image ψ, (m (φ b) : ℕ∞) ≤ analyticOrderAt G b := by
    simp only [Finset.forall_mem_image]
    intro a ha
    have haU := (hS a ha).1
    have hb : ball (0 : ℂ) 1 ∈ 𝓝 (ψ a) := isOpen_ball.mem_nhds (hψU haU)
    have ha' : φ (ψ a) = a := hφψ a haU
    have hφa : AnalyticAt ℂ φ (ψ a) := hφd.analyticAt hb
    have hga : AnalyticAt ℂ g (φ (ψ a)) := hg.analyticAt (hU.mem_nhds (ha'.symm ▸ haU))
    have hha : AnalyticAt ℂ (fun w ↦ h w ^ k) (ψ a) := (hh.fun_pow k).analyticAt hb
    -- the derivative of `φ` does not vanish, since `φ ∘ ψ = id`
    have hd : deriv φ (ψ a) ≠ 0 := by
      have h1 := hφa.differentiableAt.hasDerivAt.comp a
        (hψ.differentiableAt (hU.mem_nhds haU)).hasDerivAt
      have h2 : φ ∘ ψ =ᶠ[𝓝 a] id := (hU.eventually_mem haU).mono hφψ
      exact left_ne_zero_of_mul_eq_one (h1.unique ((hasDerivAt_id a).congr_of_eventuallyEq h2))
    rw [ha', analyticOrderAt_mul hha (hga.comp hφa),
      hha.analyticOrderAt_eq_zero.2 (pow_ne_zero _ (hh0 _ (hψU haU))), zero_add,
      analyticOrderAt_comp_of_deriv_ne_zero hφa hd, ha']
    exact hm a ha
  have key := norm_apply_zero_le_mul_prod hGd hGM (S.image ψ) (by
    simp only [Finset.forall_mem_image]
    exact fun a ha ↦ ⟨hψU (hS a ha).1, hψ0 a ha⟩) (fun b ↦ m (φ b)) hm'
  rw [Finset.prod_image hinj,
    Finset.prod_congr rfl (g := fun a ↦ ‖ψ a‖ ^ m a) fun a ha ↦ by
      rw [show φ (ψ a) = a from hφψ a (hS a ha).1]] at key
  have hG0 : ‖G 0‖ = ‖h 0‖ ^ k * ‖g c‖ := by simp [hG, hφ]
  rw [hG0] at key
  have hh1 : 0 < ‖h 0‖ := norm_pos_iff.2 (hh0 0 (mem_ball_self one_pos))
  have hgc : 0 < ‖g c‖ := norm_pos_iff.2 h0
  have := log_add_sum_le (mul_pos (pow_pos hh1 k) hgc) S m (fun a ↦ ‖ψ a‖)
    (fun a ha ↦ norm_pos_iff.2 (hψ0 a ha)) key
  rw [Real.log_mul (pow_pos hh1 k).ne' hgc.ne', Real.log_pow] at this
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
  have hρn : ‖(ρ : ℂ)‖ = ρ := by rw [norm_real, Real.norm_of_nonneg hρ.le]
  have key := jensen_of_conformal (h := fun _ ↦ (ρ : ℂ)) (ψ := fun a ↦ (a - c) / ρ) isOpen_ball
    (differentiableOn_const _) (fun _ _ ↦ hρ') (fun w hw ↦ ?_) (by fun_prop) (fun a ha ↦ ?_)
    (fun a _ ↦ by rw [div_mul_cancel₀ _ hρ', add_sub_cancel]) hg hM S hS m hm h0
  · simpa only [hρn, norm_div, inv_div] using key
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, hρn]
    exact mul_lt_of_lt_one_left hρ (mem_ball_zero_iff.1 hw)
  · rw [mem_ball_zero_iff, norm_div, hρn, div_lt_one hρ]
    exact mem_ball_iff_norm.1 ha

/-- The Cayley map `w ↦ c + 2 i (Im c) w / (1 - w)` maps the unit disc into the upper
half-plane. -/
private theorem im_cayley_pos {c w : ℂ} (hc : 0 < c.im) (hw : w ∈ ball (0 : ℂ) 1) :
    0 < (c + w * ((c - conj c) / (1 - w))).im := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hw
  have h2 : c + w * ((c - conj c) / (1 - w)) = c.re + c.im * (I * (1 + w) / (1 - w)) := by
    rw [Complex.sub_conj]
    nth_rw 1 [← re_add_im c]
    push_cast
    field_simp
    ring
  rw [h2, add_im, ofReal_im, zero_add, im_ofReal_mul]
  exact mul_pos hc (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)

/-- Jensen's inequality in the upper half-plane. The numbers `log (|c - ā| / |c - a|)` are the
values of the Green function with pole `c`. -/
theorem jensen_halfPlane {g : ℂ → ℂ} {c : ℂ} {M : ℝ} {k : ℕ} (hc : 0 < c.im)
    (hg : DifferentiableOn ℂ g {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 < z.im → ‖(z - c) ^ k * g z‖ ≤ Real.exp M)
    (S : Finset ℂ) (hS : ∀ a ∈ S, 0 < a.im ∧ a ≠ c) (m : ℂ → ℕ)
    (hm : ∀ a ∈ S, (m a : ℕ∞) ≤ analyticOrderAt g a) (h0 : g c ≠ 0) :
    Real.log ‖g c‖ + k * Real.log (2 * c.im) +
      ∑ a ∈ S, m a * Real.log (‖c - conj a‖ / ‖c - a‖) ≤ M := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hτ : ‖c - conj c‖ = 2 * c.im := by
    rw [← dist_eq_norm, dist_comm, dist_conj_self, abs_of_pos hc]
  have hτ0 : c - conj c ≠ 0 := sub_conj_ne_zero hc hc
  have h1w : ∀ w ∈ ball (0 : ℂ) 1, 1 - w ≠ 0 := fun w hw ↦ sub_ne_zero.2 fun h ↦ by
    simp [← h] at hw
  have hac : ∀ a : ℂ, 0 < a.im → a - conj c ≠ 0 := fun a ha ↦ sub_conj_ne_zero ha hc
  have key := jensen_of_conformal (h := fun w ↦ (c - conj c) / (1 - w))
    (ψ := fun a ↦ (a - c) / (a - conj c)) hopen
    (fun w hw ↦ ?_) (fun w hw ↦ div_ne_zero hτ0 (h1w w hw)) (fun w hw ↦ im_cayley_pos hc hw)
    (fun a ha ↦ ?_) (fun a (ha : 0 < a.im) ↦ ?_) (fun a (ha : 0 < a.im) ↦ ?_) hg hM S hS m hm h0
  · simp only [sub_zero, div_one, hτ, norm_div, inv_div] at key
    simpa only [norm_sub_conj_comm c, norm_sub_rev c] using key
  · have := h1w w hw
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  · have := hac a ha
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 (hac a ha)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_conj_sq]
    linarith [mul_pos ha hc]
  · have h1 := hac a ha
    have h2 : 1 - (a - c) / (a - conj c) = (c - conj c) / (a - conj c) := by
      rw [one_sub_div h1]
      ring
    rw [h2, div_div_cancel₀ hτ0, div_mul_cancel₀ _ h1, add_sub_cancel]

end MOO
