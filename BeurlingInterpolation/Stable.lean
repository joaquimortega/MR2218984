/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Counting
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# M05 — Stable interpolation: normal families and Lemma 3

The open mapping theorem for (LF)-spaces is replaced by Baire's theorem in the Banach space of the
values and Montel's theorem.

## Main results

* `MOO.exists_subseq_tendsto_iteratedDeriv`: Montel's theorem, with convergence of the derivatives.
* `MOO.exists_interpolates_of_finset`: interpolation on finite sets with uniform bounds gives
  interpolation on `X`.
* `MOO.IsInterpolating.exists_stable`: stable interpolation.
* `MOO.lemma3`: Lemma 3 of the paper.

## Implementation notes

The values are taken in the space `MOO.ValueSpace X` of the sequences `(v_λ^l)` with
`sup_λ ∑_{l < m_λ} |v_λ^l| < ∞`. Baire's theorem is applied to the closed sets
`MOO.attainedValues p X n` of the values interpolated by functions bounded by `n e^{n p}`.
-/

public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {p : ℂ → ℝ} {X : Variety}

/-- Montel's theorem for entire functions with a common locally bounded majorant, with convergence
of all the derivatives. -/
theorem exists_subseq_tendsto_iteratedDeriv {F : ℕ → ℂ → ℂ} {B : ℂ → ℝ}
    (hF : ∀ n, Differentiable ℂ (F n)) (hB : ∀ R : ℝ, BddAbove (B '' closedBall 0 R))
    (hFB : ∀ n z, ‖F n z‖ ≤ B z) :
    ∃ (f : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ B z) ∧
      ∀ l z, Tendsto (fun n ↦ iteratedDeriv l (F (φ n)) z) atTop (𝓝 (iteratedDeriv l f z)) := by
  have hb : TauCeti.IsLocallyBoundedOn F univ := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun K _ hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨M, hM⟩ := hB R
    exact ⟨M, fun n z hz ↦ (hFB n z).trans (hM (mem_image_of_mem B (hR hz)))⟩
  obtain ⟨φ, f, hφ, hf, h⟩ := TauCeti.montel isOpen_univ (fun n ↦ (hF n).differentiableOn) hb
  have hl : ∀ l z, Tendsto (fun n ↦ iteratedDeriv l (F (φ n)) z) atTop (𝓝 (iteratedDeriv l f z)) :=
    fun l z ↦ (h.iteratedDeriv (Eventually.of_forall fun n ↦ (hF (φ n)).differentiableOn)
      isOpen_univ l).tendsto_at (mem_univ z)
  refine ⟨f, φ, hφ, differentiableOn_univ.1 hf, fun z ↦ ?_, hl⟩
  have h0 := hl 0 z
  simp only [iteratedDeriv_zero] at h0
  exact le_of_tendsto' h0.norm fun n ↦ hFB _ z

/-- Interpolation on finite subsets with uniform bounds implies interpolation. -/
theorem exists_interpolates_of_finset {B : ℂ → ℝ} (hB : ∀ R : ℝ, BddAbove (B '' closedBall 0 R))
    {v : ℂ → ℕ → ℂ}
    (h : ∀ F : Finset ℂ, ↑F ⊆ X.support → ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ B z) ∧
      ∀ a ∈ F, ∀ l < X.mult a, iteratedDeriv l f a / (l.factorial : ℂ) = v a l) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ B z) ∧ Interpolates X v f := by
  have hsub : ∀ n : ℕ, ↑(X.near 0 n) ⊆ X.support := fun n a ha ↦ (X.mem_near.1 ha).1
  choose F hFd hFB hFv using fun n : ℕ ↦ h (X.near 0 n) (hsub n)
  obtain ⟨f, φ, hφ, hf, hfB, hlim⟩ := exists_subseq_tendsto_iteratedDeriv hFd hB hFB
  refine ⟨f, hf, hfB, fun a ha l hl ↦ ?_⟩
  refine tendsto_nhds_unique ((hlim l a).div_const (l.factorial : ℂ))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ⌈‖a‖⌉₊] with n hn
  refine (hFv (φ n) a (X.mem_near.2 ⟨ha, ?_⟩) l hl).symm
  rw [sub_zero]
  exact (Nat.le_ceil _).trans (by exact_mod_cast hn.trans hφ.le_apply)

/-- The Banach space of the values `(v_λ^l)`, `λ ∈ Λ`, `0 ≤ l < m_λ`, with the norm
`sup_λ ∑_{l < m_λ} |v_λ^l|`. -/
private abbrev ValueSpace (X : Variety) :=
  lp (fun a : X.support ↦ PiLp 1 fun _ : Fin (X.mult a) ↦ ℂ) ∞

/-- The values that are interpolated by the entire functions bounded by `n e^{n p}`. -/
private def attainedValues (p : ℂ → ℝ) (X : Variety) (n : ℕ) : Set (ValueSpace X) :=
  {v | ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ n * Real.exp (n * p z)) ∧
    ∀ (a : X.support) (l : Fin (X.mult a)),
      iteratedDeriv l f a / ((l : ℕ).factorial : ℂ) = v a l}

/-- The entire functions bounded by `n e^{n p}` form a normal family, so the set of the values that
they interpolate is closed. -/
private theorem isClosed_attainedValues (hp : ∀ R : ℝ, BddAbove (p '' closedBall 0 R)) (n : ℕ) :
    IsClosed (attainedValues p X n) := by
  refine IsSeqClosed.isClosed fun v w hv hlim ↦ ?_
  choose F hFd hFB hFv using hv
  have hB : ∀ R : ℝ, BddAbove ((fun z ↦ n * Real.exp (n * p z)) '' closedBall 0 R) := by
    intro R
    obtain ⟨M, hM⟩ := hp R
    refine ⟨n * Real.exp (n * M), forall_mem_image.2 fun z hz ↦ ?_⟩
    have := hM (mem_image_of_mem p hz)
    gcongr
  obtain ⟨f, φ, hφ, hf, hfB, hl⟩ := exists_subseq_tendsto_iteratedDeriv hFd hB hFB
  refine ⟨f, hf, hfB, fun a l ↦ ?_⟩
  have h1 : Tendsto (fun j ↦ v j a l) atTop (𝓝 (w a l)) := by
    have h2 : Tendsto (fun j ↦ v j a) atTop (𝓝 (w a)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hlim))
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (v j - w) a
    exact ((PiLp.continuous_apply 1 _ l).tendsto _).comp h2
  refine tendsto_nhds_unique ((hl l a).div_const ((l : ℕ).factorial : ℂ))
    ((h1.comp hφ.tendsto_atTop).congr fun j ↦ ?_)
  exact (hFv (φ j) a l).symm

/-- If `X` is interpolating, all bounded values are interpolated by a function bounded by
`n e^{n p}`, for some `n`. -/
private theorem iUnion_attainedValues (h0 : ∀ z, 0 ≤ p z) (hX : IsInterpolating p X) :
    ⋃ n, attainedValues p X n = univ := by
  classical
  refine eq_univ_of_forall fun v ↦ mem_iUnion.2 ?_
  let w : ℂ → ℕ → ℂ := fun a l ↦
    if h : a ∈ X.support ∧ l < X.mult a then v ⟨a, h.left⟩ ⟨l, h.right⟩ else 0
  have hw : ∀ (a : X.support) (l : Fin (X.mult a)), w a l = v a l := fun a l ↦
    dite_eq_left ⟨a.property, l.isLt⟩
  have hg : HasGrowth p X w := by
    refine ⟨1, ‖v‖, one_pos, fun a ha ↦ ?_⟩
    have h1 : ∑ l ∈ Finset.range (X.mult a), ‖w a l‖ = ‖v ⟨a, ha⟩‖ := by
      rw [PiLp.norm_eq_of_L1, ← Fin.sum_univ_eq_sum_range (fun l ↦ ‖w a l‖)]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hw ⟨a, ha⟩ l]
    have h2 : Real.exp (-1 * p a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [h0 a])
    rw [h1]
    exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero v ⟨a, ha⟩)
  obtain ⟨f, ⟨hf, A, B, -, -, hfB⟩, hi⟩ := hX w hg
  obtain ⟨n, hn⟩ := exists_nat_ge (max (Real.exp A) B)
  refine ⟨n, f, hf, fun z ↦ (hfB z).trans ?_, fun a l ↦ (hi a a.property l l.isLt).trans (hw a l)⟩
  rw [Real.exp_add]
  have h1 := h0 z
  gcongr
  · exact (le_max_left _ _).trans hn
  · exact (le_max_right _ _).trans hn

/-- Values `v` with `∑_{l < m_λ} |v_λ^l| ≤ 1` for all `λ`, as a point of the unit ball. -/
private theorem exists_valueSpace_norm_le_one {v : ℂ → ℕ → ℂ}
    (hv : ∀ a ∈ X.support, ∑ l ∈ Finset.range (X.mult a), ‖v a l‖ ≤ 1) :
    ∃ u : ValueSpace X, ‖u‖ ≤ 1 ∧ ∀ (a : X.support) (l : Fin (X.mult a)), u a l = v a l := by
  let w : ∀ a : X.support, PiLp 1 fun _ : Fin (X.mult a) ↦ ℂ := fun a ↦ WithLp.toLp 1 fun l ↦ v a l
  have hw : ∀ a, ‖w a‖ ≤ 1 := fun a ↦ by
    rw [PiLp.norm_eq_of_L1]
    exact (Fin.sum_univ_eq_sum_range (fun l ↦ ‖v a l‖) _).trans_le (hv a a.property)
  exact ⟨⟨w, memℓp_infty ⟨1, forall_mem_range.2 hw⟩⟩, lp.norm_le_of_forall_le zero_le_one hw,
    fun _ _ ↦ rfl⟩

/-- **Stable interpolation** (the open mapping theorem, p. 3462): the solutions of the
interpolation problem can be chosen with uniform bounds. -/
theorem IsInterpolating.exists_stable (hp : ∀ R : ℝ, BddAbove (p '' closedBall 0 R))
    (h0 : ∀ z, 0 ≤ p z) (hX : IsInterpolating p X) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : ℂ → ℕ → ℂ,
      (∀ a ∈ X.support, ∑ l ∈ Finset.range (X.mult a), ‖v a l‖ ≤ 1) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ M * Real.exp (M * p z)) ∧
          Interpolates X v f := by
  obtain ⟨n, v₀, hv₀⟩ :=
    nonempty_interior_of_iUnion_of_closed (isClosed_attainedValues hp) (iUnion_attainedValues h0 hX)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v₀ hv₀
  replace hball : ball v₀ ε ⊆ attainedValues p X n := hball.trans interior_subset
  refine ⟨max ((n : ℝ) + 1) (4 * n / ε), lt_max_of_lt_left (by positivity), fun v hv ↦ ?_⟩
  obtain ⟨u, hu, huv⟩ := exists_valueSpace_norm_le_one hv
  have h1 : v₀ + ((ε / 2 : ℝ) : ℂ) • u ∈ attainedValues p X n := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hu).trans_lt (by linarith)
  obtain ⟨f₁, hf₁, hb₁, hi₁⟩ := h1
  obtain ⟨f₀, hf₀, hb₀, hi₀⟩ := hball (mem_ball_self hε)
  refine ⟨fun z ↦ ((2 / ε : ℝ) : ℂ) * (f₁ z - f₀ z), (hf₁.sub hf₀).const_mul _, fun z ↦ ?_,
    fun a ha l hl ↦ ?_⟩
  · have hM : (n : ℝ) ≤ max ((n : ℝ) + 1) (4 * n / ε) := le_max_of_le_left (by linarith)
    have h3 := h0 z
    calc ‖((2 / ε : ℝ) : ℂ) * (f₁ z - f₀ z)‖
        ≤ 2 / ε * (n * Real.exp (n * p z) + n * Real.exp (n * p z)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add (hb₁ z) (hb₀ z))
      _ = 4 * n / ε * Real.exp (n * p z) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _
  · have e₁ := hi₁ ⟨a, ha⟩ ⟨l, hl⟩
    have e₀ := hi₀ ⟨a, ha⟩ ⟨l, hl⟩
    have hu' : (v₀ + ((ε / 2 : ℝ) : ℂ) • u) ⟨a, ha⟩ ⟨l, hl⟩ =
        v₀ ⟨a, ha⟩ ⟨l, hl⟩ + ((ε / 2 : ℝ) : ℂ) * v a l := by
      rw [← huv ⟨a, ha⟩ ⟨l, hl⟩]
      rfl
    rw [hu'] at e₁
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hf₁.contDiff.contDiffAt
      hf₀.contDiff.contDiffAt, mul_div_assoc, sub_div, e₁, e₀, add_sub_cancel_left, ← mul_assoc,
      ← Complex.ofReal_mul, show 2 / ε * (ε / 2) = 1 by field_simp, Complex.ofReal_one, one_mul]

/-- **Lemma 3**, p. 3463: if `X` is an interpolating variety, there are `C`, `M` and, for each
`λ ∈ Λ`, functions `f_λ, g_λ` with `|f_λ|, |g_λ| ≤ C e^{M p}`, such that
`f_λ^{(l)}(λ') / l! = δ_{λλ'} δ_{l0}` and `g_λ^{(l)}(λ') / l! = δ_{λλ'} δ_{l(m_λ - 1)}` for
`0 ≤ l < m_{λ'}` (the paper prints `0 ≤ l ≤ m_λ`). -/
theorem lemma3 (hp : ∀ R : ℝ, BddAbove (p '' closedBall 0 R)) (h0 : ∀ z, 0 ≤ p z)
    (hX : IsInterpolating p X) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧ ∀ a ∈ X.support, ∃ f g : ℂ → ℂ,
      (Differentiable ℂ f ∧ ∀ z, ‖f z‖ ≤ C * Real.exp (M * p z)) ∧
      (Differentiable ℂ g ∧ ∀ z, ‖g z‖ ≤ C * Real.exp (M * p z)) ∧
      (∀ b ∈ X.support, ∀ l < X.mult b,
        iteratedDeriv l f b / (l.factorial : ℂ) = if b = a ∧ l = 0 then 1 else 0) ∧
      (∀ b ∈ X.support, ∀ l < X.mult b,
        iteratedDeriv l g b / (l.factorial : ℂ) = if b = a ∧ l = X.mult a - 1 then 1 else 0) := by
  obtain ⟨M, hM, h⟩ := hX.exists_stable hp h0
  refine ⟨M, ⌈M⌉₊, hM, fun a _ ↦ ?_⟩
  have key : ∀ k : ℕ, ∃ f : ℂ → ℂ,
      (Differentiable ℂ f ∧ ∀ z, ‖f z‖ ≤ M * Real.exp (⌈M⌉₊ * p z)) ∧
      ∀ b ∈ X.support, ∀ l < X.mult b,
        iteratedDeriv l f b / (l.factorial : ℂ) = if b = a ∧ l = k then 1 else 0 := by
    intro k
    obtain ⟨f, hf, hb, hi⟩ := h (fun b l ↦ if b = a ∧ l = k then 1 else 0) fun b _ ↦ by
      refine (Finset.sum_le_sum (g := fun l ↦ if k = l then (1 : ℝ) else 0) fun l _ ↦ ?_).trans ?_
      · split_ifs with h1 h2
        · simp
        · exact absurd h1.right.symm h2
        all_goals simp
      · rw [Finset.sum_ite_eq]
        split_ifs <;> norm_num
    refine ⟨f, ⟨hf, fun z ↦ (hb z).trans ?_⟩, hi⟩
    have h1 := h0 z
    gcongr
    exact Nat.le_ceil M
  obtain ⟨f, hf, hfi⟩ := key 0
  obtain ⟨g, hg, hgi⟩ := key (X.mult a - 1)
  exact ⟨f, g, hf, hg, hfi, hgi⟩

end MOO
