/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Carleson
public import BeurlingInterpolation.Sufficiency
import BeurlingInterpolation.Schwarz

/-!
# M16 — Main results: Theorem 1, Theorem A for Beurling weights, `Ê'(ℝ)`

* `theorem1`: conditions (i) and (ii) characterize the `A_p`-interpolating varieties, for each
  Beurling weight; `theorem1_fourierE` is the case of the algebra `Ê'(ℝ)`.
* `theoremA`: the characterization by the derivatives of a function of `A_p` that vanishes on `X`.
* `isInterpolating_iff_conditionI`: in a region `|Im z| ≤ C ω |z|` condition (i) is enough.

## Implementation notes

The last result is Theorem 1 for the weight `c ω`, for which condition (ii) is empty. That condition
(i) passes from `ω` to `c ω` (`ConditionI.const_mul`) is proved by covering the disc `D(λ, c q(λ))`
by a number of small discs that does not depend on `λ`.
-/

public noncomputable section

open Set Metric

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- **Theorem 1**, p. 3462. Let `p z = |Im z| + ω |z|` be a Beurling weight. A variety
`X = {(λ, m_λ)}` is `A_p`-interpolating if and only if
(i) `N(λ, p(λ), X) ≤ C p(λ)` for all `λ ∈ Λ`, and
(ii) `sup_{x ∈ ℝ} ∑_{λ : |Im λ| > ω |λ|} m_λ |Im λ| / |x - λ|² < ∞`. -/
theorem theorem1 (hω : IsBeurlingWeight ω) (X : Variety) :
    IsInterpolating (weight ω) X ↔ ConditionI (weight ω) X ∧ ConditionII ω X :=
  ⟨fun h ↦ ⟨theorem4 hω h, h.conditionII hω⟩,
    fun h ↦ isInterpolating_of_conditionI_of_conditionII hω h.1 h.2⟩

/-- The algebra `Ê'(ℝ)` is `A_p` for the weight (1), `p z = |Im z| + log (1 + |z|²)`
(p. 3459). -/
theorem memA_log_iff_memFourierE (f : ℂ → ℂ) :
    MemA (weight fun t ↦ Real.log (1 + t ^ 2)) f ↔ MemFourierE f := by
  have he : ∀ (z : ℂ) (B : ℝ), Real.exp (B * Real.log (1 + ‖z‖ ^ 2)) = (1 + ‖z‖ ^ 2) ^ B :=
    fun z B ↦ by rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  constructor
  · rintro ⟨hf, A, B, -, hB, h⟩
    refine ⟨hf, 2 * B, B, Real.exp A, by positivity, hB, Real.exp_pos _, fun z ↦ (h z).trans ?_⟩
    have h1 : (1 + ‖z‖ ^ 2) ^ B ≤ (1 + ‖z‖) ^ (2 * B) := by
      rw [Real.rpow_mul (by positivity), Real.rpow_two]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg z]) hB.le
    have h2 : Real.exp (A + B * weight (fun t ↦ Real.log (1 + t ^ 2)) z) =
        Real.exp A * (1 + ‖z‖ ^ 2) ^ B * Real.exp (B * |z.im|) := by
      rw [← he, ← Real.exp_add, ← Real.exp_add]
      unfold weight
      congr 1
      ring
    rw [h2]
    gcongr
  · rintro ⟨hf, A, B, C, hA, hB, hC, h⟩
    set A' := |Real.log C| + A / 2 * Real.log 2 + 1 with hA'
    set B' := max (A / 2) B
    have : (0 : ℝ) ≤ A / 2 * Real.log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg one_le_two)
    refine ⟨hf, A', B', by positivity, lt_max_of_lt_right hB, fun z ↦ (h z).trans ?_⟩
    have h0 : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have hl : Real.log (1 + ‖z‖) * 2 ≤ Real.log 2 + Real.log (1 + ‖z‖ ^ 2) := by
      rw [← Real.log_mul two_ne_zero (by positivity), mul_comm, ← Nat.cast_two, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by push_cast; nlinarith [sq_nonneg (‖z‖ - 1)])
    rw [Real.rpow_def_of_pos h0]
    nth_rw 1 [← Real.exp_log hC]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h3 := mul_le_mul_of_nonneg_left hl (show 0 ≤ A / 2 by positivity)
    have h4 : A / 2 * Real.log (1 + ‖z‖ ^ 2) ≤ B' * Real.log (1 + ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
    have h5 : B * |z.im| ≤ B' * |z.im| :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    simp only [weight, mul_add]
    linarith [le_abs_self (Real.log C), hA']

/-- **Theorem 1 for `Ê'(ℝ)`**, the result of the title: the case
`p z = |Im z| + log (1 + |z|²)`. -/
theorem theorem1_fourierE (X : Variety) :
    (∀ v : ℂ → ℕ → ℂ, HasGrowth (weight fun t ↦ Real.log (1 + t ^ 2)) X v →
        ∃ f : ℂ → ℂ, MemFourierE f ∧ Interpolates X v f) ↔
      ConditionI (weight fun t ↦ Real.log (1 + t ^ 2)) X ∧
        ConditionII (fun t ↦ Real.log (1 + t ^ 2)) X := by
  rw [← theorem1 isBeurlingWeight_log_one_add_sq X]
  simp only [IsInterpolating, memA_log_iff_memFourierE]

/-- **Theorem A**, p. 3461, for Beurling weights: `X` is `A_p`-interpolating if and only if there is
`f ∈ A_p` with `X ⊆ 𝒵(f)` and `|f^{(m_λ)}(λ) / m_λ!| ≥ δ e^{-C p(λ)}` for all `λ ∈ Λ`. (The paper
quotes this from [BrLi95], for subharmonic weights; here it is a consequence of Theorem 1.) -/
theorem theoremA (hω : IsBeurlingWeight ω) (X : Variety) :
    IsInterpolating (weight ω) X ↔
      ∃ f : ℂ → ℂ, MemA (weight ω) f ∧
        (∀ a ∈ X.support, (X.mult a : ℕ∞) ≤ analyticOrderAt f a) ∧
        ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ a ∈ X.support, δ * Real.exp (-C * weight ω a) ≤
          ‖iteratedDeriv (X.mult a) f a / ((X.mult a).factorial : ℂ)‖ := by
  have hsupp : X.succ.support = X.support := by
    ext a
    change (if X.mult a = 0 then 0 else X.mult a + 1) ≠ 0 ↔ X.mult a ≠ 0
    split_ifs with h <;> simp [h]
  have hmult : ∀ a ∈ X.support, X.succ.mult a = X.mult a + 1 := fun a ha ↦
    ite_eq_right ((X.mem_support).1 ha)
  constructor
  · intro hX
    obtain ⟨hI, hII⟩ := (theorem1 hω X).1 hX
    have hs := (theorem1 hω X.succ).2 ⟨hI.succ hω, hII.succ⟩
    set v : ℂ → ℕ → ℂ := fun a l ↦ if l = X.mult a then 1 else 0 with hv
    have hgr : HasGrowth (weight ω) X.succ v := by
      refine ⟨1, 1, one_pos, fun a _ ↦ ?_⟩
      have h1 : ∑ l ∈ Finset.range (X.succ.mult a), ‖v a l‖ ≤ 1 := by
        simp only [hv, apply_ite (‖·‖), norm_one, norm_zero, Finset.sum_ite_eq']
        split_ifs <;> norm_num
      refine (mul_le_of_le_one_left (Real.exp_nonneg _) h1).trans (Real.exp_le_one_iff.2 ?_)
      have := hω.weight_nonneg a
      linarith
    obtain ⟨f, hf, hfv⟩ := hs v hgr
    have hval : ∀ a ∈ X.support, ∀ l < X.mult a + 1,
        iteratedDeriv l f a / (l.factorial : ℂ) = v a l := fun a ha l hl ↦
      hfv a (hsupp ▸ ha) l (by rw [hmult a ha]; exact hl)
    refine ⟨f, hf, fun a ha ↦ ?_, 1, 1, one_pos, one_pos, fun a ha ↦ ?_⟩
    · have han : AnalyticAt ℂ f a := hf.1.analyticAt a
      refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).2 fun l hl ↦ ?_
      have h := hval a ha l (by omega)
      rw [hv] at h
      simpa [hl.ne, l.factorial_ne_zero] using h
    · rw [hval a ha _ (Nat.lt_succ_self _)]
      have := hω.weight_nonneg a
      simpa [hv] using this
  · rintro ⟨f, ⟨hf, A, B, hA, hB, hfb⟩, hord, δ, C, hδ, -, hlow⟩
    set A' := max A |Real.log δ|
    set B' := max B C
    have hpk : HasPeakFamily ω X X.mult := by
      refine ⟨A', B', lt_max_of_lt_left hA, lt_max_of_lt_left hB, fun a ha ↦ ?_⟩
      have h0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt a)).1
        (hord a ha)
      obtain ⟨g, hg, hfg, hga, hgo⟩ := exists_eq_sub_pow_mul hf a (X.mult a) h0
      have hp := hω.weight_nonneg
      refine ⟨g, hg, fun z ↦ ?_, ?_, fun b hb hba ↦ ?_⟩
      · rw [← hfg]
        refine (hfb z).trans (Real.exp_le_exp.2 ?_)
        exact add_le_add (le_max_left _ _)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp z))
      · rw [hga]
        refine le_trans ?_ (hlow a ha)
        nth_rw 1 [← Real.exp_log hδ]
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 : |Real.log δ| ≤ A' := le_max_right _ _
        have h2 : C * weight ω a ≤ B' * weight ω a :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hp a)
        linarith [neg_abs_le (Real.log δ)]
      · rw [hgo b hba]
        exact hord b hb
    have hI := hpk.conditionI hω fun a ↦ Nat.le_succ _
    exact (theorem1 hω X).2 ⟨hI, hpk.conditionII hω (fun _ ↦ le_rfl) hI⟩

/-- Equivalent weights have the same interpolating varieties (p. 3465). -/
theorem isInterpolating_congr {p p' : ℂ → ℝ} {c c' : ℝ} (hc : 0 < c)
    (h₁ : ∀ z, p z ≤ c * p' z + c') (h₂ : ∀ z, p' z ≤ c * p z + c') :
    IsInterpolating p X ↔ IsInterpolating p' X := by
  have key : ∀ p p' : ℂ → ℝ, (∀ z, p z ≤ c * p' z + c') → (∀ z, p' z ≤ c * p z + c') →
      IsInterpolating p X → IsInterpolating p' X := by
    intro p p' h₁ h₂ hX v ⟨α, C, hα, hv⟩
    have hgr : HasGrowth p X v := by
      refine ⟨α * c, C * Real.exp (α * c'), mul_pos hα hc, fun a ha ↦ ?_⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hv a ha) (Real.exp_nonneg _))
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have := mul_le_mul_of_nonneg_left (h₂ a) hα.le
      linear_combination this
    obtain ⟨f, ⟨hf, A, B, hA, hB, hfb⟩, hfv⟩ := hX v hgr
    refine ⟨f, ⟨hf, A + B * |c'|, B * c, by positivity, mul_pos hB hc, fun z ↦
      (hfb z).trans (Real.exp_le_exp.2 ?_)⟩, hfv⟩
    have h3 := mul_le_mul_of_nonneg_left (h₁ z) hB.le
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self c') hB.le
    linear_combination h3 + h4
  exact ⟨key p p' h₁ h₂, key p' p h₂ h₁⟩

/-- For `λ` in the region `|Im z| ≤ c ω |z|`, `q(λ)` is controlled by `q` on the disc
`D(λ, c q(λ))`. -/
private theorem exists_bigWeight_le_of_region (hω : IsBeurlingWeight ω) {c : ℝ} (hc : 1 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ a z : ℂ, |a.im| ≤ c * ω ‖a‖ → ‖z - a‖ ≤ c * bigWeight ω a →
      bigWeight ω a ≤ K * bigWeight ω z := by
  have hc0 : 0 < c := by linarith
  obtain ⟨D, -, hD⟩ := hω.exists_le_add_add
  set η : ℝ := 1 / (2 * c * (1 + c)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨Cη, -, hsub⟩ := hω.exists_le_mul_add hη0
  set E := 2 * (η * c + Cη + D)
  refine ⟨1 + (1 + c) * (2 + |E|), by positivity, fun a z ha hz ↦ ?_⟩
  have hwa := hω.nonneg (norm_nonneg a)
  have hqa : bigWeight ω a ≤ 1 + (1 + c) * ω ‖a‖ := by
    have : 0 ≤ (1 + c) * ω ‖a‖ := mul_nonneg (by linarith) hwa
    refine max_le (by linarith) ?_
    unfold weight
    linear_combination ha
  have hcq : 0 ≤ c * bigWeight ω a := mul_nonneg hc0.le (bigWeight_pos ω a).le
  have h2 : ω ‖a‖ ≤ ω ‖z‖ + ω (c * bigWeight ω a) + D := by
    refine hD _ _ _ (norm_nonneg a) (norm_nonneg z) hcq ?_
    have := norm_le_norm_add_norm_sub z a
    linarith
  have h3 := hsub _ hcq
  have h4 : η * (c * bigWeight ω a) ≤ η * c + ω ‖a‖ / 2 := by
    have h5 : η * c * (1 + c) = 1 / 2 := by rw [hη]; field_simp
    calc η * (c * bigWeight ω a) = η * c * bigWeight ω a := by ring
      _ ≤ η * c * (1 + (1 + c) * ω ‖a‖) := by gcongr
      _ = η * c + η * c * (1 + c) * ω ‖a‖ := by ring
      _ = _ := by rw [h5]; ring
  have h6 : ω ‖a‖ ≤ 2 * ω ‖z‖ + |E| := by linarith [le_abs_self E]
  have h7 := apply_norm_le_bigWeight ω z
  have h8 := one_le_bigWeight ω z
  have h9 : ω ‖a‖ ≤ (2 + |E|) * bigWeight ω z := by
    have := le_mul_of_one_le_right (abs_nonneg E) h8
    linear_combination h6 + 2 * h7 + this
  have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 1 + c by linarith)
  linear_combination hqa + h10 + h8

/-- In the region `|Im z| ≤ c ω |z|`, the discs `D(λ, c q(λ))` contain `O(q(λ))` points. -/
private theorem exists_count_le_of_region (hω : IsBeurlingWeight ω) (d : LocalData ω X) {c : ℝ}
    (hc : 1 ≤ c) (hX : ∀ a ∈ X.support, |a.im| ≤ c * ω ‖a‖) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ a ∈ X.support,
      ∑ w ∈ X.near a (c * bigWeight ω a), (X.mult w : ℝ) ≤ N * bigWeight ω a := by
  obtain ⟨K', hK', hcomp⟩ := exists_bigWeight_le_of_region hω hc
  obtain ⟨K, hK, hle⟩ := hω.exists_bigWeight_le_mul c
  have hε : 0 < d.ε / K' := div_pos d.ε_pos hK'
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) c) hε
  have hC : 0 ≤ d.C := zero_le_one.trans d.one_le_C
  have : 0 ≤ K := zero_le_one.trans hK
  refine ⟨htf.toFinset.card * (d.C * K), by positivity, fun a ha ↦ ?_⟩
  set q := bigWeight ω a
  have hq0 : 0 < q := bigWeight_pos ω a
  set ζ : ℂ → ℂ := fun u ↦ a + q * u with hζ
  have hζa : ∀ u ∈ htf.toFinset, ‖ζ u - a‖ ≤ c * q := by
    intro u hu
    have h := hts (htf.mem_toFinset.1 hu)
    rw [mem_closedBall_zero_iff] at h
    rw [hζ, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hq0.le, mul_comm c]
    gcongr
  have hcover : ∀ w ∈ X.near a (c * q), (X.mult w : ℝ) ≤ ∑ u ∈ htf.toFinset,
      if w ∈ X.near (ζ u) (d.ε * bigWeight ω (ζ u)) then (X.mult w : ℝ) else 0 := by
    intro w hw
    obtain ⟨hwX, hw⟩ := (X.mem_near).1 hw
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0.ne'
    have hu' : (w - a) / q ∈ closedBall (0 : ℂ) c := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hq0.le, div_le_iff₀ hq0]
      exact hw
    obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 (hcov hu')
    have hu1 : u ∈ htf.toFinset := htf.mem_toFinset.2 hu
    have hmem : w ∈ X.near (ζ u) (d.ε * bigWeight ω (ζ u)) := by
      refine (X.mem_near).2 ⟨hwX, ?_⟩
      have e : w - ζ u = q * ((w - a) / q - u) := by
        rw [hζ, mul_sub, mul_div_cancel₀ _ hq']; ring
      rw [mem_ball, dist_eq_norm] at hwu
      rw [e, norm_mul, Complex.norm_of_nonneg hq0.le]
      calc q * ‖(w - a) / q - u‖ ≤ q * (d.ε / K') := by gcongr
        _ ≤ (K' * bigWeight ω (ζ u)) * (d.ε / K') := by
            gcongr
            exact hcomp a _ (hX a ha) (hζa u hu1)
        _ = _ := by field_simp
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> positivity) hu1)
    rw [ite_eq_left hmem]
  refine (Finset.sum_le_sum hcover).trans ?_
  rw [Finset.sum_comm, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun u hu ↦ ?_
  rw [Finset.sum_ite_mem]
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun _ _ _ ↦ Nat.cast_nonneg _).trans ?_
  rw [← X.count_eq_sum, mul_assoc]
  exact (d.count_le _).trans (mul_le_mul_of_nonneg_left (hle _ _ (hζa u hu)) hC)

/-- For varieties in a region `|Im z| ≤ c ω |z|`, condition (i) is not affected by replacing `ω`
by `c ω`. -/
theorem ConditionI.const_mul (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) {c : ℝ}
    (hc : 1 ≤ c) (hX : ∀ a ∈ X.support, |a.im| ≤ c * ω ‖a‖) :
    ConditionI (weight fun t ↦ c * ω t) X := by
  have hc0 : 0 < c := by linarith
  have hω' := hω.const_mul hc0
  obtain ⟨d⟩ := h.nonempty_localData hω
  obtain ⟨C₁, hC₁, h₁⟩ := (conditionI_iff_sum hω).1 h
  obtain ⟨N, hN, hcount⟩ := exists_count_le_of_region hω d hc hX
  have hlc := Real.log_nonneg hc
  refine (conditionI_iff_sum hω').2 ⟨C₁ + Real.log c * N, by positivity, fun a ha ↦ ?_⟩
  set q := bigWeight ω a with hq
  set q' := bigWeight (fun t ↦ c * ω t) a
  have hq0 : 0 < q := bigWeight_pos ω a
  have hq0' : 0 < q' := bigWeight_pos _ a
  have hwa := hω.nonneg (norm_nonneg a)
  have hqq : q ≤ q' := by
    refine max_le_max le_rfl ?_
    unfold weight
    gcongr
    exact le_mul_of_one_le_left hwa hc
  have hqc : q' ≤ c * q := by
    refine max_le (one_le_mul_of_one_le_of_one_le hc (one_le_bigWeight ω a)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_le_bigWeight ω a) hc0.le)
    unfold weight
    rw [mul_add]
    gcongr
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  have hterm : ∀ w ∈ (X.near a q').erase a, X.mult w * Real.log (q' / ‖w - a‖) ≤
      (if ‖w - a‖ ≤ q then X.mult w * Real.log (q / ‖w - a‖) else 0) +
        Real.log c * X.mult w := by
    intro w hw
    have hr : 0 < ‖w - a‖ := X.norm_sub_pos_of_mem_near_erase hw
    split_ifs with hwq
    · rw [mul_comm (Real.log c), ← mul_add]
      gcongr
      rw [add_comm, ← Real.log_mul hc0.ne' (div_pos hq0 hr).ne', ← mul_div_assoc]
      exact Real.log_le_log (div_pos hq0' hr) (by gcongr)
    · rw [zero_add, mul_comm (Real.log c)]
      gcongr
      refine (div_le_iff₀ hr).2 (hqc.trans ?_)
      gcongr
      exact (not_le.1 hwq).le
  have hfil : ((X.near a q').erase a).filter (fun w ↦ ‖w - a‖ ≤ q) = (X.near a q).erase a := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, X.mem_near]
    exact ⟨fun h ↦ ⟨h.1.1, h.1.2.1, h.2⟩,
      fun h ↦ ⟨⟨h.1, h.2.1, h.2.2.trans hqq⟩, h.2.2⟩⟩
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfil, ← Finset.mul_sum] at hsum
  have hlast : X.mult a * Real.log q' ≤ X.mult a * Real.log q + Real.log c * X.mult a := by
    rw [mul_comm (Real.log c), ← mul_add, add_comm, ← Real.log_mul hc0.ne' hq0.ne']
    gcongr
  have hmem : a ∈ X.near a q' := (X.mem_near).2 ⟨ha, by simpa using hq0'.le⟩
  have hn : ∑ w ∈ (X.near a q').erase a, (X.mult w : ℝ) + X.mult a ≤ N * q := by
    rw [Finset.sum_erase_add _ _ hmem]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (X.near_mono a hqc)
      fun _ _ _ ↦ Nat.cast_nonneg _).trans (hcount a ha)
  have h2 := h₁ a ha
  rw [← hq] at h2
  have h3 := mul_le_mul_of_nonneg_left hn hlc
  have h4 : (C₁ + Real.log c * N) * q ≤ (C₁ + Real.log c * N) * q' :=
    mul_le_mul_of_nonneg_left hqq (by positivity)
  linear_combination hsum + hlast + h2 + h3 + h4

/-- The geometric condition of Ehrenpreis–Malliavin and Squires (p. 3460 and Remark 2): if `Λ` is
contained in a region `|Im z| ≤ C ω |z|`, then `X` is interpolating if and only if condition (i)
holds. -/
theorem isInterpolating_iff_conditionI (hω : IsBeurlingWeight ω)
    (hX : ∃ C : ℝ, ∀ a ∈ X.support, |a.im| ≤ C * ω ‖a‖) :
    IsInterpolating (weight ω) X ↔ ConditionI (weight ω) X := by
  refine ⟨fun h ↦ theorem4 hω h, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := hX
  set c := max C 1
  have hc : 1 ≤ c := le_max_right _ _
  have hc0 : 0 < c := by linarith
  have hX' : ∀ a ∈ X.support, |a.im| ≤ c * ω ‖a‖ := fun a ha ↦
    (hC a ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω.nonneg (norm_nonneg a)))
  have hII : ConditionII (fun t ↦ c * ω t) X := by
    have h0 : ∀ x, carlesonSum (fun t ↦ c * ω t) X x = 0 := by
      intro x
      refine tsum_eq_zero_iff.2 fun a ↦ ?_
      have : X.mult a = 0 := by
        by_contra hm
        exact (hX' a ((X.mem_support).2 hm)).not_gt a.property
      simp [this]
    simp [ConditionII, h0]
  have h' := isInterpolating_of_conditionI_of_conditionII (hω.const_mul hc0)
    (h.const_mul hω hc hX') hII
  have hp := hω.weight_nonneg
  have h1 : ∀ z, weight ω z ≤ weight (fun t ↦ c * ω t) z := fun z ↦ by
    have := le_mul_of_one_le_left (hω.nonneg (norm_nonneg z)) hc
    unfold weight
    linarith
  have h2 : ∀ z, weight (fun t ↦ c * ω t) z ≤ c * weight ω z := fun z ↦ by
    have := le_mul_of_one_le_left (abs_nonneg z.im) hc
    unfold weight
    rw [mul_add]
    linarith
  refine (isInterpolating_congr (c := c) (c' := 0) hc0 (fun z ↦ ?_) fun z ↦ ?_).1 h'
  · rw [add_zero]; exact h2 z
  · rw [add_zero]; exact (h1 z).trans (le_mul_of_one_le_left ((hp z).trans (h1 z)) hc)

end MOO
