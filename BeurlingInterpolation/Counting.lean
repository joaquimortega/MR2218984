/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Weight
import TauCeti.Data.Fintype.Lattice

/-!
# M02 — Counting functions

`n(z, r)` and `N(z, r)` as finite sums over the points `X.near z r` of `Λ` in the closed disc
`D(z, r)`, the operations `X.reflect` and `X.succ` on varieties, and conditions (i) and (ii) in
terms of finite sums, with `q = max 1 p` instead of `p` in (i).
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

namespace Variety

variable (X : Variety)

/-- `λ ∈ Λ` means `m_λ ≠ 0`. -/
theorem mem_support {a : ℂ} : a ∈ X.support ↔ X.mult a ≠ 0 :=
  Iff.rfl

/-- `Λ` has finitely many points in each closed disc `D(z, r)`. -/
theorem finite_support_inter_closedBall (z : ℂ) (r : ℝ) : (X.support ∩ closedBall z r).Finite := by
  refine (X.finite_inter_closedBall (‖z‖ + r)).subset fun w hw ↦ ⟨hw.1, ?_⟩
  have h1 : ‖w - z‖ ≤ r := by simpa [dist_eq_norm] using hw.2
  have h2 := norm_le_norm_add_norm_sub' w z
  rw [mem_closedBall_zero_iff]
  linarith

/-- The points of `Λ` in the closed disc `D(z, r)`. -/
def near (z : ℂ) (r : ℝ) : Finset ℂ :=
  (X.finite_support_inter_closedBall z r).toFinset

/-- `w ∈ X.near z r` means `w ∈ Λ` and `|w - z| ≤ r`. -/
theorem mem_near {z w : ℂ} {r : ℝ} : w ∈ X.near z r ↔ w ∈ X.support ∧ ‖w - z‖ ≤ r := by
  simp [near, dist_eq_norm]

/-- `m_λ > 0` at the points of `Λ`. -/
theorem mult_pos {a : ℂ} (ha : a ∈ X.support) : 0 < X.mult a :=
  Nat.pos_of_ne_zero (X.mem_support.1 ha)

/-- `X.near z r` increases with `r`. -/
theorem near_mono (z : ℂ) {r s : ℝ} (h : r ≤ s) : X.near z r ⊆ X.near z s := fun w hw ↦ by
  rw [mem_near] at hw ⊢
  exact ⟨hw.1, hw.2.trans h⟩

/-- `|w - z| > 0` for the points of `X.near z r` other than `z`. -/
theorem norm_sub_pos_of_mem_near_erase {z w : ℂ} {r : ℝ} (hw : w ∈ (X.near z r).erase z) :
    0 < ‖w - z‖ :=
  norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hw))

/-- The terms `log (r / |w - z|)` of the sum for `N(z, r)` are nonnegative. -/
theorem log_div_norm_sub_nonneg {z w : ℂ} {r : ℝ} (hw : w ∈ (X.near z r).erase z) :
    0 ≤ Real.log (r / ‖w - z‖) :=
  Real.log_nonneg <| (one_le_div (X.norm_sub_pos_of_mem_near_erase hw)).2
    (X.mem_near.1 (Finset.mem_of_mem_erase hw)).2

/-- `n(z, r) = ∑_{w ∈ Λ, |w - z| ≤ r} m_w`. -/
theorem count_eq_sum (z : ℂ) (r : ℝ) : X.count z r = ∑ w ∈ X.near z r, (X.mult w : ℝ) := by
  rw [count, finsum_mem_eq_sum_of_inter_support_eq (t := X.near z r), Nat.cast_sum]
  ext w
  simp only [mem_inter_iff, mem_closedBall, dist_eq_norm, Finset.mem_coe, mem_near, support]
  tauto

/-- `n(z, 0) = m_z`. -/
theorem count_zero (z : ℂ) : X.count z 0 = X.mult z := by
  have h : closedBall z 0 = {z} := closedBall_zero
  rw [count, h, finsum_mem_singleton]

/-- `0 ≤ n(z, r)`. -/
theorem count_nonneg (z : ℂ) (r : ℝ) : 0 ≤ X.count z r := by
  unfold count
  positivity

/-- `n(z, r) ≤ n(w, s)` if `D(z, r) ⊆ D(w, s)`. -/
theorem count_le_count {z w : ℂ} {r s : ℝ} (h : closedBall z r ⊆ closedBall w s) :
    X.count z r ≤ X.count w s := by
  rw [count_eq_sum, count_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun _ _ _ ↦ by positivity
  rw [mem_near, ← dist_eq_norm] at ha ⊢
  exact ⟨ha.1, h ha.2⟩

/-- `n(z, t) - n(z, 0)`, `0 ≤ t ≤ r`, as a sum over the points of `D(z, r) \ {z}`. -/
private theorem count_sub_count_zero (z : ℂ) {r t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) :
    X.count z t - X.count z 0 =
      ∑ w ∈ (X.near z r).erase z, if ‖w - z‖ ≤ t then (X.mult w : ℝ) else 0 := by
  have h1 : X.near z t = (X.near z r).filter fun w ↦ ‖w - z‖ ≤ t := by
    ext w
    simp only [Finset.mem_filter, mem_near]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans htr⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [count_zero, count_eq_sum, h1, Finset.sum_filter, sub_eq_iff_eq_add]
  by_cases hz : z ∈ X.near z r
  · rw [← Finset.sum_erase_add _ _ hz]
    simp [ht]
  · have h0 : X.mult z = 0 := by
      by_contra h
      exact hz (X.mem_near.2 ⟨h, by simpa using ht.trans htr⟩)
    rw [Finset.erase_eq_of_notMem hz, h0, Nat.cast_zero, add_zero]

/-- The function `c 1_{t ≥ s} / t` is integrable on `(0, r)`. -/
private theorem intervalIntegrable_step_div {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (c : ℝ) :
    IntervalIntegrable (fun t ↦ (if s ≤ t then c else 0) / t) volume 0 r := by
  have h : (fun t ↦ (if s ≤ t then c else 0) / t) = (Ici s).indicator fun t ↦ c / max s t := by
    funext t
    by_cases h : s ≤ t <;> simp [h]
  have hc : Continuous fun t : ℝ ↦ c / max s t :=
    continuous_const.div (continuous_const.max continuous_id) fun t ↦
      (hs.trans_le (le_max_left s t)).ne'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr, h]
  exact (hc.integrableOn_Ioc).indicator measurableSet_Ici

/-- `∫₀^r c 1_{t ≥ s} dt / t = c log (r / s)`. -/
private theorem integral_step_div {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (c : ℝ) :
    ∫ t in (0 : ℝ)..r, (if s ≤ t then c else 0) / t = c * Real.log (r / s) := by
  have h : (fun t ↦ (if s ≤ t then c else 0) / t) = (Ici s).indicator fun t ↦ c * t⁻¹ := by
    funext t
    by_cases h : s ≤ t <;> simp [h, div_eq_mul_inv]
  have hset : Ioc 0 r ∩ Ici s = Icc s r := by
    ext t
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.trans_le h.1, h.2⟩, h.1⟩⟩
  rw [intervalIntegral.integral_of_le (hs.le.trans hsr), h,
    setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hsr, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hs (hs.trans_le hsr)]

/-- `N(z, r) = ∑_{0 < |w - z| ≤ r} m_w log (r / |w - z|) + m_z log r`. -/
theorem intCount_eq (z : ℂ) {r : ℝ} (hr : 0 < r) :
    X.intCount z r = ∑ w ∈ (X.near z r).erase z, X.mult w * Real.log (r / ‖w - z‖) +
      X.mult z * Real.log r := by
  have hmem : ∀ w ∈ (X.near z r).erase z, 0 < ‖w - z‖ ∧ ‖w - z‖ ≤ r := fun w hw ↦
    ⟨X.norm_sub_pos_of_mem_near_erase hw, (X.mem_near.1 (Finset.mem_of_mem_erase hw)).2⟩
  have h : ∫ t in (0 : ℝ)..r, (X.count z t - X.count z 0) / t =
      ∫ t in (0 : ℝ)..r, ∑ w ∈ (X.near z r).erase z,
        (if ‖w - z‖ ≤ t then (X.mult w : ℝ) else 0) / t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hr.le] at ht
    simp only [X.count_sub_count_zero z ht.1 ht.2, Finset.sum_div]
  rw [intCount, h, count_zero, intervalIntegral.integral_finsetSum fun w hw ↦
    intervalIntegrable_step_div (hmem w hw).1 hr.le _]
  congr 1
  exact Finset.sum_congr rfl fun w hw ↦ integral_step_div (hmem w hw).1 (hmem w hw).2 _

/-- The reflection of `X` in the real axis. -/
def reflect : Variety where
  mult z := X.mult (starRingEnd ℂ z)
  finite_inter_closedBall R := by
    refine ((X.finite_inter_closedBall R).preimage
      (f := starRingEnd ℂ) (star_injective.injOn)).subset fun z hz ↦ ⟨hz.1, ?_⟩
    simpa using hz.2

/-- `X` with all the multiplicities increased by one. -/
def succ : Variety where
  mult z := if X.mult z = 0 then 0 else X.mult z + 1
  finite_inter_closedBall R := (X.finite_inter_closedBall R).subset fun z hz ↦
    ⟨fun h ↦ hz.1 (by simp [h]), hz.2⟩

end Variety

variable {ω : ℝ → ℝ} {X : Variety}

/-- Condition (i) can be stated with `q = max 1 p` instead of `p`. -/
theorem conditionI_iff_bigWeight (hω : IsBeurlingWeight ω) :
    ConditionI (weight ω) X ↔
      ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, X.intCount a (bigWeight ω a) ≤ C * bigWeight ω a := by
  have hE := hω.finite_weight_le X 1
  have hq : ∀ a ∈ X.support, a ∉ hE.toFinset → bigWeight ω a = weight ω a := fun a ha h ↦ by
    rw [Set.Finite.mem_toFinset] at h
    exact max_eq_right (not_le.1 fun h' ↦ h ⟨ha, h'⟩).le
  constructor
  · rintro ⟨C, hC, h⟩
    set M := ∑ a ∈ hE.toFinset, |X.intCount a (bigWeight ω a)|
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨C + M, by positivity, fun a ha ↦ ?_⟩
    have hq1 := one_le_bigWeight ω a
    have hMq : M ≤ M * bigWeight ω a := le_mul_of_one_le_right hM0 hq1
    have hCq : 0 ≤ C * bigWeight ω a := mul_nonneg hC.le (by linarith)
    rw [add_mul]
    by_cases hm : a ∈ hE.toFinset
    · have : |X.intCount a (bigWeight ω a)| ≤ M :=
        Finset.single_le_sum (f := fun a ↦ |X.intCount a (bigWeight ω a)|)
          (fun _ _ ↦ abs_nonneg _) hm
      linarith [le_abs_self (X.intCount a (bigWeight ω a))]
    · have := h a ha
      rw [← hq a ha hm] at this
      linarith [mul_nonneg hM0 (zero_le_one.trans hq1)]
  · rintro ⟨C, hC, h⟩
    set M := ∑ a ∈ hE.toFinset, |X.intCount a (weight ω a) / weight ω a|
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨C + M, by positivity, fun a ha ↦ ?_⟩
    have hp := hω.weight_nonneg a
    rw [add_mul]
    by_cases hm : a ∈ hE.toFinset
    · rcases hp.eq_or_lt with h0 | h0
      · simp [Variety.intCount, ← h0]
      have : |X.intCount a (weight ω a) / weight ω a| ≤ M :=
        Finset.single_le_sum (f := fun a ↦ |X.intCount a (weight ω a) / weight ω a|)
          (fun _ _ ↦ abs_nonneg _) hm
      have h1 := (div_le_iff₀ h0).1 ((le_abs_self _).trans this)
      linarith [mul_nonneg hC.le hp]
    · have := h a ha
      rw [hq a ha hm] at this
      linarith [mul_nonneg hM0 hp]

/-- Condition (i) in terms of sums:
`∑_{0 < |w - λ| ≤ q(λ)} m_w log (q(λ) / |w - λ|) + m_λ log q(λ) ≤ C q(λ)`. -/
theorem conditionI_iff_sum (hω : IsBeurlingWeight ω) :
    ConditionI (weight ω) X ↔
      ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support,
        ∑ w ∈ (X.near a (bigWeight ω a)).erase a, X.mult w * Real.log (bigWeight ω a / ‖w - a‖) +
          X.mult a * Real.log (bigWeight ω a) ≤ C * bigWeight ω a := by
  rw [conditionI_iff_bigWeight hω]
  simp only [X.intCount_eq _ (bigWeight_pos ω _)]

/-- The two consequences of condition (i) at a point of `Λ`: both summands of `N(λ, q(λ))` are
bounded by `C q(λ)`. -/
theorem ConditionI.exists_sum_le (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support,
      ∑ w ∈ (X.near a (bigWeight ω a)).erase a, X.mult w * Real.log (bigWeight ω a / ‖w - a‖) ≤
          C * bigWeight ω a ∧
        X.mult a * Real.log (bigWeight ω a) ≤ C * bigWeight ω a := by
  obtain ⟨C, hC, h⟩ := (conditionI_iff_sum hω).1 h
  refine ⟨C, hC, fun a ha ↦ ?_⟩
  have h1 : 0 ≤ ∑ w ∈ (X.near a (bigWeight ω a)).erase a,
      X.mult w * Real.log (bigWeight ω a / ‖w - a‖) :=
    Finset.sum_nonneg fun w hw ↦ mul_nonneg (Nat.cast_nonneg _) (X.log_div_norm_sub_nonneg hw)
  have h2 : 0 ≤ X.mult a * Real.log (bigWeight ω a) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_bigWeight ω a))
  have := h a ha
  exact ⟨by linarith, by linarith⟩

/-- Under condition (i), `m_λ ≤ C q(λ)`. -/
theorem ConditionI.exists_mult_le (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, X.mult a ≤ C * bigWeight ω a := by
  obtain ⟨C, hC, h⟩ := h.exists_sum_le hω
  have hfin := hω.finite_weight_le X 2
  obtain ⟨N, hN⟩ := (hfin.image X.mult).bddAbove
  refine ⟨max (C / Real.log 2) (N + 1), by positivity, fun a ha ↦ ?_⟩
  have hq1 := one_le_bigWeight ω a
  by_cases hq : bigWeight ω a ≤ 2
  · have : X.mult a ≤ N := hN ⟨a, ⟨ha, (weight_le_bigWeight ω a).trans hq⟩, rfl⟩
    have h2 : (X.mult a : ℝ) ≤ N := by exact_mod_cast this
    have h3 := le_max_right (C / Real.log 2) (N + 1 : ℝ)
    nlinarith
  · push Not at hq
    have hl := Real.log_pos one_lt_two
    have h3 : Real.log 2 ≤ Real.log (bigWeight ω a) := Real.log_le_log two_pos hq.le
    have h4 : X.mult a * Real.log 2 ≤ C * bigWeight ω a :=
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans (h a ha).2
    calc (X.mult a : ℝ) ≤ C * bigWeight ω a / Real.log 2 := (le_div_iff₀ hl).2 h4
      _ = C / Real.log 2 * bigWeight ω a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

/-- The points `λ` of a variety with `|Im λ| > ω |λ|` stay away from the real axis: `|Im λ| ≥ η`.
At these points `q(λ) ≤ (2 / η) |Im λ|`. -/
theorem IsBeurlingWeight.exists_le_abs_im (hω : IsBeurlingWeight ω) (X : Variety) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ a ∈ X.support, ω ‖a‖ < |a.im| →
      η ≤ |a.im| ∧ bigWeight ω a ≤ 2 / η * |a.im| := by
  have := (hω.finite_weight_le X 2).to_subtype
  obtain ⟨c, hc, h⟩ := TauCeti.Finite.exists_pos_forall_le_of_pos
    fun a : {a ∈ X.support | weight ω a ≤ 2} ↦ |(a : ℂ).im|
  have h0 : 0 < min 1 c := lt_min one_pos hc
  refine ⟨min 1 c, h0, min_le_left _ _, fun a ha hl ↦ ?_⟩
  have hp : weight ω a < 2 * |a.im| := by unfold weight; linarith
  have hη : min 1 c ≤ |a.im| := by
    by_cases h2 : weight ω a ≤ 2
    · exact (min_le_right _ _).trans
        (h ⟨a, ha, h2⟩ ((hω.nonneg (norm_nonneg a)).trans_lt hl))
    · linarith [min_le_left 1 c]
  have h3 : 1 ≤ 1 / min 1 c * |a.im| := by rwa [one_div_mul_eq_div, one_le_div h0]
  have h4 : |a.im| ≤ 1 / min 1 c * |a.im| :=
    le_mul_of_one_le_left (abs_nonneg _) ((one_le_div h0).2 (min_le_left _ _))
  have h5 : 2 / min 1 c * |a.im| = 2 * (1 / min 1 c * |a.im|) := by ring
  exact ⟨hη, by rw [h5]; exact max_le (by linarith) (by linarith)⟩

/-- Condition (ii) in terms of finite sums: `∑_{λ ∈ F} m_λ |Im λ| / |x - λ|² ≤ C` for all `x ∈ ℝ`
and all finite sets `F` of points with `|Im λ| > ω |λ|`. -/
theorem conditionII_iff (ω : ℝ → ℝ) (X : Variety) :
    ConditionII ω X ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ∀ F : Finset ℂ, (∀ a ∈ F, ω ‖a‖ < |a.im|) →
      ∑ a ∈ F, X.mult a * |a.im| / ‖(x : ℂ) - a‖ ^ 2 ≤ C := by
  constructor
  · intro h
    refine ⟨(⨆ x : ℝ, carlesonSum ω X x).toReal + 1, by positivity, fun x F hF ↦ ?_⟩
    have h1 : ENNReal.ofReal (∑ a ∈ F, X.mult a * |a.im| / ‖(x : ℂ) - a‖ ^ 2) ≤
        ⨆ x : ℝ, carlesonSum ω X x := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity,
        ← Finset.sum_subtype_of_mem
          (fun a : ℂ ↦ ENNReal.ofReal (X.mult a * |a.im| / ‖(x : ℂ) - a‖ ^ 2)) hF]
      exact (sum_le_tsum _).trans (le_iSup (carlesonSum ω X) x)
    have h2 := (ENNReal.ofReal_le_iff_le_toReal h.ne).1 h1
    linarith
  · rintro ⟨C, -, h⟩
    refine lt_of_le_of_lt (iSup_le fun x ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    rw [carlesonSum, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have := h x (s.map (Function.Embedding.subtype _)) fun a ha ↦ by
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
      exact b.property
    rwa [Finset.sum_map] at this

/-- The multiplicities of `X.succ` are at most twice those of `X`. -/
private theorem succ_mult_le (X : Variety) (a : ℂ) : (X.succ.mult a : ℝ) ≤ 2 * X.mult a := by
  have : X.succ.mult a ≤ 2 * X.mult a := by
    simp only [Variety.succ]
    split_ifs <;> omega
  exact_mod_cast this

/-- Condition (i) is not affected by increasing the multiplicities by one. -/
theorem ConditionI.succ (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ConditionI (weight ω) X.succ := by
  rw [conditionI_iff_sum hω] at h ⊢
  obtain ⟨C, hC, h⟩ := h
  have hsupp : X.succ.support = X.support := by
    ext a
    simp only [Variety.support, Variety.succ, Function.mem_support]
    split_ifs with h <;> simp [h]
  refine ⟨2 * C, by positivity, fun a ha ↦ ?_⟩
  have hnear : X.succ.near a (bigWeight ω a) = X.near a (bigWeight ω a) := by
    ext w
    simp only [Variety.mem_near, hsupp]
  rw [hsupp] at ha
  have hlog : ∀ w ∈ (X.near a (bigWeight ω a)).erase a,
      0 ≤ Real.log (bigWeight ω a / ‖w - a‖) := fun _ hw ↦ X.log_div_norm_sub_nonneg hw
  have h1 : ∑ w ∈ (X.near a (bigWeight ω a)).erase a,
        X.succ.mult w * Real.log (bigWeight ω a / ‖w - a‖) ≤
      2 * ∑ w ∈ (X.near a (bigWeight ω a)).erase a,
        X.mult w * Real.log (bigWeight ω a / ‖w - a‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (succ_mult_le X w) (hlog w hw)
  have h2 : X.succ.mult a * Real.log (bigWeight ω a) ≤
      2 * (X.mult a * Real.log (bigWeight ω a)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (succ_mult_le X a) (Real.log_nonneg (one_le_bigWeight ω a))
  rw [hnear]
  linarith [h a ha]

/-- Condition (ii) is not affected by increasing the multiplicities by one. -/
theorem ConditionII.succ (h : ConditionII ω X) : ConditionII ω X.succ := by
  rw [conditionII_iff] at h ⊢
  obtain ⟨C, hC, h⟩ := h
  refine ⟨2 * C, by positivity, fun x F hF ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x F hF) zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← mul_div_assoc, ← mul_assoc]
  gcongr
  exact succ_mult_le X a

end MOO
