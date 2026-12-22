/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Main

/-!
# M17 — Remark 2: condition (i) does not imply condition (ii)

The variety `sectorVariety` consists of `2ⁿ` equispaced points on each of the segments
`{Im z = 2ⁿ, |Re z| < Im z}`, `n ≥ 1`, with multiplicity one. It satisfies condition (i) and not
condition (ii) for any Beurling weight (`remark2`).

## Implementation notes

The points are numbered as `pt n j`, with `n ≥ 1` the row and `j < 2ⁿ` the position in the row.
The number of points of a disc is bounded by the cardinality of an interval of integers: that of the
positions in the row, if the disc meets one row only, and that of the codes `2ᵏ + i` of the points
`pt k i` otherwise.
-/

@[expose] public noncomputable section

open Complex Set Metric

namespace MOO

variable {ω : ℝ → ℝ}

/-- The points `a + 2^n i`, `n ≥ 1`, with `a` an odd integer and `|a| < 2^n`: in each segment
`{Im z = 2^n, |Re z| < Im z}` there are `2^n` equispaced points. -/
def sectorSet : Set ℂ :=
  {z | ∃ (n : ℕ) (a : ℤ), 1 ≤ n ∧ Odd a ∧ |a| < 2 ^ n ∧ z = a + 2 ^ n * I}

/-- The point number `j` of the row `n` of `sectorSet`. -/
private def pt (n j : ℕ) : ℂ :=
  ⟨2 * j + 1 - 2 ^ n, 2 ^ n⟩

private theorem mem_sectorSet_iff {z : ℂ} :
    z ∈ sectorSet ↔ ∃ n j : ℕ, 1 ≤ n ∧ j < 2 ^ n ∧ z = pt n j := by
  constructor
  · rintro ⟨n, a, hn, hodd, ha, rfl⟩
    have heven : Even (2 ^ n : ℤ) := (even_two).pow_of_ne_zero (by lia)
    obtain ⟨m, hm⟩ := hodd.add_even heven
    rw [abs_lt] at ha
    have : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by push_cast; ring
    refine ⟨n, m.toNat, hn, by lia, ?_⟩
    have h3 : ((m.toNat : ℕ) : ℤ) = m := by lia
    have h4 : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast h3
    have h5 : (a : ℝ) + 2 ^ n = 2 * m + 1 := by exact_mod_cast hm
    have h6 : (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) := by push_cast; ring
    apply Complex.ext
    · simp only [pt, h6, add_re, intCast_re, re_ofReal_mul, I_re, mul_zero, add_zero, h4]
      linarith
    · simp only [pt, h6, add_im, intCast_im, im_ofReal_mul, I_im, mul_one, zero_add]
  · rintro ⟨n, j, hn, hj, rfl⟩
    have heven : Even (2 ^ n : ℤ) := (even_two).pow_of_ne_zero (by lia)
    have : (j : ℤ) < 2 ^ n := by exact_mod_cast hj
    refine ⟨n, 2 * j + 1 - 2 ^ n, hn, (odd_two_mul_add_one (j : ℤ)).sub_even heven,
      abs_lt.2 (by constructor <;> lia), ?_⟩
    have h6 : (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) := by push_cast; ring
    apply Complex.ext
    · simp only [pt, h6, add_re, intCast_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      push_cast
      ring
    · simp only [pt, h6, add_im, intCast_im, im_ofReal_mul, I_im, mul_one, zero_add]

private theorem abs_pt_re_le {n j : ℕ} (hj : j < 2 ^ n) : |(pt n j).re| ≤ 2 ^ n := by
  have h : (j : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hj
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  exact abs_le.2 ⟨by simp only [pt]; linarith, by simp only [pt]; linarith⟩

private theorem two_le_two_pow {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ≤ 2 ^ n :=
  le_self_pow₀ one_le_two (by lia)

/-- Different rows are far from each other. -/
private theorem two_pow_le_abs_sub {n k : ℕ} (h : n ≠ k) :
    (2 : ℝ) ^ n ≤ 2 * |(2 : ℝ) ^ n - 2 ^ k| := by
  rcases lt_or_gt_of_ne h with h | h
  · have h1 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two h
    rw [pow_succ] at h1
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h1 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two h
    rw [pow_succ] at h1
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem two_le_norm_sub {n j k i : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (h : pt n j ≠ pt k i) :
    2 ≤ ‖pt n j - pt k i‖ := by
  by_cases hnk : n = k
  · subst hnk
    have hji : (j : ℤ) - i ≠ 0 := fun h0 ↦ h (by rw [show j = i by lia])
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - i| := by exact_mod_cast Int.one_le_abs hji
    refine le_trans ?_ (abs_re_le_norm _)
    have h2 : (pt n j - pt n i).re = 2 * ((j : ℝ) - i) := by simp only [pt, sub_re]; ring
    rw [h2, abs_mul, abs_two]
    linarith
  · refine le_trans ?_ (abs_im_le_norm _)
    have h1 := two_pow_le_abs_sub hnk
    have h2 := two_pow_le_abs_sub (Ne.symm hnk)
    rw [abs_sub_comm] at h2
    simp only [pt, sub_im]
    rcases Nat.lt_or_gt_of_ne hnk with h | h
    · have : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (by lia)
      linarith
    · have : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by lia)
      linarith

/-- `sectorSet` is discrete. -/
theorem finite_sectorSet_inter_closedBall (R : ℝ) :
    (Function.support (sectorSet.indicator (1 : ℂ → ℕ)) ∩ closedBall 0 R).Finite := by
  refine ((Finset.range (⌊R⌋₊ + 1) ×ˢ Finset.range (⌊R⌋₊ + 1)).finite_toSet.image
    fun q ↦ pt q.1 q.2).subset fun z ⟨hz, hzR⟩ ↦ ?_
  obtain ⟨n, j, -, hj, rfl⟩ := mem_sectorSet_iff.1 (mem_of_indicator_ne_zero hz)
  rw [mem_closedBall_zero_iff] at hzR
  have h1 : (2 : ℝ) ^ n ≤ R := by
    refine le_trans ?_ ((abs_im_le_norm (pt n j)).trans hzR)
    exact le_abs_self _
  have h2 : 2 ^ n ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have h3 : n < 2 ^ n := Nat.lt_two_pow_self
  refine ⟨(n, j), ?_, rfl⟩
  simp only [Finset.coe_product, Finset.coe_range, mem_prod, mem_Iio]
  lia

/-- The variety of Remark 2: the points of `sectorSet` with multiplicity one. -/
def sectorVariety : Variety where
  mult := sectorSet.indicator 1
  finite_inter_closedBall := finite_sectorSet_inter_closedBall

private theorem support_sectorVariety : sectorVariety.support = sectorSet := by
  ext z
  simp [Variety.support, sectorVariety]

private theorem mult_sectorVariety {z : ℂ} (hz : z ∈ sectorSet) : sectorVariety.mult z = 1 :=
  indicator_of_mem hz _

/-- In a small disc there are only points of the row of its centre. -/
private theorem card_row_le {n j : ℕ} (hj : j < 2 ^ n) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : 2 * t < 2 ^ n) {S : Finset ℂ}
    (hS : ∀ w ∈ S, ∃ k i : ℕ, 1 ≤ k ∧ i < 2 ^ k ∧ w = pt k i ∧ ‖pt k i - pt n j‖ ≤ t ∧
      2 ≤ ‖pt k i - pt n j‖) : (S.card : ℝ) ≤ t + 1 := by
  have key : ∀ w ∈ S, ∃ i : ℤ, w.re = 2 * i + 1 - 2 ^ n ∧ w.im = 2 ^ n ∧
      |(i : ℝ) - j| ≤ t / 2 := by
    intro w hw
    obtain ⟨k, i, -, -, rfl, h1, -⟩ := hS w hw
    have hkn : k = n := by
      by_contra hkn
      have h2 := two_pow_le_abs_sub (Ne.symm hkn)
      rw [abs_sub_comm] at h2
      have h3 := (abs_im_le_norm (pt k i - pt n j)).trans h1
      simp only [pt, sub_im] at h3
      linarith
    subst hkn
    refine ⟨i, by simp [pt], rfl, ?_⟩
    have h3 := (abs_re_le_norm (pt k i - pt k j)).trans h1
    have h4 : (pt k i - pt k j).re = 2 * ((i : ℝ) - j) := by simp only [pt, sub_re]; ring
    rw [h4, abs_mul, abs_two] at h3
    push_cast
    linarith
  set M : ℤ := ⌊t / 2⌋
  have hM : 0 ≤ M := Int.floor_nonneg.2 (by positivity)
  have h : S.card ≤ (Finset.Icc (-M) M).card := by
    refine Finset.card_le_card_of_injOn (fun w ↦ ⌊(w.re - 1 + 2 ^ n) / 2⌋ - j) ?_ ?_
    · intro w hw
      obtain ⟨i, h1, -, h3⟩ := key w hw
      have h4 : ⌊(w.re - 1 + 2 ^ n) / 2⌋ = i := by
        rw [h1, show (2 * (i : ℝ) + 1 - 2 ^ n - 1 + 2 ^ n) / 2 = i by ring, Int.floor_intCast]
      simp only [h4, Finset.coe_Icc, mem_Icc]
      rw [abs_le] at h3
      refine ⟨?_, Int.le_floor.2 (by push_cast; exact h3.right)⟩
      rw [neg_le]
      exact Int.le_floor.2 (by push_cast; linarith [h3.left])
    · intro w hw w' hw' he
      obtain ⟨i, h1, h2, -⟩ := key w hw
      obtain ⟨i', h1', h2', -⟩ := key w' hw'
      have h4 : ∀ i : ℤ, ⌊(2 * (i : ℝ) + 1 - 2 ^ n - 1 + 2 ^ n) / 2⌋ = i := fun i ↦ by
        rw [show (2 * (i : ℝ) + 1 - 2 ^ n - 1 + 2 ^ n) / 2 = i by ring, Int.floor_intCast]
      simp only [h1, h1', h4] at he
      have hi : i = i' := by lia
      exact Complex.ext (by rw [h1, h1', hi]) (by rw [h2, h2'])
  have h5 : (S.card : ℤ) ≤ 2 * M + 1 := by
    rw [Int.card_Icc] at h
    lia
  have h6 : (S.card : ℝ) ≤ 2 * M + 1 := by exact_mod_cast h5
  linarith [Int.floor_le (t / 2)]

/-- A large disc meets the rows `k` with `2^k ≤ 3 t` only. -/
private theorem card_rows_le {n j : ℕ} {t : ℝ} (hlarge : (2 : ℝ) ^ n ≤ 2 * t) {S : Finset ℂ}
    (hS : ∀ w ∈ S, ∃ k i : ℕ, 1 ≤ k ∧ i < 2 ^ k ∧ w = pt k i ∧ ‖pt k i - pt n j‖ ≤ t ∧
      2 ≤ ‖pt k i - pt n j‖) : (S.card : ℝ) ≤ 6 * t := by
  have ht : 0 ≤ t := by linarith [pow_pos (two_pos (α := ℝ)) n]
  -- the code of the point `i` of the row `k` is `2 ^ k + i`
  have key : ∀ w ∈ S, ∃ k i : ℕ, i < 2 ^ k ∧ w = pt k i ∧
      ⌊w.im + (w.re + w.im - 1) / 2⌋₊ = 2 ^ k + i ∧ (2 : ℝ) ^ k ≤ 3 * t := by
    intro w hw
    obtain ⟨k, i, -, hi, rfl, h1, -⟩ := hS w hw
    refine ⟨k, i, hi, rfl, ?_, ?_⟩
    · have : (pt k i).im + ((pt k i).re + (pt k i).im - 1) / 2 = ((2 ^ k + i : ℕ) : ℝ) := by
        simp only [pt]
        push_cast
        ring
      rw [this, Nat.floor_natCast]
    · have h3 := (abs_im_le_norm (pt k i - pt n j)).trans h1
      simp only [pt, sub_im] at h3
      linarith [le_abs_self ((2 : ℝ) ^ k - 2 ^ n)]
  have h : S.card ≤ (Finset.Ico 1 ⌊6 * t⌋₊).card := by
    refine Finset.card_le_card_of_injOn (fun w ↦ ⌊w.im + (w.re + w.im - 1) / 2⌋₊) ?_ ?_
    · intro w hw
      obtain ⟨k, i, hi, -, h1, h2⟩ := key w hw
      have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h4 : 2 ^ k + i + 1 ≤ ⌊6 * t⌋₊ := by
        refine Nat.le_floor ?_
        have h5 : ((2 ^ k + i + 1 : ℕ) : ℝ) ≤ ((2 ^ k + 2 ^ k : ℕ) : ℝ) := by
          exact_mod_cast (by lia : 2 ^ k + i + 1 ≤ 2 ^ k + 2 ^ k)
        push_cast at h5 ⊢
        linarith
      simp only [h1, Finset.coe_Ico, mem_Ico]
      lia
    · intro w hw w' hw' he
      obtain ⟨k, i, hi, rfl, h1, -⟩ := key w hw
      obtain ⟨k', i', hi', rfl, h1', -⟩ := key w' hw'
      simp only [h1, h1'] at he
      have hk : k = k' := by
        have hlog : ∀ k i : ℕ, i < 2 ^ k → Nat.log 2 (2 ^ k + i) = k := fun k i hi ↦
          Nat.log_eq_of_pow_le_of_lt_pow (by lia) (by rw [pow_succ]; lia)
        rw [← hlog k i hi, he, hlog k' i' hi']
      subst hk
      rw [show i = i' by lia]
  rw [Nat.card_Ico] at h
  have h' : (S.card : ℝ) ≤ ⌊6 * t⌋₊ := by exact_mod_cast h.trans (Nat.sub_le _ _)
  exact h'.trans (Nat.floor_le (by positivity))

/-- The number of points of `sectorSet` in the disc `D(λ, t)`, other than its centre `λ`. -/
private theorem card_near_erase_le {a : ℂ} (ha : a ∈ sectorSet) {t : ℝ} (ht : 0 < t) :
    (((sectorVariety.near a t).erase a).card : ℝ) ≤ 6 * t := by
  obtain ⟨n, j, hn, hj, rfl⟩ := mem_sectorSet_iff.1 ha
  set S := (sectorVariety.near (pt n j) t).erase (pt n j)
  have hS : ∀ w ∈ S, ∃ k i : ℕ, 1 ≤ k ∧ i < 2 ^ k ∧ w = pt k i ∧ ‖pt k i - pt n j‖ ≤ t ∧
      2 ≤ ‖pt k i - pt n j‖ := by
    intro w hw
    obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨hw, hwt⟩ := sectorVariety.mem_near.1 hw
    rw [support_sectorVariety] at hw
    obtain ⟨k, i, hk, hi, rfl⟩ := mem_sectorSet_iff.1 hw
    exact ⟨k, i, hk, hi, rfl, hwt, two_le_norm_sub hk hn hne⟩
  rcases S.eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
  · simp only [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  have ht2 : 2 ≤ t := by
    obtain ⟨_, _, -, -, -, h1, h2⟩ := hS w₀ hw₀
    exact h2.trans h1
  by_cases hsmall : 2 * t < 2 ^ n
  · have h := card_row_le hj ht.le hsmall hS
    linarith
  · exact card_rows_le (not_lt.1 hsmall) hS

private theorem conditionI_sectorVariety (hω : IsBeurlingWeight ω) :
    ConditionI (weight ω) sectorVariety := by
  refine ⟨7, by norm_num, fun a ha ↦ ?_⟩
  rw [support_sectorVariety] at ha
  have hcount : ∀ t, 0 ≤ t → sectorVariety.count a t - sectorVariety.count a 0 =
      ((sectorVariety.near a t).erase a).card := by
    intro t ht
    have hmem : a ∈ sectorVariety.near a t :=
      sectorVariety.mem_near.2 ⟨support_sectorVariety ▸ ha, by simpa using ht⟩
    have h1 : ∀ w ∈ sectorVariety.near a t, (sectorVariety.mult w : ℝ) = 1 := fun w hw ↦ by
      have := (sectorVariety.mem_near.1 hw).left
      rw [support_sectorVariety] at this
      rw [mult_sectorVariety this, Nat.cast_one]
    rw [sectorVariety.count_eq_sum, sectorVariety.count_zero, mult_sectorVariety ha,
      Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.card_erase_add_one hmem]
    simp
  have hp : 2 ≤ weight ω a := by
    obtain ⟨n, j, hn, -, rfl⟩ := mem_sectorSet_iff.1 ha
    have h1 : (2 : ℝ) ^ n ≤ |(pt n j).im| := le_abs_self _
    have h2 := hω.nonneg (norm_nonneg (pt n j))
    have h3 := two_le_two_pow hn
    unfold weight
    linarith
  have hint : ‖∫ t in (0 : ℝ)..weight ω a,
      (sectorVariety.count a t - sectorVariety.count a 0) / t‖ ≤ 6 * |weight ω a - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le (by linarith)] at ht
    have h0 : 0 < t := ht.left
    rw [hcount t h0.le, Real.norm_of_nonneg (by positivity), div_le_iff₀ h0]
    exact card_near_erase_le ha h0
  rw [sub_zero, abs_of_nonneg (by linarith)] at hint
  have hlog := Real.log_le_self (show 0 ≤ weight ω a by linarith)
  rw [Variety.intCount, sectorVariety.count_zero a, mult_sectorVariety ha, Nat.cast_one, one_mul]
  rw [sectorVariety.count_zero a, mult_sectorVariety ha, Nat.cast_one] at hint
  linarith [(Real.le_norm_self _).trans hint]

/-- The row `n` of `sectorSet` contributes at least `1/2` to the sum of condition (ii) at `0`. -/
private theorem half_le_sum_row (n : ℕ) :
    1 / 2 ≤ ∑ a ∈ (Finset.range (2 ^ n)).image (pt n),
      sectorVariety.mult a * |a.im| / ‖((0 : ℝ) : ℂ) - a‖ ^ 2 ∨ n = 0 := by
  refine or_iff_not_imp_right.2 fun hn ↦ ?_
  have hinj : Function.Injective (pt n) := fun i j h ↦ by
    have := congrArg Complex.re h
    simpa [pt] using this
  rw [Finset.sum_image hinj.injOn]
  have h : ∀ j ∈ Finset.range (2 ^ n), 1 / (2 * (2 : ℝ) ^ n) ≤
      sectorVariety.mult (pt n j) * |(pt n j).im| / ‖((0 : ℝ) : ℂ) - pt n j‖ ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hmem : pt n j ∈ sectorSet := mem_sectorSet_iff.2 ⟨n, j, by lia, hj, rfl⟩
    have him : (pt n j).im = 2 ^ n := rfl
    have hre := abs_pt_re_le hj
    have h1 : ‖pt n j‖ ^ 2 ≤ 2 * (2 ^ n) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, him]
      nlinarith [abs_le.1 hre]
    have h2 : 0 < ‖pt n j‖ := by
      refine norm_pos_iff.2 fun h0 ↦ ?_
      rw [h0, zero_im] at him
      exact (pow_ne_zero n two_ne_zero) him.symm
    rw [mult_sectorVariety hmem, Nat.cast_one, one_mul, ofReal_zero, zero_sub, norm_neg, him,
      abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

private theorem not_conditionII_sectorVariety (hω : IsBeurlingWeight ω) :
    ¬ ConditionII ω sectorVariety := by
  rw [conditionII_iff]
  rintro ⟨C, -, h⟩
  obtain ⟨C', hC', hω'⟩ := hω.exists_le_mul_add (η := 1 / 4) (by norm_num)
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (2 * C' + 1) (one_lt_two (α := ℝ))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
  set row : ℕ → Finset ℂ := fun i ↦ (Finset.range (2 ^ (n₁ + i))).image (pt (n₁ + i))
  have hn0 : n₁ ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn₁
    linarith
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint row := by
    intro i _ k _ hik
    refine Finset.disjoint_left.2 fun w hi hk ↦ hik ?_
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨_, -, he⟩ := Finset.mem_image.1 hk
    have h1 : (2 : ℝ) ^ (n₁ + k) = 2 ^ (n₁ + i) := congrArg Complex.im he
    have h2 := pow_right_injective₀ (two_pos (α := ℝ)) (by norm_num) h1
    lia
  have hF : ∀ a ∈ (Finset.range N).biUnion row, ω ‖a‖ < |a.im| := by
    intro a ha
    obtain ⟨i, -, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_range] at hj
    have him : (pt (n₁ + i) j).im = 2 ^ (n₁ + i) := rfl
    have hnorm : ‖pt (n₁ + i) j‖ ≤ 2 * 2 ^ (n₁ + i) := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [him, abs_of_pos (pow_pos (two_pos (α := ℝ)) (n₁ + i))]
      linarith [abs_pt_re_le hj]
    have h1 : (2 : ℝ) ^ n₁ ≤ 2 ^ (n₁ + i) := pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
    rw [him, abs_of_pos (by positivity)]
    linarith [hω' _ (norm_nonneg (pt (n₁ + i) j))]
  have h1 := h 0 _ hF
  rw [Finset.sum_biUnion hdisj] at h1
  have h2 : ∑ _i ∈ Finset.range N, (1 / 2 : ℝ) ≤ C :=
    (Finset.sum_le_sum fun i _ ↦ (half_le_sum_row (n₁ + i)).resolve_right (by lia)).trans h1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  linarith

/-- **Remark 2**, p. 3462: for each Beurling weight, the variety `sectorVariety`, contained in the
sector `|Re z| < Im z`, satisfies condition (i) but not condition (ii). -/
theorem remark2 (hω : IsBeurlingWeight ω) :
    (∀ a ∈ sectorVariety.support, |a.re| < a.im) ∧ ConditionI (weight ω) sectorVariety ∧
      ¬ ConditionII ω sectorVariety := by
  refine ⟨fun a ha ↦ ?_, conditionI_sectorVariety hω, not_conditionII_sectorVariety hω⟩
  rw [support_sectorVariety] at ha
  obtain ⟨n, a, -, -, hlt, rfl⟩ := ha
  have h6 : (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) := by push_cast; ring
  simp only [h6, add_re, add_im, intCast_re, intCast_im, re_ofReal_mul, im_ofReal_mul, I_re,
    I_im, mul_zero, add_zero, mul_one, zero_add]
  exact_mod_cast hlt

/-- **Remark 2**, p. 3462, without reference to the explicit variety: for each Beurling weight there
is a variety in the sector `|Re z| < Im z` that satisfies condition (i) but not condition (ii). In
particular it is not `A_p`-interpolating. -/
theorem exists_conditionI_not_conditionII (hω : IsBeurlingWeight ω) :
    ∃ X : Variety, (∀ a ∈ X.support, |a.re| < a.im) ∧ ConditionI (weight ω) X ∧
      ¬ ConditionII ω X ∧ ¬ IsInterpolating (weight ω) X := by
  obtain ⟨h1, h2, h3⟩ := remark2 hω
  exact ⟨sectorVariety, h1, h2, h3, fun h ↦ h3 ((theorem1 hω _).1 h).right⟩

end MOO
