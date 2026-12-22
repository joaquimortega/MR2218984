/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Separation
public import BeurlingInterpolation.Regularization
public import BeurlingInterpolation.Potentials

/-!
# M12 — The weight for Hörmander's theorem

For a finite subset `F` of `Λ` we build a function `Φ`, of class `C²` and subharmonic off `F`, with
`Φ ≃ β q` on the annuli `δ_λ ≤ |z - λ| ≤ 2 δ_λ`, `Φ ≤ K β q` everywhere, and a singularity
`m_λ log |z - λ|²` at each `λ ∈ F`. The constants do not depend on `F`. This weight takes care at
once of the three regions `Ω₀`, `Ω₊`, `Ω₋` of the paper.

## Implementation notes

As in `blueprint/M12_TotalWeight.md`, except that on the annuli the disc points and the near line
points are each bounded by twice the logarithmic sum of `LocalData.sum_log_le`, separately.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter Laplacian
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ} {X : Variety}

/-- The sum of the potentials of the points `λ ∈ F` with `|Im λ| ≤ ω |λ|` (discs) and
`|Im λ| > ω |λ|` (line), with multiplicities; `ε` is the relative size of the discs. -/
def singularPart (ω : ℝ → ℝ) (X : Variety) (ε : ℝ) (F : Finset ℂ) (z : ℂ) : ℝ :=
  ∑ a ∈ F, X.mult a *
    if ω ‖a‖ < |a.im| then linePot a z else discPot a (ε * bigWeight ω a) z

/-- Comparison of `q` at a point of a disc and at its centre. -/
private theorem exists_comparison (hω : IsBeurlingWeight ω) (d : LocalData ω X) :
    ∃ K ε₀ : ℝ, 1 ≤ K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      (∀ z w : ℂ, ‖z - w‖ ≤ bigWeight ω w → bigWeight ω z ≤ K * bigWeight ω w) ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ z a : ℂ, ‖z - a‖ ≤ ε * bigWeight ω a →
        bigWeight ω a ≤ K * bigWeight ω z ∧ bigWeight ω z ≤ K * bigWeight ω a ∧
          ‖a - z‖ ≤ d.ε * bigWeight ω z ∧ ε * bigWeight ω a ≤ bigWeight ω z := by
  obtain ⟨K₁, hK₁, he⟩ := hω.exists_bigWeight_le_mul 1
  obtain ⟨ε₁, K₂, hε₁, hε₁1, -, hf⟩ := hω.exists_bigWeight_le_mul_of_near
  set K := max K₁ K₂
  have hK1 : 1 ≤ K := hK₁.trans (le_max_left _ _)
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have he' : ∀ z w : ℂ, ‖z - w‖ ≤ bigWeight ω w → bigWeight ω z ≤ K * bigWeight ω w :=
    fun z w h ↦ (he z w (by rwa [one_mul])).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (bigWeight_pos ω w).le)
  refine ⟨K, min ε₁ (min (d.ε / K) (1 / K)), hK1, ?_, (min_le_left _ _).trans hε₁1, he', ?_⟩
  · have := d.ε_pos
    exact lt_min hε₁ (lt_min (by positivity) (by positivity))
  intro ε hε hε0 z a h
  have h1 : ε ≤ ε₁ := hε0.trans (min_le_left _ _)
  have h2 : ε * K ≤ d.ε :=
    (le_div_iff₀ hK0).1 (hε0.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 : ε * K ≤ 1 :=
    (le_div_iff₀ hK0).1 (hε0.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hqa := bigWeight_pos ω a
  have hqz := bigWeight_pos ω z
  have h4 : bigWeight ω a ≤ K * bigWeight ω z :=
    (hf z a (h.trans (mul_le_mul_of_nonneg_right h1 hqa.le))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hqz.le)
  have h5 : ε * bigWeight ω a ≤ ε * K * bigWeight ω z := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 hε.le
  have h6 : ε ≤ 1 := h1.trans hε₁1
  refine ⟨h4, he' z a (h.trans (mul_le_of_le_one_left hqa.le h6)), ?_, ?_⟩
  · rw [norm_sub_rev]
    exact h.trans (h5.trans (mul_le_mul_of_nonneg_right h2 hqz.le))
  · exact h5.trans (mul_le_of_le_one_left hqz.le h3)

/-- A disc of radius `q(a)` about a point `a` with `|Im a| ≤ ω |a|` lies in the region
`|Im z| ≤ A (1 + ω |Re z|)`. -/
private theorem exists_abs_im_le (hω : IsBeurlingWeight ω) :
    ∃ A : ℝ, 0 < A ∧ ∀ a z : ℂ, |a.im| ≤ ω ‖a‖ → ‖z - a‖ ≤ bigWeight ω a →
      |z.im| ≤ A * (1 + ω |z.re|) := by
  obtain ⟨D, hD⟩ := hω.exists_subadditive
  obtain ⟨C, hC, hle⟩ := hω.exists_le_mul_add (η := 1 / 6) (by norm_num)
  refine ⟨8 + 6 * C + 6 * |D|, by positivity, fun a z ha h ↦ ?_⟩
  have hwa : 0 ≤ ω ‖a‖ := hω.nonneg (norm_nonneg a)
  have hwx : 0 ≤ ω |z.re| := hω.nonneg (abs_nonneg _)
  have hq : bigWeight ω a ≤ 1 + 2 * ω ‖a‖ := by
    refine (hω.bigWeight_le_one_add a).trans ?_
    unfold weight
    linarith
  have hy : |z.im| ≤ 1 + 3 * ω ‖a‖ := by
    have h1 : |z.im - a.im| ≤ ‖z - a‖ := by simpa using abs_im_le_norm (z - a)
    have h2 := abs_sub_abs_le_abs_sub z.im a.im
    linarith
  have hx : ‖a‖ ≤ |z.re| + (1 + 3 * ω ‖a‖) := by
    have h1 : |z.re - a.re| ≤ ‖z - a‖ := by simpa using abs_re_le_norm (z - a)
    have h2 := abs_sub_abs_le_abs_sub a.re z.re
    rw [abs_sub_comm] at h2
    linarith [norm_le_abs_re_add_abs_im a]
  have ht : 0 ≤ 1 + 3 * ω ‖a‖ := by positivity
  have h1 : ω ‖a‖ ≤ ω (|z.re| + (1 + 3 * ω ‖a‖)) :=
    hω.monotoneOn (norm_nonneg a) (add_nonneg (abs_nonneg _) ht) hx
  have h2 := hD |z.re| _ (abs_nonneg _) ht
  have h3 := hle _ ht
  have h4 : ω ‖a‖ ≤ 2 * ω |z.re| + 1 / 3 + 2 * C + 2 * |D| := by
    linarith [le_abs_self D]
  have h5 : 0 ≤ (8 + 6 * C + 6 * |D|) * ω |z.re| - 6 * ω |z.re| :=
    sub_nonneg.2 (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D]) hwx)
  linarith [abs_nonneg D]

/-- The singular part, split into the line points and the disc points. -/
private theorem singularPart_eq_add (ε : ℝ) (F : Finset ℂ) (z : ℂ) :
    singularPart ω X ε F z =
      (∑ a ∈ F with ω ‖a‖ < |a.im|, (X.mult a : ℝ) * linePot a z) +
        ∑ a ∈ F with ¬ω ‖a‖ < |a.im|, (X.mult a : ℝ) * discPot a (ε * bigWeight ω a) z := by
  rw [singularPart, ← Finset.sum_filter_add_sum_filter_not F fun a ↦ ω ‖a‖ < |a.im|]
  congr 1 <;> refine Finset.sum_congr rfl fun a ha ↦ ?_
  · rw [ite_eq_left (Finset.mem_filter.1 ha).2]
  · rw [ite_eq_right (Finset.mem_filter.1 ha).2]

/-- Each potential is `C²` off its pole. -/
private theorem contDiffAt_term {ε : ℝ} (hε : 0 < ε) {a z : ℂ} (hz : z ≠ a) :
    ContDiffAt ℝ 2 (fun w ↦ (X.mult a : ℝ) *
      if ω ‖a‖ < |a.im| then linePot a w else discPot a (ε * bigWeight ω a) w) z := by
  refine contDiffAt_const.mul ?_
  split_ifs
  · exact (contDiffOn_linePot a).contDiffAt (isOpen_compl_singleton.mem_nhds hz)
  · exact (contDiffOn_discPot (mul_pos hε (bigWeight_pos ω a))).contDiffAt
      (isOpen_compl_singleton.mem_nhds hz)

/-- The singular part is `C²` off `F`. -/
private theorem contDiffAt_singularPart {ε : ℝ} (hε : 0 < ε) {F : Finset ℂ} {z : ℂ} (hz : z ∉ F) :
    ContDiffAt ℝ 2 (singularPart ω X ε F) z :=
  ContDiffAt.sum fun _ ha ↦ contDiffAt_term hε (ne_of_mem_of_not_mem ha hz).symm

/-- The Laplacian of the singular part, term by term. -/
private theorem neg_laplacian_singularPart {ε : ℝ} (hε : 0 < ε) {F : Finset ℂ} {z : ℂ}
    (hz : z ∉ F) :
    -Δ (singularPart ω X ε F) z =
      (∑ a ∈ F with ω ‖a‖ < |a.im|, (X.mult a : ℝ) * -Δ (linePot a) z) +
        ∑ a ∈ F with ¬ω ‖a‖ < |a.im|,
          (X.mult a : ℝ) * -Δ (discPot a (ε * bigWeight ω a)) z := by
  have hne : ∀ a ∈ F, z ≠ a := fun a ha ↦ (ne_of_mem_of_not_mem ha hz).symm
  have h1 : Δ (singularPart ω X ε F) z = ∑ a ∈ F, Δ (fun w ↦ (X.mult a : ℝ) *
      if ω ‖a‖ < |a.im| then linePot a w else discPot a (ε * bigWeight ω a) w) z :=
    laplacian_finsetSum F fun a ha ↦ contDiffAt_term hε (hne a ha)
  rw [h1, ← Finset.sum_neg_distrib,
    ← Finset.sum_filter_add_sum_filter_not F fun a ↦ ω ‖a‖ < |a.im|]
  congr 1 <;> refine Finset.sum_congr rfl fun a ha ↦ ?_ <;>
    obtain ⟨haF, hl⟩ := Finset.mem_filter.1 ha
  · simp only [ite_eq_left hl]
    have h2 : ContDiffAt ℝ 2 (linePot a) z :=
      (contDiffOn_linePot a).contDiffAt (isOpen_compl_singleton.mem_nhds (hne a haF))
    have h3 := InnerProductSpace.laplacian_smul (X.mult a : ℝ) h2
    simp only [Pi.smul_def, smul_eq_mul] at h3
    rw [h3, mul_neg]
  · simp only [ite_eq_right hl]
    have h2 : ContDiffAt ℝ 2 (discPot a (ε * bigWeight ω a)) z :=
      (contDiffOn_discPot (mul_pos hε (bigWeight_pos ω a))).contDiffAt
        (isOpen_compl_singleton.mem_nhds (hne a haF))
    have h3 := InnerProductSpace.laplacian_smul (X.mult a : ℝ) h2
    simp only [Pi.smul_def, smul_eq_mul] at h3
    rw [h3, mul_neg]

/-- The sum of the Laplacians of the line potentials. -/
private theorem sum_neg_laplacian_linePot_le {η C₂ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hηX : ∀ a ∈ X.support, ω ‖a‖ < |a.im| → η ≤ |a.im| ∧ bigWeight ω a ≤ 2 / η * |a.im|)
    (hC₂ : ∀ x : ℝ, ∀ F : Finset ℂ, (∀ a ∈ F, ω ‖a‖ < |a.im|) →
      ∑ a ∈ F, X.mult a * |a.im| / ‖(x : ℂ) - a‖ ^ 2 ≤ C₂)
    {F : Finset ℂ} (hF : ↑F ⊆ X.support) {z : ℂ} (hz : z ∉ F) :
    ∑ a ∈ F with ω ‖a‖ < |a.im|, (X.mult a : ℝ) * -Δ (linePot a) z ≤
      14 / η ^ 2 * C₂ * (1 / √(1 + z.im ^ 2) ^ 3) := by
  have h1 : ∀ a ∈ F.filter (fun a ↦ ω ‖a‖ < |a.im|), (X.mult a : ℝ) * -Δ (linePot a) z ≤
      14 / η ^ 2 * (X.mult a * |a.im| / ‖(z.re : ℂ) - a‖ ^ 2) * (1 / √(1 + z.im ^ 2) ^ 3) := by
    intro a ha
    obtain ⟨haF, hl⟩ := Finset.mem_filter.1 ha
    have := mul_le_mul_of_nonneg_left (neg_laplacian_linePot_le hη hη1 (hηX a (hF haF) hl).1
      (ne_of_mem_of_not_mem haF hz).symm) (Nat.cast_nonneg (α := ℝ) (X.mult a))
    exact this.trans_eq (by ring)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  gcongr
  exact hC₂ _ _ fun a ha ↦ (Finset.mem_filter.1 ha).2

/-- The Laplacian of a single disc potential. -/
private theorem neg_laplacian_discPot_le {ρ : ℝ} (hρ : 0 < ρ) {a z : ℂ} (hz : z ≠ a) :
    -Δ (discPot a ρ) z ≤ if ‖z - a‖ < ρ then 8 / ρ ^ 2 else 0 := by
  rw [laplacian_discPot hρ hz, neg_mul, neg_neg]
  split_ifs with h
  · refine mul_le_of_le_one_right (by positivity) (max_le ?_ zero_le_one)
    exact sub_le_self _ (by positivity)
  · have h1 : 1 ≤ ‖z - a‖ ^ 2 / ρ ^ 2 := by
      rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ hρ.le (not_lt.1 h) 2
    rw [max_eq_right (by linarith), mul_zero]

/-- The sum of the Laplacians of the disc potentials. -/
private theorem sum_neg_laplacian_discPot_le (d : LocalData ω X) {K ε : ℝ} (hK : 0 < K)
    (hε : 0 < ε) {F : Finset ℂ} (hF : ↑F ⊆ X.support) {z : ℂ} (hz : z ∉ F)
    (hcomp : ∀ a : ℂ, ‖z - a‖ ≤ ε * bigWeight ω a →
      bigWeight ω z ≤ K * bigWeight ω a ∧ ‖a - z‖ ≤ d.ε * bigWeight ω z) :
    ∑ a ∈ F with ¬ω ‖a‖ < |a.im|, (X.mult a : ℝ) * -Δ (discPot a (ε * bigWeight ω a)) z ≤
      8 * K ^ 2 * d.C / ε ^ 2 / bigWeight ω z := by
  have hq := bigWeight_pos ω z
  set G := (F.filter fun a ↦ ¬ω ‖a‖ < |a.im|).filter fun a ↦ ‖z - a‖ < ε * bigWeight ω a
    with hG
  have h1 : ∀ a ∈ F.filter (fun a ↦ ¬ω ‖a‖ < |a.im|),
      (X.mult a : ℝ) * -Δ (discPot a (ε * bigWeight ω a)) z ≤
        if ‖z - a‖ < ε * bigWeight ω a then
          (X.mult a : ℝ) * (8 * K ^ 2 / (ε * bigWeight ω z) ^ 2) else 0 := by
    intro a ha
    have hqa := bigWeight_pos ω a
    have hne := (ne_of_mem_of_not_mem (Finset.mem_filter.1 ha).1 hz).symm
    refine (mul_le_mul_of_nonneg_left (neg_laplacian_discPot_le (mul_pos hε hqa) hne)
      (Nat.cast_nonneg _)).trans ?_
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := pow_le_pow_left₀ hq.le (hcomp a h.le).1 2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * ε ^ 2 by positivity)
      linear_combination h3
    · rw [mul_zero]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, ← hG, ← Finset.sum_mul]
  have h2 : G ⊆ X.near z (d.ε * bigWeight ω z) := fun a ha ↦ by
    obtain ⟨ha, h⟩ := Finset.mem_filter.1 ha
    exact X.mem_near.2 ⟨hF (Finset.mem_filter.1 ha).1, (hcomp a h.le).2⟩
  have h3 : ∑ a ∈ G, (X.mult a : ℝ) ≤ d.C * bigWeight ω z :=
    (Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ ↦ Nat.cast_nonneg _).trans
      ((X.count_eq_sum _ _).symm.trans_le (d.count_le z))
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
  field_simp

/-- Lower bound of the Laplacian of the singular part. -/
theorem exists_neg_laplacian_singularPart_le (hω : IsBeurlingWeight ω) (d : LocalData ω X)
    (hII : ConditionII ω X) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ A K : ℝ, 0 < A ∧ 0 < K ∧
      ∀ F : Finset ℂ, ↑F ⊆ X.support → ∀ z ∉ F,
        -Δ (singularPart ω X ε F) z ≤ K * (1 / √(1 + z.im ^ 2) ^ 3) +
          if |z.im| ≤ A * (1 + ω |z.re|) then K / bigWeight ω z else 0 := by
  obtain ⟨K, ε₀, hK, hε₀, hε₀1, -, hcomp⟩ := exists_comparison hω d
  obtain ⟨A, hA, hreg⟩ := exists_abs_im_le hω
  obtain ⟨C₂, hC₂0, hC₂⟩ := (conditionII_iff ω X).1 hII
  obtain ⟨η, hη, hη1, hηX⟩ := hω.exists_le_abs_im X
  have : 0 < d.C := zero_lt_one.trans_le d.one_le_C
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨ε₀, hε₀, fun ε hε hεle ↦ ⟨A, max (14 / η ^ 2 * C₂) (8 * K ^ 2 * d.C / ε ^ 2), hA,
    lt_max_of_lt_left (by positivity), fun F hF z hz ↦ ?_⟩⟩
  rw [neg_laplacian_singularPart hε hz]
  refine add_le_add ((sum_neg_laplacian_linePot_le hη hη1 hηX hC₂ hF hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) ?_
  split_ifs with h
  · refine (sum_neg_laplacian_discPot_le d hK0 hε hF hz fun a ha ↦ ?_).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (bigWeight_pos ω z).le)
    obtain ⟨-, h2, h3, -⟩ := hcomp ε hε hεle z a ha
    exact ⟨h2, h3⟩
  · refine Finset.sum_nonpos fun a ha ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    obtain ⟨haF, hl⟩ := Finset.mem_filter.1 ha
    have hqa := bigWeight_pos ω a
    refine (neg_laplacian_discPot_le (mul_pos hε hqa)
      (ne_of_mem_of_not_mem haF hz).symm).trans_eq (ite_eq_right fun hlt ↦ h ?_)
    exact hreg a z (not_lt.1 hl)
      (hlt.le.trans (mul_le_of_le_one_left hqa.le (hεle.trans hε₀1)))

/-- The points of the annulus about `a ∈ Λ` are not in `Λ`. -/
private theorem notMem_support_of_annulus (d : LocalData ω X) {a z : ℂ} (ha : a ∈ X.support)
    (h1 : d.δ a ≤ ‖z - a‖) (h2 : ‖z - a‖ ≤ 2 * d.δ a) : z ∉ X.support := by
  intro hz
  have hδ := d.δ_pos a
  have hne : a ≠ z := by
    rintro rfl
    rw [sub_self, norm_zero] at h1
    exact absurd h1 (not_le.2 hδ)
  have h3 := d.separated a ha z hz hne
  rw [norm_sub_rev] at h3
  linarith [le_max_left (d.δ a) (d.δ z)]

/-- The disc potentials on the annuli. -/
private theorem sum_neg_discPot_le (d : LocalData ω X) {ε : ℝ} {F : Finset ℂ} (hF : ↑F ⊆ X.support)
    {z : ℂ} (hz : z ∉ X.support)
    (hcomp : ∀ a : ℂ, ‖z - a‖ ≤ ε * bigWeight ω a →
      ‖a - z‖ ≤ d.ε * bigWeight ω z ∧ ε * bigWeight ω a ≤ bigWeight ω z)
    (hlog : ∀ w ∈ X.near z (d.ε * bigWeight ω z),
      0 ≤ (X.mult w : ℝ) * Real.log (bigWeight ω z / ‖w - z‖)) :
    ∑ a ∈ F with ¬ω ‖a‖ < |a.im|, (X.mult a : ℝ) * -discPot a (ε * bigWeight ω a) z ≤
      2 * ∑ w ∈ X.near z (d.ε * bigWeight ω z),
        X.mult w * Real.log (bigWeight ω z / ‖w - z‖) := by
  set G := (F.filter fun a ↦ ¬ω ‖a‖ < |a.im|).filter fun a ↦ ‖z - a‖ < ε * bigWeight ω a
    with hG
  have h2 : G ⊆ X.near z (d.ε * bigWeight ω z) := fun a ha ↦ by
    obtain ⟨ha, h⟩ := Finset.mem_filter.1 ha
    exact X.mem_near.2 ⟨hF (Finset.mem_filter.1 ha).1, (hcomp a h.le).1⟩
  have h1 : ∀ a ∈ F.filter (fun a ↦ ¬ω ‖a‖ < |a.im|),
      (X.mult a : ℝ) * -discPot a (ε * bigWeight ω a) z ≤
        if ‖z - a‖ < ε * bigWeight ω a then
          2 * ((X.mult a : ℝ) * Real.log (bigWeight ω z / ‖a - z‖)) else 0 := by
    intro a ha
    split_ifs with h
    · have hne : z ≠ a := fun e ↦ hz (e ▸ hF (Finset.mem_filter.1 ha).1)
      have hr : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have h3 : Real.log (ε * bigWeight ω a / ‖z - a‖) ≤
          Real.log (bigWeight ω z / ‖z - a‖) :=
        Real.log_le_log (div_pos (hr.trans h) hr)
          (div_le_div_of_nonneg_right (hcomp a h.le).2 hr.le)
      rw [norm_sub_rev a z, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((neg_discPot_le h).trans
        (mul_le_mul_of_nonneg_left h3 zero_le_two)) (Nat.cast_nonneg _)
    · rw [discPot_eq_zero (not_lt.1 h), neg_zero, mul_zero]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, ← hG, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg h2 fun w hw _ ↦ hlog w hw) zero_le_two

/-- A line potential at a point near its pole. -/
private theorem neg_linePot_le_near {K q : ℝ} (hK : 0 ≤ K) {w z : ℂ} (hz : z ≠ w)
    (hr : ‖z - w‖ ≤ q) (hw : |w.im| ≤ K * q) (hs : √(1 + z.im ^ 2) ≤ 2 * q) :
    -linePot w z ≤ Real.log (1 + 8 * K) + 2 * Real.log (q / ‖w - z‖) := by
  have hr0 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hq : 0 < q := hr0.trans_le hr
  rw [norm_sub_rev w z]
  refine (neg_linePot_le hz).trans ?_
  have h1 : 1 + 4 * |w.im| * √(1 + z.im ^ 2) / ‖z - w‖ ^ 2 ≤
      (1 + 8 * K) * (q / ‖z - w‖) ^ 2 := by
    have h2 : 1 ≤ (q / ‖z - w‖) ^ 2 := one_le_pow₀ ((one_le_div hr0).2 hr)
    have h3 : 4 * |w.im| * √(1 + z.im ^ 2) ≤ 4 * (K * q) * (2 * q) := by gcongr
    have h4 : 4 * |w.im| * √(1 + z.im ^ 2) / ‖z - w‖ ^ 2 ≤ 8 * K * (q / ‖z - w‖) ^ 2 := by
      rw [div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h3.trans_eq (by ring)) (sq_nonneg _)
    linarith
  refine (Real.log_le_log (by positivity) h1).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]

/-- A line potential at a point far from its pole. -/
private theorem neg_linePot_le_far {c q : ℝ} (hc : 0 < c) {w z : ℂ} (hw : w.im ≠ 0)
    (hr : c * q < ‖z - w‖) (hq : 0 < q) (hy : |z.im| ≤ q) (hs : √(1 + z.im ^ 2) ≤ 2 * q) :
    -linePot w z ≤ 8 * (1 + 1 / c) ^ 2 * q * (|w.im| / ‖(z.re : ℂ) - w‖ ^ 2) := by
  have hr0 : 0 < ‖z - w‖ := (mul_pos hc hq).trans hr
  have hz : z ≠ w := sub_ne_zero.1 (norm_pos_iff.1 hr0)
  have hx0 : 0 < ‖(z.re : ℂ) - w‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hw (by rw [← h, ofReal_im]))
  have hx : ‖(z.re : ℂ) - w‖ ≤ (1 + 1 / c) * ‖z - w‖ := by
    have h1 : ‖(z.re : ℂ) - z‖ = |z.im| := by
      conv_lhs => rw [show (z.re : ℂ) - z = -((z.im : ℂ) * I) by
        linear_combination re_add_im z]
      simp
    have h2 := norm_sub_le_norm_sub_add_norm_sub (z.re : ℂ) z w
    have h3 : q ≤ 1 / c * ‖z - w‖ := by
      rw [one_div_mul_eq_div, le_div_iff₀' hc]
      exact hr.le
    linarith
  have h1 : 1 / ‖z - w‖ ^ 2 ≤ (1 + 1 / c) ^ 2 / ‖(z.re : ℂ) - w‖ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  refine (neg_linePot_le hz).trans ((Real.log_le_sub_one_of_pos (by positivity)).trans ?_)
  rw [add_sub_cancel_left]
  calc 4 * |w.im| * √(1 + z.im ^ 2) / ‖z - w‖ ^ 2
      = 4 * |w.im| * √(1 + z.im ^ 2) * (1 / ‖z - w‖ ^ 2) := by ring
    _ ≤ 4 * |w.im| * (2 * q) * ((1 + 1 / c) ^ 2 / ‖(z.re : ℂ) - w‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- The line potentials on the annuli. -/
private theorem sum_neg_linePot_le (hω : IsBeurlingWeight ω) (d : LocalData ω X) {K C₂ : ℝ}
    (hK : 0 ≤ K)
    (he : ∀ z w : ℂ, ‖z - w‖ ≤ bigWeight ω w → bigWeight ω z ≤ K * bigWeight ω w)
    (hC₂ : ∀ x : ℝ, ∀ F : Finset ℂ, (∀ a ∈ F, ω ‖a‖ < |a.im|) →
      ∑ a ∈ F, X.mult a * |a.im| / ‖(x : ℂ) - a‖ ^ 2 ≤ C₂)
    {F : Finset ℂ} (hF : ↑F ⊆ X.support) {z : ℂ} (hz : z ∉ X.support)
    (hlog : ∀ w ∈ X.near z (d.ε * bigWeight ω z),
      0 ≤ (X.mult w : ℝ) * Real.log (bigWeight ω z / ‖w - z‖)) :
    ∑ a ∈ F with ω ‖a‖ < |a.im|, (X.mult a : ℝ) * -linePot a z ≤
      Real.log (1 + 8 * K) * (d.C * bigWeight ω z) +
        2 * (∑ w ∈ X.near z (d.ε * bigWeight ω z),
          X.mult w * Real.log (bigWeight ω z / ‖w - z‖)) +
        8 * (1 + 1 / d.ε) ^ 2 * bigWeight ω z * C₂ := by
  have hq := bigWeight_pos ω z
  have hq1 := one_le_bigWeight ω z
  have hε := d.ε_pos
  have hy := hω.abs_im_le_bigWeight z
  have hs : √(1 + z.im ^ 2) ≤ 2 * bigWeight ω z := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_abs z.im, abs_nonneg z.im]
  have hne : ∀ a ∈ F, z ≠ a := fun a ha e ↦ hz (e ▸ hF ha)
  set L := F.filter fun a ↦ ω ‖a‖ < |a.im|
  set N := L.filter fun a ↦ ‖z - a‖ ≤ d.ε * bigWeight ω z with hN
  have h2 : N ⊆ X.near z (d.ε * bigWeight ω z) := fun a ha ↦ by
    obtain ⟨ha, h⟩ := Finset.mem_filter.1 ha
    rw [norm_sub_rev] at h
    exact X.mem_near.2 ⟨hF (Finset.mem_filter.1 ha).1, h⟩
  rw [← Finset.sum_filter_add_sum_filter_not L fun a ↦ ‖z - a‖ ≤ d.ε * bigWeight ω z, ← hN]
  refine add_le_add ?_ ?_
  · have h1 : ∀ a ∈ N, (X.mult a : ℝ) * -linePot a z ≤ Real.log (1 + 8 * K) * X.mult a +
        2 * (X.mult a * Real.log (bigWeight ω z / ‖a - z‖)) := by
      intro a ha
      obtain ⟨haL, h⟩ := Finset.mem_filter.1 ha
      have haF := (Finset.mem_filter.1 haL).1
      have hr : ‖z - a‖ ≤ bigWeight ω z := h.trans (mul_le_of_le_one_left hq.le d.ε_le_one)
      have hw : |a.im| ≤ K * bigWeight ω z :=
        (hω.abs_im_le_bigWeight a).trans (he a z (by rwa [norm_sub_rev]))
      refine (mul_le_mul_of_nonneg_left (neg_linePot_le_near hK (hne a haF) hr hw hs)
        (Nat.cast_nonneg _)).trans_eq (by ring)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by linarith)))
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg h2 fun w hw _ ↦ hlog w hw) zero_le_two)
    exact (Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ ↦ Nat.cast_nonneg _).trans
      ((X.count_eq_sum _ _).symm.trans_le (d.count_le z))
  · set M := L.filter fun a ↦ ¬‖z - a‖ ≤ d.ε * bigWeight ω z
    have hMl : ∀ a ∈ M, ω ‖a‖ < |a.im| := fun a ha ↦
      (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2
    have h1 : ∀ a ∈ M, (X.mult a : ℝ) * -linePot a z ≤
        8 * (1 + 1 / d.ε) ^ 2 * bigWeight ω z * (X.mult a * |a.im| / ‖(z.re : ℂ) - a‖ ^ 2) := by
      intro a ha
      have h := not_le.1 (Finset.mem_filter.1 ha).2
      have ha0 : a.im ≠ 0 := abs_pos.1 ((hω.nonneg (norm_nonneg a)).trans_lt (hMl a ha))
      refine (mul_le_mul_of_nonneg_left (neg_linePot_le_far hε ha0 h hq hy hs)
        (Nat.cast_nonneg _)).trans_eq (by ring)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hC₂ _ _ hMl) (by positivity)

/-- Lower bound of the singular part on the annuli (Claims 9 and 11). -/
theorem exists_neg_singularPart_le (hω : IsBeurlingWeight ω) (d : LocalData ω X)
    (hII : ConditionII ω X) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ K : ℝ, 0 < K ∧
      ∀ F : Finset ℂ, ↑F ⊆ X.support → ∀ a ∈ X.support, ∀ z,
        d.δ a ≤ ‖z - a‖ → ‖z - a‖ ≤ 2 * d.δ a →
          -singularPart ω X ε F z ≤ K * bigWeight ω z := by
  obtain ⟨K, ε₀, hK, hε₀, -, he, hcomp⟩ := exists_comparison hω d
  obtain ⟨C₂, hC₂0, hC₂⟩ := (conditionII_iff ω X).1 hII
  have : 0 < d.C := zero_lt_one.trans_le d.one_le_C
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hlogK : 0 ≤ Real.log (1 + 8 * K) := Real.log_nonneg (by linarith)
  have hε := d.ε_pos
  refine ⟨ε₀, hε₀, fun ε hε' hεle ↦ ⟨Real.log (1 + 8 * K) * d.C + 4 * d.C +
    8 * (1 + 1 / d.ε) ^ 2 * C₂, by positivity, fun F hF a ha z h1 h2 ↦ ?_⟩⟩
  have hz := notMem_support_of_annulus d ha h1 h2
  have hlog : ∀ w ∈ X.near z (d.ε * bigWeight ω z),
      0 ≤ (X.mult w : ℝ) * Real.log (bigWeight ω z / ‖w - z‖) := by
    intro w hw
    obtain ⟨hwX, hw⟩ := X.mem_near.1 hw
    have hne : w ≠ z := fun e ↦ hz (e ▸ hwX)
    refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    rw [one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    exact hw.trans (mul_le_of_le_one_left (bigWeight_pos ω z).le d.ε_le_one)
  have hdisc := sum_neg_discPot_le d (ε := ε) hF hz (fun b hb ↦
    ⟨(hcomp ε hε' hεle z b hb).2.2.1, (hcomp ε hε' hεle z b hb).2.2.2⟩) hlog
  have hline := sum_neg_linePot_le hω d hK0 he hC₂ hF hz hlog
  have hsum := d.sum_log_le a ha z h1 h2
  rw [singularPart_eq_add, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  simp only [← mul_neg]
  linarith

/-- The potentials are nonpositive off their poles. -/
private theorem term_nonpos (ε : ℝ) {a z : ℂ} (hz : z ≠ a) :
    (X.mult a : ℝ) *
      (if ω ‖a‖ < |a.im| then linePot a z else discPot a (ε * bigWeight ω a) z) ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
  split_ifs
  exacts [linePot_nonpos hz, discPot_nonpos _ hz]

/-- The singular part is nonpositive off `F`. -/
private theorem singularPart_nonpos (ε : ℝ) {F : Finset ℂ} {z : ℂ} (hz : z ∉ F) :
    singularPart ω X ε F z ≤ 0 :=
  Finset.sum_nonpos fun _ ha ↦ term_nonpos ε (ne_of_mem_of_not_mem ha hz).symm

/-- The behaviour of the singular part at a pole. -/
private theorem exists_singularPart_le_log (hω : IsBeurlingWeight ω) {ε : ℝ} (hε : 0 < ε)
    {F : Finset ℂ} {a : ℂ} (ha : a ∈ F) :
    ∃ c : ℝ, ∀ᶠ z in 𝓝[≠] a,
      singularPart ω X ε F z ≤ X.mult a * Real.log (‖z - a‖ ^ 2) + c := by
  have hρ : 0 < ε * bigWeight ω a := mul_pos hε (bigWeight_pos ω a)
  have hterm : ∃ c : ℝ, ∀ᶠ z in 𝓝[≠] a,
      (if ω ‖a‖ < |a.im| then linePot a z else discPot a (ε * bigWeight ω a) z) ≤
        Real.log (‖z - a‖ ^ 2) + c := by
    split_ifs with h
    · have ha0 : a.im ≠ 0 := abs_pos.1 ((hω.nonneg (norm_nonneg a)).trans_lt h)
      exact ⟨-Real.log (a.im ^ 2), .of_forall fun z ↦
        (linePot_le_log ha0 z).trans_eq (sub_eq_add_neg _ _)⟩
    · refine ⟨3 / 2 - Real.log ((ε * bigWeight ω a) ^ 2), ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds a hρ)] with z hz hzρ
      rw [mem_ball_iff_norm] at hzρ
      exact (discPot_le_log hz hzρ).trans_eq (by ring)
  obtain ⟨c, hc⟩ := hterm
  refine ⟨X.mult a * c, ?_⟩
  have hF : ∀ᶠ z in 𝓝[≠] a, z ∉ F.erase a :=
    nhdsWithin_le_nhds ((F.erase a).finite_toSet.isClosed.compl_mem_nhds
      (Finset.notMem_erase a F))
  filter_upwards [hc, hF, self_mem_nhdsWithin] with z hz hzF _
  rw [singularPart, ← Finset.add_sum_erase F _ ha, ← mul_add]
  refine (add_le_of_nonpos_right (Finset.sum_nonpos fun b hb ↦
    term_nonpos ε (ne_of_mem_of_not_mem hb hzF).symm)).trans ?_
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)

/-- The Laplacian of the total weight off `F`. -/
private theorem laplacian_total {Q S : ℂ → ℝ} (hQ : ContDiff ℝ 2 Q) {z : ℂ}
    (hS : ContDiffAt ℝ 2 S z) (b k : ℝ) :
    Δ (fun w ↦ b * Q w + k * √(1 + w.im ^ 2) + S w) z =
      b * Δ Q z + k * (1 / √(1 + z.im ^ 2) ^ 3) + Δ S z := by
  have h1 : ContDiffAt ℝ 2 (b • Q) z := hQ.contDiffAt.const_smul b
  have h2 : ContDiffAt ℝ 2 (k • fun w : ℂ ↦ √(1 + w.im ^ 2)) z :=
    contDiff_sqrt_one_add_im_sq.contDiffAt.const_smul k
  have h3 : (fun w ↦ b * Q w + k * √(1 + w.im ^ 2) + S w) =
      b • Q + (k • fun w : ℂ ↦ √(1 + w.im ^ 2)) + S := rfl
  have h4 : ContDiffAt ℝ 2 (b • Q + k • fun w : ℂ ↦ √(1 + w.im ^ 2)) z := h1.add h2
  rw [h3, h4.laplacian_add hS, h1.laplacian_add h2,
    InnerProductSpace.laplacian_smul b hQ.contDiffAt,
    InnerProductSpace.laplacian_smul k contDiff_sqrt_one_add_im_sq.contDiffAt,
    smul_eq_mul, smul_eq_mul, laplacian_sqrt_one_add_im_sq]

/-- The weight for Hörmander's theorem. -/
theorem exists_total_weight (hω : IsBeurlingWeight ω) (d : LocalData ω X)
    (hII : ConditionII ω X) :
    ∃ β₀ K : ℝ, 0 < β₀ ∧ 0 < K ∧ ∀ β, β₀ ≤ β → ∀ F : Finset ℂ, ↑F ⊆ X.support →
      ∃ Φ : ℂ → ℝ, ContDiffOn ℝ 2 Φ (↑F : Set ℂ)ᶜ ∧ (∀ z ∉ F, 0 ≤ Δ Φ z) ∧
        (∀ z ∉ F, Φ z ≤ K * β * bigWeight ω z) ∧
        (∀ a ∈ F, ∀ z, d.δ a ≤ ‖z - a‖ → ‖z - a‖ ≤ 2 * d.δ a →
          (β - K) * bigWeight ω z ≤ Φ z) ∧
        ∀ a ∈ F, ∃ c : ℝ, ∀ᶠ z in 𝓝[≠] a, Φ z ≤ X.mult a * Real.log (‖z - a‖ ^ 2) + c := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_neg_laplacian_singularPart_le hω d hII
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_neg_singularPart_le hω d hII
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  obtain ⟨A, K, -, hK, hlap⟩ := h₁ _ hε (min_le_left _ _)
  obtain ⟨K', hK', hann⟩ := h₂ _ hε (min_le_right _ _)
  obtain ⟨Q, c, C, hc, _, hQ, hQ0, hQl, hQu, hQΔ⟩ := hω.exists_regularization A
  refine ⟨max 1 K, max (C / c + 2 * K) K', lt_max_of_lt_left one_pos,
    lt_max_of_lt_right hK', fun β hβ F hF ↦ ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβK : K ≤ β := (le_max_right _ _).trans hβ
  have : 0 < β := one_pos.trans_le hβ1
  have hS : ∀ z ∉ F, ContDiffAt ℝ 2 (singularPart ω X (min ε₁ ε₂) F) z :=
    fun z hz ↦ contDiffAt_singularPart hε hz
  have hsqrt : ContDiff ℝ 2 fun w : ℂ ↦ √(1 + w.im ^ 2) := contDiff_sqrt_one_add_im_sq
  refine ⟨fun w ↦ β / c * Q w + K * √(1 + w.im ^ 2) + singularPart ω X (min ε₁ ε₂) F w,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun a ha z h1 h2 ↦ ?_, fun a ha ↦ ?_⟩
  · exact (((contDiff_const.mul hQ).add (contDiff_const.mul hsqrt)).contDiffAt.add
      (hS z hz)).contDiffWithinAt
  · rw [laplacian_total hQ (hS z hz)]
    have h := hlap F hF z hz
    have hq := bigWeight_pos ω z
    have h3 : (if |z.im| ≤ A * (1 + ω |z.re|) then K / bigWeight ω z else 0) ≤
        β / c * Δ Q z := by
      split_ifs with hr
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQΔ z hr) (by positivity))
        rw [div_mul_div_cancel₀ hc.ne']
        exact div_le_div_of_nonneg_right hβK hq.le
      · exact mul_nonneg (by positivity) (hQ0 z)
    linarith
  · have hq := bigWeight_pos ω z
    have h3 : β / c * Q z ≤ C / c * β * bigWeight ω z :=
      (mul_le_mul_of_nonneg_left (hQu z) (by positivity)).trans_eq (by ring)
    have h4 : √(1 + z.im ^ 2) ≤ 2 * bigWeight ω z := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [sq_abs z.im, abs_nonneg z.im, hω.abs_im_le_bigWeight z, one_le_bigWeight ω z]
    have h5 : K * √(1 + z.im ^ 2) ≤ 2 * K * β * bigWeight ω z := by
      refine (mul_le_mul_of_nonneg_left h4 hK.le).trans ?_
      have := mul_le_mul_of_nonneg_left hβ1 (show 0 ≤ 2 * K * bigWeight ω z by positivity)
      linear_combination this
    have h6 := singularPart_nonpos (ω := ω) (X := X) (min ε₁ ε₂) hz
    have h7 : (C / c + 2 * K) * β * bigWeight ω z ≤
        max (C / c + 2 * K) K' * β * bigWeight ω z := by
      gcongr
      exact le_max_left _ _
    linarith
  · have hq := bigWeight_pos ω z
    have h3 : β * bigWeight ω z ≤ β / c * Q z := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hQl z) (by positivity))
      field_simp
    have h4 := hann F hF a (hF ha) z h1 h2
    have h5 : 0 ≤ K * √(1 + z.im ^ 2) := by positivity
    have h6 : K' * bigWeight ω z ≤ max (C / c + 2 * K) K' * bigWeight ω z :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
    linarith
  · obtain ⟨c₀, hc₀⟩ := exists_singularPart_le_log (X := X) hω hε ha
    set G : ℂ → ℝ := fun w ↦ β / c * Q w + K * √(1 + w.im ^ 2)
    have hGc : Continuous G :=
      ((contDiff_const.mul hQ).add (contDiff_const.mul hsqrt)).continuous
    refine ⟨G a + 1 + c₀, ?_⟩
    filter_upwards [hc₀, nhdsWithin_le_nhds
      (hGc.continuousAt.eventually_le_const (lt_add_one (G a)))] with z hz hzG
    change G z + _ ≤ _
    linarith

end MOO
