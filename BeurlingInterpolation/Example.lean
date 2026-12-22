/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Main

/-!
# M17 — Remark 2: condition (i) does not imply condition (ii)
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ}

/-- The points `a + 2^n i`, `n ≥ 1`, with `a` an odd integer and `|a| < 2^n`: in each segment
`{Im z = 2^n, |Re z| < Im z}` there are `2^n` equispaced points. -/
def sectorSet : Set ℂ :=
  {z | ∃ (n : ℕ) (a : ℤ), 1 ≤ n ∧ Odd a ∧ |a| < 2 ^ n ∧ z = a + 2 ^ n * I}

/-- The variety of Remark 2: the points of `sectorSet` with multiplicity one. -/
def sectorVariety : Variety where
  mult := sectorSet.indicator 1
  finite_inter_closedBall R := sorry

/-- **Remark 2**, p. 3462: for each Beurling weight, the variety `sectorVariety`, contained in the
sector `|Re z| < Im z`, satisfies condition (i) but not condition (ii). -/
theorem remark2 (hω : IsBeurlingWeight ω) :
    (∀ a ∈ sectorVariety.support, |a.re| < a.im) ∧ ConditionI (weight ω) sectorVariety ∧
      ¬ ConditionII ω sectorVariety :=
  sorry

/-- **Remark 2**, p. 3462, without reference to the explicit variety: for each Beurling weight there
is a variety in the sector `|Re z| < Im z` that satisfies condition (i) but not condition (ii). In
particular it is not `A_p`-interpolating. -/
theorem exists_conditionI_not_conditionII (hω : IsBeurlingWeight ω) :
    ∃ X : Variety, (∀ a ∈ X.support, |a.re| < a.im) ∧ ConditionI (weight ω) X ∧
      ¬ ConditionII ω X ∧ ¬ IsInterpolating (weight ω) X :=
  sorry

end MOO
