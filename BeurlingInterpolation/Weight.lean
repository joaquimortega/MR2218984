/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Defs

/-!
# M01 — Beurling weights

The elementary properties of `ω` and of `p z = |Im z| + ω |z|` (pp. 3460–3462): the properties (a),
(b), (e), (f), (g) of the paper, in the corrected form of `NOTEBOOK.md`, and the examples.

We work with `q = max 1 p` (`MOO.bigWeight`). It has the same growth as `p`, and it satisfies (e)
and (f) everywhere, while `p` fails to do so near the origin.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric Filter
open scoped ENNReal Topology ComplexConjugate

namespace MOO

variable {ω : ℝ → ℝ}

/-- The weight `q = max 1 p`, where `p z = |Im z| + ω |z|`. -/
def bigWeight (ω : ℝ → ℝ) (z : ℂ) : ℝ :=
  max 1 (weight ω z)

theorem one_le_bigWeight (ω : ℝ → ℝ) (z : ℂ) : 1 ≤ bigWeight ω z :=
  sorry

theorem bigWeight_pos (ω : ℝ → ℝ) (z : ℂ) : 0 < bigWeight ω z :=
  sorry

theorem weight_le_bigWeight (ω : ℝ → ℝ) (z : ℂ) : weight ω z ≤ bigWeight ω z :=
  sorry

theorem weight_conj (ω : ℝ → ℝ) (z : ℂ) : weight ω (conj z) = weight ω z :=
  sorry

theorem bigWeight_conj (ω : ℝ → ℝ) (z : ℂ) : bigWeight ω (conj z) = bigWeight ω z :=
  sorry

namespace IsBeurlingWeight

theorem nonneg (hω : IsBeurlingWeight ω) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t :=
  sorry

/-- `ω t = o(t)`, in the form used everywhere. -/
theorem exists_le_mul_add (hω : IsBeurlingWeight ω) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ω t ≤ η * t + C :=
  sorry

theorem tendsto_atTop (hω : IsBeurlingWeight ω) : Tendsto ω atTop atTop :=
  sorry

theorem weight_nonneg (hω : IsBeurlingWeight ω) (z : ℂ) : 0 ≤ weight ω z :=
  sorry

theorem abs_im_le_bigWeight (hω : IsBeurlingWeight ω) (z : ℂ) : |z.im| ≤ bigWeight ω z :=
  sorry

theorem bigWeight_le_one_add (hω : IsBeurlingWeight ω) (z : ℂ) : bigWeight ω z ≤ 1 + weight ω z :=
  sorry

theorem continuous_weight (hω : IsBeurlingWeight ω) : Continuous (weight ω) :=
  sorry

theorem continuous_bigWeight (hω : IsBeurlingWeight ω) : Continuous (bigWeight ω) :=
  sorry

/-- `q` is Lipschitz at large scale. The comparisons (b), (e) and (f) follow from this. -/
theorem exists_bigWeight_le_add (hω : IsBeurlingWeight ω) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z w, bigWeight ω z ≤ bigWeight ω w + K * (1 + ‖z - w‖) :=
  sorry

/-- Property (e) for `q`. -/
theorem exists_bigWeight_le_mul (hω : IsBeurlingWeight ω) (c : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z w, ‖z - w‖ ≤ c * bigWeight ω w → bigWeight ω z ≤ K * bigWeight ω w :=
  sorry

/-- Property (f) for `q`. -/
theorem exists_bigWeight_le_mul_of_near (hω : IsBeurlingWeight ω) :
    ∃ ε K : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ K ∧
      ∀ z w, ‖z - w‖ ≤ ε * bigWeight ω w → bigWeight ω w ≤ K * bigWeight ω z :=
  sorry

/-- Property (a) for `q`. -/
theorem exists_log_le_bigWeight (hω : IsBeurlingWeight ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, Real.log (1 + ‖z‖ ^ 2) ≤ C * bigWeight ω z :=
  sorry

/-- The sublevel sets of `p` contain finitely many points of a variety. -/
theorem finite_weight_le (hω : IsBeurlingWeight ω) (X : Variety) (T : ℝ) :
    {a ∈ X.support | weight ω a ≤ T}.Finite :=
  sorry

/-- A multiple of `ω` defines a Beurling weight too. -/
theorem const_mul (hω : IsBeurlingWeight ω) {c : ℝ} (hc : 0 < c) :
    IsBeurlingWeight fun t ↦ c * ω t :=
  sorry

/-- Property (b), p. 3460: `p(ζ) ≤ C p(z) + D` if `|ζ - z| ≤ 1`. -/
theorem property_b (hω : IsBeurlingWeight ω) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ z ζ : ℂ, ‖ζ - z‖ ≤ 1 → weight ω ζ ≤ C * weight ω z + D :=
  sorry

/-- Property (e), p. 3461, corrected: for each `c > 0` there is `C > 0` with `p(ζ) ≤ C (1 + p(z))`
if `|ζ - z| ≤ c p(z)`. Without the summand `1` it fails near the origin, for instance for
`ω t = √t`. -/
theorem property_e (hω : IsBeurlingWeight ω) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ζ : ℂ, ‖ζ - z‖ ≤ c * weight ω z → weight ω ζ ≤ C * (1 + weight ω z) :=
  sorry

/-- Property (f), p. 3462, for `1 + p` (it fails for `p` near the origin):
`1 + p(ζ) ≤ (1 + η) (1 + p(z))` if `|z - ζ| ≤ ε (1 + p(ζ))`, with `ε = ε(η)` small. -/
theorem property_f (hω : IsBeurlingWeight ω) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ζ z : ℂ, ‖z - ζ‖ ≤ ε * (1 + weight ω ζ) →
      1 + weight ω ζ ≤ (1 + η) * (1 + weight ω z) :=
  sorry

/-- Property (g), p. 3462: `ω` does not oscillate much. -/
theorem property_g (hω : IsBeurlingWeight ω) {C : ℝ} (hC : 0 < C) :
    ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → ∀ y, |y - x| < C * ω x → ω x / 2 ≤ ω y ∧ ω y ≤ 2 * ω x :=
  sorry

end IsBeurlingWeight

/-! ### Examples (p. 3461) -/

/-- `ω t = log (1 + t²)`, the function of the algebra `Ê'(ℝ)`, defines a Beurling weight. -/
theorem isBeurlingWeight_log_one_add_sq : IsBeurlingWeight fun t ↦ Real.log (1 + t ^ 2) :=
  sorry

/-- The function `log (1 + t²)` is not subadditive, contrary to what p. 3461 suggests. -/
theorem not_subadditive_log_one_add_sq :
    ¬ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      Real.log (1 + (s + t) ^ 2) ≤ Real.log (1 + s ^ 2) + Real.log (1 + t ^ 2) :=
  sorry

/-- `ω t = t^γ`, `0 < γ < 1`, defines a Beurling weight. -/
theorem isBeurlingWeight_rpow {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    IsBeurlingWeight fun t ↦ t ^ γ :=
  sorry

end MOO
