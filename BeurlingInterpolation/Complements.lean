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

/-- A Beurling weight with `ω` subadditive, as in the paper, satisfies (a) and (b), p. 3460. -/
theorem IsBeurlingWeight.isWeight (hω : IsBeurlingWeight ω)
    (hsub : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ω (s + t) ≤ ω s + ω t) : IsWeight (weight ω) :=
  sorry

/-- The weight (1), `p z = |Im z| + log (1 + |z|²)`, satisfies (a) and (b), although
`log (1 + t²)` is not subadditive. -/
theorem isWeight_log_one_add_sq : IsWeight (weight fun t ↦ Real.log (1 + t ^ 2)) where
  measurable := isBeurlingWeight_log_one_add_sq.continuous_weight.measurable
  nonneg := isBeurlingWeight_log_one_add_sq.weight_nonneg
  exists_log_le := ⟨1, one_pos, fun z ↦ by simp [weight]⟩
  exists_le_of_near := isBeurlingWeight_log_one_add_sq.property_b

/-- By (a), `A_p` contains the polynomials (p. 3460). -/
theorem IsWeight.memA_polynomial (hp : IsWeight p) (P : Polynomial ℂ) :
    MemA p fun z ↦ P.eval z :=
  sorry

/-- By (b), `A_p` is closed under differentiation (p. 3460). -/
theorem MemA.deriv (hp : IsWeight p) (hf : MemA p f) : MemA p (deriv f) :=
  sorry

/-- For `f ∈ A_p` there are `α, C > 0` with `∑_l |f^{(l)}(z) / l!| ≤ C e^{α p(z)}` (p. 3461). -/
theorem MemA.exists_tsum_le (hp : IsWeight p) (hf : MemA p f) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z,
      ∑' l : ℕ, ENNReal.ofReal ‖iteratedDeriv l f z / (l.factorial : ℂ)‖ ≤
        ENNReal.ofReal (C * Real.exp (α * p z)) :=
  sorry

/-- `A_p` is the union of the spaces `A²_{p,α}` (p. 3460). -/
theorem memA_iff_exists_lintegral_lt_top (hp : IsWeight p) (hf : Differentiable ℂ f) :
    MemA p f ↔ ∃ α : ℝ, 0 < α ∧ ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * p z)) < ∞ :=
  sorry

/-- **Remark 6**, p. 3463: `∑_λ m_λ log |(z - λ) / (z - λ̄)|⁻¹ = ∫₀¹ n_ℍ(z, t) / t dt`, where
`n_ℍ(z, t)` is the number of points of `Λ ∩ ℍ` in the pseudohyperbolic disc
`|(z - ζ) / (z - ζ̄)| < t`. -/
theorem remark6 (X : Variety) {z : ℂ} (hz : 0 < z.im) (hzX : z ∉ X.support) :
    ∑' a : {a : ℂ // 0 < a.im},
        ENNReal.ofReal (X.mult a * Real.log (‖z - a‖ / ‖z - conj (a : ℂ)‖)⁻¹) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        (∑' a : {a : ℂ // 0 < a.im ∧ ‖z - a‖ / ‖z - conj a‖ < t}, (X.mult a : ℝ≥0∞)) /
          ENNReal.ofReal t :=
  sorry

/-- **Remark 6**, p. 3463: the inequality of Proposition 5 as a lower bound of the Blaschke product
`B_λ` of `X₊ \ {(λ, m_λ)}` at `λ`. The product over finite subsets is enough, since the constant
does not depend on the subset. -/
theorem exists_le_blaschke_prod (hω : IsBeurlingWeight ω) (hX : IsInterpolating (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, 0 < a.im → ∀ F : Finset ℂ,
      (∀ b ∈ F, b ∈ X.support ∧ 0 < b.im ∧ b ≠ a) →
        Real.exp (-C * weight ω a) ≤ ∏ b ∈ F, (‖a - b‖ / ‖a - conj b‖) ^ X.mult b :=
  sorry

/-- The pseudohyperbolic disc of p. 3464 is the disc with centre
`Re z + i ((1 + t²) / (1 - t²)) Im z` and radius `(2 t / (1 - t²)) Im z`. -/
theorem setOf_pseudohyperbolic_lt {z : ℂ} (hz : 0 < z.im) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    {ζ : ℂ | 0 < ζ.im ∧ ‖z - ζ‖ / ‖z - conj ζ‖ < t} =
      ball (z.re + ((1 + t ^ 2) / (1 - t ^ 2) * z.im : ℝ) * I) (2 * t / (1 - t ^ 2) * z.im) :=
  sorry

/-- **Claim 11**, p. 3470: under the conditions of Theorem 1, the Blaschke product `B` of `X₊`
satisfies `|B z| ≥ e^{-C q(z)}` on the circles `|z - λ| = δ_λ`. The product over finite subsets is
enough, since `C` does not depend on the subset. -/
theorem claim11 (hω : IsBeurlingWeight ω) (d : LocalData ω X) (hII : ConditionII ω X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, ∀ z, 0 ≤ z.im → ‖z - a‖ = d.δ a → ∀ F : Finset ℂ,
      (∀ b ∈ F, b ∈ X.support ∧ ω ‖b‖ < b.im) →
        Real.exp (-C * bigWeight ω z) ≤ ∏ b ∈ F, (‖z - b‖ / ‖z - conj b‖) ^ X.mult b :=
  sorry

end MOO
