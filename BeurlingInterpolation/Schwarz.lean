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

/-- The Schwarz lemma with several zeros in the unit disc. -/
theorem norm_apply_zero_le_mul_prod {g : ℂ → ℂ} {M : ℝ} {k : ℕ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ k * g z‖ ≤ M)
    (S : Finset ℂ) (hS : ∀ a ∈ S, a ∈ ball (0 : ℂ) 1 ∧ a ≠ 0) (m : ℂ → ℕ)
    (hm : ∀ a ∈ S, (m a : ℕ∞) ≤ analyticOrderAt g a) :
    ‖g 0‖ ≤ M * ∏ a ∈ S, ‖a‖ ^ m a :=
  sorry

/-- Jensen's inequality in the disc `D(c, ρ)`, for a function with a zero of order `k` at the
centre and zeros of order `m a` at the points `a ∈ S`. -/
theorem jensen_disc {g : ℂ → ℂ} {c : ℂ} {ρ M : ℝ} {k : ℕ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball c ρ))
    (hM : ∀ z ∈ ball c ρ, ‖(z - c) ^ k * g z‖ ≤ Real.exp M)
    (S : Finset ℂ) (hS : ∀ a ∈ S, a ∈ ball c ρ ∧ a ≠ c) (m : ℂ → ℕ)
    (hm : ∀ a ∈ S, (m a : ℕ∞) ≤ analyticOrderAt g a) (h0 : g c ≠ 0) :
    Real.log ‖g c‖ + k * Real.log ρ + ∑ a ∈ S, m a * Real.log (ρ / ‖a - c‖) ≤ M :=
  sorry

/-- Jensen's inequality in the upper half-plane. The numbers `log (|c - ā| / |c - a|)` are the
values of the Green function with pole `c`. -/
theorem jensen_halfPlane {g : ℂ → ℂ} {c : ℂ} {M : ℝ} {k : ℕ} (hc : 0 < c.im)
    (hg : DifferentiableOn ℂ g {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 < z.im → ‖(z - c) ^ k * g z‖ ≤ Real.exp M)
    (S : Finset ℂ) (hS : ∀ a ∈ S, 0 < a.im ∧ a ≠ c) (m : ℂ → ℕ)
    (hm : ∀ a ∈ S, (m a : ℕ∞) ≤ analyticOrderAt g a) (h0 : g c ≠ 0) :
    Real.log ‖g c‖ + k * Real.log (2 * c.im) +
      ∑ a ∈ S, m a * Real.log (‖c - conj a‖ / ‖c - a‖) ≤ M :=
  sorry

end MOO
