/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Counting

/-!
# M05 — Stable interpolation: normal families and Lemma 3

The open mapping theorem for (LF)-spaces is replaced by Baire's theorem in the Banach space of the
values and Montel's theorem.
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
      ∀ l z, Tendsto (fun n ↦ iteratedDeriv l (F (φ n)) z) atTop (𝓝 (iteratedDeriv l f z)) :=
  sorry

/-- Interpolation on finite subsets with uniform bounds implies interpolation. -/
theorem exists_interpolates_of_finset {B : ℂ → ℝ} (hB : ∀ R : ℝ, BddAbove (B '' closedBall 0 R))
    {v : ℂ → ℕ → ℂ}
    (h : ∀ F : Finset ℂ, ↑F ⊆ X.support → ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ B z) ∧
      ∀ a ∈ F, ∀ l < X.mult a, iteratedDeriv l f a / (l.factorial : ℂ) = v a l) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ B z) ∧ Interpolates X v f :=
  sorry

/-- **Stable interpolation** (the open mapping theorem, p. 3462): the solutions of the
interpolation problem can be chosen with uniform bounds. -/
theorem IsInterpolating.exists_stable (hp : ∀ R : ℝ, BddAbove (p '' closedBall 0 R))
    (h0 : ∀ z, 0 ≤ p z) (hX : IsInterpolating p X) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : ℂ → ℕ → ℂ,
      (∀ a ∈ X.support, ∑ l ∈ Finset.range (X.mult a), ‖v a l‖ ≤ 1) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ M * Real.exp (M * p z)) ∧
          Interpolates X v f :=
  sorry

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
        iteratedDeriv l g b / (l.factorial : ℂ) = if b = a ∧ l = X.mult a - 1 then 1 else 0) :=
  sorry

end MOO
