/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

X. Massaneda, J. Ortega-Cerdà, M. Ounaïes, *A geometric characterization of interpolation in
`Ê'(ℝ)`*, Trans. Amer. Math. Soc. **358** (2006), 3459–3472 (MR2218984).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems. It is copied verbatim into `MOOChallenge.lean`, so it must stay free of project
imports.

## Conventions

* A variety `X = {(λ, m_λ)}_{λ ∈ Λ}` is given by its multiplicity function `m : ℂ → ℕ`, equal to
  zero off `Λ`; `Λ` is discrete, that is, it has finitely many points in each disc.
* `ω` is a function `ℝ → ℝ` of which only the values on `[0, ∞)` matter.
* The paper asks `ω` to be subadditive. We ask `ω (s + t) ≤ ω s + ω t + D` for some constant `D`.
  The paper's main example `ω t = log (1 + t²)`, which gives the algebra `Ê'(ℝ)`, satisfies this
  with `D = log 2`, but it is not subadditive.
* `n(z, r)` counts the points of the closed disc, so that `n(z, 0)` is the multiplicity of `z`.
  The value of `N(z, r)` does not depend on this choice.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric
open scoped ENNReal

namespace MOO

/-! ## Weights -/

/-- The functions `ω` that define Beurling weights (p. 3461): continuous, increasing on `[0, ∞)`,
`ω 0 = 0`, subadditive up to an additive constant, `log (1 + t) ≲ ω t` for `t > 1` (c), and
`∫₀^∞ ω t / (1 + t²) dt < ∞` (d). -/
structure IsBeurlingWeight (ω : ℝ → ℝ) : Prop where
  /-- `ω` is continuous on `[0, ∞)`. -/
  continuousOn : ContinuousOn ω (Ici 0)
  /-- `ω` is increasing on `[0, ∞)`. -/
  monotoneOn : MonotoneOn ω (Ici 0)
  /-- The normalization `ω 0 = 0`. -/
  map_zero : ω 0 = 0
  /-- `ω` is subadditive, up to an additive constant. -/
  exists_subadditive : ∃ D : ℝ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ω (s + t) ≤ ω s + ω t + D
  /-- Condition (c): `log (1 + t) ≲ ω t` for `t > 1`. -/
  exists_log_le : ∃ C : ℝ, ∀ t : ℝ, 1 < t → Real.log (1 + t) ≤ C * ω t
  /-- Condition (d): `∫₀^∞ ω t / (1 + t²) dt < ∞`. -/
  integrableOn : IntegrableOn (fun t ↦ ω t / (1 + t ^ 2)) (Ioi 0)

/-- The non-isotropic weight `p z = |Im z| + ω |z|` (p. 3461). -/
def weight (ω : ℝ → ℝ) (z : ℂ) : ℝ :=
  |z.im| + ω ‖z‖

/-- The weights `p : ℂ → [0, ∞)` of p. 3460: `log (1 + |z|²) ≤ C p z + D` (a), and
`p ζ ≤ C p z + D` if `|ζ - z| ≤ 1` (b). The paper has `D = 0` in (a); the constant makes no
difference for `A_p`, and it includes all the Beurling weights as defined below. -/
structure IsWeight (p : ℂ → ℝ) : Prop where
  measurable : Measurable p
  nonneg : ∀ z, 0 ≤ p z
  /-- Property (a). -/
  exists_log_le : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ z : ℂ, Real.log (1 + ‖z‖ ^ 2) ≤ C * p z + D
  /-- Property (b). -/
  exists_le_of_near : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ z ζ : ℂ, ‖ζ - z‖ ≤ 1 → p ζ ≤ C * p z + D

/-- The algebra `A_p`: the entire functions `f` with `log |f z| ≤ A + B p z` for some
`A, B > 0` (p. 3459). -/
def MemA (p : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z, ‖f z‖ ≤ Real.exp (A + B * p z)

/-- The algebra `Ê'(ℝ)` of the Fourier transforms of the distributions with compact support on the
line, in its Paley–Wiener–Schwartz description (p. 3459): the entire functions `f` with
`|f z| ≤ C (1 + |z|)^A e^{B |Im z|}` for some `A, B, C > 0`. -/
def MemFourierE (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
    ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ A * Real.exp (B * |z.im|)

/-! ## Varieties and interpolation -/

/-- A variety `X = {(λ, m_λ)}_{λ ∈ Λ}`: a discrete set `Λ` with a multiplicity `m_λ ≥ 1` at each of
its points, encoded by the function `m`, extended by zero (p. 3461). -/
structure Variety where
  /-- The multiplicity `m_λ`; it is zero if `λ` is not in `Λ`. -/
  mult : ℂ → ℕ
  /-- `Λ` is discrete: each disc contains finitely many points of `Λ`. -/
  finite_inter_closedBall : ∀ R : ℝ, (Function.support mult ∩ closedBall 0 R).Finite

namespace Variety

/-- The set `Λ` of the points of the variety. -/
def support (X : Variety) : Set ℂ :=
  Function.support X.mult

/-- The counting function `n(z, r) = ∑_{λ ∈ D(z, r)} m_λ` (p. 3462). -/
def count (X : Variety) (z : ℂ) (r : ℝ) : ℝ :=
  ((∑ᶠ w ∈ closedBall z r, X.mult w : ℕ) : ℝ)

/-- The integrated counting function
`N(z, r) = ∫₀^r (n(z, t) - n(z, 0)) / t dt + n(z, 0) log r` (p. 3462). -/
def intCount (X : Variety) (z : ℂ) (r : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..r, (X.count z t - X.count z 0) / t) + X.count z 0 * Real.log r

end Variety

/-- `f^{(l)}(λ) / l! = v_λ^l` for all `λ ∈ Λ` and `0 ≤ l < m_λ`. -/
def Interpolates (X : Variety) (v : ℂ → ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ a ∈ X.support, ∀ l < X.mult a, iteratedDeriv l f a / (l.factorial : ℂ) = v a l

/-- Condition (2), p. 3461: `sup_λ (∑_{l < m_λ} |v_λ^l|) e^{-α p(λ)} < ∞` for some `α > 0`. -/
def HasGrowth (p : ℂ → ℝ) (X : Variety) (v : ℂ → ℕ → ℂ) : Prop :=
  ∃ α C : ℝ, 0 < α ∧
    ∀ a ∈ X.support, (∑ l ∈ Finset.range (X.mult a), ‖v a l‖) * Real.exp (-α * p a) ≤ C

/-- `X` is an interpolating variety for `A_p` (p. 3461): for all values `v` with the growth (2)
there is `f ∈ A_p` with `f^{(l)}(λ) / l! = v_λ^l` for `λ ∈ Λ`, `0 ≤ l < m_λ`. -/
def IsInterpolating (p : ℂ → ℝ) (X : Variety) : Prop :=
  ∀ v : ℂ → ℕ → ℂ, HasGrowth p X v → ∃ f : ℂ → ℂ, MemA p f ∧ Interpolates X v f

/-- Condition (i) of Theorem 1: `N(λ, p(λ), X) ≤ C p(λ)` for all `λ ∈ Λ`. If `p(λ) = 0`, which can
only happen for finitely many `λ`, the condition is empty in the paper (`log 0 = -∞`) and
reads `0 ≤ 0` here. -/
def ConditionI (p : ℂ → ℝ) (X : Variety) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, X.intCount a (p a) ≤ C * p a

/-- The sum of condition (ii) of Theorem 1 at the point `x` of the line:
`∑_{λ : |Im λ| > ω |λ|} m_λ |Im λ| / |x - λ|²`. -/
def carlesonSum (ω : ℝ → ℝ) (X : Variety) (x : ℝ) : ℝ≥0∞ :=
  ∑' a : {a : ℂ // ω ‖a‖ < |a.im|},
    ENNReal.ofReal (X.mult a * |(a : ℂ).im| / ‖(x : ℂ) - a‖ ^ 2)

/-- Condition (ii) of Theorem 1, the Carleson-type condition
`sup_{x ∈ ℝ} ∑_{λ : |Im λ| > ω |λ|} m_λ |Im λ| / |x - λ|² < ∞`. -/
def ConditionII (ω : ℝ → ℝ) (X : Variety) : Prop :=
  ⨆ x : ℝ, carlesonSum ω X x < ∞

end MOO
