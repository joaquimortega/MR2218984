/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingInterpolation.Dbar.Defs
import BeurlingInterpolation.Dbar.Hormander
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# M13 — Hörmander's theorem

Hörmander's `L²`-estimate for `∂̄` in an open subset of the plane, for a `C²` weight, in the form in
which it is used: approximation of a smooth function by a holomorphic one.
-/

public noncomputable section

open MeasureTheory Laplacian TauCeti TopologicalSpace
open scoped ENNReal

namespace MOO

/-- **Hörmander's theorem** in dimension one ([Ho94, Theorem 4.2.1], p. 3467). Let `ψ` be of class
`C²` on the open set `Ω`, with `Δ ψ ≥ 4 Λ > 0`. For `G` of class `C¹` there is a holomorphic
function `H` on `Ω` (`u = G - H` solves `∂̄u = ∂̄G`) such that
`∫_Ω |G - H|² e^{-ψ} ≤ ∫_Ω |∂̄G|² e^{-ψ} / Λ`. -/
theorem exists_holomorphic_lintegral_sub_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ Λ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) (hΛ : ContinuousOn Λ Ω) (hΛ0 : ∀ z ∈ Ω, 0 < Λ z)
    (hΛψ : ∀ z ∈ Ω, 4 * Λ z ≤ Δ ψ z) {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G)
    (hI : ∫⁻ z in Ω, ENNReal.ofReal (‖dbar G z‖ ^ 2 * Real.exp (-ψ z) / Λ z) < ∞) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧
      ∫⁻ z in Ω, ENNReal.ofReal (‖G z - H z‖ ^ 2 * Real.exp (-ψ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar G z‖ ^ 2 * Real.exp (-ψ z) / Λ z) := by
  lift Ω to Opens ℂ using hΩ
  simp only [dbar_eq_conjWirtingerDeriv] at hI ⊢
  obtain ⟨U, hU, hUs⟩ := exists_hasWeakConjWirtingerDerivOn_lintegral_le hψ hΛ hΛ0 hΛψ
    (hG.continuous_conjWirtingerDeriv_apply 1).aestronglyMeasurable hI
  have h0 := (hasWeakConjWirtingerDerivOn_of_contDiffOn hG.contDiffOn).sub hUs
  rw [sub_self] at h0
  obtain ⟨H, hH, hae⟩ := h0.exists_differentiableOn_ae_eq
  refine ⟨H, hH, le_trans (lintegral_mono_ae ?_) hU⟩
  filter_upwards [hae] with z hz
  simp [← hz]

end MOO
