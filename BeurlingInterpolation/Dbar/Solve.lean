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

open Complex Set MeasureTheory Metric Filter Laplacian TopologicalSpace
open scoped ENNReal Topology ComplexConjugate Distributions

namespace MOO

/-- `IsWeakDbarSol` implies Tau Ceti's weak equation. -/
private theorem IsWeakDbarSol.hasWeakConjWirtingerDerivOn {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {u g : ℂ → ℂ} (h : IsWeakDbarSol Ω u g) :
    TauCeti.HasWeakConjWirtingerDerivOn volume (⟨Ω, hΩ⟩ : Opens ℂ) u g := by
  refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2 ⟨inferInstance, h.1, h.2.1, fun φ ↦ ?_⟩
  have hd : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  have hsub : Function.support (cplx φ) ⊆ Function.support (φ : ℂ → ℝ) :=
    fun z hz h0 ↦ hz (by simp [cplx, h0])
  have h3 := h.2.2 (cplx φ) (ofRealCLM.contDiff.comp φ.contDiff) (φ.hasCompactSupport.mono hsub)
    ((closure_mono hsub).trans φ.tsupport_subset)
  have hv (v : ℂ) : Integrable fun z ↦ (fderiv ℝ (φ : ℂ → ℝ) z v : ℂ) * u z := by
    simpa only [Complex.real_smul] using
      TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn h.1 φ v
  have hdb (z : ℂ) : dbar (cplx φ) z = (1 / 2 : ℂ) *
      ((fderiv ℝ (φ : ℂ → ℝ) z 1 : ℂ) + I * (fderiv ℝ (φ : ℂ → ℝ) z I : ℂ)) := by
    have : fderiv ℝ (cplx φ) z = ofRealCLM.comp (fderiv ℝ (φ : ℂ → ℝ) z) :=
      (ofRealCLM.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv
    simp [dbar, this]
  have hl (z v : ℂ) : lineDeriv ℝ (φ : ℂ → ℝ) z v = fderiv ℝ (φ : ℂ → ℝ) z v :=
    (hd z).lineDeriv_eq_fderiv
  have e : ∀ z, u z * dbar (cplx φ) z = (1 / 2 : ℂ) * ((fderiv ℝ (φ : ℂ → ℝ) z 1 : ℂ) * u z +
      I * ((fderiv ℝ (φ : ℂ → ℝ) z I : ℂ) * u z)) := fun z ↦ by rw [hdb]; ring
  have e' : ∀ z, g z * cplx φ z = (φ z : ℂ) * g z := fun z ↦ mul_comm _ _
  simp only [e, e'] at h3
  rw [integral_const_mul, integral_add (hv 1) ((hv I).const_mul I), integral_const_mul] at h3
  simp only [hl, Complex.real_smul, smul_eq_mul]
  linear_combination 2 * h3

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
  have hm : AEStronglyMeasurable (dbar G) (volume.restrict Ω) :=
    ((continuousOn_dbar hΩ hG.contDiffOn).aestronglyMeasurable hΩ.measurableSet)
  obtain ⟨U, hU, hUs⟩ := hormander hΩ hψ hΛ hΛ0
    (fun z hz ↦ by have := hΛψ z hz; simp only [lap]; linarith) hm hI
  have h0 := ((isWeakDbarSol_of_contDiffOn hΩ hG.contDiffOn).hasWeakConjWirtingerDerivOn hΩ).sub
    (hUs.hasWeakConjWirtingerDerivOn hΩ)
  rw [sub_self] at h0
  obtain ⟨H, hH, hae⟩ := h0.exists_differentiableOn_ae_eq
  refine ⟨H, hH, le_trans (lintegral_mono_ae ?_) hU⟩
  filter_upwards [hae] with z hz
  rw [← hz]; simp

end MOO
