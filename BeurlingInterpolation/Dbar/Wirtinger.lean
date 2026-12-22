/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# M13 — The `∂̄`-operator: the Bochner–Kodaira identity

Complements to Tau Ceti's calculus of the Wirtinger derivatives `∂ = wirtingerDeriv · · 1` and
`∂̄ = conjWirtingerDeriv · · 1`: the derivatives of `e^ψ` for a real function `ψ`, the formula
`∂̄∂ψ = Δψ / 4`, the vanishing of `∫_Ω ∂̄A` and `∫_Ω ∂A` for `A` of class `C¹` with compact support
in `Ω`, and the pointwise Bochner–Kodaira identity `conjWirtingerDeriv_sub_wirtingerDeriv_eq`, on
which the `L²`-estimate is based.

**Provenance.** Adapted from the companion project MR1655834
(`BerndtssonOrtegaCerda/Calculus/Wirtinger.lean`, same author, Apache-2.0); rewritten with the
Wirtinger derivatives of Tau Ceti.
-/

public noncomputable section

open MeasureTheory Complex Laplacian TauCeti
open scoped ComplexConjugate

namespace MOO

/-! ### Real functions -/

/-- `∂̄(e^ψ) = e^ψ ∂̄ψ` for a real function `ψ`. -/
theorem conjWirtingerDeriv_ofReal_exp_comp {ψ : ℂ → ℝ} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z)
    (v : ℂ) : conjWirtingerDeriv (fun w ↦ (Real.exp (ψ w) : ℂ)) z v =
      Real.exp (ψ z) * conjWirtingerDeriv (fun w ↦ (ψ w : ℂ)) z v := by
  have h := conjWirtingerDeriv_comp (φ := cexp) (g := fun w ↦ (ψ w : ℂ))
    (differentiable_exp _) (ofRealCLM.differentiableAt.comp z hψ)
  have e : (fun w ↦ (Real.exp (ψ w) : ℂ)) = cexp ∘ fun w ↦ (ψ w : ℂ) := by ext; simp
  rw [e, h]
  simp [mul_comm]

/-- `∂(e^ψ) = e^ψ ∂ψ` for a real function `ψ`. -/
theorem wirtingerDeriv_ofReal_exp_comp {ψ : ℂ → ℝ} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z)
    (v : ℂ) : wirtingerDeriv (fun w ↦ (Real.exp (ψ w) : ℂ)) z v =
      Real.exp (ψ z) * wirtingerDeriv (fun w ↦ (ψ w : ℂ)) z v := by
  apply (starRingEnd ℂ).injective
  rw [← conjWirtingerDeriv_ofReal_comp_apply, conjWirtingerDeriv_ofReal_exp_comp hψ, map_mul,
    conj_ofReal, conjWirtingerDeriv_ofReal_comp_apply]

/-- `∂̄∂ψ = Δψ / 4` for a real function `ψ` of class `C²`. -/
theorem conjWirtingerDeriv_wirtingerDeriv_ofReal {ψ : ℂ → ℝ} {z : ℂ} (hψ : ContDiffAt ℝ 2 ψ z) :
    conjWirtingerDeriv (fun w ↦ wirtingerDeriv (fun y ↦ (ψ y : ℂ)) w 1) z 1 =
      ((Δ ψ z / 4 : ℝ) : ℂ) := by
  have h : Δ (fun y ↦ (ψ y : ℂ)) z = (Δ ψ z : ℂ) := hψ.laplacian_CLM_comp_left (l := ofRealCLM)
  have hc : ContDiffAt ℝ 2 (fun y ↦ (ψ y : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hψ
  rw [conjWirtingerDeriv_wirtingerDeriv_self hc]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at h
  simp only [smul_eq_mul, mul_one, h]
  push_cast
  ring

/-! ### Integrals of derivatives -/

/-- `∂̄f` is zero off the topological support of `f`. -/
theorem support_conjWirtingerDeriv_subset (f : ℂ → ℂ) :
    Function.support (fun z ↦ conjWirtingerDeriv f z 1) ⊆ tsupport f := fun z hz ↦
  by_contra fun h ↦ hz (by simp [conjWirtingerDeriv_of_notMem_tsupport h])

/-- `∫ ∂̄A = 0` for `A` of class `C¹` with compact support. -/
theorem integral_conjWirtingerDeriv_eq_zero {A : ℂ → ℂ} (hA : ContDiff ℝ 1 A)
    (hc : HasCompactSupport A) : ∫ z, conjWirtingerDeriv A z 1 = 0 := by
  have i (v : ℂ) := integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hA hc v
  simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
  rw [integral_const_mul, integral_add (i 1) ((i I).const_mul I), integral_const_mul,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport hA hc,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport hA hc]
  simp

variable {Ω : Set ℂ}

/-- If `A` is of class `C¹` on the open set `Ω`, with compact support in `Ω`, then `∂̄A` is
integrable on `Ω` and `∫_Ω ∂̄A = 0`. -/
theorem setIntegral_conjWirtingerDeriv_eq_zero (hΩ : IsOpen Ω) {A : ℂ → ℂ}
    (hA : ContDiffOn ℝ 1 A Ω) (hc : HasCompactSupport A) (hs : tsupport A ⊆ Ω) :
    IntegrableOn (fun z ↦ conjWirtingerDeriv A z 1) Ω ∧
      ∫ z in Ω, conjWirtingerDeriv A z 1 = 0 := by
  have hA' := hA.contDiff_of_tsupport_subset hΩ hs
  refine ⟨((hA'.continuous_conjWirtingerDeriv_apply 1).integrable_of_hasCompactSupport
    (hc.mono' (support_conjWirtingerDeriv_subset A))).integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    simp [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hz (hs h)]]
  exact integral_conjWirtingerDeriv_eq_zero hA' hc

/-- If `A` is of class `C¹` on the open set `Ω`, with compact support in `Ω`, then `∂A` is
integrable on `Ω` and `∫_Ω ∂A = 0`. -/
theorem setIntegral_wirtingerDeriv_eq_zero (hΩ : IsOpen Ω) {A : ℂ → ℂ}
    (hA : ContDiffOn ℝ 1 A Ω) (hc : HasCompactSupport A) (hs : tsupport A ⊆ Ω) :
    IntegrableOn (fun z ↦ wirtingerDeriv A z 1) Ω ∧ ∫ z in Ω, wirtingerDeriv A z 1 = 0 := by
  have hs' : tsupport (fun z ↦ conj (A z)) ⊆ tsupport A :=
    closure_mono fun z hz h ↦ hz (by simp [h])
  have h := setIntegral_conjWirtingerDeriv_eq_zero hΩ (A := fun z ↦ conj (A z))
    (conjCLE.contDiff.comp_contDiffOn hA) (hc.comp_left (map_zero _)) (hs'.trans hs)
  simp only [conjWirtingerDeriv_conj_comp_apply, integral_conj, map_eq_zero] at h
  refine ⟨?_, h.2⟩
  simpa [IntegrableOn] using conjCLE.toContinuousLinearMap.integrable_comp h.1

/-! ### The Bochner–Kodaira identity -/

/-- The **Bochner–Kodaira identity**, pointwise: for `ψ` real and `γ` complex, of class `C²`,
`∂̄(γ \overline{∂̄γ} e^ψ) - ∂(γ \overline{q} e^ψ) = (|∂̄γ|² - ¼ Δψ |γ|² - |q|²) e^ψ`, where
`q = ∂γ + γ ∂ψ`. -/
theorem conjWirtingerDeriv_sub_wirtingerDeriv_eq {ψ : ℂ → ℝ} {γ : ℂ → ℂ} {z : ℂ}
    (hψ : ContDiffAt ℝ 2 ψ z) (hγ : ContDiffAt ℝ 2 γ z) :
    conjWirtingerDeriv (fun w ↦ γ w * conj (conjWirtingerDeriv γ w 1) * Real.exp (ψ w)) z 1 -
      wirtingerDeriv (fun w ↦ γ w * conj (wirtingerDeriv γ w 1 +
        γ w * wirtingerDeriv (fun y ↦ (ψ y : ℂ)) w 1) * Real.exp (ψ w)) z 1 =
      (((‖conjWirtingerDeriv γ z 1‖ ^ 2 - Δ ψ z / 4 * ‖γ z‖ ^ 2 -
        ‖wirtingerDeriv γ z 1 + γ z * wirtingerDeriv (fun y ↦ (ψ y : ℂ)) z 1‖ ^ 2) *
          Real.exp (ψ z) : ℝ) : ℂ) := by
  have hcψ : ContDiffAt ℝ 2 (fun y ↦ (ψ y : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hψ
  have dψ : DifferentiableAt ℝ ψ z := hψ.differentiableAt two_ne_zero
  have dγ : DifferentiableAt ℝ γ z := hγ.differentiableAt two_ne_zero
  have dbγ : DifferentiableAt ℝ (fun w ↦ conjWirtingerDeriv γ w 1) z :=
    (hγ.conjWirtingerDeriv_apply (m := 1) (by norm_num) 1).differentiableAt one_ne_zero
  have dzγ : DifferentiableAt ℝ (fun w ↦ wirtingerDeriv γ w 1) z :=
    (hγ.wirtingerDeriv_apply (m := 1) (by norm_num) 1).differentiableAt one_ne_zero
  have dzψ : DifferentiableAt ℝ (fun w ↦ wirtingerDeriv (fun y ↦ (ψ y : ℂ)) w 1) z :=
    (hcψ.wirtingerDeriv_apply (m := 1) (by norm_num) 1).differentiableAt one_ne_zero
  have dE : DifferentiableAt ℝ (fun w ↦ (Real.exp (ψ w) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z dψ.exp
  have dconj {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) :
      DifferentiableAt ℝ (fun w ↦ conj (f w)) z :=
    conjCLE.differentiableAt.comp z hf
  have hmul {f g : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
      wirtingerDeriv (fun w ↦ f w * g w) z 1 =
        f z * wirtingerDeriv g z 1 + wirtingerDeriv f z 1 * g z := by
    simpa only [smul_eq_mul] using wirtingerDeriv_smul_apply hf hg 1
  have hmul' {f g : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
      conjWirtingerDeriv (fun w ↦ f w * g w) z 1 =
        f z * conjWirtingerDeriv g z 1 + conjWirtingerDeriv f z 1 * g z := by
    simpa only [smul_eq_mul] using conjWirtingerDeriv_smul_apply hf hg 1
  have dq := dzγ.fun_add (dγ.fun_mul dzψ)
  rw [hmul' (dγ.fun_mul (dconj dbγ)) dE, hmul' dγ (dconj dbγ), conjWirtingerDeriv_conj_comp_apply,
    hmul (dγ.fun_mul (dconj dq)) dE, hmul dγ (dconj dq), wirtingerDeriv_conj_comp_apply,
    conjWirtingerDeriv_fun_add dzγ (dγ.fun_mul dzψ), add_apply, hmul' dγ dzψ,
    conjWirtingerDeriv_wirtingerDeriv_ofReal hψ, wirtingerDeriv_conjWirtingerDeriv_comm hγ,
    conjWirtingerDeriv_ofReal_exp_comp dψ, wirtingerDeriv_ofReal_exp_comp dψ,
    conjWirtingerDeriv_ofReal_comp_apply]
  push_cast
  rw [← mul_conj' (conjWirtingerDeriv γ z 1), ← mul_conj' (γ z),
    ← mul_conj' (wirtingerDeriv γ z 1 + _)]
  simp only [map_add, map_mul, map_div₀, conj_ofReal, map_ofNat]
  ring

end MOO
