/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Wirtinger.Weak
import BeurlingInterpolation.Dbar.Wirtinger
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# M13 — The `∂̄`-operator: from an a-priori inequality to a weak solution

If `‖b γ‖ ≤ ‖a ∂̄γ‖` in `L²(Ω)` for all test functions `γ`, then for `f ∈ L²(Ω)` the equation
`∂̄(a u) = b f` has a weak solution with `‖u‖ ≤ ‖f‖`
(`exists_hasWeakConjWirtingerDerivOn_of_eLpNorm_le`). Test functions are Mathlib's `𝓓(Ω, ℂ)`, and
weak solutions are Tau Ceti's `HasWeakConjWirtingerDerivOn`.

**Provenance.** Adapted from the companion project MR1655834
(`BerndtssonOrtegaCerda/Dbar/Duality.lean`, same author, Apache-2.0); rewritten with the test
functions of Mathlib and the weak derivatives of Tau Ceti.
-/

public noncomputable section

open MeasureTheory Complex TauCeti TopologicalSpace
open scoped ComplexConjugate Distributions InnerProductSpace

namespace MOO

/-- Let `S`, `T` be linear maps from `D` to Hilbert spaces with `‖T η‖ ≤ ‖S η‖`. For each `f` there
is `u` with `‖u‖ ≤ ‖f‖` and `⟪u, S η⟫ = ⟪f, T η⟫` for all `η`. (`S` is the formal adjoint of an
operator `L` and `T` the inclusion of the test functions: `u` is a weak solution of `L u = f`.) -/
theorem exists_norm_le_forall_inner_eq {D H G : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (S : D →ₗ[ℂ] H) (T : D →ₗ[ℂ] G) (h : ∀ η, ‖T η‖ ≤ ‖S η‖) (f : G) :
    ∃ u : H, ‖u‖ ≤ ‖f‖ ∧ ∀ η, ⟪u, S η⟫_ℂ = ⟪f, T η⟫_ℂ := by
  obtain ⟨g, hgS, hg⟩ := ((innerSL ℂ f).toLinearMap ∘ₗ T).exists_comp_eq_of_norm_le S
    (norm_nonneg f) fun η ↦ (norm_inner_le_norm f (T η)).trans (by gcongr; exact h η)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm g, by simpa using hg, fun η ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact congr($hgS η)

variable {Ω : Opens ℂ} {a b : ℂ → ℂ}

/-- `∂̄` as an operator on the test functions on `Ω`. -/
private def conjWirtingerTest : 𝓓(Ω, ℂ) →ₗ[ℂ] 𝓓(Ω, ℂ) where
  toFun γ :=
    { toFun := fun z ↦ conjWirtingerDeriv γ z 1
      contDiff' := contDiff_iff_contDiffAt.2 fun _ ↦
        γ.contDiff.contDiffAt.conjWirtingerDeriv_apply (by simp) 1
      hasCompactSupport' := γ.hasCompactSupport.mono' (support_conjWirtingerDeriv_subset γ)
      tsupport_subset' := (closure_minimal (support_conjWirtingerDeriv_subset γ)
        (isClosed_tsupport γ)).trans γ.tsupport_subset }
  map_add' γ₁ γ₂ := by
    ext z
    exact congr($(conjWirtingerDeriv_add (γ₁.contDiff.differentiable (by simp) z)
      (γ₂.contDiff.differentiable (by simp) z)) 1)
  map_smul' c γ := by
    ext z
    exact congr($(conjWirtingerDeriv_const_smul (g := γ) (x := z) c) 1)

/-- The product of a test function on `Ω` and a function continuous on `Ω` is in `L²(Ω)`. -/
theorem memLp_two_mul_testFunction (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    MemLp (fun z ↦ a z * γ z) 2 (volume.restrict Ω) := by
  have hs : tsupport (fun z ↦ a z * γ z) ⊆ Ω := tsupport_mul_subset_right.trans γ.tsupport_subset
  refine Continuous.memLp_of_hasCompactSupport ?_ γ.hasCompactSupport.mul_left
  rw [← contDiff_zero (𝕜 := ℝ)]
  exact (contDiffOn_zero.2 (ha.mul γ.continuous.continuousOn)).contDiff_of_tsupport_subset
    Ω.isOpen hs

/-- The product of `∂̄γ`, for a test function `γ` on `Ω`, and a function continuous on `Ω` is in
`L²(Ω)`. -/
theorem memLp_two_mul_conjWirtingerDeriv (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    MemLp (fun z ↦ a z * conjWirtingerDeriv γ z 1) 2 (volume.restrict Ω) :=
  memLp_two_mul_testFunction ha (conjWirtingerTest γ)

/-- The operator `γ ↦ a γ` from the test functions on `Ω` to `L²(Ω)`. -/
private def mulTest (ha : ContinuousOn a Ω) :
    𝓓(Ω, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℂ)) where
  toFun γ := (memLp_two_mul_testFunction ha γ).toLp
  map_add' γ₁ γ₂ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ mul_add _ _ _)
  map_smul' c γ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ mul_left_comm _ _ _)

private theorem coeFn_mulTest (ha : ContinuousOn a Ω) (γ : 𝓓(Ω, ℂ)) :
    mulTest ha γ =ᵐ[volume.restrict Ω] fun z ↦ a z * γ z :=
  (memLp_two_mul_testFunction ha γ).coeFn_toLp

/-- **Duality.** Let `a`, `b` be continuous on `Ω`, with `‖b γ‖ ≤ ‖a ∂̄γ‖` in `L²(Ω)` for all test
functions `γ`. For each `f ∈ L²(Ω)` there is `u ∈ L²(Ω)` with `‖u‖ ≤ ‖f‖` such that `∂̄(a u) = b f`
on `Ω` in the weak sense. -/
theorem exists_hasWeakConjWirtingerDerivOn_of_eLpNorm_le (ha : ContinuousOn a Ω)
    (hb : ContinuousOn b Ω)
    (hab : ∀ γ : 𝓓(Ω, ℂ), eLpNorm (fun z ↦ b z * γ z) 2 (volume.restrict Ω) ≤
      eLpNorm (fun z ↦ a z * conjWirtingerDeriv γ z 1) 2 (volume.restrict Ω))
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ u : ℂ → ℂ, MemLp u 2 (volume.restrict Ω) ∧
      eLpNorm u 2 (volume.restrict Ω) ≤ eLpNorm f 2 (volume.restrict Ω) ∧
      HasWeakConjWirtingerDerivOn volume Ω (fun z ↦ a z * u z) (fun z ↦ b z * f z) := by
  -- The solution is `u = -conj u₀`, where `⟪u₀, a ∂̄γ⟫ = ⟪conj f, b γ⟫` for all `γ`.
  have hf' : MemLp (fun z ↦ conj (f z)) 2 (volume.restrict Ω) := hf.star
  obtain ⟨u₀, hu₀, hu⟩ := exists_norm_le_forall_inner_eq (mulTest ha ∘ₗ conjWirtingerTest)
    (mulTest hb) (fun γ ↦ by
      rw [LinearMap.comp_apply]
      simp only [mulTest, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      exact ENNReal.toReal_mono (memLp_two_mul_testFunction ha _).eLpNorm_ne_top (hab γ))
    hf'.toLp
  -- the relation between `u₀` and `f`, as integrals
  have hu' (γ : 𝓓(Ω, ℂ)) : ∫ z in Ω, a z * conjWirtingerDeriv γ z 1 * conj (u₀ z) =
      ∫ z in Ω, b z * γ z * f z := by
    have h := hu γ
    rw [L2.inner_def, L2.inner_def] at h
    convert h using 1
    · refine integral_congr_ae ?_
      filter_upwards [coeFn_mulTest ha (conjWirtingerTest γ)] with z hz
      rw [LinearMap.comp_apply, hz, RCLike.inner_apply]
      rfl
    · refine integral_congr_ae ?_
      filter_upwards [coeFn_mulTest hb γ, hf'.coeFn_toLp] with z hz hz'
      rw [hz, hz', RCLike.inner_apply, conj_conj]
  have hum : MemLp (fun z ↦ -conj (u₀ z)) 2 (volume.restrict Ω) := (Lp.memLp u₀).star.neg
  have hloc {c v : ℂ → ℂ} (hc : ContinuousOn c Ω) (hv : MemLp v 2 (volume.restrict Ω)) :
      LocallyIntegrableOn (fun z ↦ c z * v z) Ω :=
    (hv.locallyIntegrableOn one_le_two).continuousOn_mul hc Ω.isOpen.isLocallyClosed
  refine ⟨fun z ↦ -conj (u₀ z), hum, ?_, hasWeakConjWirtingerDerivOn_iff.2
    ⟨inferInstance, hloc ha hum, hloc hb hf, fun φ ↦ ?_⟩⟩
  · calc eLpNorm (fun z ↦ -conj (u₀ z)) 2 (volume.restrict Ω)
        = eLpNorm (conj (u₀ : ℂ → ℂ)) 2 (volume.restrict Ω) := eLpNorm_neg _ _ _
      _ = eLpNorm u₀ 2 (volume.restrict Ω) := eLpNorm_conj _ _ _
      _ ≤ eLpNorm (conj f) 2 (volume.restrict Ω) := by
        rw [Lp.norm_def, Lp.norm_toLp] at hu₀
        exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) hf'.eLpNorm_ne_top).1 hu₀
      _ = eLpNorm f 2 (volume.restrict Ω) := eLpNorm_conj _ _ _
  · let γ : 𝓓(Ω, ℂ) := TestFunction.postcompCLM ofRealCLM φ
    have hd (z : ℂ) : lineDeriv ℝ φ z 1 • (a z * -conj (u₀ z)) +
        I • (lineDeriv ℝ φ z I • (a z * -conj (u₀ z))) =
          -2 * (a z * conjWirtingerDeriv γ z 1 * conj (u₀ z)) := by
      have h : conjWirtingerDeriv γ z 1 = _ := conjWirtingerDeriv_ofReal_comp_apply_eq_lineDeriv
        (φ.contDiff.differentiable (by simp) z) 1
      rw [h]
      simp only [real_smul, smul_eq_mul, mul_one]
      ring
    have h0 {z : ℂ} (hz : z ∉ (Ω : Set ℂ)) : z ∉ tsupport γ := fun h ↦ hz (γ.tsupport_subset h)
    have i (v : ℂ) := integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc ha hum) φ v
    rw [← integral_smul, ← integral_add (i 1) ((i I).fun_smul I), integral_congr_ae (.of_forall hd),
      integral_const_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun z hz ↦ by
      simp [conjWirtingerDeriv_of_notMem_tsupport (h0 hz)], hu' γ,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport (h0 hz)], smul_eq_mul]
    congr 2 with z
    rw [real_smul, ← TestFunction.postcompCLM_ofRealCLM_apply]
    ring

end MOO
