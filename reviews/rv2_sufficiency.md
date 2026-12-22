# Referee rv2: modules M09–M18 (sufficiency, main results, complements)

Base: commit 29d7262. Every proof was reconstructed by hand with its constants and quantifiers. What was checked by machine is listed in "Checks".

## Verdicts
| Module | Statements | Written proof | Findings |
|---|---|---|---|
| M09 Laplacian | true | correct, complete | – |
| M10 Regularization | true | correct, complete | – |
| M11 Potentials | true | correct, complete | 1 (major), 2 |
| M12 TotalWeight | true, constants uniform in `F` | correct, complete | 3 |
| M13 Dbar | true | correct; the plan was carried out in a scratch file and works | 4, 5 |
| M14 SmoothInterpolant | true, `K` absolute | correct, complete | – |
| M15 Sufficiency | true, `M` independent of `F` and `v` | correct, complete | 6 |
| M16 Main | true, faithful | correct, complete | 7 |
| M17 Example | true, faithful | correct | 8 |
| M18 Complements | true | correct | 9 (major), 10 |

**No blockers. No false statement and no gap in the new sufficiency proof.** Two majors: 1 (hypotheses that the proofs do not use, on which the implementers are told to stop) and
9 (the paper's main example is not covered by `isWeight`). Everything can be frozen after 1 and 9.

## Findings

**1. `linePot_nonpos`, `linePot_le_log` (M11) — major (process).** Unused hypotheses, and `GUIDE_impl` tells the implementer to stop on them (`unusedVariables` is on, with `analyzeTactics`).
* `linePot_nonpos`: `ha : a.im ≠ 0` is not needed. `0 < ‖z-a‖² ≤ lineDen a z` holds for every `a` and `z ≠ a`. (`hz` is needed: at `z = a`, `log 0 = 0` and `-log (lineDen a a)` can be positive.)
* `linePot_le_log`: `hz : z ≠ a` is not needed. The proof only uses `0 < (Im a)² ≤ lineDen a z`. (`ha` is needed: for real `a` the left side is `0`.)

Fix, Lean (both proved in a scratch file):
```lean
theorem linePot_nonpos (hz : z ≠ a) : linePot a z ≤ 0
theorem linePot_le_log (ha : a.im ≠ 0) (z : ℂ) :
    linePot a z ≤ Real.log (‖z - a‖ ^ 2) - Real.log (a.im ^ 2)
```
Fix, document: in M11 write "`linePot_nonpos`: `0 < ‖z-a‖² ≤ D` (no condition on `a`)"; "`linePot_le_log`: `D ≥ (Im a)² > 0`, also for `z = a`". M12 and M18 only lose an argument.

**2. Other superfluous hypotheses in M11 — minor.** They are used by the natural proofs, so nobody would be stopped, but the statements hold without them.
* `neg_linePot_le`, `contDiffOn_linePot`, `laplacian_linePot`: `ha` can go. For `z ≠ a`, `lineDen a z ≥ ‖z-a‖² > 0`; if `Im a = 0` then `linePot a = 0` off `a` and the formula reads `0 = 0`.
* `discPot_nonpos`: `hρ` can go (`‖z-a‖ < ρ` implies `0 < ρ`; otherwise the value is `0`).
* `neg_discPot_le`: `hz` can go (at `z = a` it reads `-3/2 ≤ 0`; proved in a scratch file without `hz`).

Proposed: remove them, and add to the interface the lemma that replaces `lineDen_pos` in these proofs:
```lean
theorem norm_sub_sq_le_lineDen (a z : ℂ) : ‖z - a‖ ^ 2 ≤ lineDen a z
```
(from `lineDen_eq`, `|a.im * z.im| ≤ |a.im| √(1+z.im²)`). The docstring of `le_lineDen` already claims this inequality, but the statement does not give it directly.

**3. M12 document, library name — minor.** `ContDiffAt.laplacian_const_smul` does not exist. Write `InnerProductSpace.laplacian_smul` (`Δ (v • f) x = v • Δ f x`, `v` explicit, `ContDiffAt ℝ 2 f x`). It is stated for `v • f`, so rewrite `X.mult a * …` with `smul_eq_mul`.

**4. M13 document: simplify the bridge to Weyl's lemma — minor.** The plan is realistic: see "Checks". Corrections to the text:
* The only change needed in the port v4.36 → v4.37 is in `Dbar/Duality.lean`, `locallyIntegrableOn_of_lintegral_lt_top`: replace `rw [memLp_iff,` by `rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num),`. (`LinearEquiv.coe_coe` is deprecated: `LinearEquiv.coe_toLinearMap`.)
* `dz` and `cplx` are defined in `Calculus/Wirtinger.lean`, not in `Defs.lean`. Only `lap`, `dbar` and `IsWeakDbarSol` are in `Defs.lean`. Do not copy the rest of that file: it has an `IsInterpolating` that would clash with `MOO.IsInterpolating`.
* Do not subtract with `IsWeakDbarSol.sub`: it is in `Complex/Weyl.lean` and needs further lemmas of that file. Translate both equations to Tau Ceti and use `HasWeakConjWirtingerDerivOn.sub`. Nothing from `Complex/Weyl.lean` or `Pompeiu.lean` is needed.
* The translation lemma must be `private` (or the Tau Ceti import `public`): a public statement cannot mention a privately imported constant. In `Solve.lean`: `import BeurlingInterpolation.Dbar.Hormander`, `import TauCeti.Analysis.Complex.Wirtinger.Weyl`.
* The vendored files need `@[expose] public noncomputable section`, because `Solve.lean` unfolds `lap`, `cplx`, `dbar`, `IsWeakDbarSol`; and docstrings for the public theorems that lack one (e.g. `hormander`).

The complete text of `Solve.lean` after the vendoring is in Appendix A. It compiles without `sorry`.

**5. `exists_holomorphic_lintegral_sub_le` (M13) — remark, no change.** `hI` is not logically necessary (if the right side is `∞`, `H = 0` works), but it is used by the proof and M15 has it. Keep.

**6. M15 document: source of the mean-value estimate, and a name clash — minor.** The companion project has a different lemma with the same name, `BOC.norm_sq_le_lintegral_ball` (general radius, constant on the other side). Copied into the namespace `MOO` it clashes with the frozen `MOO.norm_sq_le_lintegral_ball`,
and it needs `Calculus/Polar.lean`. Nothing has to be copied: Tau Ceti has `AnalyticOnNhd.norm_rpow_le_setAverage_ball` (`Analysis/Complex/JensenFormula.lean`). Appendix B has complete proofs of the frozen statement and of the version for radius `r`, which is the one that
`exists_extension_of_lintegral_lt_top` uses on `D(z, t/2)`. In that lemma, after `U → 0`: `Complex.differentiableOn_update_limUnder_of_bddAbove` is the simplest reference, and `g = dslope U a` (`Complex.differentiableOn_dslope`).

**7. M16 document, `theoremA` (⇒) — minor.** Say explicitly that `X.succ.support = X.support` and `X.succ.mult a = X.mult a + 1` for `a ∈ Λ`, so `l = m_a` is an admissible index; and that the case `X.support = ∅` needs no separate treatment.

**8. M17 document, the integral — minor.** The text offers three alternatives and does not settle integrability. Replace the parenthesis by: "`‖(n(λ,t) - n(λ,0))/t‖ ≤ 6` for `0 < t ≤ p`, so `intervalIntegral.norm_integral_le_of_norm_le_const` gives `∫_0^p ≤ 6p`; it needs no integrability".

**9. `IsBeurlingWeight.isWeight` (M18) — major (scope).** The hypothesis `hsub` (exact subadditivity) is necessary for a general `ω`: an `ω` that vanishes near `0` satisfies our axioms but not (a). But it excludes `ω t = log (1+t²)`, by `not_subadditive_log_one_add_sq`. So `memA_polynomial`, `MemA.deriv`,
`MemA.exists_tsum_le` and `memA_iff_exists_lintegral_lt_top` do not apply, as things stand, to the weight (1), that is, to `Ê'(ℝ)`. Fix: keep `isWeight` and add (compiles as it is, given M01)
```lean
/-- The weight (1), `p z = |Im z| + log (1 + |z|²)`, satisfies (a) and (b), although
`log (1 + t²)` is not subadditive. -/
theorem isWeight_log_one_add_sq : IsWeight (weight fun t ↦ Real.log (1 + t ^ 2)) where
  measurable := isBeurlingWeight_log_one_add_sq.continuous_weight.measurable
  nonneg := isBeurlingWeight_log_one_add_sq.weight_nonneg
  exists_log_le := ⟨1, one_pos, fun z ↦ by simp [weight]⟩
  exists_le_of_near := isBeurlingWeight_log_one_add_sq.property_b
```
Document: add "**isWeight_log_one_add_sq**: (a) with `C = 1`, since `p z ≥ log(1+|z|²)`; (b) is `property_b`."

**10. M18 imports — minor.** `memA_iff_exists_lintegral_lt_top` uses `norm_sq_le_lintegral_ball` of M15, which `Complements.lean` does not import; nothing in M18 uses `Carleson`. Fix: in `Complements.lean` replace `public import BeurlingInterpolation.Carleson` by `public import BeurlingInterpolation.Sufficiency`;
in README §3, M18 depends on "M12, M15"; in the document delete "(M15; if the import is not available move the lemma to a common file)" and write "(M15)".

**11. NOTEBOOK, new candidate (p. 3470, proof of Claim 11).** For `|z-λ| = δ_λ` the pseudohyperbolic distance is `|z-λ|/|z-λ̄| ≈ δ_λ/(2 Im λ)`, not `δ_λ`. So `n_ℍ(z,t)` need not vanish for `t < δ_λ`, and the first integral must start at `δ_λ/|z-λ̄|`. This adds about `m_λ log(2 Im λ)`, which is `≲ p(λ)` by (i).
The claim is true; our proof avoids the point. Items A.6, A.7, A.10 and A.11 were compared with the PDF and are right.

## What was checked in the sufficiency proof
* **Order of quantifiers.** `ε₀` depends on `ω, d`; then `A, K_L, K_S` on `ε`; then `Q, c, C` on `A`; then `β₀, K`. None depends on `F`. `A` does not depend on `ε` (`ε ≤ 1` is enough), so there is no circularity. `β` in M15 depends on `K, K₃, C_a` only.
* **Region of the discs.** `ω|a| ≤ 2ω|x| + C` for disc points `a` near `z`; near the origin the `1 +` in `|Im z| ≤ A(1+ω|Re z|)` is what makes it true.
* **Points of `Λ` outside `F`**: harmless, all estimates count points of `Λ` and the potentials are those of `F`.
* **Laplacian off `C²`**: `discPot` is `C²` across `‖z-a‖ = ρ` (`E`, `E'`, `E''` vanish at `s = 1`), `profile` is `C²` at `±1`, `linePot` is `C²` across the real axis. `Δ` is only evaluated off `F`.
* **`F = ∅`, `X = ∅`, negative `α`, `A` or `c`, `C₀ < 0` in (2)**: all covered (`|α|`, `max C₀ 1`, `max (2A) 1`, `|c|`).
* **`exists_neg_laplacian_singularPart_le`**: `∑ 8m_a/(εq a)² ≤ 8K₁² d.C/(ε² q z)`; line part `14C₂/(η₀² s³)`. **`exists_neg_singularPart_le`**: `2Σ`, `log(1+8K₁)n + 2Σ`, `8(1+1/d.ε)²C₂ q z`. Both right.
* **Hörmander step**: `Λ = 2/(1+|z|²)²`, `4Λ = 8/(1+|z|²)² ≤ Δψ`, `e^{-ψ}/Λ = ½e^{-Φ}`. Right, and consistent with the inequality printed on p. 3467.
* **`ConditionI.const_mul`**: the comparison `q a ≤ K' q z` on `D(a, c q a)` does use `hX`; the covering argument is right.

## Checks
* sympy: the formulas for `lineDen`, `Δ linePot` (evaluated at random points, both signs of `Im a`), `Δ discPot`, `Δ(Rθ(y/R))` for a general `R`, `Δ√(1+y²)`, `Δ log(1+|z|²)`.
* numpy, 10⁶ random points: the largest ratio of the two sides in `neg_laplacian_linePot_le` is `0.22` (the constant 14 is enough); `neg_linePot_le`, `linePot_nonpos` hold.
* `exists_radius` for `log(1+t²)`, `√t`, `t^{0.8}` and a step-like `ω`: lower bound holds with ratio `≤ 0.21`, `min R R'' ≥ -0.02`.
* Singular part for `ω = log(1+t²)`, `ε = 1/4`, a variety with real, disc and line points and growing multiplicities, truncated at 50, 200, 800, 3000: the suprema in M12 stay bounded (`1.38→1.46`, `128`, `2.81→2.87`, `|y|/(1+ω|x|) ≤ 0.58`).
* Lean: `Wirtinger.lean`, `Duality.lean`, `Hormander.lean` concatenated (1331 lines, Lean v4.37.0-rc2) with the one change of finding 4 and Appendix A compile in about 10 s. `#print axioms` of the M13 theorem: `propext, Classical.choice, Quot.sound`. Appendix B, the fixes of finding 1, `neg_discPot_le` without `hz` and the theorem of finding 9 compile
  (the last ones on top of the `sorry`s of the scaffold).
* `Real.log (x)⁻¹` in `remark6` parses as `log (x⁻¹)`, as intended. The other library names in M09–M18 exist.

## Appendix A: `Dbar/Solve.lean` after the vendoring
Opens: `Complex Set MeasureTheory Metric Filter Laplacian TopologicalSpace`; scoped `ENNReal Topology ComplexConjugate Distributions`.
```lean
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
```

## Appendix B: the mean-value estimates of M15
`import TauCeti.Analysis.Complex.JensenFormula`.
```lean
/-- The `L²` mean-value estimate on a disc of radius `r`. -/
theorem pi_mul_norm_sq_le {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z r)) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖f z‖ ^ 2) ≤
      ∫⁻ w in ball z r, ENNReal.ofReal (‖f w‖ ^ 2) := by
  have h := hf.norm_rpow_le_setAverage_ball hr (p := 2) (by norm_num)
  simp only [Real.rpow_two] at h
  have hc : ContinuousOn (fun w ↦ ‖f w‖ ^ 2) (closedBall z r) := (hf.continuousOn.norm.pow 2)
  have hi : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (ball z r) :=
    (hc.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hv : volume.real (ball z r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball]
    simp [ENNReal.toReal_ofReal hr.le, mul_comm]
  rw [setAverage_eq, hv, smul_eq_mul] at h
  have hp : 0 < Real.pi * r ^ 2 := by positivity
  calc Real.pi * r ^ 2 * ‖f z‖ ^ 2 ≤ Real.pi * r ^ 2 * ((Real.pi * r ^ 2)⁻¹ * _) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem norm_sq_le_lintegral_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    ENNReal.ofReal (‖f z‖ ^ 2) ≤
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w in ball z 1, ENNReal.ofReal (‖f w‖ ^ 2) := by
  have h := pi_mul_norm_sq_le (z := z) one_pos (fun w _ ↦ hf.analyticAt w)
  calc _ = ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (Real.pi * 1 ^ 2 * ‖f z‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    _ ≤ _ := by gcongr
```
