# M07 Outer
`P_y(s) = y/(π(s²+y²))`, `∫ P_y = 1`. Let `w(t) = ω|t|` on `ℝ`; `w/(1+t²)` is integrable on `ℝ` by (d) and evenness (`integrable_comp_abs`-type lemma or splitting).
* **Definition.** `L z = (1/(πi)) ∫_ℝ w(t) (1/(t-z) - t/(1+t²)) dt` (Tau Ceti has this Schwarz integral: grep `upperHalfPlaneSchwarzIntegral`, with holomorphy and
  `Re = Poisson integral`; `Outer/Basic.lean`), or `L z = (2z/(πi)) ∫_0^∞ ω t/(t²-z²) dt`. Holomorphy: differentiation under the integral
  (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), locally `|1/(t-z) - t/(1+t²)| ≤ C/(1+t²)`.
* **Real part.** `Re L(x+iy) = ∫ w(t) P_y(x-t) dt = ∫ w(x-s) P_y(s) ds`.
* **Estimate.** `|w(x-s) - w(x)| ≤ w(s) + D` (monotone + quasi-subadditive: `|x-s| ≤ |x|+|s|`, `|x| ≤ |x-s|+|s|`). So `|Re L - w(x)| ≤ D + ∫ w P_y`.
  `∫ w P_y`: on `|s| ≤ 1`, `≤ ω 1`; on `|s| > 1`, `P_y(s) ≤ y/(πs²) ≤ 2y/(π(1+s²))`, so `≤ B₀ y`, `B₀ = (2/π)∫ w/(1+s²)`.
  And `|ω|z| - ω|x|| ≤ ω y + D ≤ y + C₁ + D` (`exists_le_mul_add`, `η = 1`). Total `A + B y`. The paper omits the factor `1/π` of the Poisson kernel.
* **Tau Ceti names** (`Analysis/Complex/UpperHalfPlane/Poisson/Function.lean`): `L = TauCeti.upperHalfPlaneSchwarzIntegralFun (fun t ↦ (ω |t| : ℂ))`; `differentiableOn_upperHalfPlaneSchwarzIntegralFun`, `re_upperHalfPlaneSchwarzIntegralFun` give holomorphy and the real part under
  `Integrable (fun t ↦ ω |t|) upperHalfPlanePoissonMeasure` (`integrable_upperHalfPlanePoissonMeasure_iff`). Integrability of `ω|t|/(1+t²)` on `ℝ`: `TauCeti.MeasureTheory.integrable_comp_abs` (`TauCeti/MeasureTheory/Integral/Bochner/Basic.lean`) applied to (d).
