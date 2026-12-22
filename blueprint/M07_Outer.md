# M07 Outer
`P_y(s) = y/(π(s²+y²))`, `∫ P_y = 1`. Let `w(t) = ω|t|` on `ℝ`; `w/(1+t²)` is integrable on `ℝ` by (d) and evenness (Tau Ceti's `TauCeti.MeasureTheory.integrable_comp_abs`), that is, `w` is integrable for the Poisson
measure (`integrable_comp_abs`, private).
* **Definition.** `L z = (1/(πi)) ∫_ℝ w(t) (1/(t-z) - t/(1+t²)) dt`, Tau Ceti's `TauCeti.upperHalfPlaneSchwarzIntegralFun (fun t ↦ (ω |t| : ℂ))` (`Analysis/Complex/UpperHalfPlane/Poisson/Function.lean`).
  It is holomorphic (`differentiableOn_upperHalfPlaneSchwarzIntegralFun`) and its real part is the Poisson integral of `w` (`re_upperHalfPlaneSchwarzIntegralFun`, `re_upperHalfPlanePoissonIntegralFun`):
  `Re L(x+iy) = ∫ w(t) P_y(t-x) dt`.
* **Pointwise bound** (`poissonKernel_mul_le`). `w P_y ≤ ω 1 · P_y + (2/π) y w/(1+s²)`: on `|s| ≤ 1`, `w ≤ ω 1`; on `|s| > 1`, `P_y(s) ≤ y/(πs²) ≤ 2y/(π(1+s²))`.
* **exists_integral_poisson_le.** Integrating, `∫ w(t-x) P_y(t-x) dt = ∫ w P_y ≤ ω 1 + B₀ y`, `B₀ = (2/π)∫ w/(1+s²)`.
* **exists_abs_integral_poisson_sub_le.** `|w(t) - w(x)| ≤ w(t-x) + D` (`IsBeurlingWeight.exists_le_add_add`: `|t| ≤ |x|+|t-x|`, `|x| ≤ |t|+|t-x|`). So `|Re L - w(x)| ≤ D + ω 1 + B₀ y`.
* **exists_outer.** `|ω|z| - ω|x|| ≤ ω y + D ≤ y + C₁ + D` (`exists_le_mul_add`, `η = 1`). Total `A + B y`. The paper omits the factor `1/π` of the Poisson kernel.

## Implementation notes
The estimate is made in the variable of integration `t`, not in `s = x - t`; the translation is `integral_sub_right_eq_self`.
