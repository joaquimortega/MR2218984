# M18 Complements
* **isWeight**: measurable (continuous); (b) is `property_b`; (a): `exists_log_le_bigWeight` and `q ≤ 1 + p`.
* **memA_polynomial**: `‖P z‖ ≤ C(1+|z|)^N ≤ C(2(1+|z|²))^{N/2}`; bound each monomial of `Polynomial.eval_eq_sum_range`; (a).
* **MemA.deriv**: Cauchy on the circle of radius 1 (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`), (b).
* **exists_tsum_le**: (b) twice: `p ζ ≤ C'p z + D'` for `|ζ-z| ≤ 2`. Cauchy with radius 2 (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`): `‖f^{(l)}(z)/l!‖ ≤ 2^{-l} e^{A + B(C'p z + D')}`; geometric series.
* **memA_iff_exists_lintegral_lt_top**: (⇒) `‖f‖² e^{-αp} ≤ e^{2A} e^{-(α-2B)p} ≤ e^{2A}(1+|z|²)^{-2}` for `α = 2B + 2C_a` (and a factor `e^{2D_a}`). (⇐) `norm_sq_le_lintegral_ball` (M15): `p ζ ≤ Cp z + D` on `D(z,1)`: `|f z|² ≤ π⁻¹ e^{α(Cp z + D)} I`.
* **remark6**: `ρ_a = ‖z-a‖/‖z-ā‖ ∈ (0,1)` for `a ∈ Λ`, `Im a > 0`, and `log(1/ρ) = ∫_ρ^1 dt/t`. As `ℝ≥0∞`-valued: LHS `= ∑_a m_a ∫⁻_{(0,1)} 1_{ρ_a < t}/t`. Only countably many `a` have `m_a ≠ 0` (`Λ` is countable: union of the finite sets `Λ ∩ closedBall 0 n`):
  restrict the sums to `Λ`, `lintegral_tsum`. The integrand on the right is `(∑_a m_a 1_{ρ_a<t}) / t`.
* **exists_le_blaschke_prod**: `proposition5` (partial sums of the `tsum`, `sum_le_tsum`): `∑_{b∈F} m_b log(‖a-b̄‖/‖a-b‖) ≤ C p(a)`; exponentiate (`Real.exp_sum`, `Real.exp_natCast_mul`, `Real.exp_log`; the factors are positive).
* **setOf_pseudohyperbolic_lt**: `‖z-ζ‖² < t²‖z-ζ̄‖²` with `‖z-ζ̄‖² = ‖z-ζ‖² + 4 Im z Im ζ`; expand in coordinates, complete the square. For `⊇` also `Im ζ > 0`: `(1+t²)/(1-t²) - 2t/(1-t²) = (1-t)/(1+t) > 0`.
* **claim11**: `F' = F` (points of `Λ` with `ω|b| < Im b`). `-singularPart ω X ε F' z ≤ K q z` (`exists_neg_singularPart_le`, any admissible `ε`; the points of `F'` are line points). `lineDen b z ≥ ‖z-b̄‖²` (`le_lineDen`; `|y| + Im b ≥ |y + Im b|`), so
  `linePot b z ≤ 2 log(‖z-b‖/‖z-b̄‖)` and `∑ m_b log(‖z-b‖/‖z-b̄‖) ≥ -K q z/2`; `z ≠ b` (annulus: `‖z-a‖ = δ a` excludes `a`, and the other points are at distance
  `≥ 4δ a` from `a`), and `z ≠ b̄` because `0 ≤ Im z` and `Im b > 0`. (The hypothesis `0 ≤ Im z` is needed: for `z = b̄` Lean gives `x/0 = 0` and the product vanishes.)

## Implementation notes
* In **remark6** the restriction of the sums to the countable `Λ` is `tsum_subtype_eq_tsum_support` (with `countable_support`), and `∫_ρ^1 dt/t` is `lintegral_Ioo_inv`.
* The Blaschke products of **exists_le_blaschke_prod** and **claim11** are written as exponentials with `prod_pow_eq_exp_sum`.
