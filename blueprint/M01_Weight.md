# M01 Weight
**exists_le_add_add**: there is `D` with `ω s ≤ ω t + ω u + D` for `s ≤ t + u` (`s, t, u ≥ 0`), by monotonicity and quasi-subadditivity; `s = t = u = 0` gives `D ≥ 0`. This `D` is used below.
* **bigWeight basics**: `le_max_left/right`; `apply_norm_le_weight`, `apply_norm_le_bigWeight`: `ω|z| ≤ p z ≤ q z`; `weight_conj`: `abs_neg`, `Complex.norm_conj`.
* **nonneg**: `ω 0 = 0` and monotone.
* **exists_le_mul_add**. Let `I(T) = ∫_T^{2T} ω/(1+t²)`, the difference of the integrals over `(0,2T)` and `(0,T)`; `I(T) → 0` as `T → ∞` (`intervalIntegral_tendsto_integral_Ioi`). For `T ≥ 1`,
  on `[T,2T]`: `ω t/(1+t²) ≥ ω T/(1+4T²) ≥ ω T/(5T²)`, so `ω T/(5T) ≤ I(T)`. Take `T₀ ≥ 1` with `5 I(T) ≤ η` for `T ≥ T₀`; `C = ω T₀`
  (for `t ≤ T₀`, `ω t ≤ ω T₀`).
* **tendsto_atTop**: (c) with `C` replaced by `max C 1`: `ω t ≥ log(1+t)/C`.
* **continuous_weight**: `ω ∘ ‖·‖` with `ContinuousOn.comp_continuous`.
* **exists_bigWeight_le_add** (the inequality for `p` is the private `exists_weight_le_add`): `K₀` from `exists_le_mul_add` with `η = 1`: `|Im z| ≤ |Im w| + ‖z-w‖`; `ω‖z‖ ≤ ω(‖w‖+‖z-w‖) ≤ ω‖w‖ + ‖z-w‖ + K₀ + D`. So
  `p z ≤ p w + 2‖z-w‖ + K₀ + D` and `K = 2 + K₀ + D`; for `max 1`, use `q w ≥ 1`, `q w ≥ p w`.
* **exists_bigWeight_le_mul**: `q z ≤ q w + K(1 + c q w) ≤ (1 + K + K|c|) q w` as `1 ≤ q w`.
* **exists_bigWeight_le_mul_of_near**: `ε = 1/(2K)`: `q w ≤ q z + K(1+‖w-z‖) ≤ q z + K + q w/2`, so `q w ≤ 2 q z + 2K ≤ (2+2K) q z`.
* **exists_log_le_bigWeight**: `log(1+r²) ≤ 2 log(1+r)`; for `r > 1` use (c); for `r ≤ 1`, `log(1+r²) ≤ r² ≤ 1 ≤ q`.
* **finite_weight_le**: `ω → ∞`, so `{p ≤ T}` lies in a disc `closedBall 0 R`; use `X.finite_inter_closedBall R`.
* **const_mul**: each field; `D ↦ cD`, `C ↦ C/c`.
* **property_b**: from `exists_weight_le_add`, `p z ≤ p w + K(1+‖z-w‖)`. **property_e**: same lemma.
* **property_f** (with `P = 1 + p`). From `p ζ ≤ p z + K(1+‖z-ζ‖)`: `P ζ ≤ P z + K + Kε P ζ`. Let `κ = η/(4(1+η))` and `T = K/κ`. *Case `P ζ ≥ T`*: if `Kε ≤ κ`, `P ζ (1 - 2κ) ≤ P z`, and `1/(1-2κ) = 2(1+η)/(2+η) ≤ 1+η`.
  *Case `P ζ < T`*: `ω‖ζ‖ < T` bounds `‖ζ‖ ≤ R` (`tendsto_atTop`); `p` is uniformly continuous on `closedBall 0 (R+1)`: there is `ε' ≤ 1` with `|p ζ - p z| ≤ η` if `‖z-ζ‖ ≤ ε'`. Take also `ε ≤ ε'/T`: `P ζ ≤ P z + η ≤ (1+η)P z` as `P z ≥ 1`.
* **property_g**: by `exists_le_mul_add` with `η = 1/(4C)`: `ω(Cω x) ≤ ω x/4 + C'`. For `x` large `Cω x ≤ x/2` (again `o(x)`), so `y > 0`, and `C' + D ≤ ω x/4`. Then
  `ω y ≤ ω x + ω(Cω x) + D ≤ (3/2) ω x` and `ω x ≤ ω y + ω(Cω x) + D ≤ ω y + ω x/2` (`exists_le_add_add`).
* **isBeurlingWeight_log_one_add_sq**: `1+(s+t)² ≤ 2(1+s²)(1+t²)`, `D = log 2`; (c): `1+t ≤ 1+t²` for `t ≥ 1`; (d): `log P ≤ 4 P^{1/4}`, `P = 1+t²` (`Real.log_le_rpow_div`), so the
  integrand is `≤ 4 P^{-3/4}`, integrable on the line (`integrable_rpow_neg_one_add_norm_sq`).
* **not_subadditive_log_one_add_sq**: `s = t = 1`: `log 5 ≤ 2 log 2 = log 4` is false.
* **isBeurlingWeight_rpow**: subadditivity `Real.rpow_add_le_add_rpow` (`0 ≤ γ ≤ 1`); (c) `Real.log_le_rpow_div`-type; (d) `t^γ ≤ P^{γ/2}`, so the integrand is `≤ P^{-(2-γ)/2}`, integrable since `2 - γ > 1`.

## Implementation notes
In the examples, the domination by a power of `1 + t²` holds on the whole half-line: no splitting at `t = 1`.
