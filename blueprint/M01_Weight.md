# M01 Weight
Fix `D ≥ 0` with `ω(s+t) ≤ ω s + ω t + D` (replace `D` by `max D 0`).
* **bigWeight basics**: `le_max_left/right`; `weight_conj`: `abs_neg`, `Complex.norm_conj`.
* **nonneg**: `ω 0 = 0` and monotone.
* **exists_le_mul_add**. Let `I(T) = ∫_{Ioi T} ω/(1+t²) → 0` as `T → ∞` (`MeasureTheory.tendsto_setIntegral_of_antitone` or `intervalIntegral_tendsto_integral_Ioi`). For `T ≥ 1`,
  on `[T,2T]`: `ω t/(1+t²) ≥ ω T/(1+4T²) ≥ ω T/(5T²)`, so `ω T/(5T) ≤ ∫_T^{2T} ω/(1+t²) ≤ I(T)`. Take `T₀ ≥ 1` with `5 I(T) ≤ η` for `T ≥ T₀`; `C = ω T₀`
  (for `t ≤ T₀`, `ω t ≤ ω T₀`).
* **tendsto_atTop**: (c) with `C` replaced by `max C 1`: `ω t ≥ log(1+t)/C`.
* **continuous_weight**: `ω ∘ ‖·‖` with `ContinuousOn.comp_continuous`.
* **exists_bigWeight_le_add** `K₀` from `exists_le_mul_add` with `η = 1`: `|Im z| ≤ |Im w| + ‖z-w‖`; `ω‖z‖ ≤ ω(‖w‖+‖z-w‖) ≤ ω‖w‖ + ‖z-w‖ + K₀ + D`. So
  `p z ≤ p w + 2‖z-w‖ + K₀ + D` and `K = 2 + K₀ + D`; for `max 1`, use `q w ≥ 1`, `q w ≥ p w`.
* **exists_bigWeight_le_mul**: `q z ≤ q w + K(1 + c q w) ≤ (1 + K + K|c|) q w` as `1 ≤ q w`.
* **exists_bigWeight_le_mul_of_near**: `ε = 1/(2K)`: `q w ≤ q z + K(1+‖w-z‖) ≤ q z + K + q w/2`, so `q w ≤ 2 q z + 2K ≤ (2+2K) q z`.
* **exists_log_le_bigWeight**: `log(1+r²) ≤ 2 log(1+r)`; for `r > 1` use (c); for `r ≤ 1` it is `≤ 2 log 2 ≤ 2 ≤ 2 q`.
* **finite_weight_le**: `ω → ∞`, so `{p ≤ T}` lies in a disc `closedBall 0 R`; use `X.finite_inter_closedBall R`.
* **const_mul**: each field; `D ↦ cD`, `C ↦ C/c`.
* **property_b**: from the proof of `exists_bigWeight_le_add` (state the inequality for `p` as a private lemma: `p z ≤ p w + K(1+‖z-w‖)`). **property_e**: same lemma. 
* **property_f** (with `P = 1 + p`). From `p ζ ≤ p z + K(1+‖z-ζ‖)`: `P ζ ≤ P z + K + Kε P ζ`. Let `κ = η/(4(1+η))` and `T = K/κ`. *Case `P ζ ≥ T`*: if `Kε ≤ κ`, `P ζ (1 - 2κ) ≤ P z`, and `1/(1-2κ) = 2(1+η)/(2+η) ≤ 1+η`.
  *Case `P ζ < T`*: `ω‖ζ‖ < T` bounds `‖ζ‖ ≤ R` (`tendsto_atTop`) and `|Im ζ| ≤ ‖ζ‖`; `p` is uniformly continuous on `closedBall 0 (R+1)`: there is `ε' ≤ 1` with `|p ζ - p z| ≤ η` if `‖z-ζ‖ ≤ ε'`. Take also `ε ≤ ε'/T`: `P ζ ≤ P z + η ≤ (1+η)P z` as `P z ≥ 1`.
* **property_g**: by `exists_le_mul_add` with `η = 1/(4C)`: `ω(Cω x) ≤ ω x/4 + C'`. For `x` large `Cω x ≤ x/2` (again `o(x)`), so `y > 0`, and `C' + D ≤ ω x/4`. Then
  `ω y ≤ ω(x + Cω x) ≤ ω x + ω(Cω x) + D ≤ (3/2) ω x` and `ω x ≤ ω(y + |x-y|) ≤ ω y + ω x/2`.
* **isBeurlingWeight_log_one_add_sq**: `1+(s+t)² ≤ 2(1+s²)(1+t²)`, `D = log 2`; (c): `1+t ≤ 1+t²` for `t ≥ 1`; (d): `log(1+t²) ≤ C √t`-type bound (e.g. `Real.log_le_rpow_div`,
  `log(1+t²) ≤ 2 log(1+t) ≤ 4 (1+t)^{1/2}`), and `(1+t)^{1/2}/(1+t²)` is integrable on `(0,∞)`: compare with `integrable_rpow_neg_one_add_norm_sq` / `integrableOn_Ioi_rpow_of_lt`
  on `(1,∞)` and continuity on `[0,1]`.
* **not_subadditive_log_one_add_sq**: `s = t = 1`: `log 5 ≤ 2 log 2 = log 4` is false.
* **isBeurlingWeight_rpow**: subadditivity `Real.rpow_add_le_add_rpow` (`0 ≤ γ ≤ 1`); (c) `Real.log_le_rpow_div`-type; (d) as above, exponent `γ - 2 < -1` at infinity.
