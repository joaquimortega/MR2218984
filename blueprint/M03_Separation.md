# M03 Separation (Lemma 7, Claim 9)
Input: `C₀ > 0` from `ConditionI.exists_sum_le` (M02): for `a ∈ Λ`, `S(a) := ∑_{w ∈ near a (q a), w≠a} m_w log(q a/‖w-a‖) ≤ C₀ q a` and `m_a log q a ≤ C₀ q a` 
`K₁` = constant of (e) for `c = 1`: `‖z-w‖ ≤ q w ⇒ q z ≤ K₁ q w`. `(ε₁, K₂)` from (f): `‖z-w‖ ≤ ε₁ q w ⇒ q w ≤ K₂ q z`. Put `K = max K₁ K₂`.
**Step 1, `m_a ≤ C₁ q a`**: `ConditionI.exists_mult_le` (M02).
**Step 2, `n(a, q a/2) ≤ C₂ q a` for `a ∈ Λ`.** For `w ≠ a`, `‖w-a‖ ≤ q a/2`: `log(q a/‖w-a‖) ≥ log 2`. So the sum of these `m_w` is `≤ C₀ q a/log 2`; add `m_a`.
**Step 3 (Lemma 7 (ii)), `n(z, ε q z) ≤ C₂K q z` for all `z`, if `ε ≤ 1`, `ε ≤ ε₁` and `εK ≤ 1/4`.** If `D(z, ε q z)` has no point of `Λ` it is `0`. Otherwise let `a` be one: `q z ≤ K q a`
(symmetric use of (f) with `‖z-a‖ ≤ ε q z`, `ε ≤ ε₁`) and `closedBall z (ε q z) ⊆ closedBall a (2ε q z) ⊆ closedBall a (q a/2)`. By Step 2 `≤ C₂ q a ≤ C₂ K q z` (`‖a-z‖ ≤ q z`).
**Step 4, separation.** Let `a ≠ b ∈ Λ`, `‖a-b‖ < 1`. As `‖a-b‖ < 1 ≤ q a`: `b ∈ near a (q a)`, so `m_b log(q a/‖a-b‖) ≤ C₀ q a ≤ C₀K₁ q b`, and since `q a ≥ 1`,
`m_b log(1/‖a-b‖) ≤ C₀K₁ q b`. By symmetry the same with `a`. So with `C₄ = C₀K₁`: `‖a-b‖ ≥ exp(-C₄ q a/m_a)` and `≥ exp(-C₄ q b/m_b)`; also true if `‖a-b‖ ≥ 1`.
**δ** (`ConditionI.exists_separation_radii`): `δ a = exp(-C₄ q a/max(m_a,1))/8 ≤ 1/8`. Then `4 max(δ a)(δ b) ≤ ‖a-b‖`, `m_a log(1/δ a) = m_a log 8 + C₄ q a ≤ (3C₁ + C₄) q a`.
**Step 5, the logarithmic sum.** `a ∈ Λ`, `δ a ≤ ‖z-a‖ ≤ 2δ a ≤ 1/2`; `q z ≤ K₁ q a`, `q a ≤ K₁ q z`. Take `ε ≤ 1/(4K)`. Term `w = a` (if it is in `near z (ε q z)`):
`m_a log(q z/‖a-z‖) ≤ m_a(log K₁ + log q a + log(1/δ a)) ≤ C q a`. Terms `w ≠ a` (`log_div_le_of_annulus`): `‖w-a‖ ≥ 4δ a ≥ 2‖z-a‖`, so `‖w-z‖ ≥ ‖w-a‖/2` and
`‖w-a‖ ≤ 2‖w-z‖ ≤ 2ε q z ≤ q a/2`. Hence `log(q z/‖w-z‖) ≤ log(2K₁) + log(q a/‖w-a‖)`, and the sum is `≤ log(2K₁) n(a, q a/2) + S(a) ≤ C q a ≤ C K₁ q z`.
`C` = 1 + the sum of the constants, `ε = min ε₁ (1/(4K))`.
* **lemma7_i**: from Step 4 directly, not from `LocalData`. `q ≤ 1 + p` and `m ≥ 1` give `exp(-C₄q/m) ≥ e^{-C₄} exp(-C₄p/m)`; `δ = e^{-C₄}/2`.
* **lemma7_ii**: `ε p ≤ ε q`, `count_le_count`, `q ≤ 1+p`.
* **claim9**: `z ∉ Λ` (`z ≠ a`, and `‖z-a‖ ≤ 2δ a < 4δ a ≤ ‖b-a‖` for the others), so `m_z = 0` and `intCount_eq` gives `∑_{near} m_w log(εq z/‖w-z‖) ≤ ∑ m_w log(q z/‖w-z‖)` (`ε ≤ 1`).

## Implementation notes
Private lemmas: Step 2 `ConditionI.exists_count_half_le`, Step 3 `count_le_of_count_half_le`, Step 4 `ConditionI.exists_exp_le_norm_sub`, the radii `ConditionI.exists_separation_radii`,
Step 5 `sum_log_le_of_annulus`. `ConditionI.nonempty_localData` only chooses the constants. The step `q z ≤ K q a ⇒ ε q z ≤ q a/4` of Steps 3 and 5 is `mul_le_div_four`.
