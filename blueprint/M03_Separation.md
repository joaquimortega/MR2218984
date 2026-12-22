# M03 Separation (Lemma 7, Claim 9)
Input: `C₀ ≥ 1` from `conditionI_iff_sum`: for `a ∈ Λ`, `S(a) := ∑_{w ∈ near a (q a), w≠a} m_w log(q a/‖w-a‖) ≤ C₀ q a` and `m_a log q a ≤ C₀ q a` (both summands are `≥ 0`).
`K₁` = constant of (e) for `c = 1`: `‖z-w‖ ≤ q w ⇒ q z ≤ K₁ q w`. `(ε₁, K₂)` from (f): `‖z-w‖ ≤ ε₁ q w ⇒ q w ≤ K₂ q z`. Put `K = max K₁ K₂`.
**Step 1, `m_a ≤ C₁ q a`.** If `q a ≥ 2`, `m_a log 2 ≤ C₀ q a`. The `a` with `q a < 2` are finitely many (`finite_weight_le`): take the maximum of their `m_a`.
**Step 2, `n(a, q a/2) ≤ C₂ q a` for `a ∈ Λ`.** For `w ≠ a`, `‖w-a‖ ≤ q a/2`: `log(q a/‖w-a‖) ≥ log 2`. So the sum of these `m_w` is `≤ C₀ q a/log 2`; add `m_a`.
**Step 3 (Lemma 7 (ii)), `n(z, ε q z) ≤ C₃ q z` for all `z`, if `ε ≤ 1` and `2εK ≤ 1/2`.** If `D(z, ε q z)` has no point of `Λ` it is `0`. Otherwise let `a` be one: `q z ≤ K q a`
(symmetric use of (f) with `‖z-a‖ ≤ ε q z`, `ε ≤ ε₁`) and `closedBall z (ε q z) ⊆ closedBall a (2ε q z) ⊆ closedBall a (q a/2)`. By Step 2 `≤ C₂ q a ≤ C₂ K₁ q z` (`‖a-z‖ ≤ q z`).
**Step 4, separation.** Let `a ≠ b ∈ Λ`, `‖a-b‖ < 1`. As `‖a-b‖ < 1 ≤ q a`: `b ∈ near a (q a)`, so `m_b log(q a/‖a-b‖) ≤ C₀ q a ≤ C₀K₁ q b`, and since `q a ≥ 1`,
`m_b log(1/‖a-b‖) ≤ C₀K₁ q b`. By symmetry the same with `a`. So with `C₄ = C₀K₁`: `‖a-b‖ ≥ exp(-C₄ q a/m_a)` and `≥ exp(-C₄ q b/m_b)`; also true if `‖a-b‖ ≥ 1`.
**δ**: `δ a = exp(-C₄ q a/max(m_a,1))/8 ≤ 1/8`. Then `4 max(δ a)(δ b) ≤ ‖a-b‖`, `m_a log(1/δ a) = m_a log 8 + C₄ q a ≤ (3C₁ + C₄) q a`.
**Step 5, the logarithmic sum.** `a ∈ Λ`, `δ a ≤ ‖z-a‖ ≤ 2δ a ≤ 1/2`; `q z ≤ K₁ q a`, `q a ≤ K₁ q z`. Take `ε ≤ 1/(4K₁)`. Term `w = a` (if it is in `near z (ε q z)`):
`m_a log(q z/‖a-z‖) ≤ m_a(log K₁ + log q a + log(1/δ a)) ≤ C q a`. Terms `w ≠ a`: `‖w-a‖ ≥ 4δ a ≥ 2‖z-a‖`, so `‖w-z‖ ≥ ‖w-a‖/2` and
`‖w-a‖ ≤ 2‖w-z‖ ≤ 2ε q z ≤ q a/2`. Hence `log(q z/‖w-z‖) ≤ log(2K₁) + log(q a/‖w-a‖)`, and the sum is `≤ log(2K₁) n(a, q a/2) + S(a) ≤ C q a ≤ C K₁ q z`.
`C` = the maximum of the constants, `ε` = the minimum of the bounds above.
* **lemma7_i**: with `d : LocalData`? No: from Step 4 directly (make Step 4 a private lemma). `q ≤ 1 + p` and `m ≥ 1` give `exp(-C₄q/m) ≥ e^{-C₄} exp(-C₄p/m)`; `δ = e^{-C₄}/2`.
* **lemma7_ii**: `ε p ≤ ε q`, `count_le_count`, `q ≤ 1+p`.
* **claim9**: `z ∉ Λ` (`z ≠ a`, and `‖z-a‖ ≤ 2δ a < 4δ a ≤ ‖b-a‖` for the others), so `m_z = 0` and `intCount_eq` gives `∑_{near} m_w log(εq z/‖w-z‖) ≤ ∑ m_w log(q z/‖w-z‖)` (`ε ≤ 1`).
