# M17 Example (Remark 2)
Every point is `a + 2^n i` with `a` odd, `|a| < 2^n`, `n ≥ 1`; the pair `(n, a)` is determined by the point; the row `n` has `2^n` points, consecutive ones at distance 2. All multiplicities are 1.
* **finite_inter_closedBall**: `2^n ≤ R`, `|a| ≤ R`: finitely many pairs.
* **First claim**: `|a| < 2^n`.
* **Condition (i)**, with `n₀(t) := n(λ,t) - n(λ,0) = n(λ,t) - 1`, `λ` in the row `n`. Claim: `0 ≤ n₀(t) ≤ 6t` for all `t > 0`. Different points are at distance `≥ 2` (same row: 2; rows `j ≠ k`, `j,k ≥ 1`: `|2^j - 2^k| ≥ 2`), so `n₀(t) = 0` for `t < 2`.
  For `2 ≤ t < 2^{n-1}` only the row `n` meets the disc, in at most `t + 1 ≤ 2t` points. For `t ≥ 2^{n-1}`, `t ≥ 2`, the rows `k` that meet it have `2^k ≤ 2^n + t ≤ 3t`, and `∑_{2^k ≤ 3t} 2^k ≤ 6t`.
  So directly from the definition `N(λ, p) ≤ ∫_0^p 6 dt + log p ≤ 7p` (`p = p(λ) ≥ 2^n ≥ 2`; `intervalIntegral.integral_mono_on`; integrability of `n₀(t)/t`: it is `0` near `0` and monotone/continuous factors otherwise; or use `intCount_eq` and layer cake; or bound with
  `intervalIntegral` of a function that is `≤ 6`, `integral_le…` when not integrable the integral is `0`).
* **Condition (ii) fails** at `x = 0`. For `n ≥ n₁` all points of the row `n` satisfy `ω|λ| < 2^n`: `|λ| ≤ 2·2^n`, `ω(2·2^n) ≤ (1/4)·2·2^n + C < 2^n`. Each contributes `2^n/|λ|² ≥ 2^n/(2·4^n)`, so the row contributes `≥ 1/2`; the finite sums over the rows
  `n₁ ≤ n < n₁ + N` are `≥ N/2`: contradiction with `conditionII_iff`. For the row, use the injection `j ∈ Fin (2^n) ↦ 2j + 1 - 2^n`.
* **exists_conditionI_not_conditionII**: `remark2` and `theorem1`.
