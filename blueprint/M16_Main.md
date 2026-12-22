# M16 Main
* **theorem1**: `theorem4`, `IsInterpolating.conditionII`, `isInterpolating_of_conditionI_of_conditionII`.
* **memA_log_iff_memFourierE**: (⇒) `exp(A + B|y| + B log(1+|z|²)) = e^A (1+|z|²)^B e^{B|y|}`, `1+|z|² ≤ (1+|z|)²`; exponents `2B`, `B`, `e^A`. (⇐) `(1+|z|)^A ≤ (2(1+|z|²))^{A/2}`: `C(1+|z|)^A e^{B|y|} ≤ exp(log⁺C + (A/2) log 2 + (A/2) log(1+|z|²) + B|y|)`.
* **theorem1_fourierE**: `isBeurlingWeight_log_one_add_sq`, previous, `theorem1`.
* **theoremA**. (⇒) (i), (ii) hold for `X` by Theorem 1, for `X.succ` by `ConditionI.succ`, `ConditionII.succ`, so `X.succ` is interpolating. `X.succ.support = X.support` and `X.succ.mult a = X.mult a + 1` for `a ∈ Λ`, so `l = m_a` is admissible. Values `v a l = 1` if `l = m_a`, else `0` (growth (2): sums `≤ 1`, `p ≥ 0`). `f` has zeros of order `≥ m_a`, and
  `f^{(m_a)}(a)/m_a! = 1 ≥ 1·e^{-p(a)}`. (⇐) `exists_eq_sub_pow_mul` with `k = m_a` gives a peak family with `k = X.mult`, `A, B` large (`B ≥ C`, `A ≥ log⁺(1/δ)`): `HasPeakFamily.conditionI` (`m ≤ m+1`), `HasPeakFamily.conditionII` (`m ≤ m`), Theorem 1.
* **isInterpolating_congr**: by symmetry one direction. Let `X` be interpolating for `p`, `∑ ≤ C e^{αp'}` (replace `C` by `max C 1`). By `h₂`, `∑ ≤ C e^{αc'} e^{αc p}`: growth (2) for `p` with `αc`. The solution
  `f ∈ A_p` is in `A_{p'}` by `h₁`: `A + Bp ≤ (A + B|c'|) + Bc p'`.
* **ConditionI.const_mul**. `q' = bigWeight (cω)`, `q ≤ q' ≤ c q` (`const_mul`, `c ≥ 1`), `d` from `nonempty_localData`. By `conditionI_iff_sum` it is enough that for `a ∈ Λ`
  `∑_{w ∈ near a (q' a), w≠a} m_w log(q' a/‖w-a‖) + m_a log q' a ≤ C q' a`. For `‖w-a‖ ≤ q a`: `log(q'/·) ≤ log c + log(q/·)`; for `q a < ‖w-a‖ ≤ q' a`: `≤ log c`. So the sum is
  `≤ S(a) + m_a log q a + log c · n(a, c q a)`, and it remains to see `n(a, c q a) ≤ C q a`.
  1. *Comparison.* If `‖z-a‖ ≤ c q a` then `q a ≤ K' q z`: `q a ≤ 1 + (1+c)ω|a|` because of `hX`; `ω|a| ≤ ω|z| + ω(c q a) + D ≤ ω|z| + ηc(1+(1+c)ω|a|) + C_η + D`; choose `ηc(1+c) ≤ 1/2`: `ω|a| ≤ 2ω|z| + C`.
     (Without `hX` this fails: take `a = iy` and `z` near `0`. For general `X` we do not claim that (i) for `ω` implies (i) for `cω`.)
  2. *Covering.* `closedBall 0 c ⊆ ⋃_{i ≤ N} closedBall u_i ε'` with `u_i ∈ closedBall 0 c`, `ε' = d.ε/K'` (compactness: `finite_cover_balls_of_compact`). So `closedBall a (c q a) ⊆ ⋃ closedBall z_i (ε' q a)`, `z_i = a + (q a)u_i`,
     and `ε' q a ≤ d.ε q z_i`. Hence `n(a, c q a) ≤ ∑_i n(z_i, d.ε q z_i) ≤ N d.C max_i q z_i ≤ N d.C K q a` ((e) with constant `c`).
* **isInterpolating_iff_conditionI**: (⇒) Theorem 1. (⇐) `c = max C 1`, `ω' = cω`; `ω ≥ 0` gives `|Im a| ≤ cω|a|`. Condition (ii) for `ω'` is trivial (every term has `X.mult a = 0`), (i) by the previous lemma. So `X` is interpolating for `weight ω'`,
  and `weight ω ≤ weight ω' ≤ c · weight ω`: `isInterpolating_congr`.

## Implementation notes
The comparison and the covering of **ConditionI.const_mul** are the private lemmas `exists_bigWeight_le_of_region` and `exists_count_le_of_region`. Condition (ii) for `cω` in **isInterpolating_iff_conditionI** is immediate because `carlesonSum` is a sum of zeros.
