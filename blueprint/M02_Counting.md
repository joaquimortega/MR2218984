# M02 Counting
* **finite_support_inter_closedBall**: `closedBall z r ⊆ closedBall 0 (‖z‖ + r)`.
* **count_eq_sum**: `finsum_mem_eq_sum_of_inter_support_eq` or `finsum_mem_eq_finite_toFinset_sum`; push the cast.
* **count_zero**: `near z 0 = {z}` or `∅`. **count_le_count**: `Finset.sum_le_sum_of_subset_of_nonneg`.
* **intCount_eq**. Let `S = (near z r).erase z`. For `0 < t ≤ r`: `n(z,t) - n(z,0) = ∑_{w∈S} m_w 1_{‖w-z‖ ≤ t}`. For `0 < s ≤ r`:
  `∫_0^r 1_{s ≤ t} t⁻¹ dt = ∫_s^r t⁻¹ = log(r/s)` (`integral_inv_of_pos`). Exchange the finite sum and the integral
  (`intervalIntegral.integral_finsetSum`; interval integrability of `1_{[s,r]} t⁻¹`: bounded and measurable). The value at `t = 0` is irrelevant.
* **reflect**: the finite set is the image of `support ∩ closedBall 0 R` under conjugation.
* **conditionI_iff_bigWeight**. The points with `p a < 1` form a finite set `E` (`finite_weight_le`). On the others `q a = p a`. (⇒) take
  `C' = max C (max_{a∈E} |N(a, q a)|)` (`q ≥ 1`). (⇐) for `a ∈ E` with `p a > 0` use `C' ≥ N(a,p a)/p a`; if `p a = 0` then `N(a,0) = 0 + m·log 0 = 0 ≤ 0`
  (`intervalIntegral.integral_same`, `Real.log_zero`).
* **conditionI_iff_sum**: previous + `intCount_eq` with `r = q a > 0`.
* **ConditionI.exists_mult_le**, **IsBeurlingWeight.exists_le_abs_im**: proved in the scaffold (by referee rv1).
* **conditionII_iff**: (⇒) `C = (⨆ …).toReal + 1`; a finite sum of `ofReal`s is a partial sum of the `tsum` (`sum_le_tsum` on `F.subtype`/`attach`), `ENNReal.ofReal_sum_of_nonneg`.
  (⇐) `tsum_eq_iSup_sum`, every finite partial sum is `≤ ofReal C`; `iSup_le`.
* **ConditionI.succ**: by `conditionI_iff_sum`; `m+1 ≤ 2m` for `m ≥ 1`, all logs are `≥ 0` (`‖w-a‖ ≤ q`, `q ≥ 1`), `near` is the same for `X.succ`. **ConditionII.succ**: `conditionII_iff`, `m+1 ≤ 2m` or both `0`.
