# M02 Counting
* **finite_support_inter_closedBall**: `closedBall z r ⊆ closedBall 0 (‖z‖ + r)`.
* **near** and its lemmas: `mult_pos`, `near_mono`, `norm_sub_pos_of_mem_near_erase`; `log_div_norm_sub_nonneg`: `log(r/‖w-z‖) ≥ 0` for `w ∈ (near z r).erase z`.
* **count_eq_sum**: `finsum_mem_eq_sum_of_inter_support_eq`; push the cast.
* **count_zero**: `closedBall z 0 = {z}`. **count_le_count**: `Finset.sum_le_sum_of_subset_of_nonneg`.
* **intCount_eq**. Let `S = (near z r).erase z`. For `0 < t ≤ r`: `n(z,t) - n(z,0) = ∑_{w∈S} m_w 1_{‖w-z‖ ≤ t}`. For `0 < s ≤ r`:
  `∫_0^r 1_{s ≤ t} t⁻¹ dt = ∫_s^r t⁻¹ = log(r/s)` (`integral_inv_of_pos`). Exchange the finite sum and the integral
  (`intervalIntegral.integral_finsetSum`; interval integrability: on `[s,∞)` the integrand is `c/max s t`, continuous). At `t = 0` both sides of the first identity are `0`.
* **reflect**: the finite set is the preimage of `support ∩ closedBall 0 R` under conjugation. **succ**: `m + 1` where `m ≠ 0`; the support does not change.
* **conditionI_iff_bigWeight**. The points with `p a ≤ 1` form a finite set `E` (`finite_weight_le`). On the others `q a = p a`. (⇒) take
  `C' = C + ∑_{a∈E} |N(a, q a)|` (`q ≥ 1`). (⇐) `C' = C + ∑_{a∈E} |N(a,p a)/p a|`: for `a ∈ E` with `p a > 0`, `N(a,p a) ≤ C' p a`; if `p a = 0` then `N(a,0) = 0 + m·log 0 = 0 ≤ 0`
  (`intervalIntegral.integral_same`, `Real.log_zero`).
* **conditionI_iff_sum**: previous + `intCount_eq` with `r = q a > 0`.
* **ConditionI.exists_sum_le**: both summands of `conditionI_iff_sum` are `≥ 0`, so each of them is `≤ C q a`.
* **ConditionI.exists_mult_le**: if `q a > 2`, `m_a log 2 ≤ m_a log q a ≤ C q a`; the points with `q a ≤ 2` are finitely many (`finite_weight_le`), so there `m_a ≤ N ≤ N q a`.
* **IsBeurlingWeight.exists_le_abs_im**: let `ω|a| < |Im a|`. Then `p a < 2|Im a|`. Finitely many points of `Λ` have `p a ≤ 2`; let `c > 0` be a lower bound of `|Im a|` where it is positive
  (Tau Ceti's `TauCeti.Finite.exists_pos_forall_le_of_pos`), and `η = min 1 c`. The others have `|Im a| > 1`. Finally `q a ≤ max 1 (2|Im a|) ≤ (2/η)|Im a|`.
* **conditionII_iff**: (⇒) `C = (⨆ …).toReal + 1`; a finite sum of `ofReal`s is a partial sum of the `tsum` (`Finset.sum_subtype_of_mem`, `sum_le_tsum`), `ENNReal.ofReal_sum_of_nonneg`.
  (⇐) `tsum_eq_iSup_sum`, every finite partial sum is `≤ ofReal C`; `iSup_le`.
* **ConditionI.succ**: by `conditionI_iff_sum`; `m+1 ≤ 2m` for `m ≥ 1`, all logs are `≥ 0` (`‖w-a‖ ≤ q`, `q ≥ 1`), `near` is the same for `X.succ`. **ConditionII.succ**: `conditionII_iff`, `m+1 ≤ 2m` or both `0`.
