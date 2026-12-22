# M06 Necessity of (i)
* **HasPeakFamily**: the entire functions `g_a`, `a ∈ Λ`, with `|(z-a)^{k a} g_a z| ≤ e^{A+Bp z}`, `|g_a(a)| ≥ e^{-(A+Bp a)}` and order `≥ m_b` at the other `b ∈ Λ`.
* `weight ω` is locally bounded (continuous on compact balls) and `≥ 0`: Lemma 3 applies (`exists_lemma3_weight`, with the bounds as one exponential).
* **hasPeakFamily_zero**: `g_a = f_a` (`f_a(a) = 1`). `C e^{Mp} ≤ e^{A+Bp}` with `A = max (log C) 0 + 1`, `B = M + 1`. For `b ≠ a` the derivatives of order `< m_b` vanish at `b`:
  `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero` (`le_analyticOrderAt_of_div_eq_zero`).
* **hasPeakFamily_pred**: `g_a` of Lemma 3 vanishes to order `m_a - 1` at `a`: `exists_eq_sub_pow_mul` with `k = m_a - 1` gives `g` with `g a = 1` and the same orders off `a`.
* **HasPeakFamily.conditionI**: by `conditionI_iff_sum`. For `a ∈ Λ` apply `jensen_disc` with `c = a`, `ρ = q a`, `S = ((near a (q a)).erase a).filter (‖·-a‖ < q a)`, `m = X.mult`,
  `M = A + B K q a` where `q z ≤ K q a` on the disc ((e) with `c = 1`), `p ≤ q`. As `log‖g a‖ ≥ -(A + B q a)`:
  `k_a log q a + ∑_S m_w log(q a/‖w-a‖) ≤ C q a`. The points with `‖w-a‖ = q a` contribute `log 1 = 0`. Finally `m_a log q a ≤ (k_a+1) log q a ≤ k_a log q a + q a`.
* **theorem4**: `hasPeakFamily_pred`. (The paper uses `f_λ` and `g_λ`; `g_λ` is enough.)
