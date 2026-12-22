# M15 Sufficiency
* **exists_extension_of_lintegral_lt_top**. `U z = u z/(z-a)^{m-1}` is holomorphic in the punctured disc with `∫|U|²/|z-a|² < ∞`. Then `U` extends with `U(a) = 0`: for `0 < |z-a| = t < r/2`, the mean value estimate on `D(z, t/2)` gives
  `|U z|² ≤ (4/(πt²)) ∫_{D(z,t/2)} |U|² ≤ (4/(πt²)) (3t/2)² ∫_{D(a,2t)} |U|²/|w-a|² → 0`. So `U → 0`, removable (`Complex.differentiableOn_compl_singleton_and_continuousAt_iff`), `U = (z-a) g`, `u = (z-a)^m g`.
  Use `pi_mul_norm_sq_le` on `closedBall z (t/2)` (`pi_mul_norm_sq_le_lintegral_div`), and `g = dslope U a` (`Complex.differentiableOn_dslope`).
* **pi_mul_norm_sq_le**, **norm_sq_le_lintegral_ball**: the sub-mean value property of `|f|²` on discs, from `AnalyticOnNhd.norm_rpow_le_setAverage_ball` (Tau Ceti).
* **exists_interpolant_finset**. Replace `α` by `|α|`. Constants: `K_G` of M14, `β₀, K` of `exists_total_weight`, `K₁` of (e), `C_a` of (a): `log(1+|z|²) ≤ C_a q`, `d.C`. Let `F`, `v` be given.
  1. `G` from M14 with `m = X.mult`, `δ = d.δ`. On the annulus of `a`: `‖∂̄G‖ ≤ (K_G/δ_a)e^{αq(a)}`; `log(1/δ_a) ≤ m_a log(1/δ_a) ≤ d.C q a`, `q a ≤ K₁ q z`: `‖∂̄G z‖² ≤ K_G² e^{K₃ q z}`, `K₃ = 2K₁(d.C + α)`. Likewise `‖G z‖² ≤ e^{K₃ q z}`.
  2. `Φ` for `β = max β₀ (K + K₃ + 2C_a)`, which does not depend on `F`. On the annuli `‖∂̄G‖²e^{-Φ} ≤ K_G² e^{(K₃ + K - β)q} ≤ K_G²(1+|z|²)^{-2}`; elsewhere `∂̄G = 0`.
  3. `ψ = Φ + 2 log(1+|z|²)` on `Ω = Fᶜ` (open), `Λ z = 2/(1+|z|²)²`: `Δψ ≥ 8/(1+|z|²)² = 4Λ`. `∫_Ω ‖∂̄G‖²e^{-ψ}/Λ = ½∫‖∂̄G‖²e^{-Φ} ≤ ½K_G² ∫(1+|z|²)^{-2} =: J < ∞` (`integrable_rpow_neg_one_add_norm_sq`, dimension 2).
     `H` from M13 with `∫_Ω |G-H|²e^{-ψ} ≤ J`.
  4. At `a ∈ F`: in a small disc `B` around `a` (radius `< δ_a`, without other points of `F`), `G = P_a`, `ψ ≤ m_a log|z-a|² + c`, so `∫_{B∖{a}} |H-P_a|²/|z-a|^{2m_a} ≤ e^c J < ∞`: `H - P_a = (z-a)^{m_a} g_a`. (`m_a ≥ 1` as `a ∈ Λ`.)
     Define `f = H` off `F`, `f a = v a 0` on `F`. `f` is entire and `f - P_a = (z-a)^{m_a}g_a` near `a`: the derivatives of order `l < m_a` at `a` are those of `P_a`, that is `l! v a l`.
  5. Growth. `Φ ≤ Kβ q` off `F`, `2 log(1+|z|²) ≤ 2C_a q`; `e^{-K₄q} ≤ e^{-ψ}`, `K₄ = Kβ + 2C_a`. `‖G‖² e^{-K₅q} ≤ (1+|z|²)^{-2}` with `K₅ = K₃ + 2C_a`. With `K₆ = max K₄ K₅`:
     `∫|f|²e^{-K₆q} ≤ 2∫|G|²e^{-K₆q} + 2∫|G-H|²e^{-K₆q} ≤ J'` (`F` is null). On `D(z,1)`: `q ≤ K₁ q z`. By the mean value estimate `|f z|² ≤ π⁻¹e^{K₆K₁q z}J'`. `M` = the maximum of the constants; none depends on `F` or `v`.
* **isInterpolating_of_conditionI_of_conditionII**: `d` from `nonempty_localData`. `v` with `(∑‖v a l‖)e^{-αp(a)} ≤ C₀`: `∑ ≤ max(C₀,1) e^{αp} ≤ e^{α'q}`, `α' = α + log max(C₀,1)` (`q ≥ 1`, `q ≥ p`). `exists_interpolant_finset`, then `exists_interpolates_of_finset` with
  `B z = M e^{M q z}` (locally bounded, `q` continuous). `q ≤ 1 + p` gives `f ∈ A_p`.

## Implementation notes
* The steps of `exists_interpolant_finset` are the private lemmas `exists_smooth_step` (1), `exists_holomorphic_step` (2 and 3), `exists_zero_step` and `exists_entire_step` (4), `norm_le_step` (5); the theorem chooses the constants.
* The Taylor coefficients in step 4 are computed in `iteratedDeriv_sum_add_pow_mul`, with the characterization of the order of vanishing by the iterated derivatives.
* The powers of `1 + |z|²` are written as `((1+|z|²)²)⁻¹`, and `ψ = Φ + (ℓ + ℓ)` with `ℓ = log(1+|z|²)`, so that `Δψ` needs only `ContDiffAt.laplacian_add`.
