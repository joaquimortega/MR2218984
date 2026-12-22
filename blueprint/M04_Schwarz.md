# M04 Schwarz
* **exists_eq_sub_pow_mul**: proved in the scaffold (by referee rv1), with Tau Ceti's `AnalyticOnNhd.exists_eq_prod_pow_smul`.
* **norm_apply_zero_le_mul_prod**, without induction: `AnalyticOnNhd.exists_eq_prod_pow_smul` (`TauCeti/Analysis/Analytic/ExtractZeros.lean`) with `U = ball 0 1`, `s = S`: `g z = ∏ (z-a)^{m a} · h z`. Put `H z = h z ∏ (1 - ā z)^{m a}`,
  `b z = |z|^k ∏ (|z-a|/|1-ā z|)^{m a}`. Then `b z · ‖H z‖ = ‖z^k g z‖ ≤ M` in the disc, `b` is continuous on the closed disc and `b = 1` on the circle.
  Given `θ < 1` there is `r < 1` with `b ≥ θ` on `|z| = r` (compactness of the closed disc: uniform continuity), so `‖H 0‖ ≤ M/θ` (`Complex.norm_le_of_forall_mem_frontier_norm_le` on `ball 0 r`); `θ → 1`: `‖H 0‖ ≤ M`.
  Finally `‖g 0‖ = ∏ ‖a‖^{m a} ‖H 0‖`. This also covers `g ≡ 0` (order `⊤`) and `m a = 0`. The reduction to `‖H 0‖ ≤ M` in Lean (checked):
```lean
  obtain ⟨h, hh, hgh⟩ := (hg.analyticOnNhd isOpen_ball).exists_eq_prod_pow_smul S m hm
  simp only [smul_eq_mul] at hgh
  -- `H = h ∏ (1 - ā z)^m`
  set H : ℂ → ℂ := fun z ↦ h z * ∏ a ∈ S, (1 - (starRingEnd ℂ) a * z) ^ m a with hH
  have hHd : DifferentiableOn ℂ H (ball 0 1) := by
    refine hh.differentiableOn.mul ?_
    fun_prop
  -- the function `B r = r^k ∏ |b_a|^m` on circles
  have key : ‖H 0‖ ≤ M := by
    -- continuity of `z ↦ ‖z‖^k ∏ (‖z-a‖/‖1-ā z‖)^m`, value 1 on the circle
    let b : ℂ → ℝ := fun z ↦ ‖z‖ ^ k * ∏ a ∈ S, (‖z - a‖ / ‖1 - (starRingEnd ℂ) a * z‖) ^ m a
    have hb1 : ∀ z ∈ sphere (0:ℂ) 1, b z = 1 := by
      sorry
    sorry
  have h0 : g 0 = (∏ a ∈ S, (0 - a) ^ m a) * H 0 := by simp [hgh 0, hH]
  rw [h0, norm_mul, norm_prod, mul_comm]
  simp only [zero_sub, norm_pow, norm_neg]
  exact mul_le_mul_of_nonneg_right key (by positivity)
```
* **jensen_disc**: `G w = ρ^k g(c + ρw)`; `w^k G(w) = (z-c)^k g z`; zeros `(a-c)/ρ`, orders preserved by the affine map (`analyticOrderAt_comp_of_deriv_ne_zero` or a local factorization).
  So `ρ^k ‖g c‖ ≤ e^M ∏ (‖a-c‖/ρ)^{m a}`; take logarithms (`g c ≠ 0`, `a ≠ c`).
* **jensen_halfPlane**: Cayley map `φ w = (c - c̄ w)/(1-w)`, disc → half-plane, `φ 0 = c`, inverse `z ↦ (z-c)/(z-c̄)`; `φ w - c = 2iη w/(1-w)`, `η = Im c`.
  `G w = (2iη/(1-w))^k g(φ w)`: `w^k G w = (z-c)^k g z`, `‖G 0‖ = (2η)^k ‖g c‖`, zeros `(a-c)/(a-c̄)` with `|a-c̄| = |c-ā|`. Conclude as before.
