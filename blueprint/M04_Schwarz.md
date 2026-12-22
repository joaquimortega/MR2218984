# M04 Schwarz
* **exists_eq_sub_pow_mul**. Induction on `k` with `dslope`: if `F` is entire and `F a = 0`, then `F z = (z-a) · dslope F a z`, `dslope F a` is entire (`Differentiable.dslope` / `differentiableOn_dslope`).
  Alternatively `g z = (z-a)^{-k} f z` off `a` with the Taylor series; or `AnalyticAt.analyticOrderAt` API: `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero` gives `k ≤ order`, `natCast_le_analyticOrderAt` a local factor `g₀`;
  glue: `g = f/(z-a)^k` off `a`, `g₀ a` at `a`; entire by `Complex.differentiableOn_update_limUnder…` or `DifferentiableAt` near `a` from `g₀`. Tau Ceti: grep `iteratedDeriv_dslope`, `ZeroMultiplicity`, `PrescribedZeros`.
  Value at `a`: the `k`-th Taylor coefficient of `(z-a)^k g` (`iteratedDeriv` of a product with `(z-a)^k`; or via `HasFPowerSeriesAt` and `coeff_order`). Orders at `b ≠ a`: `analyticOrderAt_mul`, the order of `(z-a)^k` at `b` is 0.
* **norm_apply_zero_le_mul_prod**. First `‖g z‖ ≤ M` on the disc: for `|z| < r < 1`, the maximum principle on `|z| ≤ r` gives `‖g‖ ≤ M r^{-k}`; `r → 1`. (`Complex.norm_le_of_forall_mem_frontier_norm_le`.) Then
  induction on the total multiplicity (`Finset.induction` on `S`, inner induction on `m a`), with the one-zero step:
  *if `g` is holomorphic in the disc, `‖g‖ ≤ M`, `g a = 0`, `0 < |a| < 1`, then `g = b_a h` with `b_a z = (z-a)/(1-ā z)`, `h` holomorphic, `‖h‖ ≤ M`*, `|b_a(0)| = |a|`, and the orders of `h` and `g` agree off `a`, while at `a` it drops by one.
  The step: `h = dslope g a · (1-ā z)`; `|b_a| → 1` at the circle, so `‖h‖ ≤ M/min_{|z|=r}|b_a|` on `|z| ≤ r`, `r → 1`. The companion MR2036925 (`InterpolationConstant/HalfPlane.lean`, `Duality.lean`) and
  MR1682065 (`Products/Blaschke.lean`) have this division for finite Blaschke products: copy with provenance. `M ≥ 0` follows from the hypothesis.
* **jensen_disc**: `G w = ρ^k g(c + ρw)`; `w^k G(w) = (z-c)^k g z`; zeros `(a-c)/ρ`, orders preserved by the affine map (`analyticOrderAt_comp_of_deriv_ne_zero` or a local factorization).
  So `ρ^k ‖g c‖ ≤ e^M ∏ (‖a-c‖/ρ)^{m a}`; take logarithms (`g c ≠ 0`, `a ≠ c`).
* **jensen_halfPlane**: Cayley map `φ w = (c - c̄ w)/(1-w)`, disc → half-plane, `φ 0 = c`, inverse `z ↦ (z-c)/(z-c̄)`; `φ w - c = 2iη w/(1-w)`, `η = Im c`.
  `G w = (2iη/(1-w))^k g(φ w)`: `w^k G w = (z-c)^k g z`, `‖G 0‖ = (2η)^k ‖g c‖`, zeros `(a-c)/(a-c̄)` with `|a-c̄| = |c-ā|`. Conclude as before.
