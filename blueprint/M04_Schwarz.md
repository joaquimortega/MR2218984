# M04 Schwarz
* **norm_sub_conj_sq**, **norm_sub_conj_comm**, **norm_ofReal_sub_conj**, **sub_conj_ne_zero**: `|z-b̄|² = |z-b|² + 4 Im z Im b`, `|z-b̄| = |b-z̄|`, `|x-b̄| = |x-b|` for real `x`, and `z ≠ b̄` for `z, b` in the
  upper half-plane. Used here and in M08.
* **exists_eq_sub_pow_mul**: Tau Ceti's `AnalyticOnNhd.exists_eq_prod_pow_smul` for the set `{a}` gives `f z = (z-a)^k g z`; the value `g a` is `TauCeti.iteratedDeriv_pow_sub_smul_self`; off `a` the order of
  `(z-a)^k` is `0`.
* **norm_apply_zero_le_mul_prod**, without induction: `AnalyticOnNhd.exists_eq_prod_pow_smul` (`TauCeti/Analysis/Analytic/ExtractZeros.lean`) with `U = ball 0 1`, `s = S`: `g z = ∏ (z-a)^{m a} · h z`. Put
  `H z = h z ∏ (1 - ā z)^{m a}`, `b z = |z|^k ∏ |B_a z|^{m a}`, where `B_a z = (z-a)/(1-ā z)` is Tau Ceti's `TauCeti.blaschkeFactor`: it is analytic on the closed disc and has modulus `1` on the circle.
  Then `b z · ‖H z‖ = ‖z^k g z‖ ≤ M` in the disc, `b` is continuous on the closed disc and `b = 1` on the circle.
  Given `θ < 1` there is `r < 1` with `b ≥ θ` on `|z| = r` (uniform continuity on the closed disc), so `‖H 0‖ ≤ M/θ` (`Complex.norm_le_of_forall_mem_frontier_norm_le` on `ball 0 r`); `θ → 1`: `‖H 0‖ ≤ M`
  (private lemma `norm_apply_zero_le_of_mul_le`). Finally `‖g 0‖ = ∏ ‖a‖^{m a} ‖H 0‖`. This also covers `g ≡ 0` (order `⊤`) and `m a = 0`.
* **jensen_of_conformal** (private), the common part of the two Jensen inequalities. Let `φ w = c + w h(w)` map the unit disc into the open set `U`, `h ≠ 0`, and let `ψ : U → 𝔻` be holomorphic with `φ ∘ ψ = id`.
  Put `G w = h(w)^k g(φ w)`: `w^k G w = (z-c)^k g z` for `z = φ w`, and `‖G 0‖ = |h 0|^k ‖g c‖`. The order of `G` at `ψ a` is the order of `g` at `a`: `φ'(ψ a) ≠ 0` by the chain rule for `φ ∘ ψ = id`
  (`analyticOrderAt_comp_of_deriv_ne_zero`). The Schwarz lemma for `G` and the points `ψ a`, `a ∈ S`, and logarithms (`log_add_sum_le`; `g c ≠ 0`, `a ≠ c`) give
  `log|g c| + k log|h 0| + ∑ m_a log|ψ a|⁻¹ ≤ M`.
* **jensen_disc**: `U = D(c,ρ)`, `h = ρ`, `ψ a = (a-c)/ρ`.
* **jensen_halfPlane**: `U = ℍ`, `h w = (c-c̄)/(1-w)`, `ψ a = (a-c)/(a-c̄)`, `|h 0| = 2 Im c`, `|a-c̄| = |c-ā|`. `φ` maps the disc into `ℍ` (`im_cayley_pos`): `φ w = Re c + (Im c) i(1+w)/(1-w)`, and Tau Ceti has the
  Cayley map (`TauCeti.bijOn_I_mul_one_add_div_one_sub_ball`). `|ψ a| < 1` by `norm_sub_conj_sq`.

## Implementation notes
Jensen's formula itself (Mathlib, Tau Ceti `JensenFormula`) is not used: it needs the function on the closed disc, and it is not available in the half-plane.
