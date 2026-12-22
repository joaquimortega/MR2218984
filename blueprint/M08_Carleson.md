# M08 Necessity of (ii)
* **reflect**: `g*(z) = conj(g(conj z))` is entire (`differentiableAt_conj_conj_iff`, Mathlib `Analysis/Calculus/Deriv/Star`), `‖g*(z)‖ = ‖g(z̄)‖`, `weight_conj`. Orders: copy `TauCeti.iteratedDeriv_conj_conj` (`Analysis/Calculus/IteratedDeriv/Star.lean`, 10 lines, that module has no olean)
  with a provenance line, and `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero` twice.
* **exists_sum_log_le**. `A, B` of the family, `L, A', B'` of `exists_outer`. For `a ∈ Λ`, `Im a > 0`, put `G z = g z · exp(i M₁ z - B L z)`, `M₁ = B + B B'`. In the half-plane
  `‖(z-a)^k G z‖ ≤ exp(A + B|y| + Bω|z| - M₁ y - B(ω|z| - A' - B'y)) = exp(A + BA')`. `log‖G a‖ ≥ -(A+Bp(a)) - M₁ Im a - B(ω|a| + A' + B' Im a) ≥ -C q a`.
  Multiplication by a non-vanishing holomorphic function does not change orders. Apply `jensen_halfPlane` with `S`, `m = X.mult`.
* **conditionII**, by `conditionII_iff`. Private lemma `aux`: *if `HasPeakFamily ω X k`, `k ≤ X.mult` and `∀ a ∈ X.support, X.mult a ≤ C₁ q a`, there is `C > 0` such that `∑_{b∈F} m_b Im b/‖x-b‖² ≤ C` for all `x` and all
  finite `F ⊆ {b ∈ X.support | ω‖b‖ < Im b}`.* Steps 0–3 prove `aux` (if `F = ∅` the sum is 0). Then: `C₁` from `ConditionI.exists_mult_le`; apply `aux` to `X, k` and to `X.reflect, k ∘ conj` (`HasPeakFamily.reflect`; `X.reflect.mult a = X.mult (conj a)` and
  `bigWeight_conj` give its two other hypotheses with the same `C₁`; condition (i) of the reflection is not needed). For a general `F` drop the points with `X.mult = 0`, split according to the sign of `Im` (`Im b ≠ 0` as `ω ≥ 0`), and map the part `Im < 0` by `conj`:
  `‖x - conj b‖ = ‖x - b‖`, `ω‖conj b‖ = ω‖b‖`. The constant is the sum of the two.
  0. `η₀` from `IsBeurlingWeight.exists_le_abs_im`: `Im b ≥ η₀` and `q b ≤ (2/η₀) Im b`.
  1. Let `a ∈ F` be nearest to `x` (`Finset.exists_min_image`). For `b ∈ F`: `|a - b̄| ≤ |a-x| + |x-b̄| ≤ 2|x-b|`, so `Im b/|x-b|² ≤ 4 Im b/|a-b̄|²`.
  2. `b = a`: `4 m_a Im a/(2 Im a)² = m_a/Im a ≤ C q a/Im a ≤ C'` (`m_a ≤ C₁ q a`).
  3. `b ≠ a`, `ρ = |a-b|/|a-b̄| ∈ (0,1)`: `1-ρ² = 4 Im a Im b/|a-b̄|²` and `1-ρ² ≤ -2 log ρ`. So `4 Im b/|a-b̄|² ≤ (2/Im a) log(1/ρ)`, and by `exists_sum_log_le`
     `∑ ≤ (2/Im a)(C q a - k_a log(2 Im a)) ≤ (2/Im a)(C q a + m_a log⁺(1/η₀)) ≤ C'`.
* **proposition5**: family of order `0`; finite partial sums (`tsum_eq_iSup_sum`; points off `Λ` contribute 0), `‖a-b̄‖/‖a-b‖ = (‖a-b‖/‖a-b̄‖)⁻¹`. To replace `q a` by `p a`: `p a ≥ Im a > 0` and only finitely many `a ∈ Λ`
  have `p a < 1`, so `q a ≤ C_X p a` on `Λ ∩ ℍ`.
* **IsInterpolating.conditionII**: family of order 0 and `theorem4`.
