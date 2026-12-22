# M08 Necessity of (ii)
* **reflect**: `g*(z) = conj(g(conj z))` is entire (`DifferentiableAt.star_star`/`Complex.differentiableAt_conj…`; grep `conj_conj`, `starRingEnd` in Mathlib `Analysis/Complex/Conformal`/`Calculus/Deriv/Star`), `‖g*(z)‖ = ‖g(z̄)‖`, orders: `iteratedDeriv` of `g*` at `z` is the conjugate
  of `iteratedDeriv g` at `z̄` (or local factorizations). `weight_conj`.
* **exists_sum_log_le**. `A, B` of the family, `L, A', B'` of `exists_outer`. For `a ∈ Λ`, `Im a > 0`, put `G z = g z · exp(i M₁ z - B L z)`, `M₁ = B + B B'`. In the half-plane
  `‖(z-a)^k G z‖ ≤ exp(A + B|y| + Bω|z| - M₁ y - B(ω|z| - A' - B'y)) = exp(A + BA')`. `log‖G a‖ ≥ -(A+Bp(a)) - M₁ Im a - B(ω|a| + A' + B' Im a) ≥ -C q a`.
  Multiplication by a non-vanishing holomorphic function does not change orders. Apply `jensen_halfPlane` with `S`, `m = X.mult`.
* **conditionII**, by `conditionII_iff`. Split `F` into `Im > 0` and `Im < 0` (reflection), and discard the points off `Λ`. So let `F ⊆ Λ₊ = {ω|b| < Im b}` be finite non-empty, `x ∈ ℝ`.
  0. There is `η₀ ∈ (0,1]` with `Im b ≥ η₀` for all `b ∈ Λ₊`: `Im b > ω|b| ≥ 1` off a disc, and finitely many points inside. And `q b ≤ (2/η₀) Im b`, since `p b < 2 Im b`.
  1. Let `a ∈ F` be nearest to `x` (`Finset.exists_min_image`). For `b ∈ F`: `|a - b̄| ≤ |a-x| + |x-b̄| ≤ 2|x-b|`, so `Im b/|x-b|² ≤ 4 Im b/|a-b̄|²`.
  2. `b = a`: `4 m_a Im a/(2 Im a)² = m_a/Im a ≤ C q a/Im a ≤ C'` (`m_a ≤ C q a` from condition (i): Step 1 of M03, or `LocalData.mult_le`).
  3. `b ≠ a`, `ρ = |a-b|/|a-b̄| ∈ (0,1)`: `1-ρ² = 4 Im a Im b/|a-b̄|²` and `1-ρ² ≤ -2 log ρ`. So `4 Im b/|a-b̄|² ≤ (2/Im a) log(1/ρ)`, and by `exists_sum_log_le`
     `∑ ≤ (2/Im a)(C q a - k_a log(2 Im a)) ≤ (2/Im a)(C q a + m_a log⁺(1/η₀)) ≤ C'`.
* **proposition5**: family of order `0`; finite partial sums (`ENNReal.tsum_eq_iSup_sum`; points off `Λ` contribute 0), `‖a-b̄‖/‖a-b‖ = (‖a-b‖/‖a-b̄‖)⁻¹`. To replace `q a` by `p a`: `p a ≥ Im a > 0` and only finitely many `a ∈ Λ`
  have `p a < 1`, so `q a ≤ C_X p a` on `Λ ∩ ℍ`.
* **IsInterpolating.conditionII**: family of order 0 and `theorem4`.
