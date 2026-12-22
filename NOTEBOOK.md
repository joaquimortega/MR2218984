# Notebook: mistakes, clarifications, simplifications

Paper: X. Massaneda, J. Ortega-Cerdà, M. Ounaïes, *A geometric characterization of interpolation in Ê'(ℝ)*, Trans. AMS 358 (2006), 3459–3472 (MR2218984). Page numbers refer to the printed version.
None of the points below affects the truth of Theorem 1. (First version, before the independent audit.)

## A. Mistakes and imprecisions
1. **p. 3461, subadditivity.** `ω(t) = log(1+t²)`, the weight of `Ê'(ℝ)`, is not subadditive (`s = t = 1`: `log 5 > 2 log 2`). It is subadditive up to the constant `log 2`, and that is all the proofs use. The formalization asks only `ω(s+t) ≤ ω(s)+ω(t)+D`.
2. **Properties (e), (f)** fail near the origin, where `p` vanishes (e.g. `ω(t) = √t`). They hold with `1 + p`.
3. **Condition (i) when `p(λ) = 0`** (only possible if `λ = 0`): `N(0,0)` contains `log 0`; read as `0`. Only finitely many `λ` have `p(λ) < 1`. (With subadditivity up to a constant, `ω` may vanish on an interval, and then `p(λ) = 0` is possible for finitely many real `λ`.)
4. **p. 3462, `n(z,r)`** must count the points of the closed disc, or `n(z,0) = m_z` has to be a convention.
5. **Lemma 3**: the range of `l` must be `0 ≤ l < m_{λ'}`.
6. **p. 3464, Poisson transform**: the factor `1/π` is missing; without it `|log|H(z)| - ω(|z|)| ≤ A + B|Im z|` is false.
7. **Proposition 5 ⇒ (ii)**: `|λ - λ̄'| ≤ 2|x - λ'|` gives a factor `4`, not `2`; and the term `λ' = λ`, equal to `m_λ/(4 Im λ)`, is not covered by Proposition 5: it is bounded by (i).
8. **Lemma 7 (ii)** fails near `0` if `0 ∈ Λ`; it needs `C(1+p(z))`. In its proof (p. 3465) the integrand must be `n(λ, p(λ)/2) - m_λ`, not `n(λ, p(λ)/2) - 1`, and `m_λ ≲ p(λ)` is needed: it comes from the term `m_λ log p(λ)` of `N`.
9. **Lemma 8**: `p̃ ≃ p` is impossible near `0` (`p(0) = 0`, `p̃ > 0`); it holds with `1 + p`. The normalizations of the Laplacian in its proof are not consistent.
10. **p. 3466, `δ_λ`** should be `δ e^{-C p(λ)/m_λ}`; with `δ e^{-C p(λ)}` the estimate `m_λ log(1/δ_λ) ≲ p(λ)` fails.
11. **Lemma 10**: the constant in `Δφ` is `2`, not `4`.

## B. Clarifications
1. `Λ ∩ ℝ = ∅` is not needed in Proposition 5.
2. For varieties in a region `|Im z| ≤ C ω(|z|)`, that (i) alone characterizes interpolation needs that (i) for `ω` implies (i) for `C ω`; this uses that `p` is comparable to `ω(|λ|)` in the whole disc `D(λ, C p(λ))`.

## C. Simplifications
1. **Sufficiency with one weight.** No decomposition `X₀ ∪ X₊ ∪ X₋`, Weierstrass product, Blaschke product, multiplier lemma [OrSe99], Theorem A [BrLi95] or gluing theorem [Ou03]: see `blueprint/README.md`, §2.
2. **Lemma 8 without partition or convolution**: `P(x+iy) = R(x) θ(y/R(x))`.
3. **Theorem 4** needs only the functions `g_λ`.
4. **Theorem A for Beurling weights** is a corollary of Theorem 1 (apply it to the multiplicities `m_λ + 1`).
5. Jensen's formula is replaced by the Schwarz lemma with several zeros.
