# Notebook: mistakes, clarifications, simplifications

Paper: X. Massaneda, J. Ortega-Cerdà, M. Ounaïes, *A geometric characterization of interpolation in Ê'(ℝ)*, Trans. Amer. Math. Soc. 358 (2006), 3459–3472 (MR2218984). Pages are those of the printed version.

Theorem 1 is true as stated, once "subadditive" is read as "subadditive up to a constant" (A2). Some steps of the printed proof are false as written; all of them can be repaired without changing the structure of the proof.

Notation: `Δ` is the usual Laplacian, so `Δ log|z| = 2πδ₀` and `Δ|Im z| = 2dx` (`dx` on the real line). `f ≲ g` means `f ≤ Cg`; `f ≃ g` means `f ≲ g ≲ f`. The rest is as in the paper.

## A. Mistakes

**A1. Convolution equations (p. 3459).** *Printed:* every solution of `μ⋆g = 0` is a limit of linear combinations of `e^{iλx}`, `λ` in the zero set of `μ̂`. *False* if `μ̂` has multiple zeros: for `μ = δ''` the equation is `g'' = 0`, the only zero is `0`, and `g(x) = x` is not a limit of constants. *Correction:* use the functions `x^k e^{iλx}`, `0 ≤ k < m_λ`.

**A2. Subadditivity (p. 3461).** *Printed:* `ω` is subadditive, and `ω(t) = log(1+t²)` is an example. *False:* for `s = t = 1`, `log 5 > 2 log 2`. So the weight of `Ê'(ℝ)` would not be covered by Theorem 1. *Correction:* ask only `ω(s+t) ≤ ω(s) + ω(t) + D`. For `log(1+t²)` this holds with `D = log 2` (the best constant is `log(4/3)`), and the proofs need no more. With this hypothesis `ω` may vanish near 0, so (a), p. 3460, must be read as `log(1+|z|²) ≤ Cp(z) + D`.

**A3. Properties (e) and (f) (pp. 3461–3462).** *False* near the origin, where `p` vanishes. For `ω(t) = √t` and `z = x → 0⁺`, the point `ζ = x + c√x/2` is in `D(z, c p(z))` and `p(ζ) ≃ x^{1/4}`, much bigger than `p(z) = x^{1/2}`; and `z = 0` is in `D(ζ, εp(ζ))` for small real `ζ`, with `p(0) = 0 < p(ζ)`. *Correction:* write `1+p` instead of `p`. The constant of (f) still tends to 1.

**A4. Lemma 3, range of `l` (p. 3463).** *Printed:* `0 ≤ l ≤ m_λ`. *Correct:* `0 ≤ l < m_{λ'}`. The printed statement is false: let `ω(t) = log(1+t²)`, `Λ = ℤ`, with all multiplicities 1 except `m_{2^j} = ⌊√j⌋+1`. This variety is interpolating by Theorem 1. For `λ = 2^j` the printed `f_λ` would vanish to order `m_λ+1` at all the other integers, and Jensen's formula in `D(λ,p(λ))` would give `m_λ p(λ) ≲ p(λ)`.

**A5. Proposition 5 implies (ii) (p. 3463).** (a) `|λ-λ̄'| ≤ 2|x-λ'|` gives the factor 4, not 2, in the next formula: for `Λ₊ = {i}` and `x = 0` the printed inequality is `1 ≤ 1/2`. (b) The term `λ' = λ`, equal to `m_λ/(4 Im λ)`, is not covered by Proposition 5. It is bounded because `m_λ log p(λ) ≤ N(λ,p(λ)) ≲ p(λ) ≤ 2 Im λ`, by Theorem 4. (c) The points in the lower half-plane need the same argument there.

**A6. Blaschke products (pp. 3463, 3469).** The product of the factors `((z-λ)/(z-λ̄))^{m_λ}` need not converge: for `λ_n = 2^n i`, which satisfies (i) and (ii), each factor tends to `-1`. *Correction:* add the usual unimodular factors. Only `|B|` is used.

**A7. Poisson transform of `ω` (p. 3464).** The factor `1/π` is missing. As printed, `u(x+iy) → πω(|x|)` when `y → 0`, and `|log|H(z)| - ω(|z|)| ≤ A + B|Im z|` is false.

**A8. Jensen's formula in the half-plane (p. 3464).** *Printed* as an equality. *False* for bounded functions, which may have a factor `e^{icz}` or another inner factor without zeros: for `X = {λ}` and `f_λ = 1` the two sides are `-M₁ Im λ - M₂u(λ)` and `-M₂u(λ)`. The printed formula also needs `1/π` in the Poisson kernel and `1/(2π)` in front of the Laplacian. *Correction:* `log|h_λ(λ)| ≤ ∫ P(λ,x) log|h_λ(x)| dx - ∑_{λ'≠λ} m_{λ'} G(λ,λ')`, which is all that is needed.

**A9. Lemma 7 (ii) (p. 3465).** *Printed:* `n(z,εp(z)) ≤ Cp(z)`. *False* near 0 if `0 ∈ Λ` and `ω(t) = √t`: the left side is at least 1 and `p(z) → 0`. *Correction:* `n(z,ε(1+p(z))) ≤ C(1+p(z))`. In the proof, `n(λ,p(λ)/2) - 1` must be `n(λ,p(λ)/2) - m_λ`, and the term `m_λ log p(λ)` of `N` has to be used. The printed inequality fails for one point with `p(λ) = 1` and `m_λ ≥ 2`.

**A10. Lemma 8, comparison with `p` (pp. 3465–3466).** *Printed:* `p̃ ≃ p`. The function built in the proof satisfies `p̃(0) > 0 = p(0)`. *Correction:* `p̃ ≃ 1+p`, which also gives `A_{p̃} = A_p`.
The printed statement holds near the origin for some `ω` with another function (`√|z|` for `ω(t) = √t`), but not for all. Let `ω` be concave, almost constant on intervals `[t_k, t_k^{1/2}]` with `t_k → 0`, and much smaller just below `t_k`. The mean of `p̃` on `|z| = r` is convex in `log r`, so it cannot be comparable to `ω(r)`.

**A11. Lemma 8, `p̃` is not subharmonic (p. 3466).** With `r = ∫ log|z-w| (dμ-dν)`, `Δp̃ = 2dν + 2π(dμ-dν) = 2π dμ - (2π-2)dν`, which is negative on the real line, whatever the normalization of `Δ`. *Correction:* `r = (1/π)∫ log|z-w| (dμ-dν)`; then `Δp̃ = 2dμ ≥ 0`.

**A12. Lemma 8, details of the proof (pp. 3465–3466).**
(a) `x₀` is used but not defined: take `x₀ = 0`. For `n ≤ 0` the length of `I_n` is `ω_n`, not `ω(x_n)`.
(b) `r(z) = 0` for `|Im z| ≥ 10ω(|z|)` is not true: if `ω(t) = log(1+t²)` and `x₁ = 100`, the point `z = 1000i` is inside the support of `μ₀`, while `10ω(1000) ≈ 138`. It holds for `|Im z| ≥ C(1+ω(|z|))`.
(c) In the last sentence `z` must belong to some `D(x_n,3ω_n)`, not `D(x_n,10ω_n)`, because the lower bound of `r_n` was proved there. This needs `ω(y)/ω(x) → 1` in (g) (see C2), and `x₁` big.
(d) `r` must be defined as the locally finite sum of the `r_n`.

**A13. The radii `δ_λ` (p. 3466).** *Printed:* `δ_λ = δe^{-Cp(λ)}`. Lemma 7 gives `δe^{-Cp(λ)/m_λ}`, and this is necessary: the estimate `m_λ log(1/δ_λ) ≲ p(λ)`, used on p. 3468, fails with the printed radii if `m_λ` is unbounded.

**A14. Supports (pp. 3467–3468).** The support of `𝒳(|z-λ|²/δ_λ²)` is the disc of radius `√2 δ_λ`, not contained in `D_λ`. The proof of Claim 9 uses `n(z,t) ≤ m_λ` for `t < 2δ_λ` and `|z-λ| ≤ 2δ_λ`, so it needs `|λ-λ'| ≥ 4δ_λ`; Lemma 7 gives `2δ_λ`. *Correction:* take for `δ_λ` half of the radii of Lemma 7. Besides, `δ` has to be so small that `2δ_λ ≤ εp(λ)`, so that `C_λ ⊂ D(λ,εp(λ))` in the estimate of `ψ_β - βp` (p. 3468).

**A15. The exponent `β'` (p. 3468).** *Printed:* `∫|u|²e^{-β'p} ≲ ∫|u|²e^{-ψ_β}(1+|z|²)^{-2}` for any `β' > β`. This needs `e^{-(β'-β)p} ≲ (1+|z|²)^{-2}`, false for `ω(t) = log(1+t²)`, `β'-β = 1/2` and `z` real. *Correction:* `β'` big enough.

**A16. Proof of Claim 9 (p. 3468).** The first inequality for `N(z,C(ε)p(z))` is false: since `n(z,0) = 0`, subtracting `m_λ` in the second integral loses the term `m_λ log(C(ε)p(z)/(2δ_λ))`. For one point with `|z-λ| = δ_λ` it says `log(C(ε)p(z)/δ_λ) ≤ log 2`. *Correction:* the first integral has to run up to `C(ε)p(z)`. It is `≲ p(λ)`, by A13 and (i).

**A17. Lemma 10 (pp. 3469–3470).** *Printed:* `Δφ = 4∑ m_λ Im λ/|x-λ|² dx`. The factor `1/2` of `log(1/|B|) = (1/2)∑ m_λψ_λ` was forgotten: the constant is 2. The Laplacian of `φ` is not "uniformly bounded"; it is a measure on `ℝ` with bounded density. In the next formula `dx` appears twice, and `Δ(N|Im z|) = 2N dx`.

**A18. Proof of Claim 11 (pp. 3470–3471).** The first inequality is false for the same reason as in A16. Besides, `|z-λ| = δ_λ` is a Euclidean condition: in the pseudohyperbolic distance `z` is at about `δ_λ/(2 Im λ)` from `λ`, so `n_ℍ(z,t) ≥ m_λ` long before `t = δ_λ`, and a pseudohyperbolic disc of radius `2δ_λ` has Euclidean radius about `4δ_λ Im λ` and may contain other points.
*Correction:* let `D_λ` be the pseudohyperbolic disc with centre `λ` and radius `δ_λ = δe^{-Cp(λ)/m_λ}`, with `δ` small and `C` big, so that `D_λ ⊂ D(λ,1)` and the other points of `Λ₊` are at pseudohyperbolic distance at least `3δ_λ` from `λ` (possible because `m_λ log p(λ) ≲ p(λ)`). Integrate the first term up to 1.

## B. Imprecisions and misprints

**B1. Weights (pp. 3459, 3461).** The weights are nonnegative, not positive (`p(0) = 0` for Beurling weights). Theorem A has to include the hypothesis that `p` is subharmonic.

**B2. Poisson kernel (p. 3462).** `P(λ,x)` lacks the factor `1/π`. This does not matter for (ii), but it does in Jensen's formula (A8).

**B3. `n(z,r)` (p. 3462).** It must count the points of the closed disc, so that `n(z,0) = m_z`. With open discs `n(λ,0) = 0` and `N(λ,r) = ∞` for `λ ∈ Λ`.

**B4. Remark 2 (p. 3462).** "Basically `n(λ,t) ≤ t`" is false for `t < 1`, and the constant is not 1. For the points `a + 2^n i`, `a` odd, the maximum of `(n(λ,t)-1)/t` for `t ≤ p(λ)` is about 2.2. Read `n(λ,t) - 1 ≲ t`.

**B5. Proof of Proposition 5 (p. 3464).** First one takes `M₂ ≥ M`, and then `M₁` big, depending on `M₂`. The lower bound of `|h_λ(λ)|` is `ce^{-Cp(λ)}`. The end of the proof uses that `p` is bounded below by a positive constant on `Λ ∩ ℍ`, and that `h_λ` vanishes with multiplicities.

**B6. Lemma 7 (i) (p. 3465).** `|λ-λ'| ≥ 2δ max[…]` is stronger than the disjointness of the discs, not equivalent to it ("i.e."). The proof needs `p(λ) ≥ 1` (true except for finitely many points) and `p(λ) ≲ 1+p(λ')` if `|λ-λ'| < 1`.

**B7. Normalizations of the Laplacian.** The paper uses four: `Δ log|z| = δ₀` (p. 3464), `Δ|Im z| = dx` (pp. 3466, 3470), `Δ|z|² = 1` (p. 3468), and the usual one (p. 3469). With the usual one, the lower bound of `Δv` on p. 3468 has the factor 4.

**B8. The constants `C(ε)`.** In (f), p. 3462, `C(ε) → 1`; in the case `Λ₀`, p. 3468, `C(ε)` must tend to 0, so that Lemma 7 can be applied in `D(z,C(ε)p(z))`.

**B9. Misprints.**
- p. 3463: "There exist `C`".
- pp. 3465, 3469, 3470: `X^±` and `Λ^+` are `X_±` and `Λ_+`.
- p. 3467, (4): `dm(z)` is missing.
- p. 3468: in the estimate of `ψ_β - βp` the letter `λ` is used both for the fixed point and for the index of the sum; `u^{(l)}(λ) = 0` for `λ ∈ Λ₀`, not `Λ`; `|z| ≤ |λ|+2δ_λ`, not `<`.
- p. 3469: `ε, k > 0` should be `ε, K > 0`; "the necessary conditions imply" that `X₊` satisfies the Blaschke condition should be "condition (ii), with `x = 0`, implies".
- p. 3470: `|g(0)|` should be `|g(λ)|`; the constants of Claim 11 do not depend on `λ`; Remark 6 has no part (b).
- p. 3471: "condition (ii) in Theorem 1 we obtain" should be "condition (i)"; `δ` has two meanings.
- [Ga81] is in the references, but it is not cited in the printed paper.

**B10. Hörmander's theorem and the mean of the logarithm (p. 3467).** The formula for the mean of `log|ζ|²` on a disc is obtained by integration in `r`, not "by parts". The theorem quoted from [Ho94] should be 4.2.6, not 4.2.1: with `a = 2`, `a∫|u|²(1+|z|²)^{-a}e^{-φ} ≤ ∫|f|²(1+|z|²)^{2-a}e^{-φ}` is the inequality of the paper, with the constant 2. (The number is taken from papers that quote the theorem; the authors should check it in the book.)

## C. Clarifications

**C1. Points with small `p(λ)`.** If `p(λ) = 0`, `N(λ,p(λ))` contains `log 0 = -∞` and (i) is void. For subadditive `ω` this only happens for `λ = 0`; with a constant `D`, `ω` may vanish on an interval, and it can happen for finitely many real `λ`. Only finitely many `λ ∈ Λ` have `p(λ) < 1`, so they never matter, but several proofs use `p(λ) ≥ 1`.

**C2. Property (g) (p. 3462).** The estimate `ω(x) = o(x/log x)` of Björck is not needed. From (d) and the monotonicity, `ω(x) = o(x)`; hence, if `|x-y| ≤ Cω(x)`, `|ω(x)-ω(y)| ≤ ω(Cω(x)) + D = o(ω(x))`. So `ω(y)/ω(x)` even tends to 1.

**C3. Regions `|Im z| ≤ Cω(|z|)` (p. 3460 and Remark 2).** Theorem 1 says directly that (i) characterizes interpolation if `Λ` is in `|Im z| ≤ ω(|z|)`; p. 3460 claims it for every `C`. This is true, and there are two ways to see it. First, in such a region (i) implies (ii): there are `O(r)` points at distance `≤ r` from `x` if `r ≥ 1+ω(|x|)`, and the sum in (ii) is `≲ 1 + ∫_1^∞ ω(t)t^{-2}dt`. Second, one may replace `ω` by `Cω`, because (i) for `ω` implies (i) for `Cω` in that region.

**C4. The assumption `Λ ∩ ℝ = ∅` (p. 3463)** is not needed: Proposition 5 only involves `Λ ∩ ℍ`, and the real zeros of `h_λ` do no harm.

**C5. The estimate `log t⁻¹ ≥ 1-t` (p. 3463)** is used with `t = |(λ-λ')/(λ-λ̄')|²`, for which `1-t = 4 Im λ Im λ'/|λ-λ̄'|²`. The nearest point of `Λ₊` to `x` exists if `Λ₊` is not empty.

**C6. The weight after Lemma 8 (pp. 3466–3468).** From here on `p` stands for `p̃`: it is subharmonic, `≃ 1+|Im z|+ω(|z|)`, and bounded below, so (e), (f) and Lemma 7 hold without the summand 1. The discs `D(λ,εp(λ))`, `λ ∈ Λ₀`, are in `|Im z| ≤ 2(1+ω(|z|))`; near the origin this is safer than `|Im z| ≤ 2ω(|z|)`, and Lemma 8 holds in this region.

**C7. The estimate of `log|H|` (p. 3464)**, quoted from Björck, is elementary: `|ω(|t|)-ω(|x|)| ≤ ω(|t-x|) + D`, so the difference is at most `D` plus the Poisson transform of `ω` at `iy`, which is `≤ A + By` by (d).

## D. Simplifications

**D1. Sufficiency with one weight.** The decomposition `X₀ ∪ X₊ ∪ X₋`, the Weierstrass and Blaschke products, the multiplier lemma [OrSe99], Theorem A [BrLi95] and the gluing theorem [Ou03] are not needed. One application of Hörmander's theorem to the whole variety is enough, with a weight that is the sum of a regularization of `p`, a multiple of `√(1+y²)`, and one logarithmic potential for each point.
For `|Im λ| ≤ ω(|λ|)` the potential is supported in a disc, as in the paper. For the other points it is a smooth version of the Green function, `log|z-λ|² - log((x-Re λ)² + (√(1+y²)+|Im λ|)² - 1)`, defined in the whole plane. Condition (ii) says that the sum of the negative parts of their Laplacians is bounded by a multiple of `Δ√(1+y²) = (1+y²)^{-3/2}`. This is done for finite subsets of `Λ`, with uniform constants, and then one uses normal families. Details are in `blueprint/README.md`, section 2.

**D2. Lemma 8 without partition or convolution.** `P(x+iy) = R(x)θ(y/R(x))`, where `R ≃ 1+ω(|x|)` is `C²` with `RR'' ≥ -2`, and `θ(u) = (3+6u²-u⁴)/8` for `|u| ≤ 1`, `θ(u) = |u|` for `|u| ≥ 1`.

**D3. Theorem 4** needs only the functions `g_λ` of Lemma 3.

**D4. Theorem A for Beurling weights** is a corollary of Theorem 1: conditions (i) and (ii) do not change if the multiplicities `m_λ` are replaced by `m_λ+1`, and one interpolates the value 1 for the derivative of order `m_λ` and 0 for the others.

**D5. Jensen's formula**, in the disc and in the half-plane, is replaced by the Schwarz lemma with several zeros.

## E. Not formalized

- The Paley–Wiener–Schwartz theorem: `Ê'(ℝ)` is defined by its growth condition, as on p. 3459. The statements on convolution equations and exponentials (p. 3459).
- The (LF) topology of `A_p` (p. 3460). The open mapping theorem is replaced by Baire's theorem and normal families.
- Results that are only quoted: [BrLi95, Corollary 4.8], [EhMa74] and [Sq83] on slowly decreasing functions, Leont'ev's theorem, and `ω(x) = o(x/log x)`.
- Theorem A for general subharmonic weights [BrLi95]. It is proved for Beurling weights (D4).
- The gluing theorem of [Ou03], the multiplier lemma of [OrSe99], Lemma 10 and (5): steps of the paper's proof that the new route avoids (D1).
- The auxiliary function `r` and its properties (i)–(iii) in the proof of Lemma 8 (replaced by D2).
- The analogue of Proposition 5 for the half-planes `{Im z > a}` (p. 3463). The lower half-plane follows by reflection.
- Infinite Blaschke products: Remark 6 and Claim 11 are stated for the products over finite subsets, with a constant that does not depend on the subset.
