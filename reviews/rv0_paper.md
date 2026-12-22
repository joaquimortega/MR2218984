# rv0 — audit of the paper MR2218984 and faithfulness of the scaffold

Referee rv0. Paper read page by page in `literature/2006TAMS.pdf` (pages rendered as images); `apzcor.tex` compiled in a scratch folder and compared with the PDF token by token.
No Lean build was run. Computations are by hand unless marked (num), which were checked numerically.
Conventions: `q = max(1,p)`; `Δ` is the usual Laplacian `∂_x² + ∂_y²`, so `Δ log|z| = 2π δ₀` and `Δ|Im z| = 2 dx`.

**Verdict.** No error found affects Theorem 1. Some steps are false as printed, all repairable. New, not in NOTEBOOK: P1, P5, P8, P10, P12, P14, P15, P16b, P16c, P18, P19 (a: strengthened; c–f), P21–P27, P29–P32, and parts of P13, P17, P28.
Of the NOTEBOOK items one is wrong in part (A9, "impossible"), two have a wrong page (A1, A4); the others are confirmed. Lean: no blocker, no major; 9 minor.

---

## 1. The paper, in order

### Introduction and preliminaries

**P1 (erratum), p. 3459**, "Any solution g … is the limit of linear combinations of `{e^{iλx}}_{λ∈Λ}` where Λ is the zero set of `μ̂`." False if `μ̂` has multiple zeros: for `μ = δ''` the equation is `g'' = 0`, `Λ = {0}`, and `g(x) = x` is not a limit of constants.
Correction: "linear combinations of `x^k e^{iλx}`, `λ ∈ Λ`, `0 ≤ k < m_λ`, where `Λ` is the zero set of `μ̂` and `m_λ` the multiplicities" (or "if the zeros of `μ̂` are simple").

**P2 (clarification), p. 3459 and p. 3460**, "positive measurable weights", `p : ℂ → ℝ₊`: Beurling weights have `p(0) = 0`; read "nonnegative".

**P3 (erratum), p. 3461**, "ω(t) is a subadditive increasing continuous function … Canonical examples … `ω(t) = log(1+t²)`". `log(1+t²)` is not subadditive: `s = t = 1` gives `log 5 = 1.609 > 2 log 2 = 1.386`. So Theorem 1 as printed does not cover the weight (1) of the title.
It is subadditive up to a constant: `1+(s+t)² ≤ (4/3)(1+s²)(1+t²)` (num; sharp at `s = t = 1/√2`; the constant 2 is immediate). Correction: "`ω(s+t) ≤ ω(s)+ω(t)+D` for some constant `D ≥ 0`".
Alternative: keep subadditivity and use `ω(t) = 2 log(1+t)`, which gives the same algebra. With the additive constant the proofs of (g), Theorem 4, Prop. 5, Lemmas 7 and 8 still work.

**P4 (erratum), p. 3461 (e), p. 3462 (f).** Both fail near the origin for some `ω`. For `ω(t) = √t`, `z = x → 0⁺`: `ζ = x + c√x/2 ∈ D(z, c p(z))` has `p(ζ) ≃ x^{1/4} ≫ x^{1/2} = p(z)`; and `z = 0 ∈ D(ζ, ε p(ζ))` for small real `ζ`, with `p(0) = 0 < p(ζ)`.
Correction: replace `p` by `1 + p` in (e) and (f), including the radii if wanted. The claim `C(ε) → 1` survives with `1 + p`, for all `ζ`, also with the additive constant `D` (uniform continuity of `p` on compact sets, and `ω(εs)/s → 0` uniformly for `s ≥ 1`).

**P5 (clarification), p. 3462, proof of (g).** The appeal to `ω(x) = o(x/log x)` [Bj66, 1.2.8] is not needed. `ω(t) = o(t)` (immediate from (d) and monotonicity) is enough: for `|x-y| ≤ Cω(x)`, `|ω(x)-ω(y)| ≤ ω(Cω(x)) + D = o(ω(x))`. This gives more than printed: `ω(y)/ω(x) → 1`, which is used in P17.

**P6 (clarification), p. 3462, `n(z,r) = Σ_{λ∈D(z,r)} m_λ`.** If `D(z,r)` is open, `D(z,0) = ∅`, `n(z,0) = 0` and `N(λ,r) = ∞` for `λ ∈ Λ`. Say that `D(z,r)` is the closed disc, so `n(z,0) = m_z` (`0` off `Λ`).

**P7 (clarification), p. 3462, condition (i) when `p(λ) = 0`** (only for `λ = 0`): `N(0,0)` contains `log 0 = -∞`; the condition is then empty. Only finitely many `λ` have `p(λ) < 1`, so they never matter, but the proofs on pp. 3465 and 3471 use `p(λ) ≥ 1` without saying it (P13, P31).

**P8 (misprint), p. 3462, "`P(λ,x) = |Im λ|/|x-λ|²`".** The Poisson kernel is `(1/π)|Im λ|/|x-λ|²`. Harmless for (ii), but the same `P` appears in Jensen's formula on p. 3464, where the factor is needed. Correction: insert `1/π` here (condition (ii) is not changed), or write "is, up to the factor `1/π`,".

**P9 (clarification), p. 3460 and Remark 2, p. 3462.** Theorem 1 gives the characterization by (i) alone in `|Im z| ≤ ω(|z|)`, but p. 3460 claims it in `|Im z| ≤ C log(1+|z|²)` for every `C`. For `C > 1` one needs an argument. Shortest: (i) ⇒ (ii) in the region `|Im z| ≤ Cω(|z|)`.
By Lemma 7 (ii) and a covering by discs `D(z,εp(z))`, `n(x,r) ≲ r` there for `r ≥ ω(x) ≥ 1`, and `|Im λ| ≲ ω(x) + ω(r)` if `|x-λ| ≤ r`; summing over `r = 2^k ω(x)`, the sum in (ii) is `≲ 1 + ∫_1^∞ ω(t)/t² dt < ∞`. (The route of NOTEBOOK B2, replacing `ω` by `Cω`, is also correct.)

**P10 (clarification), Remark 2, p. 3462, "basically `n(λ,t) ≤ t` for `t ≤ p(λ)`".** False for `t < 1` (`n(λ,0) = 1`), and the constant is not 1: with the points `a + 2^n i`, `a` odd, `|a| < 2^n`, `n ≥ 1`, the maximum of `(n(λ,t)-1)/t` for `t ≤ p(λ)` is about 2.2 (num). Correction: "`n(λ,t) - 1 ≲ t`".

### Necessity

**P11 (erratum), Lemma 3, p. 3463, "`∀ λ,λ' ∈ Λ, 0 ≤ l ≤ m_λ`".** Must be `0 ≤ l < m_{λ'}`. The printed range is false, not only unjustified. Take `ω = log(1+t²)`, `Λ = ℤ`, all multiplicities 1 except `m_{2^j} = ⌊√j⌋+1`: (i) holds and (ii) is void, so `X` is interpolating.
The printed `f_{2^j}` would vanish to order `m_{2^j}+1` at every other integer, and Jensen's formula in `D(λ,p(λ))` gives `m_λ p(λ) ≲ p(λ)` with `m_λ → ∞`.

**P12 (misprint), Prop. 5, p. 3463**, "There exist C > 0" → "There exists C > 0".

**P13 (erratum), Prop. 5 ⇒ (ii), p. 3463.** (a) `|λ-λ̄'| ≤ 2|x-λ'|` gives the factor **4**, not 2, in the next display: for `Λ₊ = {i}`, `x = 0` the printed inequality reads `1 ≤ 1/2`. (b) The right-hand sum contains `λ' = λ`, equal to `m_λ/(4 Im λ)`, not covered by Prop. 5.
Add: "the term `λ' = λ` is bounded because `m_λ log p(λ) ≤ N(λ,p(λ)) ≲ p(λ) ≤ 2 Im λ` by Theorem 4" (finitely many `λ` have `p(λ) < e`). (c) `log t⁻¹ ≥ 1-t` is used with `t = |(λ-λ')/(λ-λ̄')|²`, for which `1 - t = 4 Im λ Im λ'/|λ-λ̄'|²`; say so.
(d) Assume `Λ₊ ≠ ∅` for the nearest point. (e) (ii) also needs the lower half-plane; say "and similarly for `Λ₋`".

**P14 (erratum), Remark 6, p. 3463, and p. 3469: the Blaschke product.** `∏((z-λ)/(z-λ̄))^{m_λ}` need not converge without convergence factors: for `λ_n = 2^n i` (which satisfies (i) and (ii)) each factor tends to `-1`.
Correction: "`B(z) = ∏ (ε_λ (z-λ)/(z-λ̄))^{m_λ}` with suitable `|ε_λ| = 1`" (as in [Ga81]). Only `|B|` is used.

**P15 (misprint), p. 3463/3470.** p. 3470 quotes "Remark 6(b)"; Remark 6 has no parts. Print "Remark 6". (The formula for `∫ n_ℍ/t` is correct for `z ∉ Λ`; if `z ∈ Λ` both sides are `+∞`. The centre and radius of the disc are correct.)

**P16 (clarification), p. 3463, "Assume Λ ∩ ℝ = ∅; otherwise move the horizontal line".** Not needed: Prop. 5 only involves `Λ ∩ ℍ`, and real zeros of `h_λ` do not harm the inequality in Jensen's formula. Delete the sentence.

**P16a (erratum), p. 3464, `u(z) = P[ω](z) = ∫ yω(|t|)/((x-t)²+y²) dt`.** The factor `1/π` is missing. As printed `u → πω(|x|)` as `y → 0`, so `|log|H(z)| - ω(|Re z|)| ≤ A + B|Im z|` is false.

**P16b (erratum), p. 3464, "Jensen's formula in the half-plane".** The equality `log|h_λ(λ)| = ∫P log|h_λ| - ∫GΔ log|h_λ|` is false for three reasons: `P` needs `1/π` (P8); `Δ` needs `1/2π`; and for bounded `h` there is only "`≤`", because of the factor `e^{icz}` and the singular inner factor.
Example: `X = {λ}`, `f_λ ≡ 1`: left side `-M₁ Im λ - M₂u(λ)`, right side `-M₂u(λ)`. Correction: "`log|h_λ(λ)| ≤ ∫P(λ,x) log|h_λ(x)|dx - Σ_{λ'≠λ} m_{λ'} G(λ,λ')`". The conclusion only needs `≤`.

**P16c (clarification), p. 3464.** Order of the choice: first `M₂ ≥ M`, then `M₁ ≥ M + BM₂` ("M₁ and M₂ big enough" is not enough). `|h_λ(λ)| ≥ e^{-Cp(λ)}` should be `≥ c e^{-Cp(λ)}`. "with pole in λ" → "at λ".
"`h_λ` vanishes on `Λ∖{λ}`" → "with multiplicities". The final `≲ p(λ)` uses that `p(λ)` is bounded below on `Λ ∩ ℍ`.

### Sufficiency, case Λ₀

**P17 (erratum), Lemma 7, p. 3465.**
(i) "pairwise disjoint, i.e. `|λ-λ'| ≥ 2δ max[…]`": the second statement is stronger than the first; write "and moreover". In the proof, `N(λ,p(λ)) ≥ ∫_{|λ-λ'|}^1` needs `p(λ) ≥ 1` (finitely many exceptions, absorbed in `δ`).
"Reversing the roles" gives `|λ-λ'| ≥ e^{-Cp(λ')/m_λ}`, so property (b) is needed to change `p(λ')` into `p(λ)`.
(ii) `n(z,εp(z)) ≤ Cp(z)` fails near 0 if `0 ∈ Λ` and `ω = √t` (the left side is ≥ 1, `p(z) → 0`). Correction: `≤ C(1+p(z))`. For the same reason "exists by property (f)" needs `1+p`.
In the proof, `n(λ, 1/2 p(λ)) - 1` should be `- m_λ`, the rest coming from `m_λ log p(λ)`. The printed inequality is true for `p(λ) ≥ 2` but fails for `1 ≤ p(λ) < 2` (one point, `p(λ) = 1`, `m_λ ≥ 2`: `(m_λ-1) log 2 ≤ 0`).

**P18 (misprint), p. 3465 and pp. 3469–3470**: `X^+, X^-, Λ^+` should be `X_+, X_-, Λ_+` as defined on p. 3464 (last paragraph before Lemma 7; title of 4.2; sums in the proof of Lemma 10).

**P19 (erratum), Lemma 8, pp. 3465–3466.**
(a) *The function `p̃` of the proof is not subharmonic.* With `r = ∫log|z-w|(dμ-dν)`, `Δp̃ = 2dν + 2π(dμ-dν) = 2πdμ - (2π-2)dν`, which is negative on `ℝ`; this does not depend on the normalization of `Δ`. Correction: `r(z) = (1/π)∫log|z-w|(dμ(w)-dν(w))`; then `Δp̃ = 2dμ ≥ 0`. All the later estimates of `r` hold up to `1/π`.
(b) *`p ≃ p̃` is false near the origin*: `p(0) = 0`, `p̃(0) = r(0) > 0`. Likewise `dμ ≃ 1/ω(|z|) ≃ 1/p(z)` and `r ≃ ω`. Correction: `p̃ ≃ 1 + p` (enough for `A_p = A_{p̃}`).
The printed statement itself is not absurd: for `ω = √t`, `√|z|` is subharmonic, vanishes at 0, and near 0 is `≃ p` with `Δ√|z| = |z|^{-3/2}/4 ≥ c/√|z|`. But it fails for some `ω`. Take `ω` concave with `ω ≃ h_k` on `[t_k, t_k^{1/2}]` and `ω(κt_k) ≤ κ'h_k`, `κ, κ'` small, `t_k → 0`:
the circular means of `p̃` would be convex in `log r`, comparable to `ω(r)`, with slope `≥ ch_k` at `t_k`, hence `≥ ch_k log(1/t_k)/2 ≫ h_k` at `t_k^{1/2}`.
(c) `x₀` is not defined in the print (`x_n` only for `|n| ≥ 1`), but `D(x_n,3ω_n)` and `ω(x_n)` are used for all `n`. Add `x₀ = 0` and write `ω_n` instead of `ω(x_n)` (three times in the last display, and in "the same mass `ω(x_n)`"): for `n ≤ 0`, `ω(x_n)` is not the length of `I_n`.
(d) The last sentence, "at least to one `D(x_n,10ω_n)`": the lower bound of `r_n` was proved in `D(x_n,3ω_n)`, so read `3ω_n`. That `|Im z| ≤ 2ω(|z|)` implies this needs `ω(|z|)/ω_n → 1` (P5), since `√(1+2²) < 3`; with the factor 2 of (g) it does not follow. Also "a finite number" → "a bounded number".
(e) Property (ii), `r(z) = 0` if `|Im z| ≥ 10ω(|z|)`, is not exact: for `ω = log(1+t²)`, `x₁ = 100`, the point `z = 1000i` is interior to `S₀` (`10ω₀ = 2000`), so `r(z) > 0`, while `10ω(1000) ≈ 138`. Correction: `r(z) = 0` if `|Im z| ≥ C(1+ω(|z|))`.
(f) `r` must be defined as `Σ r_n` (locally finite); the integral against `dμ - dν` is not absolutely convergent.

**P20 (erratum), p. 3466, `δ_λ := δe^{-Cp(λ)}` "given by Lemma 7(i)".** Lemma 7 gives `δe^{-Cp(λ)/m_λ}`, and this is needed: p. 3468 uses `m_λ log(ε²p²(λ)/|z-λ|²) ≲ p(λ)`, false with the printed radius if `m_λ` is unbounded. p. 3470 has the right formula. (That estimate also uses `m_λ log p(λ) ≲ p(λ)`, from (i); say so.)

**P21 (erratum), pp. 3467–3468, size of the discs.** `𝒳(|z-λ|²/δ_λ²)` is supported in `|z-λ| ≤ √2 δ_λ`, not in `D_λ = D(λ,δ_λ)`; "the support of `F` is contained in `∪D_λ`" is false.
In the proof of Claim 9, "`n(z,t) = 0` for `t < δ_λ` and `n(z,t) ≤ m_λ` for `t < 2δ_λ`" with `|z-λ| ≤ 2δ_λ` needs `|λ-λ'| ≥ 4δ_λ`, while Lemma 7 gives `2δ_λ`.
Correction: "let `δ_λ` be **half** of the radii of Lemma 7(i), so that the discs `D(λ,2δ_λ)` are pairwise disjoint and `|λ-λ'| ≥ 4 max(δ_λ,δ_{λ'})`", and replace `D_λ` by `D(λ,2δ_λ)` in the estimate of `F`. Also "Its support is the union of the annuli" → "is contained in".

**P22 (misprint), (4), p. 3467**: `dm(z)` is missing in both integrals.

**P23 (clarification), p. 3467, "Integrating by parts the equality"**: it is integration in `r` (against `2r dr/r²`), not by parts. The formula is correct (num). The reference [Ho94, Theorem 4.2.1] should be checked by the authors: I could not verify the number; the inequality, with the constant 2, is correct.

**P24 (clarification), pp. 3464–3470, normalizations of `Δ`.** Four are used: `Δ log|z| = δ₀` (p. 3464); `Δ|Im z| = dx`, i.e. `½Δ` (pp. 3466, 3470); `Δ|z|² = 1`, i.e. `¼Δ` (p. 3468, `Δv ≥ -Σm_λ/(ε²p²)`; the usual one gives `-4Σ…`); and the usual one (p. 3469).
Fix the usual one, and correct p. 3466 (`Δ|Im z| = 2dν`), p. 3468 (factor 4) and p. 3470 (P28).

**P25 (clarification), p. 3468, the constant `C(ε)`.** It is not the one of (f): that tends to 1, this must tend to 0 (Lemma 7(ii) and Claim 9 need `C(ε)p(z)` small). Rename it, e.g. `ε'`, with `ε' → 0`.

**P26 (erratum), p. 3468, "for any `β' > β`: `∫|u|²e^{-β'p} ≲ ∫|u|²e^{-ψ_β}/(1+|z|²)²`".** It needs `e^{-(β'-β)p} ≲ (1+|z|²)^{-2}`, false for small `β'-β`: `ω = log(1+t²)`, `β'-β = 1/2`, `z` real. Correction: "for `β' ≥ β + 2C`, `C` the constant in (a)". The reference should be to (a), not (c).

**P27 (erratum), p. 3468, first line of the estimate in the proof of Claim 9.** `N(z,C(ε)p(z)) ≤ ∫_{δ}^{2δ} m_λ/t dt + ∫_{2δ}^{C(ε)p(z)} (n(z,t)-m_λ)/t dt` is false. Here `n(z,0) = 0`, so the term `m_λ log(C(ε)p(z)/2δ_λ)` has been lost. For `Λ = {λ}`, `m_λ = 1`, `|z-λ| = δ_λ`: left side `log(C(ε)p(z)/δ_λ)`, right side `log 2`.
Correction: add `+ m_λ log(C(ε)p(z)/2δ_λ)`, which is `≲ p(λ)` by the choice of `δ_λ` (P20) and by (i). The conclusion is not affected.
Also here: "`u^{(l)}(λ) = 0` for all `λ ∈ Λ`" → `λ ∈ Λ₀`; and in the display before Claim 9 the summation index `λ` clashes with the fixed `λ` of `z ∈ C_λ`.

### Sufficiency, case Λ₊

**P28 (erratum), Lemma 10, p. 3470, `Δφ = 4Σ…`.** `φ - log|F| = ψ = ½Σm_λψ_λ` and the jump of `∂_yψ_λ` is `4 Im λ/|x-λ|²`, so `Δφ = 2Σ m_λ Im λ/|x-λ|² dx`. Next line: "`ΔΨ = N dx - Δφ(x) dx`" repeats `dx` and uses `Δ|Im z| = dx`; with the usual `Δ`, `ΔΨ = (2N - 2Σ_{λ∈Λ₊} m_λ Im λ/|x-λ|²) dx`.
In the statement, "its Laplacian is uniformly bounded" → "its Laplacian is a measure on `ℝ` with bounded density".

**P29 (misprint), p. 3469**: "for some constants `ε,k > 0`" → `ε,K > 0`. "the necessary conditions imply" → "condition (ii) (at `x = 0`) implies": here (i) and (ii) are the hypotheses.

**P30 (misprint), p. 3470**: "`|G^{(m_λ)}(λ)/m_λ!| = |g(0)|`" → `|g(λ)|`. Claim 11 should be quantified: "There exist `C,ε > 0` such that `|B(z)| ≥ εe^{-Cp(z)}` for all `λ ∈ Λ₊` and `z ∈ ∂D_λ`" (the `ϵ` of the print is not introduced).

**P31 (erratum), proof of Claim 11, pp. 3470–3471.**
(a) `∫₀¹ n_ℍ(z,t)/t dt ≲ ∫_δ^{2δ} m_λ/t + ∫_{2δ}^1 (n_ℍ-m_λ)/t` is false, for the reason of P27 (one point: the left side is `m_λ log(|z-λ̄|/δ_λ)`, the right side `m_λ log 2`), and also because `n_ℍ(z,t) ≥ m_λ` already for `t > δ_λ/|z-λ̄| ≈ δ_λ/(2 Im λ)`, much smaller than `δ_λ`.
Moreover a pseudohyperbolic disc of radius `2δ_λ` has Euclidean radius about `4δ_λ Im λ`, so it can contain other points unless `δ_λ p(λ)` is small.
Correction: choose `C` in `δ_λ` so large that `δ_λ ≤ c/(1+p(λ))` (possible by `m_λ log p(λ) ≲ p(λ)`) and add the term `m_λ log(|z-λ̄|/δ_λ) ≲ p(λ)`.
Simplest: compare the Green sums term by term. For `λ' ≠ λ`, `|z-λ'| ≥ |λ-λ'|/2` and `|z-λ̄'| ≤ (3/2)|λ-λ̄'|`, so the sum over `λ' ≠ λ` at `z` is at most the one at `λ` plus `log 3` times the number of points near `λ`, the far ones being controlled by (ii).
(b) "With this and condition (ii) in Theorem 1 we obtain": it is condition **(i)** (`m_λ log(1/δ_λ), m_λ log p(λ) ≲ p(λ)`).
(c) `Σ_{0<|λ-λ'|<p(λ)} … ≤ N(λ,p(λ))` needs `p(λ) ≥ 1`. The letter `δ` is used with two meanings ("There exists `δ > 0` … `D_ℍ(λ,δ) ⊂ D(λ,p(λ))`"; `δ = 1/3` works, also for `δ|λ-λ̄'| ≤ p(λ)`).
Verified as printed: the change of variables `s = (t+δ)/(1+tδ)` with its Jacobian bound; `3δ/(1+2δ²) > 2δ ⇔ δ < 1/2`; the last display.

**P32 (misprint), references**: [Ga81] is never cited; cite it for the Blaschke product (Remark 6, p. 3469).

## 2. The items of NOTEBOOK.md

| Item | Verdict |
|---|---|
| A1 | Confirmed (P3). The page is **3461**, not 3459–3460. Sharp constant `log(4/3)`. |
| A2 | Confirmed (P4). `C(ε) → 1` also holds with `1+p`. For `ω = log(1+t²)` they do not fail near 0. |
| A3 | Confirmed (P7). |
| A4 | Confirmed (P6). The page is **3462**, not 3461. |
| A5 | Confirmed (P11); the printed range is false, not only imprecise. |
| A6 | Confirmed (P16a). Add P8 and P16b: same factor, and Jensen's equality. |
| A7 | Confirmed, both parts (P13). |
| A8 | Confirmed (P17) for `ω = √t`; for `ω = log(1+t²)` it fails only at `z = 0` itself. |
| A9 | **Partly wrong.** "`p̃ ≃ p` is impossible near 0" is not true for every `ω` (`√|z|` for `ω = √t`); what is true is that the `p̃` of the proof does not satisfy it, that no `C²` function with `1/p̃ ≲ Δp̃` can, and that the statement fails for some `ω` (P19b). "The normalizations are not consistent" is too mild: the printed `p̃` is not subharmonic (P19a). |
| A10 | Confirmed (P20). |
| A11 | Confirmed (P28). |
| B1 | Confirmed (P16). |
| B2 | Confirmed, correct argument. Shorter alternative in P9. |
| C1–C5 | C3, C4, C5 checked, correct. C1, C2 are the new route; I only checked the formula for `ΔQ` in M10, correct. |

## 3. From the TeX source to the printed text

The list of replacements that turn the TeX source into the printed text is kept locally, with the source. Apart from the definition of `x_n, I_n, ω_n` (p. 3466) the source and the print differ only in
punctuation, a few words, front matter and references. No erratum of Section 1 is due to the TeX.

## 4. Faithfulness of the Lean statements

Checked: every declaration of `Defs.lean`, and all those with a name or page of the paper. `⨆ x, carlesonSum ω X x < ∞` parses as `(⨆ x, …) < ∞` (the body of `⨆` has precedence 60 in Mathlib), as intended.

**Definitions: faithful.** `IsBeurlingWeight` is more general than the print (`D = 0` is the printed class), so the Lean theorem implies the printed one and includes the case of the title. `count` uses closed discs (P6). `intCount` at `r = 0` is `0` (P7). `theoremA` uses `m_λ ≤ order`; with the lower bound this forces equality, so it agrees with `X ⊂ 𝒵(f)`.
**Theorems faithful as stated:** `theorem1`, `theorem1_fourierE`, `memA_log_iff_memFourierE`, `theoremA`, `isInterpolating_congr`, `isInterpolating_iff_conditionI`, `property_b`, `property_g`, `lemma3` (corrected range), `theorem4`, `proposition5`, `lemma7_i`, `lemma7_ii` (corrected), `lemma8` (corrected), `remark2`, `remark6`, `setOf_pseudohyperbolic_lt`, `exists_outer`, `memA_polynomial`, `MemA.deriv`, `MemA.exists_tsum_le`, `memA_iff_exists_lintegral_lt_top`, the two examples.

**L1 (minor), `Regularization.lean`, docstring of `lemma8`; NOTEBOOK A9.** "that is impossible near the origin, where `p` vanishes" is not correct in general (P19b). Proposed: "which prints `P ≃ p`; the function built there does not satisfy this near the origin, where `p` vanishes, and for some `ω` no function does".

**L2 (minor), `Weight.lean`, `property_f`.** The print claims (f) for all `ζ`; the Lean statement is only for `|ζ| ≥ T`. The corrected property holds everywhere with `1 + p`. Proposed: `∃ ε, 0 < ε ∧ ∀ ζ z, ‖z - ζ‖ ≤ ε * (1 + weight ω ζ) → 1 + weight ω ζ ≤ (1 + η) * (1 + weight ω z)`; or say in the docstring that the restriction to large `|ζ|` is the correction chosen.

**L3 (minor), `Complements.lean`, `IsBeurlingWeight.isWeight`.** It assumes literal subadditivity, so it does not apply to `ω = log(1+t²)`, and nothing says that the weight (1) of the paper is a weight in the sense of p. 3460. Add `isWeight_log : IsWeight (weight fun t ↦ Real.log (1 + t ^ 2))` (true; (a) with `C = 1`), or replace `hsub` by `∃ c > 0, ∀ t ∈ Icc 0 1, c * t ^ 2 ≤ ω t`, which covers both cases.
(Some hypothesis is needed: with the constant `D`, `ω` may vanish on `[0,1]`, and then (a) fails.)

**L4 (minor), `Separation.lean`, `claim9`; `Complements.lean`, `claim11`.** They are stated for an abstract `LocalData`, whose field `sum_log_le` already is, essentially, Claim 9; so `claim9` alone says little, and the content is in `ConditionI.nonempty_localData`. For readers, state it from the hypothesis of the paper:
`ConditionI (weight ω) X → ∃ δ c C ε K, 0 < δ ∧ …`, with radii `δ e^{-C p(λ)/m_λ}`; or say in the docstring that the data are provided by `nonempty_localData`.

**L5 (minor), Remark 6, first half, neither stated nor listed**: Prop. 5 is equivalent to `|B_λ(λ)| ≥ δe^{-Cp(λ)}`. Add it for finite subproducts, as in `claim11`, or list it.

**L6 (minor), p. 3463, "an analogous result could be given for any upper or lower half-plane", neither stated nor listed.** The lower half-plane follows from `HasPeakFamily.reflect`; the half-planes `{Im z > a}` are not covered. List it.

**L7 (minor), README §1, "Not formalized" is incomplete.** Not stated and not listed: the statements on convolution equations and exponentials (p. 3459); the background results of [BrLi95, Cor. 4.8], [EhMa74], [Sq83] (slowly decreasing functions) and Leont'ev; `A_p = ∪A^∞_{p,α}` (trivial); `ω(x) = o(x/log x)` [Bj66, 1.2.8] (replaced by `exists_le_mul_add`);
the mean value formula for `log|ζ|²` on discs (p. 3467); the normal derivative of the Green function (p. 3469); (5) for `G` (p. 3470); properties (i)–(iii) of `r` in the proof of Lemma 8 (replaced by `exists_regularization`).

**L8 (minor), README §1, "the properties (a)–(g)".** (c) and (d) are hypotheses; (a) and (b) as `IsWeight` hold only for subadditive `ω` (L3); (e) and (f) are the corrected forms. Say so.

**L9 (minor), `NOTEBOOK.md`.** Correct the pages in A1 and A4 and the text of A9, and add P1, P8, P14, P15, P16b, P19a, P19c–f, P21, P25–P27, P29–P31. In particular P14, P16b, P19a, P26, P27 and P31a are false displayed formulas or statements that the corrected paper must change.
