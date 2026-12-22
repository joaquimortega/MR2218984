# Blueprint: A geometric characterization of interpolation in Ê'(ℝ) (MR2218984)

Paper: `literature/2006TAMS.pdf` (authoritative; pp. 3459–3472). TeX aid: `literature/apzcor.tex`.
Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, Tau Ceti `b1f62893` (`.lake/packages/TauCeti`; search it first). Namespace `MOO`, library `BeurlingInterpolation`.

## 1. Scope
Main result: **Theorem 1**, unconditional, for all Beurling weights `p z = |Im z| + ω|z|`, and its case `Ê'(ℝ)`. Also: Theorem A for Beurling weights,
Lemma 3, Theorem 4, Proposition 5, Lemmas 7 and 8, Claims 9 and 11, Remarks 2 and 6, the properties (a), (b), (e), (f), (g) ((c), (d) are hypotheses; (e), (f) in the corrected form, with `max(1,p)` or `1+p`), the preliminaries on `A_p`.
Not formalized: the Paley–Wiener–Schwartz theorem (the algebra `Ê'(ℝ)` is defined by its growth condition, as on p. 3459), the (LF) topology, Theorem A for general
subharmonic weights [BrLi95], the gluing theorem of [Ou03], the multiplier lemma of [OrSe99] and Lemma 10 (steps of the paper's proof that our route avoids); the statements on convolution equations (p. 3459); the background results of [BrLi95, Cor. 4.8], [EhMa74], [Sq83] and Leont'ev
that are only quoted; `ω(x) = o(x/log x)` [Bj66, 1.2.8] (we use `ω(x) = o(x)`); the analogues of Proposition 5 for half-planes `{Im z > a}` (the lower half-plane follows with `reflect`); properties (i)–(iii) of `r` in the proof of Lemma 8 and (5).

## 2. Route, and where it differs from the paper
**Notation.** `p = weight ω`, `q = bigWeight ω = max 1 p`, `m_λ = X.mult λ`, `Λ = X.support`, `Λ₁ = {λ : ω|λ| < |Im λ|}` ("line points"), `Λ₀` the rest.
* **Sufficiency.** The paper splits `X = X₀ ∪ X₊ ∪ X₋`, solves `∂̄` for `X₀`, and for `X₊` uses Theorem A, a Weierstrass product, a Blaschke product and the multiplier lemma, and then
  glues with [Ou03]. We use *one* weight for the whole `X` and one application of Hörmander's theorem:
  `Φ = β Q + κ √(1+y²) + ∑_{λ ∈ F∩Λ₀} m_λ discPot + ∑_{λ ∈ F∩Λ₁} m_λ linePot`, `F ⊆ Λ` finite.
  `Q` is an explicit regularization of `p` (Lemma 8). `linePot λ z = log(|z-λ|²/D_λ(z))`, `D_λ = (x-ξ)² + (√(1+y²)+|η|)² - 1`, is a smooth Green function of the half-plane;
  condition (ii) says exactly that the sum of the negative parts of the Laplacians is `≤ C (1+y²)^{-3/2} = C Δ√(1+y²)`. Constants do not depend on `F`; Montel gives the result for `X`.
* **Necessity.** Lemma 3 by Baire + Montel; Jensen's formula replaced by the Schwarz lemma with zeros in the disc and the half-plane; explicit formula for `log H`.
* **Theorem A** follows from Theorem 1 applied to `X` with multiplicities `m_λ + 1`, and from the same necessity argument for the family `f/(z-λ)^{m_λ}`.
* `ω` is subadditive *up to a constant*: `log(1+t²)`, the paper's main example, is not subadditive.

## 3. Modules
| Module | File | Content | Depends |
|---|---|---|---|
| M00 | Defs | definitions of the statements | – |
| M01 | Weight | `ω`, `p`, `q`; (a)–(g); examples | M00 |
| M02 | Counting | `n`, `N` as sums; (i), (ii) in terms of sums; `reflect`, `succ` | M01 |
| M03 | Separation | Lemma 7, Claim 9, `LocalData` | M02 |
| M04 | Schwarz | Jensen inequalities in disc and half-plane | – |
| M05 | Stable | Montel, Baire, Lemma 3, passage from finite to infinite | M02 |
| M06 | Necessity | peak families, Theorem 4 | M04, M05 |
| M07 | Outer | `log H` | M01 |
| M08 | Carleson | Proposition 5, necessity of (ii) | M06, M07 |
| M09 | Laplacian | `Δ` by partial derivatives, explicit Laplacians | – |
| M10 | Regularization | `R`, `θ`, `Q`, Lemma 8 | M01, M09 |
| M11 | Potentials | `discPot`, `linePot` | M09 |
| M12 | TotalWeight | `Φ` | M03, M10, M11 |
| M13 | Dbar/* | `∂̄`, Hörmander's estimate, interface | – |
| M14 | SmoothInterpolant | `F`, `∂̄F` | M13 defs |
| M15 | Sufficiency | (i)+(ii) ⇒ interpolating | M05, M12, M13, M14 |
| M16 | Main | Theorem 1, Theorem A, `Ê'(ℝ)`, regions | M08, M15 |
| M17 | Example | Remark 2 | M16 |
| M18 | Complements | `A_p`, Remark 6, Claim 11 | M08, M12, M15 |

The proofs are described in `Mxx_*.md`, with implementation notes where the Lean proof differs from the plan. The statement in the Lean file is the binding one.
Conventions: `GUIDE_impl.md`; files ≤ 1500 lines, lines ≤ 100 characters, declarations ≤ 100 lines.
