# Formalization of Massaneda–Ortega-Cerdà–Ounaïes, *A geometric characterization of interpolation in Ê′(ℝ)* (2006)

A Lean 4 / Mathlib formalization of

> X. Massaneda, J. Ortega-Cerdà, M. Ounaïes, *A geometric characterization of interpolation in Ê′(ℝ)*, Trans. Amer. Math. Soc. **358** (2006), 3459–3472. MR2218984.

Page numbers are those of the journal. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

Let `p z = |Im z| + ω|z|` be a Beurling weight, for instance `ω t = log (1 + t²)`, and let `A_p` be the algebra of the entire functions `f` with
`log |f z| ≤ A + B p z`. For `ω t = log (1 + t²)` it is `Ê′(ℝ)`, the algebra of the Fourier transforms of the distributions with compact support in `ℝ`.
A variety `X = {(λ, m_λ)}` (a discrete set of points with multiplicities) is `A_p`-interpolating if every sequence of values with the growth of `A_p` can be
interpolated by a function of `A_p`, with multiplicities.

| Paper | Lean (namespace `MOO`) |
|---|---|
| **Theorem 1** (p. 3462): `X` is `A_p`-interpolating iff (i) `N(λ, p(λ), X) ≤ C p(λ)` and (ii) `sup_x ∑_{\|Im λ\| > ω\|λ\|} m_λ \|Im λ\|/\|x - λ\|² < ∞` | `theorem1` |
| The result of the title, for `Ê′(ℝ)` | `theorem1_fourierE`, `memA_log_iff_memFourierE` |
| **Theorem A** (p. 3461, quoted from Berenstein–Li), for Beurling weights | `theoremA` |
| Lemma 3, Theorem 4, Proposition 5: the necessity of (i) and (ii) (pp. 3463–3464) | `lemma3`, `theorem4`, `proposition5` |
| Lemmas 7 and 8, Claims 9 and 11 (pp. 3465–3470), corrected | `lemma7_i`, `lemma7_ii`, `lemma8`, `claim9`, `claim11` |
| In a region `\|Im z\| ≤ C ω\|z\|`, (i) alone characterizes interpolation (p. 3460) | `isInterpolating_iff_conditionI` |
| **Remark 2** (p. 3462): (i) does not imply (ii), for every Beurling weight | `remark2`, `exists_conditionI_not_conditionII` |
| Remark 6 (p. 3463); the preliminaries on weights and on `A_p` (pp. 3460–3462) | `remark6`, `exists_le_blaschke_prod`; `property_b`, `property_e`, `property_f`, `property_g`, `MemA.deriv`, … |

All definitions used in these statements are in [`BeurlingInterpolation/Defs.lean`](BeurlingInterpolation/Defs.lean), which imports only Mathlib.

**A different proof of the sufficiency.** The paper decomposes `X`, and uses Hörmander's theorem, a Weierstrass and a Blaschke product, and three results from the
literature (Theorem A, a multiplier lemma, a gluing theorem). Here Hörmander's theorem is applied once, to the whole variety, with an explicit weight that has a logarithmic
pole at each point and constants that do not depend on the number of points; see [`blueprint/README.md`](blueprint/README.md), §2. Hörmander's theorem itself is proved, not assumed.

**Not formalized**: the Paley–Wiener–Schwartz theorem (`Ê′(ℝ)` is defined by its growth condition, as on p. 3459), the statements on convolution equations, the (LF) topology of
`A_p`, Theorem A for general subharmonic weights, the gluing theorem and the multiplier lemma, and Lemma 10 (a step of the paper's proof that this route avoids). The full list is in
[`NOTEBOOK.md`](NOTEBOOK.md), section E.

## What the formalization found

Theorem 1 is true. Several steps of the printed proof are false as written, and all of them can be repaired. [`NOTEBOOK.md`](NOTEBOOK.md) lists 18 mistakes, 10 groups of
imprecisions, 7 clarifications and 5 simplifications; the main ones:

- **Hypothesis** (A2): `log (1 + t²)`, the weight of the title, is not subadditive, as the paper asks; it is so up to a constant, and this is enough.
- **Mistakes in the proof**: Lemma 3 with the printed range of `l` (A4); the function built for Lemma 8 is not subharmonic without a factor `1/π`, and it is comparable to `1 + p`, not to `p` (A10, A11); the
  radii `δ_λ` need the exponent `-C p(λ)/m_λ` (A13); the estimates in the proofs of Claims 9 and 11 lose a term (A16, A18).
- **Simplifications**: one weight for the sufficiency (D1), an explicit regularization of the weight (D2), Theorem A as a corollary of Theorem 1 (D4).

A corrected version of the paper, with its original proof, is [`fixed/paper.pdf`](fixed/paper.pdf).

## Status

**No `sorry`, and no hypotheses from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The @NTHM@ theorems of
[`comparator/statements.lean`](comparator/statements.lean) are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`MOOChallenge.lean`](MOOChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (@LINES@ lines, @FILES@ files) builds without warnings with the Mathlib
standard linter set; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md) for the quality pass.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Montel's theorem, Weyl's lemma, Poisson integrals in the half-plane, division by zeros).

```sh
lake exe cache get
lake build BeurlingInterpolation   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `BeurlingInterpolation/` | the formalization, one file per module (`blueprint/README.md`, §3) |
| `MOOChallenge.lean`, `MOOSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design, one detailed proof document per module, quality pass |
| `reviews/` | independent reviews: paper audit (rv0), scaffold (rv1, rv2) |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

`BeurlingInterpolation/Dbar/{Wirtinger,Duality,Hormander}.lean` are copied from the companion formalization of MR1655834, by the same author.

Made with Claude Code: design by Claude Opus 5.6, independent reviews by Claude Opus 5.6, implementation by Claude Sonnet 5.6. License: Apache-2.0.
