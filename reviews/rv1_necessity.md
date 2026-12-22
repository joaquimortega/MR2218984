# Referee rv1: modules M00–M08 (definitions, weight, counting, separation, necessity)

Reviewed at commit `29d7262`. Method: every proof was redone by hand with all constants and quantifiers; degenerate cases listed in
§2; numerical tests of the estimates of M03, M04, M07, M08 (§3); the library names of the documents were checked with `#check`
or by grep; the two helper lemmas and the M04 lemma marked "checked in Lean" below were elaborated in scratch files against the
scaffold (they use only scaffold statements and the libraries).

## 1. Verdicts

| Module | Statements | Document | Verdict |
|---|---|---|---|
| M00 Defs | true to the paper, no junk-value problem | – | **accept** |
| M01 Weight | all true | complete | **accept** |
| M02 Counting | all true | complete; one wrong lemma name | **accept** (minor 3, 4) |
| M03 Separation | all true | complete | **accept** |
| M04 Schwarz | all true | correct, but the hardest route is proposed and one pointer is not importable | **accept** (minor 5, 6) |
| M05 Stable | all true | complete | **accept** |
| M06 Necessity | all true | complete | **accept** |
| M07 Outer | true | complete | **accept** (minor 7) |
| M08 Carleson | all true | step 2 cites something the file cannot see; the reflection step is incomplete | **accept after fixing 1** |

No blocker. One major (document and imports of M08). No frozen statement has to change; findings 1 and 2 propose two *new* public lemmas.

## 2. Findings

### 1. `HasPeakFamily.conditionII` (M08) — MAJOR (document + interface)
*Reason.* Step 2 (and step 3) use `m_a ≤ C q a` "from condition (i): Step 1 of M03, or `LocalData.mult_le`". Neither is available:
`Carleson.lean` imports only `Necessity` and `Outer`, which do not import `Separation` (checked: `LocalData` is an unknown identifier
after `import BeurlingInterpolation.Carleson`), and Step 1 of M03 is not a declaration. Moreover the case `Im < 0` is dispatched with the
word "reflection": the statement has the hypothesis `ConditionI (weight ω) X`, and nothing says how to get what is needed for `X.reflect`
(there is no `ConditionI.reflect`). The mathematics is correct.

*Fix (Lean).* Add to `Counting.lean`, after `conditionI_iff_sum`, (statement and proof checked in Lean):
```lean
/-- Under condition (i), `m_λ ≤ C q(λ)`. -/
theorem ConditionI.exists_mult_le (hω : IsBeurlingWeight ω) (h : ConditionI (weight ω) X) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ X.support, X.mult a ≤ C * bigWeight ω a :=
  sorry
```
*Fix (documents).* M02: add "**ConditionI.exists_mult_le**: `C₀` from `conditionI_iff_sum`; both summands are `≥ 0`. If `q a > 2`,
`m_a log 2 ≤ m_a log q a ≤ C₀ q a`. If `q a ≤ 2` then `p a ≤ 2`: finitely many `a` (`finite_weight_le`), `m_a ≤ N ≤ N q a`.
`C = max (C₀/log 2) (N+1)`." M03, Step 1: "`ConditionI.exists_mult_le`". M08, replace the first line of **conditionII** by:
"Private lemma `aux`: if `HasPeakFamily ω X k`, `k ≤ X.mult` and `∀ a ∈ X.support, X.mult a ≤ C₁ q a`, there is `C > 0` such that
`∑_{b∈F} m_b Im b/‖x-b‖² ≤ C` for all `x` and all finite `F ⊆ {b ∈ X.support | ω‖b‖ < Im b}`. Steps 0–3 prove `aux` (if `F = ∅` the sum is 0).
Then: `C₁` from `ConditionI.exists_mult_le`; apply `aux` to `X, k` and to `X.reflect, k ∘ conj` (`HasPeakFamily.reflect`;
`X.reflect.mult a = X.mult (conj a)` and `bigWeight_conj` give its two other hypotheses, with the same `C₁`; `ConditionI` of the reflection
is not needed). For a general `F` drop the points with `X.mult = 0`, split according to the sign of `Im` (`Im b ≠ 0` as `ω ≥ 0`), and map the part `Im < 0` by `conj`:
`‖x - conj b‖ = ‖x - b‖`, `ω‖conj b‖ = ω‖b‖`. The constant is the sum of the two."
With this no import has to be added to `Carleson.lean`. (Alternative without new statements: `public import BeurlingInterpolation.Separation` there and `LocalData.mult_le`; no import cycle.)

### 2. Lower bound `|Im a| ≥ η₀` on the line points (M08 step 0 and M12, constants) — minor (duplicate)
*Reason.* The same fact is proved in two modules that do not see each other (M08 needs it with `q b ≤ (2/η₀)|Im b|`).
*Fix.* One public lemma in `Counting.lean` (checked in Lean, statement and proof):
```lean
/-- The points of a variety with `|Im λ| > ω |λ|` stay away from the real axis. -/
theorem IsBeurlingWeight.exists_le_abs_im (hω : IsBeurlingWeight ω) (X : Variety) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ a ∈ X.support, ω ‖a‖ < |a.im| →
      η ≤ |a.im| ∧ bigWeight ω a ≤ 2 / η * |a.im| :=
  sorry
```
Proof for M02: `p a < 2|Im a|`. The `a` with `p a ≤ 2` are finitely many, with `|Im a| > ω|a| ≥ 0`: `η = min(1, min |Im a|)`
(`Set.exists_min_image`). If `p a > 2`, `|Im a| > 1`. And `1 ≤ |Im a|/η`, `p a < 2|Im a| ≤ (2/η)|Im a|`. Refer to it in M08 step 0 and in M12.

### 3. `Variety.restrict` (M02, `Counting.lean`) — minor
Not used by any statement or document (grep). *Fix:* delete it (or say in M02 what it is for).

### 4. Library names (M02) — minor
* `intervalIntegral.integral_finset_sum` does not exist in this Mathlib: it is `intervalIntegral.integral_finsetSum`.
* `ENNReal.sum_le_tsum`, `ENNReal.tsum_eq_iSup_sum` are deprecated: use the root lemmas `sum_le_tsum`, `tsum_eq_iSup_sum` (M02, M08).
* The other Mathlib names of M01–M08 that I looked up exist (list checked by `#check` or grep).

### 5. M04, `exists_eq_sub_pow_mul` and `norm_apply_zero_le_mul_prod` — minor (document: shorter proof)
*Reason.* The document proposes an induction on `k`, or a gluing of local factors, and for the second lemma a double induction that tracks orders
through each division. Tau Ceti has the needed division, with an olean: `AnalyticOnNhd.exists_eq_prod_pow_smul`
(`TauCeti/Analysis/Analytic/ExtractZeros.lean`): if `f` is analytic on a neighbourhood of `U` and `k x ≤ analyticOrderAt f x` for `x ∈ s`, then
`f z = (∏ x ∈ s, (z - x)^k x) • g z` for all `z`, `g` analytic on a neighbourhood of `U`.
*Fix (M04).*
* **exists_eq_sub_pow_mul** (complete proof checked in Lean): apply it with `U = univ`, `s = {a}`; the hypothesis by
  `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`. Value at `a`: `TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul k 0`
  (`TauCeti/Analysis/Complex/IteratedDeriv.lean`). Orders at `b ≠ a`: `analyticOrderAt_mul`, and `analyticOrderAt_eq_zero` for `(z-a)^k`.
* **norm_apply_zero_le_mul_prod**, without induction: apply it with `U = ball 0 1`, `s = S`: `g z = ∏ (z-a)^{m a} · h z`. Put `H z = h z ∏ (1 - ā z)^{m a}`,
  `b z = |z|^k ∏ (|z-a|/|1-ā z|)^{m a}`. Then `b z · ‖H z‖ = ‖z^k g z‖ ≤ M` in the disc, `b` is continuous on the closed disc and `b = 1` on the circle.
  Given `θ < 1` there is `r < 1` with `b ≥ θ` on `|z| = r`, so `‖H 0‖ ≤ M/θ` (`Complex.norm_le_of_forall_mem_frontier_norm_le` on `ball 0 r`); `θ → 1`: `‖H 0‖ ≤ M`.
  Finally `‖g 0‖ = ∏ ‖a‖^{m a} ‖H 0‖`. (Reduction to `H` checked in Lean.) This also covers `g ≡ 0` (order `⊤`) and `m a = 0`.

### 6. Tau Ceti modules without olean (M04, M08; GUIDE_impl) — minor
*Reason.* The shared package is read only and only 2499 modules are compiled. A file that imports a module without olean fails with "object file … does not exist". Not compiled, among those
that the documents name or suggest: `Analysis/Complex/ZeroMultiplicity`, `Analysis/Calculus/IteratedDeriv/Star`. Compiled: `HolomorphicFunctions/Montel/Basic`,
`Complex/IteratedDeriv`, `Analytic/ExtractZeros`, `UpperHalfPlane/Poisson/{Basic,Function}`, `UpperHalfPlane/Outer/Basic`, `MeasureTheory/Integral/Bochner/Basic`.
*Fix.* GUIDE_impl: "Before importing a Tau Ceti module check that `.lake/packages/TauCeti/.lake/build/lib/lean/TauCeti/….olean` exists; otherwise copy the lemma with
a provenance line." M04: remove `ZeroMultiplicity`, `PrescribedZeros` (the second does not occur in Tau Ceti). M08, **reflect**: copy
`TauCeti.iteratedDeriv_conj_conj` (`Analysis/Calculus/IteratedDeriv/Star.lean`, 10 lines); differentiability is `differentiableAt_conj_conj_iff` (Mathlib,
`Analysis/Calculus/Deriv/Star`); then `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero` twice.

### 7. M07, exact pointers — minor
Take `L = TauCeti.upperHalfPlaneSchwarzIntegralFun (fun t ↦ (ω |t| : ℂ))` (`UpperHalfPlane/Poisson/Function.lean`): `differentiableOn_upperHalfPlaneSchwarzIntegralFun` and
`re_upperHalfPlaneSchwarzIntegralFun` give holomorphy and the real part, under `Integrable (fun t ↦ ω |t|) upperHalfPlanePoissonMeasure`
(`integrable_upperHalfPlanePoissonMeasure_iff`). The integrability of `ω|t|/(1+t²)` on `ℝ` is `TauCeti.MeasureTheory.integrable_comp_abs` (note the namespace) applied to (d).
`TendstoLocallyUniformlyOn.iteratedDeriv` (M05) is in the root namespace.

### 8. NOTEBOOK — minor
* A1: subadditivity and the example are on p. 3461 (p. 3459 has only the weight (1)). A4: `n(z,r)` is defined on p. 3462, not p. 3461.
* A3: "only possible if `λ = 0`" is right for the paper's (subadditive) `ω`. With `ω(s+t) ≤ ω s + ω t + D` as in `Defs`, `ω` may vanish on an interval
  (`ω t = max 0 (log(1+t) - log(3/2))`), so `p(λ) = 0` is possible at finitely many real `λ`. `Defs.lean` says it correctly; add the remark.
* A7, A8, A10, A5, A6, B1, C3: verified against the PDF, correct.
* New candidate, p. 3465, proof of Lemma 7 (ii): the integrand must be `n(λ,½p(λ)) - m_λ`, not `n(λ,½p(λ)) - 1`, and one then needs `m_λ ≲ p(λ)`, which comes from the term
  `m_λ log p(λ)` of `N` and is not mentioned. Both parts of the proof also use `p(λ) ≥ 1`, false for finitely many `λ`.

## 3. What was checked

**Degenerate cases.** Empty or finite `X`: all statements hold (M05: the space is `lp` over an empty or finite index set; `CompleteSpace` and `Nonempty` instances found by Lean).
`p(λ) = 0`: `intCount a 0 = 0` (Lean), `ConditionI` reads `0 ≤ 0`; `lemma7_i` holds since `2δ = e^{-C₄} ≤ ‖a-b‖`; `lemma7_ii` needs, and has, `1 + p`. `λ = 0`: no special role once `q ≥ 1` is used.
Points with `‖w-a‖ = q a` contribute `log 1 = 0` on both sides (M02, M06: `S` is the open disc, `near` the closed one). `w = z` in `intCount_eq` is erased; in `sum_log_le`, `z ∉ Λ`.
`carlesonSum`: `|Im a| > ω‖a‖ ≥ 0` excludes `x = a`; `conditionII_iff` holds even for `ω` of any sign. `k = 0`: `k log(2 Im a) = 0`. `2 Im a < 1`: the negative term
`k_a log(2 Im a)` is moved to the right with `k_a ≤ m_a ≤ Cq a` and `Im a ≥ η₀`; this is where `hk` and `hI` are used. `g ≡ 0` is excluded by `h0` in the Jensen lemmas and allowed (`⊤`) in the
other two of M04; `M ≥ 0` in `norm_apply_zero_le_mul_prod` follows from `hM`. Constants `C` in the hypotheses of `IsBeurlingWeight` may a priori be negative: harmless (replace by `max C 1`).
`exists_bigWeight_le_mul` with `c < 0`: true. `ω = √t`: (e), (f) fail for `p` near 0 and hold for `q`, as stated.

**Constants recomputed.** M01: `K = 2+K₀+D`; near: `ε = 1/(2K)`, `2+2K`; property (f): `1/(1-η/(2(1+η))) = 2(1+η)/(2+η) ≤ 1+η`; property (g): `3/2`, `1/2`. M03: Steps 1–5, `log 8 ≤ 3`,
`2εK ≤ 1/2`, `ε ≤ 1/(4K₁)`, strict disjointness of the annuli. M06: `C q a`, with `M = A+BKq a`. M07: `B₀`, the factor `2y/(π(1+s²))` for `|s| > 1`, real part of `1/(πi(t-z))`.
M08: `M₁ = B+BB'` gives the bound `exp(A+BA')`; `1-ρ² = 4 Im a Im b/|a-b̄|² ≤ 2 log(1/ρ)`.

**Numerics.** `sup |P[ω](z) - ω|z||/(1+y)` over `x ∈ [0,10⁵]`, `y ∈ [10⁻³,10⁵]`: 0.21 (`√t`), 0.35 (`log(1+t²)`), 3.9 (`t^0.9`), 0.15 (an `ω` vanishing on `[0,½]`): finite, as M07 claims;
the second formula for `L` agrees with the Poisson integral to 11 digits. `jensen_halfPlane` on 300 products of Blaschke factors times `e^{isz}` with `k ≤ 2`: no violation. The two inequalities of M08 steps 1 and 3 on 10⁵ random
triples: none (some of the Poisson quadratures gave accuracy warnings; these tests are only a control of the hand proofs). Separation of M03 with the radii of Step 4–5 on 160 random varieties (4 weights, with and without `0 ∈ Λ`): none.

**Consumers.** M12 uses `count_le`, `sum_log_le`, (e), (f) in the form given; M14 asks exactly `0 < δ ≤ 1/4` and `4 max ≤ ‖a-b‖`; M15 uses `mult_mul_log_le`, `exists_interpolates_of_finset` with `B = M e^{Mq}`
(locally bounded); M16 uses `HasPeakFamily` with `k = m` (Theorem A) and `conditionI_iff_sum` for `cω`; M17 the definition of `ConditionI`; M18 `LocalData` through M12. I found no missing hypothesis, and no unused one (by inspection of the proofs).
