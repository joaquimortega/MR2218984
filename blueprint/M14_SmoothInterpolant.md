# M14 SmoothInterpolant
`χ(s) = Real.smoothTransition (2 - s)`: smooth, `χ = 1` for `s ≤ 1`, `0` for `s ≥ 2`, `0 ≤ χ ≤ 1`, `|χ'| ≤ K₀` (`χ'` continuous, zero off `[1,2]`: compactness).
`G z = ∑_{a∈F} χ(‖z-a‖²/δ_a²) P_a(z)`, `P_a z = ∑_{l<m a} v a l (z-a)^l`. Smooth: finite sum, `‖z-a‖²` is smooth.
The summand of `a` is `0` for `‖z-a‖² ≥ 2δ_a²`, hence off `D(a, 2δ_a)`. These discs are pairwise disjoint (`‖a-b‖ ≥ 4 max(δ_a,δ_b) ≥ 2δ_a + 2δ_b`): at each `z`, and near each `z`, at most one summand is `≠ 0`
(closed discs `‖z-a‖ ≤ √2 δ_a` are at positive distance; for `dbar` use that the derivative of a summand vanishes where `‖z-a‖² > 2δ_a²`, and at `‖z-a‖² = 2δ_a²` because `χ' = 0`, `χ = 0` there; the `dbar` of the finite sum is the sum of the `dbar`s).
* On `closedBall a (δ a)`: `χ = 1` for `a`, `0` for the others.
* `‖G z‖ ≤ ‖P_a z‖ ≤ ∑‖v a l‖` since `‖z-a‖ ≤ 2δ_a ≤ 1/2`.
* `dbar (χ(‖z-a‖²/δ²) P_a) = P_a χ'(s) (z-a)/δ²` (`dbar P_a = 0`, `dbar ‖z-a‖² = z-a`). It is `0` for `‖z-a‖ < δ_a` and for `‖z-a‖ ≥ 2δ_a`. Norm `≤ ∑‖v a l‖ · K₀ · 2δ_a/δ_a²`; `K = 2K₀ + 1`. If `‖z-a‖ = δ a` the bound also holds.

## Implementation notes
Uniqueness of the active summand is used with the open discs `‖z-a‖ < 2δ_a`, which contain every nonzero summand and every nonzero `∂̄` of a summand; no neighbourhood argument is needed.
