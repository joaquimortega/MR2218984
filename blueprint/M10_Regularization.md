# M10 Regularization (Lemma 8)
**exists_radius.** `D ≥ 0`. For `X > 0`: `W₁(X) = X⁻¹∫_0^X ω`, `W₂(X) = X⁻¹∫_0^X W₁`. As `ω` is increasing, `0 ≤ W₂ ≤ W₁ ≤ ω` (`W₁` is increasing: `W₁' = (ω-W₁)/X ≥ 0`), `W₁` is bounded near 0 and continuous on `(0,∞)`, so integrable.
FTC at `X > 0`: `W₁' = (ω-W₁)/X`, `W₂' = (W₁-W₂)/X ≥ 0`, `W₂'' = (ω - 3W₁ + 2W₂)/X² ≥ -2ω(X)/X²`, continuous; so `W₂ ∈ C²(0,∞)`.
Lower bound: `ω(X/2) ≥ (ω X - D)/2`, `W₁(X) ≥ X⁻¹∫_{X/2}^X ω ≥ (ω X - D)/4`, `W₂(X) ≥ ½ W₁(X/2) ≥ (ω X - 3D)/16`. Hence `(16+3D)(1+W₂(X)) ≥ 1 + ω X`.
Put `A' = (16+3D)A`, `R x = A'(1 + W₂(√(T²+x²)))`, `T ≥ 1` to be chosen. `X = √(T²+x²) ≥ |x|`, so `R x ≥ A(1+ω|x|)`; and `R x ≤ A'(1+ω(T+|x|)) ≤ A'(1+ω T+D)(1+ω|x|)`.
`X' = x/X`, `X'' = T²/X³ ≥ 0`: `R'' = A'(W₂'' x²/X² + W₂' X'') ≥ -2A'ω(X)/X²`. `R R'' ≥ -2A'²(1+ω X)ω X/X² ≥ -2` as soon as `1 + ω X ≤ X/A'` for `X ≥ T`: `exists_le_mul_add` with `η = 1/(2A')` and `T ≥ 2A'(C+1)`.
**profile.** For `|u| ≤ 1`: `θ - |u| = (1-|u|)³(3+|u|)/8 ∈ [0, 3/8]`; `θ ≥ 3/8` (`6u² - u⁴ ≥ 0`). `C²`: `θ' u = (3u - u³)/2` for `|u| ≤ 1`, `sign u` outside; `θ'' u = (3/2) max(1-u²) 0`. A clean way: `θ₁ u := ∫_0^u (3/2)max(1-s²,0) ds`,
`θ u = 3/8 + ∫_0^u θ₁`; or prove `HasDerivAt` at `±1` from the two sides (`HasDerivWithinAt.union`), then `contDiff_succ_iff_deriv` twice. Export `HasDerivAt profile (θ' u) u`, `HasDerivAt θ' (θ'' u) u`.
**le_laplacian_mul_profile.** `u = y/R`. `∂_yy = θ''(u)/R`. `∂_x (Rθ(y/R)) = R'(θ - uθ')`, `∂_xx = R''(θ - uθ') + θ''(u) u² R'²/R`. `θ - uθ' = (3/8) max(1-u²,0)²`. So
`Δ = (θ''/R)(1 + u²R'²) + R''(3/8)max(1-u²,0)² ≥ (3/(2R))m - (2/R)(3/8)m² ≥ (3/(4R)) m`, `m = max(1-u²,0) ≤ 1`. Use `laplacian_eq_add_of_hasDerivAt`; the function is `C²` (composition; `R > 0`).
**exists_regularization.** `R` from `exists_radius` with `max (2A) 1`; `Q z = R x θ(y/R x)`. `|y| ≤ Q ≤ |y| + (3/8)R`, `Q ≥ (3/8)R ≥ (3/8)(1+ω|x|)`. With `ω|z| ≤ ω|x| + ω|y| + D ≤ ω|x| + |y| + C`: `q ≤ 1 + p ≤ C'Q`. Upper bound:
`R ≤ C(1+ω|x|) ≤ 2C q` (`|x| ≤ |z|`). If `|y| ≤ A(1+ω|x|) ≤ R/2`: `ΔQ ≥ (3/(4R))(3/4) ≥ c/q`. Take the smallest `c`.
**lemma8.** `P = Q`. `|y| ≤ cω|z|`, `ω|z| ≤ ω|x| + η|y| + C_η + D` with `|c|η ≤ 1/2`: `|y| ≤ 2|c|(ω|x| + C_η + D) ≤ A(1+ω|x|)`. `q ≤ 1+p ≤ 2q`. `ΔP ≥ c'/q ≥ κ/P`.

## Implementation notes
* The means are written as `segmentMean f X = ∫₀¹ f(sX) ds`: this is continuous in `X ∈ ℝ`, increasing for `X ≥ 0` by monotonicity of the integral (no differentiation), and equal to `X⁻¹∫_0^X f`, so that `hasDerivAt_segmentMean` is the fundamental theorem of calculus. `ω` is replaced by `t ↦ ω(max t 0)`.
* `exists_double_mean` contains `W₂` and its properties, `exists_deriv_comp_sqrt` the composition with `√(T²+x²)`.
* `θ'` is `profileDeriv`, defined by cases, and `θ''` is written as `(3/2) max(1-u²) 0`; both derivatives come from `hasDerivAt_ite_le` (M09) at `±1`, and `contDiff_profile` from `contDiffOn_two_of_hasDerivAt`.
* The inequality `ω|z| ≤ ω|x| + ω|y| + D` comes from `IsBeurlingWeight.exists_le_add_add` (M01); the bounds of `r θ(y/r)` are `abs_le_mul_profile`, `mul_profile_le` and `div_le_mul_max`.
