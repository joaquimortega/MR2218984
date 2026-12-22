# M09 Laplacian
* **laplacian_eq_add_of_hasDerivAt**: `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`: `Δ f z = D²f(z)(1,1) + D²f(z)(I,I)`. `iteratedFDeriv_two_apply`. For `v ∈ {1, I}`: near `z`, `d/dt f(z+tv) = Df(z+tv)v`, and the
  derivative of `t ↦ Df(z+tv)v` at `0` is `D²f(z)(v,v)` (`ContDiffAt 2` ⇒ `fderiv` differentiable at `z`). Uniqueness of derivatives with `f₁`, `f₂` (eventual equality ⇒ same derivative).
* **laplacian_finsetSum**: induction with `ContDiffAt.laplacian_add`; empty sum `laplacian_const`/zero.
* **laplacian_log_norm_sub_sq**: Mathlib has the harmonicity of `log ‖f‖` for `f` analytic non-vanishing (`AnalyticAt.harmonicAt_log_norm`); `log ‖·‖² = 2 log ‖·‖`; `HarmonicAt` contains `Δ = 0` near the point.
* **laplacian_log_one_add_norm_sq**, **laplacian_sqrt_one_add_im_sq**: first lemma with explicit derivatives. With `N = 1+x²+y²`: `∂_xx log N = 2/N - 4x²/N²`; sum `4/N - 4(x²+y²)/N² = 4/N²`.
  With `s = √(1+y²)`: `s' = y/s`, `s'' = 1/s - y²/s³ = 1/s³`.
All formulas were checked with sympy.
