# M09 Laplacian
* **laplacian_eq_add_of_hasDerivAt**: `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`: `Δ f z = D²f(z)(1,1) + D²f(z)(I,I)`. `iteratedFDeriv_two_apply`. For `v ∈ {1, I}`: near `z`, `d/dt f(z+tv) = Df(z+tv)v`, and the
  derivative of `t ↦ Df(z+tv)v` at `0` is `D²f(z)(v,v)` (`ContDiffAt 2` ⇒ `fderiv` differentiable at `z`). Uniqueness of derivatives with `f₁`, `f₂` (eventual equality ⇒ same derivative).
* **laplacian_log_norm_sub_sq**: Mathlib has the harmonicity of `log ‖f‖` for `f` analytic non-vanishing (`AnalyticAt.harmonicAt_log_norm`); `log ‖·‖² = 2 log ‖·‖`; `HarmonicAt` contains `Δ = 0` near the point.
* **laplacian_log_one_add_norm_sq**: the function is radial; with `F(s) = log(1+s)`, `Δ F(|z|²) = 4|z|² F''(|z|²) + 4F'(|z|²) = 4/(1+|z|²) - 4|z|²/(1+|z|²)² = 4/(1+|z|²)²`.
* **laplacian_sqrt_one_add_im_sq**: first lemma. With `s = √(1+y²)`: `s' = y/s`, `s'' = 1/s - y²/s³ = 1/s³`.
All formulas were checked with sympy.

## Implementation notes
The Laplacian of a finite sum is `TauCeti.laplacian_fun_sum`, and that of a radial function `ContDiffAt.laplacian_comp_norm_sq` (Tau Ceti).
Three lemmas on functions of a real variable are shared by M10 and M11: `hasDerivAt_sqrt_const_add_sq` and `hasDerivAt_div_sqrt_const_add_sq` (the first two derivatives of `√(c + x²)`), `contDiffOn_two_of_hasDerivAt` (`C²` from explicit derivatives)
and `hasDerivAt_ite_le` (gluing at a point where the values and the derivatives agree).
