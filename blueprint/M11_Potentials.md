# M11 Potentials
**discPot.** `E(s) = log s - (s-1) + (s-1)²/2` for `0 < s < 1`, `0` for `s ≥ 1`. `E' = (1-s)²/s` for `s<1`, `0` after (`= max(1-s,0)²/s`); `E'' = -(1-s²)/s²` for `s < 1`, `0` after (`= -max(1-s,0)(1+s)/s²`): both continuous on `(0,∞)`, so `E ∈ C²(0,∞)`
(at `s = 1` glue one-sided derivatives, or write `E'` with `max` and show `E(s) = -∫_s^1 max(1-r,0)²/r dr`). `discPot a ρ z = E(‖z-a‖²/ρ²)` (note `‖z-a‖ < ρ ↔ s < 1`), composition with the smooth `s(z) = |z-a|²/ρ²`.
Laplacian: `Δ(E∘s) = E''|∇s|² + E'Δs = (4/ρ²)(sE'' + E')`, and `sE''+E' = -(1-s²)/s + (1-s)²/s = -2(1-s)`. So `Δ = -(8/ρ²) max(1-s, 0)`. The function is radial about `a`: `ContDiffAt.laplacian_comp_norm_sq` and the invariance by translations.
Signs: `E ≤ 0` because `E' ≥ 0` and `E(1) = 0` (or `log s ≤ (s-1) - (s-1)²/2 + …`: monotonicity); `-(s-1)+(s-1)²/2 ∈ [0, 3/2]` for `s ∈ [0,1]` gives `neg_discPot_le` and `discPot_le_log`.
**linePot.** `η = |Im a|`, `s = √(1+y²)`, `X = x - Re a`.
* `lineDen_eq`: `(s+η)² - 1 = y² + η² + 2ηs`, `|z-a|² = X² + y² - 2 y Im a + η²`.
* `le_lineDen`: `s ≥ |y|` and `(s+η)² - 1 = y²+η²+2ηs ≥ (|y|+η)²`. `lineDen_pos`: `≥ η² > 0`. Smoothness: `s` smooth, `lineDen > 0`, `‖z-a‖² > 0` off `a`.
* Laplacian: `log‖z-a‖²` is harmonic. For `D = lineDen`: `D_x = 2X`, `D_xx = 2`, `D_y = 2y(1+η/s)`, `D_yy = 2 + 2η/s³`. `Δ log D = (ΔD)/D - |∇D|²/D²` and
  `4D - 4X² - 4y²(1+η/s)² = 4η²/s² + 8η/s` (use `s² = 1+y²`). So `Δ log D = 2η/(s³D) + 8η/(sD²) + 4η²/(s²D²)`.
* `neg_laplacian_linePot_le` (here `η₀` is the `η` of the statement): `D ≥ X² + |Im a|² = ‖x-a‖²`, so `|Im a|/D ≤ P := |Im a|/‖x-a‖²`. `D ≥ (|y|+|Im a|)² ≥ η₀²(1+|y|)² ≥ η₀²s²`; `|Im a|/D ≤ 1/(|y|+|Im a|) ≤ 1/(η₀ s)`.
  Total `(2 + 8/η₀² + 4/η₀) P/s³ ≤ (14/η₀²) P/s³`.
* `norm_sub_sq_le_lineDen`: `lineDen_eq`, `|Im a·y| ≤ ηs`. It gives `D > 0` for `z ≠ a`, also for real `a`, which is all that `contDiffOn_linePot`, `laplacian_linePot`, `linePot_nonpos`, `neg_linePot_le` need. `neg_linePot_le`: `D ≤ ‖z-a‖² + 4ηs`. `linePot_le_log`: `D ≥ (Im a)² > 0`, also for `z = a`. `neg_discPot_le` at `z = a` reads `-3/2 ≤ 0`.
All formulas were checked with sympy.

## Implementation notes
* `E` is the private `discProfile`, `E' = (1-m)²/m` and `E'' = 1 - 1/m²` with `m = min s 1`: their continuity on `(0,∞)` is then evident. The gluing at `s = 1` is `hasDerivAt_ite_le` (M09).
* `laplacian_discPot` uses Tau Ceti's Laplacian of a radial function, `laplacian_linePot` the partial derivatives (`laplacian_eq_add_of_hasDerivAt`), since `lineDen` is not radial.
* `lineDen_pos` (`Im a ≠ 0`) is not used in the other modules: `norm_sub_sq_le_lineDen` gives what is needed, also for real `a`.
