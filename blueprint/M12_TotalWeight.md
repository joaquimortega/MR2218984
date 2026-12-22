# M12 TotalWeight
Constants: `K₁` of (e) with `c = 1`, `(ε₁, K₂)` of (f), `d.C`, `d.ε`; `C₂` from `conditionII_iff`; `η₀ ∈ (0,1]` with `|Im a| ≥ η₀` for all `a ∈ Λ` with `ω|a| < |Im a|` (`IsBeurlingWeight.exists_le_abs_im`, M02).
Off `F` all potentials are `C²` (`Im a ≠ 0` for line points, since `ω ≥ 0`), so `Δ` of the sum is the sum (`TauCeti.laplacian_fun_sum`, `InnerProductSpace.laplacian_smul`, stated for `v • f`).
**exists_neg_laplacian_singularPart_le.** `ε₀ = min(ε₁, 1, d.ε/K, 1/K)`, `K = max K₁ K₂`.
* Line points: `∑ m_a(-Δ linePot) ≤ (14/η₀²) (1/s³) ∑ m_a |Im a|/‖x-a‖² ≤ (14C₂/η₀²)/s³`.
* Disc points: `∑_{‖z-a‖ < εq a} 8 m_a/(ε²q(a)²)`. For such `a`: `q a ≤ K₂ q z` and `q z ≤ K₁ q a`, so `1/(ε q a)² ≤ K₁²/(ε q z)²`, `‖a-z‖ ≤ εK₂ q z ≤ d.ε q z`, and the sum is
  `≤ (8K₁²/(ε² q z²)) n(z, d.ε q z) ≤ 8K₁² d.C/(ε² q z)`. If no such `a` exists the sum is `0`.
* If such an `a` exists, `|Im z| ≤ A(1+ω|Re z|)`: `|Im a| ≤ ω|a|`, `q a ≤ 1 + 2ω|a|`, `|y| ≤ |Im a| + q a ≤ 1 + 3ω|a|`; `|a| ≤ |Re a| + |Im a| ≤ |x| + q a + ω|a| ≤ |x| + 1 + 3ω|a|`, so
  `ω|a| ≤ ω|x| + ω(1+3ω|a|) + D ≤ ω|x| + ω|a|/2 + C` (`exists_le_mul_add`, `η = 1/6`): `ω|a| ≤ 2ω|x| + 2C`. `A` does not depend on `ε`.
**exists_neg_singularPart_le.** `a ∈ Λ`, `z` in the annulus, `ε₀` as above. `d.sum_log_le` bounds `Σ := ∑_{w ∈ near z (d.ε q z)} m_w log(q z/‖w-z‖) ≤ d.C q z`, all terms `≥ 0`; `z ∉ Λ`.
* Disc points `w` with `‖z-w‖ < ε q w`: as before `w ∈ near z (d.ε q z)`, `ε q w ≤ εK₂ q z ≤ q z`; `-discPot ≤ 2 log(εq w/‖z-w‖) ≤ 2 log(q z/‖z-w‖)`: total `≤ 2Σ`. The others vanish.
* Line points, near (`‖z-w‖ ≤ d.ε q z`): `|Im w| ≤ q w ≤ K₁ q z`, `s ≤ 1+|y| ≤ 2q z`: `1 + 4|Im w|s/‖z-w‖² ≤ (1+8K₁) q z²/‖z-w‖²` (`‖z-w‖ ≤ q z`). So `≤ log(1+8K₁) n(z, d.ε q z) + 2Σ`.
* Line points, far (`‖z-w‖ > d.ε q z`): `log(1+t) ≤ t`; `‖x-w‖ ≤ ‖z-w‖ + |y| ≤ (1+1/d.ε)‖z-w‖`. So `≤ 4s(1+1/d.ε)² ∑ m_w|Im w|/‖x-w‖² ≤ 8(1+1/d.ε)²C₂ q z`.
**exists_total_weight.** `ε = min` of the two `ε₀`; `A, K_L` from the first, `K_S` from the second; `Q, c, C` from `exists_regularization` with this `A`. `Φ = (β/c) Q + K_L √(1+y²) + singularPart ε F`, `β₀ = max 1 K_L`.
* Laplacian: `(β/c)ΔQ ≥ β/q ≥ K_L/q` in the region, `≥ 0` elsewhere; `K_L Δ√(1+y²) = K_L/s³`.
* Upper bound: potentials `≤ 0` off `F`, `√(1+y²) ≤ 2q`: `Φ ≤ (C/c)β q + 2K_L β q`.
* Annuli: `(β/c)Q ≥ β q`, second term `≥ 0`, third `≥ -K_S q`. `K = max` of the constants.
* Pole at `a ∈ F`: `Q`, `s` are continuous, so bounded near `a`; the potentials of the other points are `≤ 0`; `discPot_le_log`, `linePot_le_log` times `m_a`.

## Implementation notes
* `K = max K₁ K₂` and `ε₀` are given by `exists_comparison`, which is used for both theorems; the constant `A` is given by `exists_abs_im_le`.
* The sums over the line points and over the disc points are separate lemmas: `sum_neg_laplacian_linePot_le`, `sum_neg_laplacian_discPot_le` for the Laplacian, `sum_neg_linePot_le` (near and far points: `neg_linePot_le_near`, `neg_linePot_le_far`) and `sum_neg_discPot_le` on the annuli.
* On the annuli the disc points and the near line points are each bounded by `2Σ`, so the final constant has `4 d.C`.
* The filters are over the condition `ω|a| < |Im a|`, which is that of `singularPart`.
