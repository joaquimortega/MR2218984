# M05 Stable
* **exists_subseq_tendsto_iteratedDeriv**: `TauCeti.montel` with `Ω = univ` (`IsLocallyBoundedOn` from `hB`), and `TendstoLocallyUniformlyOn.iteratedDeriv` (Tau Ceti, `Analysis/Complex/IteratedDeriv.lean`), evaluated at a point.
  The bound passes to the limit (`le_of_tendsto`, `l = 0`).
* **exists_interpolates_of_finset**: `F_n = X.near 0 n`, solutions `f_n`; for fixed `a ∈ Λ`, `l < m_a`, `a ∈ F_n` for `n ≥ ‖a‖`, so the sequence `iteratedDeriv l f_{φ n} a/l!` is eventually constant `= v a l`.
* **IsInterpolating.exists_stable**. Banach space `E = ValueSpace X = lp (fun a : X.support ↦ PiLp 1 (fun _ : Fin (X.mult a) ↦ ℂ)) ∞`, with the norm `sup_a ∑_l |v_a^l|`.
  `K_n = attainedValues p X n = {v ∈ E : ∃ f entire, ‖f‖ ≤ n e^{n p}, f interpolates v}`.
  1. `⋃ K_n = E` (`iUnion_attainedValues`): `v` bounded has the growth (2) with `α = 1` (`p ≥ 0`); `f ∈ A_p`: `‖f‖ ≤ e^{A+Bp} ≤ n e^{np}` for `n ≥ max(e^A, B)`.
  2. `K_n` closed (`isClosed_attainedValues`): `v_j → v` in `E`, `f_j` as above; the subsequence of the first lemma (majorant `n e^{np}`, locally bounded by `hp`) converges to `f`; coordinates of `v_j` converge.
  3. `nonempty_interior_of_iUnion_of_closed`: `ball v₀ ε ⊆ K_n`. For `‖v‖ ≤ 1` (`exists_valueSpace_norm_le_one` makes `v` a point of `E`): `v₀ + (ε/2)v` and `v₀` are in `K_n`; `f = (2/ε)(f₁ - f₀)` interpolates `v`, `‖f‖ ≤ (4n/ε) e^{np}`. `M = max(n+1, 4n/ε)`.
  `iteratedDeriv` is linear on entire functions (`iteratedDeriv_fun_sub`, `iteratedDeriv_const_mul_field`).
* **lemma3**: `exists_stable` for `v a' l = [a' = a ∧ l = 0]` and `[a' = a ∧ l = m_a - 1]`: the sums are `≤ 1`; `M` natural by `Nat.ceil`, `p ≥ 0`.
