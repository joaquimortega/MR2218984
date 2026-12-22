# M13 Dbar
The interface is **exists_holomorphic_lintegral_sub_le** (`Dbar/Solve.lean`): for `Ω` open, `ψ ∈ C²(Ω)`, `0 < 4Λ ≤ Δψ` and `G ∈ C¹` with `∫_Ω |∂̄G|² e^{-ψ}/Λ < ∞` there is `H` holomorphic in `Ω` with `∫_Ω |G-H|² e^{-ψ} ≤ ∫_Ω |∂̄G|² e^{-ψ}/Λ`.
The mathematical content is that of the companion project MR1655834; the proofs have been rewritten with the Wirtinger derivatives, the weak derivatives and Weyl's lemma of Tau Ceti and with the test functions `𝓓(Ω, ℂ)` of Mathlib.

Write `∂ = wirtingerDeriv · · 1`, `∂̄ = conjWirtingerDeriv · · 1` (`dbar_eq_conjWirtingerDeriv`: the `dbar` of the statements is `∂̄`).
1. *Bochner–Kodaira* (`Dbar/Wirtinger.lean`, `conjWirtingerDeriv_sub_wirtingerDeriv_eq`). For `γ` complex and `ψ` real, of class `C²`, and `q = ∂γ + γ∂ψ`, pointwise
   `∂̄(γ conj(∂̄γ) e^ψ) - ∂(γ conj(q) e^ψ) = (|∂̄γ|² - ¼Δψ|γ|² - |q|²) e^ψ`. It uses `∂̄∂ψ = Δψ/4` (`conjWirtingerDeriv_wirtingerDeriv_ofReal`).
   The integrals of `∂̄A` and `∂A` over `Ω` vanish if `A` is `C¹` with compact support in `Ω` (`setIntegral_conjWirtingerDeriv_eq_zero`, `setIntegral_wirtingerDeriv_eq_zero`).
2. *A-priori inequality* (`Dbar/Hormander.lean`, `setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq`). Integrate 1 and omit `|q|²`: `∫_Ω Λ|γ|² e^ψ ≤ ∫_Ω |∂̄γ|² e^ψ` for the test functions `γ`.
3. *Duality* (`Dbar/Duality.lean`). `exists_norm_le_forall_inner_eq`: if `‖Tγ‖ ≤ ‖Sγ‖` for all `γ`, for each `f` there is `u` with `‖u‖ ≤ ‖f‖` and `⟪u, Sγ⟫ = ⟪f, Tγ⟫` (extension of a bounded functional, Tau Ceti's `LinearMap.exists_comp_eq_of_norm_le`, and Riesz).
   With `Sγ = a ∂̄γ`, `Tγ = bγ` in `L²(Ω)`: if `‖bγ‖ ≤ ‖a ∂̄γ‖`, then `∂̄(au) = bf` has a weak solution with `‖u‖ ≤ ‖f‖` (`exists_hasWeakConjWirtingerDerivOn_of_eLpNorm_le`).
4. *Hörmander's theorem* (`exists_hasWeakConjWirtingerDerivOn_lintegral_le`): 3 with `a = e^{ψ/2}`, `b = √Λ e^{ψ/2}`, `f = g/b`; the hypothesis is 2, and `U = au`.
5. *Conclusion.* 4 with `g = ∂̄G` gives `U`; `G` is a weak solution too, so `∂̄(G-U) = 0` weakly, and `G-U` is a.e. equal to a holomorphic `H` by Weyl's lemma (Tau Ceti).
