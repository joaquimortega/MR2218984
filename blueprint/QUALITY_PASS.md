## Quality pass (Tau Ceti filters)

Final pass (22 December 2026) on the finished formalization, with the criteria of the companion projects (library duplicates, project
duplicates, hypotheses and imports, proofs, names and docstrings, blueprint). Two agents worked at the same time: part A on Weight, Counting,
Separation, Schwarz, Stable, Necessity, Outer and Carleson; part B on the other files.

Mechanical checks on the final tree:

* no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`, `maxHeartbeats` in `BeurlingInterpolation/`;
* `#print axioms` of all the public theorems outside `Dbar/`: only `propext`, `Classical.choice` and `Quot.sound`;
* the library builds without warnings with the Mathlib standard linter set (`unusedVariables.analyzeTactics`, `longFile = 1500`); `linter.flexible`, run by hand on every file, gives no warning;
* `#lint in BeurlingInterpolation`: 0 errors;
* no line is longer than 100 characters, no file longer than 610 lines, no declaration longer than 75 lines;
* `scripts/extract_statements.py` and `scripts/make_challenge.py` regenerate the comparator files byte for byte, and `lake comparator` accepts the 11 main theorems (`comparator/last_run.log`).

### Part A

- **Q1, library duplicates: changed.** The private Blaschke lemmas of Schwarz are replaced by `TauCeti.blaschkeFactor` and its lemmas; also from
  Tau Ceti: `iteratedDeriv_pow_sub_smul_self`, the Cayley map `bijOn_I_mul_one_add_div_one_sub_ball`, `UpperHalfPlane.coe_sub_conj_ne_zero`, the nonnegativity
  and integrability of the Poisson kernel (Outer), `Finite.exists_pos_forall_le_of_pos` (Counting, Carleson), `dist_le_dist_conj_of_im_nonneg`; and
  `AnalyticAt.star_star`.
  `exact?` was run on 16 general-purpose statements (400000 heartbeats): 11 searches finished without a match and 5 timed out. For one of the 11 a text search did find
  a Tau Ceti lemma, now used, so "no match" is not a proof of absence.
- **Q2, project duplicates: changed.** New public helpers replace repeated inline proofs. Weight: `apply_norm_le_weight`, `apply_norm_le_bigWeight`,
  `IsBeurlingWeight.exists_le_add_add`. Counting: `Variety.mult_pos`, `Variety.near_mono`, `Variety.norm_sub_pos_of_mem_near_erase`, `Variety.log_div_norm_sub_nonneg`,
  `ConditionI.exists_sum_le`. Schwarz: `norm_sub_conj_sq`, `norm_sub_conj_comm`, `norm_ofReal_sub_conj`, `sub_conj_ne_zero`; the private `jensen_of_conformal` is the common proof of
  `jensen_disc` and `jensen_halfPlane`.
- **Q3, hypotheses and imports: checked.** The unused-argument linters are silent. Each Tau Ceti and project import was removed in turn: all are needed.
- **Q4, proofs: changed.** Longest declaration: 73 lines, docstring included (`sum_log_le_of_annulus`); `jensen_halfPlane` went from 118 to about 30. The splits have named private helpers
  (`ConditionI.exists_separation_radii`, `attainedValues` and `iUnion_attainedValues` for the Baire argument, `exists_abs_integral_poisson_sub_le`, `sum_im_div_sq_le`, …).
- **Q5, names and docstrings: changed.** Every declaration has a docstring, also the private ones and the fields of `LocalData`.
- **Q6, blueprint: changed.** M01–M08 describe the final proofs; the identifiers in them were checked by script.

Two statements differ from the tag `scaffold-reviewed`, both of helpers that were private: `ConditionI.exists_sum_le` moved from Separation to Counting and is public,
and `isClosed_values` (Stable) is now `isClosed_attainedValues`, stated for the named set.

### Part B

- **Q1, library duplicates: changed.** `Dbar/` (1125 → 558 lines): the Wirtinger calculus, weak solutions, test functions and duality, first vendored from the companion project MR1655834, are replaced by library
  versions: Tau Ceti's `wirtingerDeriv`, `conjWirtingerDeriv`, `HasWeakConjWirtingerDerivOn` with Weyl's lemma, `LinearMap.exists_comp_eq_of_norm_le`, and Mathlib's test functions `𝓓(Ω, ℂ)`. The
  project's `dbar` is related to Tau Ceti's by `dbar_eq_conjWirtingerDeriv`. `laplacian_finsetSum` is now `TauCeti.laplacian_fun_sum`; the Laplacians of radial functions use
  `ContDiffAt.laplacian_comp_norm_sq`. Not replaced: `laplacian_log_one_add_norm_sq_of_analyticAt` of Tau Ceti, whose module is not compiled in our packages. No library version was found of the gluing lemma `hasDerivAt_ite_le`.
- **Q2, project duplicates: changed.** Shared helpers in Laplacian (`hasDerivAt_sqrt_const_add_sq`, `hasDerivAt_div_sqrt_const_add_sq`, `contDiffOn_two_of_hasDerivAt`, each proved three times before), Potentials
  (`contDiffAt_discPot`, `contDiffAt_linePot`), Regularization, TotalWeight and Complements; the helpers of part A are used everywhere. Unused lemmas deleted (the vendored ones, and `lineDen_pos`).
- **Q3, hypotheses and imports: changed.** The unused-argument linters are silent. In each file every Tau Ceti and project import and every opened namespace was removed in turn, and what was not needed is deleted.
- **Q4, proofs: changed.** `exists_regularization`, `tendsto_zero_of_lintegral_div_lt_top`, `remark6` and Hörmander's theorem are split into named steps.
- **Q5, names and docstrings: changed.** Every public declaration has a docstring; the module docstrings were corrected.
- **Q6, blueprint: changed.** M13 is rewritten; M09–M12, M15, M16 and M18 have implementation notes; the names in the documents were checked by script.

Relative to the tag `scaffold-reviewed` no statement changed; 82 are removed: the 80 vendored lemmas of `Dbar/`, `laplacian_finsetSum` and `lineDen_pos`.
