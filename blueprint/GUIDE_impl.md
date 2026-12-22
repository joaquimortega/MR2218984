# Guide for implementers
Replace the `sorry`s of your files by proofs, following `blueprint/Mxx_*.md`. Statements are frozen at tag `scaffold-reviewed`
(`python3 scripts/check_statements.py scaffold-reviewed .` must report no change). You may add helper lemmas (private, or with a docstring) and
split files. If a frozen statement is false, unprovable or has an unused hypothesis, stop on it and report precisely; never weaken it.
No sorry left in what you report as done, no axiom, admit, native_decide, `maxHeartbeats` above 800000, no linter suppression
(`set_option linter…`, `have _ := h`, `_h`): fix the code. Search Mathlib and `.lake/packages/TauCeti` first (grep); sibling projects
(`/data/lean/papers-lean/MR1682065`, `MR1655834`, `MR2036925`, …; Apache-2.0, READ ONLY) may be copied with a provenance line.
Before importing a Tau Ceti module check that `.lake/packages/TauCeti/.lake/build/lib/lean/TauCeti/….olean` exists (not all are compiled); otherwise copy the lemma with a provenance line.
Record deviations in "Implementation notes" at the end of the module document; mistakes of the *paper* there too, tagged NOTEBOOK.
Mechanics: work only in your own worktree and branch. Build single modules with `scripts/lbuild BeurlingInterpolation.Name`, or elaborate one scratch file with
`scripts/lbuild --lean scratch/x.lean` (memory-capped, one build at a time for the whole project, so keep each run short: develop one lemma at a time in a small scratch file
that imports only what it needs, and do not rebuild everything). Never plain `lake build`, never `lake update/clean/cache`; never modify `.lake/packages`, `Defs.lean` or siblings.
Scratch files in `scratch/` (gitignored). Stage files by name, commit after every proved lemma or two (a usage limit may interrupt you), do not push. Commit messages end with
`Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`.
Style: `public` files of the module system: helper definitions that other files unfold must be exposed; Mathlib naming; every public declaration has a docstring; `↦`, not `=>`.
Final report: per declaration proved / not proved (why), statement problems, last build lines, check_statements output.
