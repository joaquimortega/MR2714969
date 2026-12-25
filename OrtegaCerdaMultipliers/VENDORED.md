# Vendored library

**In this project** the files that the library shares with the one of MR2439653 (44 files) are the Lean v4.37.0-rc2 versions of
MR2439653, and the other 12 files are those of MR1340337: see `../VENDORED.md`. The text below is the history of the copy in MR1340337.

This directory is a copy of the library `OrtegaCerdaMultipliers` from the companion formalization of
J. Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates*, Rev. Mat. Iberoam. 18 (2002):
https://github.com/joaquimortega/MR1949832, commit `4aa833effea581fa4a511772c4f55e3666b53930`,
refreshed (2026-11-04) with the lint fixes of commit `c8916e6d0343bff5b9107c77cb64aba4550f1ddb`:

* every file except `Main.lean` and `Theorem3.lean` is a copy of `c8916e6` (these files did not change
  between `4aa833e` and `0b811f4`, the last commit before the lint fixes);
* `Main.lean`, `Theorem3.lean` and the root `OrtegaCerdaMultipliers.lean` are those of `4aa833e`
  (later versions import the vendored `OrtegaCerdaSeip`, see the note below), with the changes of
  `c8916e6` to `Theorem3.lean` ported (`lintegral_ball_divMeasure_le` and
  `isWeakDbarSolMeasure_sum_mul` lose hypotheses their proofs do not use).

It is vendored so that this repository builds with Mathlib as its only dependency. Do not edit it here.
To update it, copy `OrtegaCerdaMultipliers/` and `OrtegaCerdaMultipliers.lean` from that repository.
Only `BerndtssonOrtegaCerda/Uniform/Theorem6Unconditional.lean` imports it.

**Note (2026-11-02).** From MR1949832 commit `503f1af` on, `OrtegaCerdaMultipliers` also imports a vendored subset of the library `OrtegaCerdaSeip` (github.com/joaquimortega/MR1682065), which proves `OC.TheoremOCS` and makes MR1949832's Theorem 3 unconditional. A refresh of this copy from such a commit must also copy `OrtegaCerdaSeip/` and `OrtegaCerdaSeip.lean` and declare that library in `lakefile.toml`. The copy here (`4aa833e`) predates that change and is sufficient for this project, which only uses `OC.theorem2_uniform`.

## Compatibility update for Lean/Mathlib v4.36.0 (2026-11-25)

The files were brought to Lean/Mathlib v4.36.0 with the port made upstream (MR1949832, commit
`be11cad`, the last commit before that project's final quality pass): every file identical to
`c8916e6` was replaced by its ported version, and the port diff was applied to `Theorem3.lean` by
a 3-way merge. The changes are mechanical (deprecation renames, elaboration-order and timeout
fixes; the two `set_option maxHeartbeats` were removed by restructuring the proofs); no
statement changed.
