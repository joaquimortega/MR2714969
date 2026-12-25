# Vendored libraries

The libraries below come from the formalizations of the five papers that came out of the thesis, and from those of two later
papers (MR2439653, MR2754834), all by the same author and under the Apache 2.0 license. They are copies: the sibling repositories were not modified. The toolchain here is Lean /
Mathlib `v4.37.0-rc2`.

| Library here | Sibling repository | Commit | Files taken | Modified in the port |
|---|---|---|---|---|
| `BrunaOrtegaCerda` | https://github.com/joaquimortega/MR1612330 | `2c01c60` | the whole library: 51 files and the root file | 14 |
| `CharpentierOrtegaCerda` | https://github.com/joaquimortega/MR1405591 | `70df5e7` | the whole library: 33 files and the root file | 3 |
| `BerndtssonOrtegaCerda` | https://github.com/joaquimortega/MR1340337 | `2d0a020` | the whole library: 40 files and the root file | 4 |
| `OrtegaCerdaMultipliers` | https://github.com/joaquimortega/MR2439653 and MR1340337 | `d15366b`, `2d0a020` | see below: 44 + 12 files | see below |
| `BeurlingDensity` | https://github.com/joaquimortega/MR1655834 | `bfc86e0` | the whole library: 52 files and the root file | 13 |
| `FiniteRiemannSurfaces` | https://github.com/joaquimortega/MR2439653 | `d15366b` | `Disc/*.lean` and their imports inside the library: 45 files | 2, and a new root file |
| `ZeroSetsBidisk` | https://github.com/joaquimortega/MR1611181 | `cb24cf6` | the whole library: 40 files and the root file | 0 (already v4.37) |

Libraries of the siblings that are subsets of the ones here are not copied: `OrtegaCerdaMultipliers` of MR1612330 and
`BerndtssonOrtegaCerda` of MR1655834. The users of those subsets (`BrunaOrtegaCerda`, `BeurlingDensity`) build against
the larger libraries; the public declarations of the MR1655834 subset are all in the copy of MR1340337.

## `OrtegaCerdaMultipliers`

* **From MR2439653** (44 files, unchanged; already v4.37; that project took them from MR1949832, commit `dfa122b`): all the
  files of its library.
* **From MR1340337** (12 files): `Doubling/LineMeasure`, `Foundations/LocalEstimates`, `Foundations/Weyl`, `Line/Basic`,
  `Line/Partition`, `Line/Potential`, `Main`, `Partition/Properties`, `Potential/GlobalKernels`, `Theorem1`, `Theorem3`,
  `Theorem5`. Two of them were modified: `Doubling/LineMeasure` and `Theorem1` (two renamed lemmas).
* The root file is the one of MR1340337 with the three files that only MR2439653 has (`Doubling/AbstractBase`,
  `ModelKernelsBase`, `Multiplier/Assembly`).

Statements that differ from the MR1340337 copy, all with fewer hypotheses (the version of MR2439653 is used):

* no `[TopologicalSpace.SeparableSpace X]` in `IsLocDoublingM.lemma3`, `IsLocDoublingM.lemma3_paper`, `lemma3_quant`;
* `dyadic_sum_le` without `hr`; `ennreal_thm4_bounds` without `hC`; `Prop2.sepColoring_generic` without `hρ`;
  `prop2_disc_unif` without `hab`;
* `HDisc.isOpen_iff_hypDist` writes `.val` instead of `.1` (same term).

Public declarations of the MR1340337 copy that are not in the merged library (the newer files moved, merged or removed
them; nothing here uses them): `M03b.dist_ofReal_ofReal`, `M03b.measurableEmbedding_ofReal`, `HDisc.hypDist_radial'`,
`mk_exp_mul_log_eq_rpow`, `testFunction_facts`, `l4_rect_subset_ball`, `Reg.laplacian_testFunction`,
`measClassDisc_of_hypArea`, `Prop2.measClassDisc_of_hypArea_aux`, `measurableSet_goodSet_disc`, and
`Thm2.{cosh_le_two_of_le_one, hasCompactSupport_laplacian, hypArea_lt_top_of_isCompact,
integrable_mul_of_tsupport_subset_real, isLocallyDoublingDiscWith_hypArea}`.

## Changes made in the port

Only proofs, imports and comments changed; no statement or definition of the other libraries was edited.

* `MemLp` is now `inhmgELpNorm f p μ < ∞` in Mathlib: proofs go through `memLp_iff_eLpNorm_of_ne_zero` and
  `MemLp.eLpNorm_lt_top` (`BrunaOrtegaCerda`, `BerndtssonOrtegaCerda`, `BeurlingDensity`).
* `∏ᶠ u, (· - u) ^ d u` is now folded as `Function.factorizedRational d`: two `change` steps
  (`CharpentierOrtegaCerda/OneVar/Factorization`).
* `BeurlingDensity/SamplingNecessity/PointRemovalAux`: a private lemma allows `p = 0`, where the new `MemLp` is no longer
  `eLpNorm < ∞`; that case is now proved separately.
* `OrtegaCerdaMultipliers`: the two renamed lemmas above.
* `FiniteRiemannSurfaces/Disc/Dbar` and `Disc/Nodes`: `import OrtegaCerdaMultipliers` became
  `import OrtegaCerdaMultipliers.Theorem2`, because the root file here is not a `module` file.
* One module docstring (`BrunaOrtegaCerda/Zeros/Theorem53`) describes the new `MemLp`.

**A change of meaning that comes from Mathlib.** The text of the statements with `MemLp` is the same, but the new `MemLp`
differs from the old one at the exponent `p = 0` (it asks for a support of finite measure). Statements with an exponent
`ENNReal.ofReal p` only see this for `p ≤ 0`.

* `BrunaOrtegaCerda/Harmonic/{LayerCake,Maximal,Tent}` are now `module`s: the challenge file of the comparator needs it for
  the definition of the cone integral. Nothing else changed in them.

* Names deprecated in the Mathlib used here were replaced by the new ones, in the places that gave a warning, in
  `BrunaOrtegaCerda`, `CharpentierOrtegaCerda`, `BerndtssonOrtegaCerda` and `BeurlingDensity`. No statement changed.

## Single files

* `TesiOrtegaCerda/Foundations/Schatten.lean`: from https://github.com/joaquimortega/MR2754834,
  `FockHankel/Schatten.lean` and the definition `MemSchatten` of `FockHankel/Defs.lean`. The namespace, the imports
  and the module docstring changed, and one unused lemma (`MemSchatten.comp_comp`) was removed.
