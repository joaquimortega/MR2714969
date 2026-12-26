# Quality pass (Tau Ceti filters)

Pass of December 2026 on the finished library (`TesiOrtegaCerda/`), by three agents on disjoint folders and the coordinator. The copied
libraries (`VENDORED.md`) had their own pass in their projects; here only deprecated names were replaced in them.
No main statement and no definition changed: a script compared the statements of the 132 main theorems and all the definitions before and
after the pass.

## Q1, Q2. Duplicates
Found by reading and by a search of identical statements; there was no systematic comparison with Mathlib.
* The evenness of the mollifying kernel had been proved three times: now `Foundations/Mollifier.lean`.
* `Chapter3/Bergman`: `rho_triangle`, `lintegral_eq_bergmanNorm_rpow`, `mobius_eq`, `mobius_mem`, `mobius_mem_disc` repeated other
  lemmas. New common lemmas `InterpolatesWith.mono`, `SeparatedBy.sub_le_rho_map`, `SeparatedBy.injOn_map`.
* `Chapter2/Bounded`: the compactness of the torus and the monotonicity and openness of the corners come from `CharpentierOrtegaCerda`;
  a sequence of radii, from Mathlib; the continuous extension to the bidisc is one lemma.
* `Chapter1/Remarks` had copies of private lemmas of `Chapter1/Results` on pseudo-hyperbolic discs, which are now public.
* `Chapter1`, `Chapter2/Growth`: the continuity of the mollification is one lemma; small lemmas replaced by those of Mathlib
  (`mem_ball_zero_iff`, `Real.rpow_add_one`) and of `OrtegaCerdaMultipliers` (area of a disc).

Helpers that were not used anywhere were deleted (about a dozen; found by name).
* Left: the mollification `moll` is defined in `Chapter3/OhsawaRegularization` and in `Chapter3/Interpolation/Smoothing`, with the
  arguments in a different order and lemmas under different hypotheses.

## Q3. Hypotheses
`#lint` (`unusedArguments`) found four instance arguments that were not used, in helpers of `Chapter1/Quoted/CoifmanMeyerStein` and
`Chapter2/Bounded/DiscGreen`: removed. Not checked: hypotheses that are used but follow from others.

## Q4. Section variables
No finding (build and `#lint` are clean).

## Q5. Long proofs
37 proofs had more than 100 lines (the longest, 203). All were split into lemmas with a docstring; none has more than 100 now.

## Theorems 1.2 and 1.3 of chapter 0 (added after the pass)
Six new files (`CechH2`, `Contractible`, `DomainOfHolomorphy`, `Hypersurface`, `Reduced`, `Theorem13`) under the same rules. The old
`theorem1_2`, with the solvability of `∂̄` as hypothesis, is now `theorem1_2_of_dbarSolvable`; the other old statements did not change.

## General data (M50, M51; added on 26 December 2026)
* New: `Foundations/Dilation`, `Chapter0/{SquarefreePart,ComponentsDefs,Components/,Singular/}`, `Chapter2/Bounded/{FormDefs,Form/}`, `Chapter2/Andersson/{CurrentDefs,Current/,PlurisubharmonicDef}`,
  `Chapter3/{SubharmonicPlane,Interpolation/{WeightDefs,Prop44Radius,Prop44General}}`. No old statement of a main theorem changed.
* Duplicates: the private lemmas of `Reduced` on the square-free part, needed again for the components, are in `SquarefreePart`. `Andersson.IsPlurisubharmonicOn` is equivalent to the definition of PaperLib (`isPlurisubharmonicOn_iff`).
* Left: `subharmonic_scale` (`SubharmonicPlane`) is a case of `isSubharmonicOn_affine` (`Current/Plurisubharmonic`).
* One proof of more than 100 lines was split. `Current/Plurisubharmonic` uses `import all` of `Complements/GaussMeasure`, for a definition that is not exposed there.

## Mechanical checks on the final tree
* `scripts/lbuild TesiOrtegaCerda TesiOrtegaCerdaChallenge TesiOrtegaCerdaSolution`: no error; the only warnings are the intended
  `sorry`s of the challenge file. The library is linted with the Mathlib standard set (`weak.linter.mathlibStandardSet`,
  `unusedVariables.analyzeTactics`, `longFile = 1500`).
* `#lint in TesiOrtegaCerda`, 14 linters: 0 errors in 2560 declarations, plus 1361 automatically generated ones.
* `#print axioms` of the 163 main theorems: `propext`, `Classical.choice`, `Quot.sound`.
* No `sorry`, `axiom`, `native_decide`, `set_option`, `nolint`, `maxHeartbeats` or `have _ :=` in the library.
* No line has more than 100 characters; the longest file has 1108 lines. `scripts/check_binders.py`: 0 binders to review.
* `scripts/check_constants.sh`: the 586 constants in the statements of the 163 main theorems are the same in the challenge file and in
  the library.
* `lake comparator` accepts the 163 theorems, in one run (`comparator/last_run.log`).
