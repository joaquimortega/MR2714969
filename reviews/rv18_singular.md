# rv18. Final review of part F of M50: Theorem 1.3 of chapter 0 with singular cohomology
26 Dec 2026. Independent review: I wrote neither the plan, nor the proof, nor the first review (rv17). Read: `Chapter0/Singular/{Defs,Cochains,Affine,Cech}.lean` (`Cochains` in the version with `singularH2Zero_iff_isZero_homology`), part F of `blueprint/M50_GeneralData.md`, the changed documents, the definitions of Mathlib and Tau Ceti that are used, and chapter 0 of the thesis. Lean was not run.

**Result.** No blocker. The definition is the standard one, the statements are right and not vacuous, the proof on paper is complete, its signs are right, and the files follow it. One must-fix finding (S1): the documents attribute to the thesis a word that it does not contain. The others are minor.

## Must fix
**S1. "With singular cohomology, as in the thesis": the thesis does not say which cohomology.** Its words are "el segon grup de cohomologia entera sigui 0 (`H²(Ω, ℤ) = 0`)"; the chapter names no theory, neither singular nor Čech. For open sets of `ℂⁿ` all the usual theories agree, so the singular group is a fair reading, but it is our reading.
* `README.md`, first item of "Not formalized, or restricted". *Text:*
  > Ch. 0, Theorem 1.3: the thesis asks `H²(Ω, ℤ) = 0` and does not say in which cohomology. The theorem is proved with singular cohomology (`theorem1_3_singular`, `theorem1_3_components_singular`; by `singularH2Zero_iff_isZero_homology` the condition is the usual one) and with Čech cohomology (`theorem1_3`, `theorem1_3_components`). Proved: if the singular `H²(Ω, ℤ)` is zero, so is the Čech group; the converse, which is not needed, is not formalized.
  > Convex and contractible sets satisfy both conditions (`cechH2Zero_of_convex`, `singularH2Zero_of_contractibleSpace`), so the theorem holds in balls and polydiscs without conditions.
* `Singular/Cech.lean`, docstring of `theorem1_3_singular` (it is copied to the challenge file). *Text:* "**Theorem 1.3**, with singular cohomology: if `Ω` is pseudoconvex and `H²(Ω, ℤ) = 0`, every analytic set …".
* `M50_GeneralData.md`, table, row F: "`H²(Ω,ℤ) = 0` in singular cohomology" (delete ", as in the thesis"). In "**Statement.**": "holds if the singular group `H²(Ω,ℤ)` is zero" for "holds with the hypothesis of the thesis".
* `NOTEBOOK.md:13`, last sentence. *Text:* "The thesis does not say which cohomology `H²` is: the theorem is proved for the singular one (`theorem1_3_singular`), and the proof passes to Čech cohomology (`cechH2Zero_of_singularH2Zero`)."

## Minor
**S2. Two different conditions are now called `H²(Ω, ℤ) = 0`.** The docstrings of `theorem1_3`, `theorem1_3_divisor`, `theorem1_3_components`, `cousinTwo_of_cechH2Zero`, `cechH2Zero_of_contractibleSpace` and `cechH2Zero_of_convex` say `H²(Ω, ℤ) = 0`, and the hypothesis is `CechH2Zero`; `theorem1_3_singular` uses the same words for `SingularH2Zero`. *Text:* in the six docstrings, and in the headers of `Theorem13.lean`, `CechH2.lean` and `Defs.lean`, write `Ȟ²(Ω, ℤ) = 0`, as `Contractible.lean` does in its header. In `Chapter0.lean`:
"`CechH2`: the first Cousin problem and `Ȟ²(Ω, ℤ) = 0` (Čech cohomology) solve the second one." "`Contractible`: `Ȟ²(Ω, ℤ) = 0` for contractible sets, for example convex ones." "`Theorem13`: Theorem 1.3 in pseudoconvex sets with `Ȟ²(Ω, ℤ) = 0`."

**S3. Convex sets and the singular condition.** The docstring "Contractible spaces, for example convex sets, satisfy the condition" is false for the empty set, which is convex and not contractible (it does satisfy the condition). README says that convex sets satisfy both conditions; for the singular one there is no theorem on convex sets. *Text of the docstring:* "Contractible spaces, for example nonempty convex sets, satisfy the condition." This is enough. A `singularH2Zero_of_convex`, with the empty case apart as in `cechH2Zero_of_convex`, would make the sentence of the README a theorem.

**S4. Docstrings that say less than the statement.**
* `SingularH2Zero.exists_small`: the hypothesis and the degree are missing. *Text:* "**F4.** If `H²(X, ℤ) = 0`, a 2-cochain that is a cocycle on the simplices subordinate to an open cover is a coboundary on them."
* `singularH2Zero_iff_isZero_homology`: add "`ULift ℤ` is `ℤ` in the universe of `X`."
* `exists_cochains` (private). *Text:* "**F2 to F4.** From `e_ab`, with `de_bd - de_ad + de_ab = 0` on the 1-simplices in `W_a ∩ W_b ∩ W_d`, to 1-cochains `φ_a` that are cocycles on `W_a`, with `φ_b - φ_a = de_ab` on the 1-simplices in `W_a ∩ W_b`."
* `exists_primitive`. *Text:* "**F5.** If `φ` is a cocycle on the 2-simplices in the convex set `C`, there is `K` with `φ([x, y]) = K(y) - K(x)` for the affine 1-simplices with vertices `x, y ∈ C`."
* `affineSimplex_zero`. *Text:* "An affine simplex of dimension `0` has the constant value `p 0`."

**S5. The new theorem `singularH2Zero_iff_isZero_homology` is not in the texts.** The old sentences are true, but this is the stronger evidence, because it uses only definitions of Mathlib, and it is the one that comparator checks.
* Header of `Singular/Defs.lean`. *Text:* "The definition is written without categories; `singularH2Zero_iff_isZero_homology` (`Singular/Cochains.lean`) says that it is the vanishing of the cohomology in degree 2 of `Hom(C_•(X), ℤ)`, with the singular chains of Mathlib, and `singularH2Zero_iff_isZero` that it agrees with the singular cohomology of Tau Ceti."
* `M50_GeneralData.md`, last sentence of "**Definition**". *Text:* "It is the usual definition of `H²(X;ℤ) = 0`, written without categories: `singularH2Zero_iff_isZero_homology` proves that it is the vanishing of the cohomology in degree 2 of `Hom(C_•(X), ℤ)`, with the singular chains of Mathlib, and `singularH2Zero_iff_isZero` that it agrees with the singular cohomology of Tau Ceti."
* `TABLE.md`, row of Theorem 1.3: after `cechH2Zero_of_singularH2Zero` add `singularH2Zero_iff_isZero_homology`, `singularH2Zero_of_contractibleSpace`.

**S6. `TABLE.md`, the same row, column "Origin".** Part F is in M50. *Text:* "new, M41, M50, M00".

**S7. `M50_GeneralData.md`, title and line 3.** *Title:* "M50. General weights, general currents, divisors with components, singular cohomology". *Line 3:* "Reviewed in `reviews/rv15_M50_plan.md` (findings F1-F11 applied here); part F in `reviews/rv17_final_general.md`, section "Part F"."

**S8. `M50_GeneralData.md`, "Searched".** "Tau Ceti has the small singular chains and the singular cohomology, not the comparison with the Čech group" is true but leaves out the nearest result: the Čech–singular double complex of an open cover, whose total complex computes the singular homology. *Text:* "Tau Ceti has the small singular chains, the singular cohomology, and the Čech–singular double complex of an open cover for homology (`quasiIso_cechTotalAugmentation`), not the comparison of the groups `H²` in cohomology".

**S9. `blueprint/README.md`, row of M50.** The new folder is missing. *Text:* content: "general data in 4.4 of chapter 3, 1.4 and 2.5 of chapter 2, 1.3 of chapter 0 (divisors with components; singular cohomology)"; Lean: add `Chapter0/Singular/`.

**S10. `M41_CousinGeneral.md`.** In the definition of `Ȟ²`, "the direction that is needed" does not say which one. *Text:* "(a standard fact, not formalized; that `Ȟ²(Ω,ℤ) = 0` if the singular group is zero is proved in `M50_GeneralData.md`, part F)". Last line of the file: add "Singular cohomology: `M50_GeneralData.md`, part F."

**S11. `NOTEBOOK.md:16`, remark on the ball and the polydisc.** It speaks only of Čech cocycles. *Text:* add at the end "For singular cohomology it is `singularH2Zero_of_contractibleSpace`, from Tau Ceti."

## Condition before the commit
README and `formalization.yaml` say that comparator accepts the 162 theorems. While I wrote this, the run for the present list was in progress: the log showed 0 different constants and 0 errors of `#lint`, and comparator had not ended. The sentences are true only when it ends with "okay", and only if no source changes after it: S1-S5 change docstrings, some of them copied to the challenge file, so after them the challenge file must be generated and checked again.

## Checked and right
**Definitions.**
* `StdSimplex ℝ (Fin (n+1))` of Mathlib: nonnegative weights with sum 1; for a finite index set its topology is the one induced by `ℝ^{n+1}` (`topologicalSpace_eq`). So `C(StdSimplex ℝ (Fin (n+1)), X)` are the singular `n`-simplices.
* `singularFace i` is the composition with `StdSimplex.map i.succAbove`: the vertices go to those different from `i`, in order. It is the face that Mathlib uses (`toSSetObjEquiv_δ_apply`).
* `singularCoboundary`: signs `(-1)^i`, `i = 0, …, n+1`. `SingularH2Zero`: cochains on `Fin 3`, cocycle condition on `Fin 4`, primitive on `Fin 2`: degree 2, with the right neighbours. The chains are not normalized, as usual.
* The cochains are all the functions, with values in `ℤ`; no finiteness is asked, as it must be. Sums are finite: no junk value. Empty space: there are no simplices, because the standard simplex is not empty, and the condition holds, as it should. `SingularH2Zero Ω` is about the type `↥Ω`, with the subspace topology.

**Statements.**
* `singularH2Zero_iff_isZero_homology`. `chainComplex` is the alternating face complex of the coproducts of copies of the coefficients on the simplices, `linearYonedaObj` applies `Hom(-, M)` with precomposition as differential, and `.homology 2` is taken in a cochain complex, between degrees 1 and 3. `IsZero` in `ModuleCat` says that the module is trivial. Coefficients of the chains, base ring and values are all `ULift ℤ`, the ring `ℤ` in the universe of `X`: this is `H²(X;ℤ)`.
* `singularH2Zero_iff_isZero`. The arguments `R`, `k`, `M`, `n` of `TopCat.singularCohomology` are in the right places, and it unfolds to the previous one. Tau Ceti also has `TopCat.integralCohomology`, only for spaces in `Type`, with base ring `ℤ`; it is the same group up to `ULift`.
* `SingularH2Zero.exists_small`: true for every open cover, indexed in any universe. "Small" is "image in one set of the cover", as in Tau Ceti (`mem_smallSingularSubcomplex_iff`).
* `singularH2Zero_of_contractibleSpace`: from the vanishing in Tau Ceti for degrees `≠ 0`. So the hypothesis of the new theorems can be satisfied, by balls for example.
* `cechH2Zero_of_singularH2Zero`: no hypothesis that `Ω` is open. If it is not, there is no open cover, and `CechH2Zero` holds trivially; this is said. The index set of the refinement is `↥Ω`, in the universe of `E`, as `CechH2Zero` asks.
* `theorem1_3_singular`, `theorem1_3_components_singular`: the old theorems with the new hypothesis, which implies the old one. `E` is any finite-dimensional complex normed space, and `Ω` need not be connected: more general than the thesis. The conclusion is that of the thesis, `X = {F = 0}`, `F ∈ H(Ω)`.

**The proof on paper, by hand** (and the identities of F1 and the order of the faces also with a small program).
* F1: the relation of `CechH2Zero` at `(x,a,b,c)` is `c_abc - c_xbc + c_xac - c_xab = 0`; the point is in the four sets.
* F2: with `(s,a,b)`, `de_ab - de_sb + de_sa = 0`, so `f_b - f_a = de_ab`. The ends of `σ` are in `V_s ∩ V_a`, where `e_sa` has a meaning. `e_ab` is not continuous, and nobody says that it is: only `c_abc` is used on `σ`.
* F3: the faces of a simplex in `V_a` are in `V_a`, so `df_b - df_a = dde_ab = 0`, and `dg = ddf_a = 0` on the small 3-simplices.
* F4: `r` is a strict retraction, `ri = 1`; `g r_2 ∂ = g ∂ r_3 = 0`.
* F5: `dφ_a = g - g = 0` in `V_a`; `φ([x,y]) - φ([a,y]) + φ([a,x]) = 0`.
* F6: `de_ab([x,y]) = e_ab(y) - e_ab(x)`, because `∂_0` is the end; `φ_b - φ_a = (k_b - k_a)(y) - (k_b - k_a)(x)`; in `b_bc - b_ac + b_ab` the terms with `k` cancel. The result is the right side of `CechH2Zero`, with its signs.

**The files follow the document.** F1, F2: in `cechH2Zero_of_singularH2Zero`; F2-F4: `exists_cochains` with `exists_small`; F5: `exists_primitive`; F6: `sub_add_eq`. In Lean `s(σ)` is also defined, arbitrarily, for the simplices that are not small; it is used only through "if `σ` is in some `V_a`, it is in `V_{s(σ)}`". No proof has more than 100 lines; no `sorry`, `axiom`, `set_option` or `nolint` in the four files, and no line over 100 characters.

**Documents.** Every Lean name in the changed texts exists. `challenge.json` and `formalization.yaml` have the same 162 theorems; the files named in the new entries are right. 174 files and about 48,500 lines, counted. Part E of `rv17` agrees with what was done. Part F removed the restriction from README and `formalization.yaml`, and no old sentence says that only Čech cohomology is available, except as in S10 and S11. The corrected thesis does not say which cohomology is used, so it needs no change.

**Hygiene.** No local path, session link, e-mail address or name of an ignored file in the changed files or in the new ones.

## Not checked
That the final tree compiles, axioms, `#lint`, comparator: I only looked at the log of the run in progress. The proofs of Mathlib and Tau Ceti. The Lean proofs step by step: I read them against the document, and Lean must check them. The counts of `QUALITY_PASS.md`, which wait for the last run.
