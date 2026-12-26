# rv17. Final review of the general data (modules M50 and M51)
26 Dec 2026. Independent referee; I wrote none of the plan, the statements, the proofs or the documents. Compared: the commits after `d3f1e19` and the uncommitted documents, the thesis, and the reviews rv14-rv16.
I read; I did not run Lean, `lake` or comparator. The tree changed during the review (a repair of the comparator check, see 1); the statements of the nine new theorems did not.

**Result.** The nine new statements say what the thesis says, and none is empty. No old statement changed. The mathematics of M51 is right, except for one hypothesis that is written too strong (finding 5).
One blocker, which was being repaired while I wrote: comparator did not accept the new list. Six findings (2-7) must be fixed; all are sentences of the documents. The rest is minor.

| | |
|---|---|
| Blocker | 1 |
| Must fix | 2-7 |
| Minor | 8-20 |

## Blocker
**1. The documents say that comparator accepts the 153 theorems; the last complete run rejected them.** `README.md` (Status), `formalization.yaml` (`status.scope`), `comparator/last_run.log`.
That run stopped with "Const does not match between challenge and target `Tesi.Interpolation.HasLapGE`"; a new one has started. The definition is being moved to a new file, `Chapter3/Interpolation/WeightDefs.lean`. I compared its text with the old one: it is the same definition, so no statement changes.
*Correction:* commit only after a run that ends with "Your solution is okay!" for the 153 theorems, with the log of that run. Then the sentences are true as they are. The new file must also be in the lists of `QUALITY_PASS.md` and of M50 (finding 15).

## Must fix
**2. `README.md:35-39`: two restrictions of chapter 0 are no longer listed.**
The old sentence "Divisors are given by Cousin data; the correspondence with the irreducible components and their multiplicities is not formalized" was deleted. Part of it is still true:
(a) The thesis says that two Cousin data are equivalent if and only if they have the same divisor, so that divisors and classes of Cousin data correspond one to one. Lean has: each Cousin datum has a divisor with components (`IsCousinDatum.exists_isDivisor`), and each divisor is principal if `H² = 0` (`theorem1_3_components`).
The "if and only if" is not stated. `NOTEBOOK.md:15` says so, the README does not. (rv14, row 19, asked for this line.)
(b) Theorem 3.2 is stated for a Cousin datum, with `Θ = i∂∂̄ log|f_i|`. That `Θ` is `π ∑ m_k` times the integration over `X_k`, as in the text, is not formalized. The deleted sentence covered this too.
*Corrected text*, in place of lines 38-39:
> Theorem 3.1: for closed positive currents of the bidisc.
> Theorem 3.2: in the bidisc, for locally integrable `u`; the divisor is given by a Cousin datum and its current is `i∂∂̄ log|f_i|`; that this is the current of integration on the components, with their multiplicities, is not formalized.
> §1: every Cousin datum has a divisor `(X_k, m_k)`, formed by the irreducible components of its zero set; that two Cousin data are equivalent if and only if they have the same divisor is not stated.

*Better, for (a):* prove it. At a point of `U_i ∩ V_j` the two local forms, with the same reduced equations, give `f_i = unit · g_j`; `sameDivisorOn_of_local_unit` glues. Conversely, equivalent data have the same zeros, and the multiplicities agree by `eq_of_mul_pow_eventuallyEq`. I estimate 60-120 lines, with the lemmas that exist.

**3. `README.md:41`, `NOTEBOOK.md:48`: Theorem 1.4, a restriction that is not named.**
After Theorem 1.4 the thesis says that it gives the decomposition for functions `u ∈ L¹(D²)`, without "plurisubharmonic". Lean has it for `u` plurisubharmonic in `L¹`, or of class `C²` near the closed bidisc. For other `u ∈ L¹` the coefficients of `i∂∂̄u` are not measures, and the integrals of `L` have no meaning without a further definition. The thesis only uses the plurisubharmonic case.
*Corrected text*, `README.md:41`:
> - Ch. 2, Theorem 1.4: for plurisubharmonic `u ∈ L¹(𝔻²)`, at almost every point (the slices of a current exist for almost every point), and for `u` of class `C²` near the closed bidisc, at every point. The text says "`u ∈ L¹(𝔻²)`"; it uses the formula for plurisubharmonic `u`. The area of a variety is given by its formula or by the trace of its current.

`NOTEBOOK.md:48`, add at the end: "It also says that the formula holds for functions of `L¹(𝔻²)`; for `u` neither plurisubharmonic nor smooth, `i∂∂̄u` is not a measure, and nothing is formalized."

**4. `NOTEBOOK.md:49`, M50 part B: `C^∞(D̄²)` does not mean the same in the hypothesis and in the conclusion of `lemma2_5_form`.**
The hypothesis is "restrictions of functions of `C^∞(ℂ²)`" (`ContDiff ℝ ∞`). The conclusion is `ContDiffOn ℝ ∞ v (closedBall 0 1)`. The two notions agree by the extension theorem of Whitney and Seeley, which is not in Mathlib. rv15 (F7) asked for one line; M50 says that F1-F11 are applied, but this one is not.
In M50 the statement promises more than Lean gives. Moreover, the statement of the thesis does not say that the form is closed, and the notebook does not say that this hypothesis was added.
*Corrected text*, `NOTEBOOK.md:49`:
> - **Lemma 2.5. Clarification:** the form must be closed (the statement does not say it). In the hypothesis, `C^∞(D̄²)` means restrictions of functions of `C^∞(ℂ²)`; in the conclusion, that all the derivatives are continuous up to the boundary (`ContDiffOn`). Both notions agree by the extension theorem of Whitney and Seeley, not formalized. **Gap:** the proof starts from a solution that is smooth up to the boundary, and does not prove that there is one; it is constructed in `M50_GeneralData.md`, B.

`M50_GeneralData.md:32-33`: "Then there is `v`, smooth up to the boundary of `D²` (`ContDiffOn` on `D̄²`), with …" in place of "Then there is `v ∈ C^∞(D̄²)` with …".

**5. `M51_Components.md:63`, §5: the hypothesis "`D(x,·)` polynomial" does not hold where §7 uses it.**
§7 applies §5 twice. The second time ("`D = H f_i`") the divisor is `f_i∘φ`, which is a polynomial times a unit, not a polynomial in `w`. Only `D(x,·) ≢ 0` is used, and Lean (`LocalModel.exists_quotient`) assumes the right thing: the zeros of `D` in the box have `|w| < ρ/2`.
*Corrected text*, §5, first lines:
> `W = {x∈B', |w|<ρ}`. `g`, `D` holomorphic on `{x∈B, |w|<ρ}`; the zeros of `D` there have `|w| < ρ/2` (so `D(x,·) ≢ 0` for every `x∈B`); at each point of `W`, `g = k D` with `k` holomorphic. Then the `k` glue: `g = F D` on `W`. For `x` in the closed ball of radius `r/2` and `|w| = 3ρ/4`, `g/D` is continuous, so `|F| ≤ M` there if `x∈B'`; by the maximum principle in `w` also inside.
> Hence `F` extends (Riemann) to `G` holomorphic on the smaller box, and `g = G D` there by continuity.

**6. `VENDORED.md:28` is now false:** "It is used only in `TesiOrtegaCerda/Chapter0/DomainOfHolomorphy.lean`". `Chapter2/Andersson/PlurisubharmonicDef.lean` imports PaperLib too.
*Corrected text:* "It is used in `TesiOrtegaCerda/Chapter0/DomainOfHolomorphy.lean`; `Chapter2/Andersson/PlurisubharmonicDef.lean` only compares its definition of plurisubharmonic function with the one used here."

**7. `blueprint/README.md:3-4` is not true for M51:** "Each new module has a document with its definitions, statements and detailed proofs; they were reviewed (`../reviews/`) before the implementation." M51 was written from the finished proof and was not reviewed before.
*Corrected text:* "… they were reviewed (`../reviews/`) before the implementation, except `M51_Components.md`: it was written with the implementation, from the sketch in M50, and reviewed after it (`../reviews/rv17_final_general.md`)."

## Minor
**8. `Chapter2/Andersson/PlurisubharmonicDef.lean`, module docstring.** "is the definition of the thesis" is too strong. The thesis asks for the sub-mean value inequality only for arbitrarily small circles, and only near each point; Lean asks for it on every circle whose disc is in the set. They are equivalent by a standard theorem, which the thesis lists as a property and which is not formalized.
*Text:* "`Tesi.Andersson.IsPlurisubharmonicOn` follows the definition of the thesis, by complex lines, with the upper semicontinuity that it leaves out and with the mean value inequality for all discs in the set, not only for small ones (equivalent by a standard theorem); `Complex.IsPlurisubharmonicOn` is the one of PaperLib."

**9. Regular points.** M50, D, says "Definitions (those of the thesis)". The thesis defines a regular point by a biholomorphic change of coordinates that takes `X` to `{z_n = 0}`; Lean by an equation with `dg ≠ 0`.
*Text* for the docstring of `IsRegularEquation`: add "The thesis asks for holomorphic coordinates in which `X` is a coordinate hyperplane; this is equivalent by the implicit function theorem (`exists_graph_coordinates` is one direction)." In M50: "(those of the thesis; for regular points, an equivalent form)".

**10. The docstrings of the new main theorems say less than the statements**, and they go to the challenge file. Texts:
* `proposition4_4_subharmonic`: "**Proposition 4.4**, for every subharmonic weight. If `ψ ≢ -∞` is subharmonic in `ℂ`, `Δψ ≥ δ > 0` as a distribution, `2 ≤ p < ∞` and `r > 0`, then `∂̄u = f` has a solution with `∫ |u|^p e^{-p ψ̃ / 2} ≤ C ∫ |f|^p e^{-p ψ / 2}`, `ψ̃(z) = sup_{|ζ - z| < r} ψ(ζ)`; `C` depends only on `p`, `δ`, `r`."
* `lemma2_5_form`: "**Lemma 2.5** for every closed real form `Θ` with coefficients in `C^∞(D̄²)`, with the sign of the last term corrected: `i∂∂̄v = Θ` has a real solution, smooth up to the boundary, with explicit values on the torus."
* `theorem1_4_psh`: "**Theorem 1.4** for plurisubharmonic `u ∈ L¹(D²)`: `Θ = i∂∂̄u` is a closed positive current with a density and slices, and for almost every `z` the integrals of `L[Θ](z)` converge and `u = Π[u] + L[Θ]`."
* `theorem1_3_components`: add "if `Ω` is pseudoconvex and `H²(Ω, ℤ) = 0`, some `F ∈ H(Ω)` defines the divisor."

**11. Labels of a review inside Lean files.** `Components/ReducedEquation.lean:231` "**F4.**"; `Components/Divisor.lean:23` "(F3)" and `:25` ", F4". They number findings of rv15. Delete them. (D1, D2, C0, C4 refer to M50, which the files cite: they can stay.)

**12. `Components/Irreducible/LocalModel.lean:46`:** `δ` is not "The discriminant"; it comes from a Bézout identity over the field of fractions. *Text:* "A holomorphic function, not locally zero, off whose zeros the roots are simple." In the headers of `Sheets.lean` and `Quotient.lean`, "where `δ` does not vanish" and "the zeros of `δ`" in place of "the discriminant".

**13. The lists of files in four headers do not have the new files.** Add:
* `Chapter0.lean`: "`SquarefreePart`: the square-free part of a Weierstrass polynomial." and "`ComponentsDefs`, `Components/`: Theorem 1.3 for divisors `(X_i, m_i)`; the irreducible components of a hypersurface; the divisor of a Cousin datum."
* `Chapter2/Andersson.lean`: "`CurrentDefs`, `Current/`: the formula for plurisubharmonic functions of `L¹`. `PlurisubharmonicDef`: comparison with the definition of PaperLib."
* `Chapter2/Bounded.lean`: "`FormDefs`, `Form/`: Lemma 2.5 for closed real forms."
* `Chapter3/Interpolation.lean`: "`WeightDefs`, `Prop44Radius`, `Prop44General`: Proposition 4.4 for subharmonic weights and discs of any radius."

**14. Old texts that should point to the new results.** `M21_Andersson.md` (M24 and M31 have such a line): "For plurisubharmonic `u ∈ L¹(D²)` see `M50_GeneralData.md`, part C." `M41_CousinGeneral.md`, E: "Divisors `(X_i, m_i)`: `M50_GeneralData.md`, part D, and `M51_Components.md`." Docstring of `lemma2_5` (`Lemma25Main.lean`), last sentence: "For a closed real form `Θ` see `lemma2_5_form`."

**15. Counts and lists changed by the repair in 1.** `README.md:68` and `formalization.yaml:71` say 168 files; with `WeightDefs.lean` there are 169 (47,726 lines, so "about 47700" is right). `QUALITY_PASS.md`: add `Interpolation/WeightDefs` to the list of new files. M50, notes of part A: add "`WeightDefs.lean` (`HasLapGE`)".

**16. `formalization.yaml`.** Line 1006, `wall_time`: "one day (25 December 2026); general data, 26 December 2026". Line 1021, first sentence of `divergences`: "In chapters 2 and 3 divisors of the bidisc and of the polydisc are given by a holomorphic function; in chapter 0 by Cousin data or by irreducible hypersurfaces with multiplicities;".

**17. `blueprint/TABLE.md:42`:** "for plurisubharmonic `u ∈ L¹(𝔻²)`, almost everywhere; for `u` of class `C²` near the closed bidisc, everywhere".

**18. Instructions left in M50.** Line 75 "(add this to the statement of `exists_reduced_coeff`)": write "(`exists_reduced_coeff`)". Part E, lines 84-85, is written as orders ("Copy …", "Check before …") about another repository. *Text:* "The files `ZeroSetsBidisk/` and those of `Chapter2/Bounded/` for 2.5-2.7 and 2.1' are copied in the repository of MR1405591; the theorems there are `lemma3_current`, `lemma4_current`, `theorem1'_current`." The words "frozen statement" and "frozen text" (lines 96, 118) mean nothing to a reader: write "reviewed".

**19. M51, notation and one omitted remark.** `E'`, `F` and `M` are not defined. Add after the title: "`F`: a finite-dimensional complex space. `x ∈ E' = ℂ^{n-1}`, `w ∈ ℂ`, `M : E' × ℂ → E` a linear isomorphism, `B' = B ∩ {δ ≠ 0}`." In (5a), after "choose the box inside its domain": "(all the roots of `P(x,·)` tend to `0` as `x → 0`, so a smaller box has the same `P` and the same `Q`)". Lean avoids this: it fixes the given reduced equation first and then takes the box.

**20. Reviews and small things.** rv15 and rv16 name local files that are not in the repository: write "the draft of the statements (not in the repository)" and "the thesis". `subharmonic_scale` (`SubharmonicPlane.lean`) is the case `p = 0` of `isSubharmonicOn_affine` (`Current/Plurisubharmonic.lean`), both private: join them or say it in `QUALITY_PASS.md`.
`fixed/tesi_corregida.pdf` does not have the two new remarks of chapter 2 (Theorem 1.4 almost everywhere; the existence of the smooth solution in Lemma 2.5): optional, two footnotes.

## Checked and right
**Statements.** Read in the Lean files and compared with the thesis.
* *Proposition 4.4:* the weights and the radius of the text, `p ≥ 2`, `Δ = ∂²/∂z∂z̄` as in chapter 3, the corrected signs. `C` is chosen before `ψ` and `f`. `S_r` is finite and measurable. The solution need not be the canonical one; the notebook says it.
* *Lemma 2.5:* closed and real forms; positivity is not needed. Same formula as `lemma2_5`. The hypotheses are satisfied by `i∂∂̄u`, `u` smooth.
* *Theorem 1.4:* the terms of `currentSolution` are those of `anderssonSolution`, with `H_jk dσ` for `θ_jk dm` and the slice in `M₁I₂`; eight operators of the thesis, seven product kernels and the slice. `hne` is part of "`u ∈ L¹`".
* *Theorem 1.3:* `IsDivisor` contains the divisors of the thesis (`irreducibleComponents_spec` with multiplicities `≥ 1`). `DefinesDivisor` fixes the zeros and the multiplicities. `exists_isDivisor` uses the irreducible components, as rv16 (S3) asked. Irreducibility and distinctness are not used in the proof, as M50 and the notebook say.
* S1-S5 of rv16 are applied. The nine statements in the challenge file agree with the library, compared as text.

**Old statements.** The challenge files of `d3f1e19` and now, compared by blocks: every old block is there, except the generated list of namespaces. The list of theorems has the old 144 and nine new ones, without repetitions. `Reduced.lean`: the lemmas moved to `SquarefreePart.lean` have the same statements, only `exists_reduced_coeff` has one more conclusion (`δ` holomorphic); `eq_of_frequently_ne_zero` keeps its name and namespace.

**M50, part D, and M51.** Read completely. T1, T2, the sheets, density, the extension of `Q`, `{Q = 0} = closure C`, local finiteness, the union, irreducibility, the smooth divisor lemma, uniqueness and constancy of `m`, the local form at singular points: correct, with finding 5. The two corrections to the sketch are real.
The files of `Components/` follow the document step by step (T1 `exists_eventuallyEq_sub_mul`, T2 `exists_isPreconnected_inter`, (a) `eq_of_locally_const`, (b) `exists_sheets`, (c) `mem_closure_good`, §3 `exists_equation`, §5 `exists_quotient`, §6 `exists_eq_mul_sub_pow`, §7 `Equations.exists_unit`). Parts A, B and C: the main files follow the steps of M50 and the implementation notes are true.

**Documents.** Every Lean name in the new text exists, in this repository or, for part E, in the one of MR1405591. Lines and files counted. The accusations against the thesis in the new notebook entries are fair. The restrictions of 4.4 and 2.5 are gone from README, TABLE, M24 and M31, and no old sentence repeats them.

**Hygiene.** No local path, session link, private e-mail address, machine name, or text of the TeX source in the files to be committed or in the commit messages. The local files (source of the thesis, drafts, notes, the TeX of `fixed/`) are ignored by git.

**Lean at a glance.** No `sorry` outside the challenge file, no `axiom`, `native_decide`, `set_option` or `nolint`; no "TODO", "MISSING" or "copied from". No line over 100 characters, no proof over 100 lines. One `import all`, declared in `QUALITY_PASS.md`.

## Not checked
That the final tree compiles; axioms, `#lint`, the check of the numerals and comparator (only the log). The proofs in `Bounded/Form/` and `Andersson/Current/` line by line: I read the main files and the statements and headers of the others. The corrected PDF beyond the passages of 1.1-1.3 of chapter 0, 1.4 and 2.5 of chapter 2 and 4.4 of chapter 3. The repository of MR1405591.

# Second round
26 Dec 2026. Same rules: read only. All the repairs of 2-20 were compared with the texts above, and the two new theorems of `Components/Irreducible/Equivalence.lean` were read with their proofs.

**Result.** The new statements are right, and so are the repairs. One must-fix finding is left (R1): a part of the sentence of the thesis on divisors and Cousin data is still not stated, and no document says so. R2 corrects a sentence that I wrote. R3-R5 are minor.

## The two new theorems: right
* `IsCousinDatum.equivalent_iff`. The left side is the definition of the thesis: `f_i / g_j` holomorphic without zeros in `U_i ∩ V_j`, for all `i`, `j`. The right side is "the same divisor": one function `m` on the irreducible components of the zero set of the first datum, defined by the `f_i` and by the `g_j`.
  It looks asymmetric, but it is not: `zeros` for the `g_j` says that the second datum has the same zero set, so the same components, and then `m` is its multiplicity too.
* `IsCousinDatum.multiplicity_unique`. True: every component has a regular point of the zero set, which is in no other component, and there `order` fixes `m`. So "the" divisor of a Cousin datum has a meaning.
* Degenerate cases. `Ω = ∅`, or no index: no components, only one `m`, both sides of the equivalence are true. No zeros: the same, and the left side holds because the `f_i` and `g_j` are units. Dimension 0: there are no components, because a point is not a hypersurface. `U_i ∩ V_j = ∅`: no condition. The index sets can be in different universes.
* The proofs use what they should: in one direction the zero sets and the multiplicity at a regular point, in the other the local forms with the same reduced equations. No hypothesis on `Ω` beyond that of a Cousin datum.

## Must fix
**R1. "A bijective correspondence between divisors and equivalence classes of Cousin data": that every divisor comes from a Cousin datum is not stated for general `Ω`.**
Lean has now that the map from classes to divisors is well defined (`exists_isDivisor`, `multiplicity_unique`, `equivalent_iff`) and injective (`equivalent_iff`). It is surjective by `theorem1_3_components` only if `Ω` is pseudoconvex with `H²(Ω, ℤ) = 0`. The thesis says it for every domain.
The proof for every open `Ω` is in the library, in the private lemma `exists_isCousinDatum_of_isDivisor`, which gives the local form only at the centre `p` of `U_p`. README and TABLE do not mention this, and `NOTEBOOK.md:14-15` reads as if the correspondence were complete.

*Best repair: state it.* In `Components/Divisor.lean`:
```lean
/-- **Every divisor comes from a Cousin datum**, in every open set `Ω`. -/
theorem IsDivisor.exists_isCousinDatum [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {ι : Type v} {X : ι → Set E} {m : ι → ℕ} (hX : IsDivisor Ω X m) :
    ∃ (U : Ω → Set E) (f : Ω → E → ℂ), IsCousinDatum Ω U f ∧
      ∀ p, DefinesDivisor (U p) (fun i ↦ X i ∩ U p) m (f p)
```
(I did not elaborate it.) In the private lemma ask for the local form at every `q ∈ U p`: the last part of its proof works with `q`, `hq` in place of `p`, `hpU p`. Then `definesDivisor_of_local_form` in `U p`, with the step "a hypersurface of `Ω` cut with `U p` is one of `U p`" of the proof of `exists_isDivisor`, and `IsReducedEquation.congr_set` to pass from `X i ∩ U p` to `X i`. I estimate 30-50 lines.
Then the correspondence is complete, and `NOTEBOOK.md:15` needs only the name.

*Otherwise, say it.* `README.md`, in the first item of "Not formalized, or restricted":
> §1: that every divisor comes from a Cousin datum is stated only if `Ω` is pseudoconvex and `H²(Ω, ℤ) = 0` (`theorem1_3_components`); for other `Ω` it is a step of the proof.

`NOTEBOOK.md:15`, after "(`multiplicity_unique`)":
> That every divisor comes from a Cousin datum is stated only under the hypotheses of Theorem 1.3; the proof does not need them.

## Minor
**R2. `NOTEBOOK.md`, Theorem 1.4, last sentence (my text of finding 3 was wrong).** "for `u` neither plurisubharmonic nor smooth, `i∂∂̄u` is not a measure" is false for a difference of two plurisubharmonic functions. *Text:* "for `u` neither plurisubharmonic nor smooth, `i∂∂̄u` need not be a measure, and nothing is formalized."

**R3. The automatic replacements in rv15 and rv16 broke three sentences.**
* rv15, line 2: "and (briefly) the draft of the statements (not in the repository)." ("the draft" is there twice.)
* rv16, title: "# rv16. Review of the statements of module M50 (a draft that is not in the repository)".
* rv16, line 3: "Compared with `blueprint/M50_GeneralData.md`, the thesis and the definitions of the repository. The tests are three Lean files that are not in the repository (`x.lean`, `y.lean` and `z.lean`); all three elaborate without errors."

**R4. M51 uses two letters twice.** `F` is a space in the new line of notation and in T1, and the quotient in §5 and §7; `M` is the linear isomorphism, and the bound in §5. *Text:* in the notation and in T1, "`H`" for the space ("`G` holomorphic at `(x1,a)` in `H×ℂ`"); in §5, "`|F| ≤ K`".

**R5. The new theorems are not in two places.** `blueprint/TABLE.md:14`: add `multiplicity_unique` after `IsCousinDatum.equivalent_iff`. Header of `Chapter0.lean`: "the divisor of a Cousin datum, and when two data have the same one."

## Conditions before the commit
* The challenge file, `config.json` and `last_run.log` that I saw are those of a run with 153 theorems, which comparator accepted; the two new theorems are not in them. README and `formalization.yaml` already say 155. They are true only after the run with 155. The same for the counts in `QUALITY_PASS.md`.
* I saw four lines of more than 100 characters in three changed docstrings; they were corrected while I wrote. `#lint` and the style linter must run after the last change, because README and `QUALITY_PASS.md` say that there are no warnings.

## Checked
Findings 2 (b), 3 (README) and 4-19: applied with the right text, without new errors. README: 170 files and 47,900 lines, counted before R1. `formalization.yaml` has 155 entries. The new docstrings of the main theorems agree with the statements. `HasLapGE` is unchanged in `WeightDefs.lean`; the removed `FiniteDimensional` arguments weaken nothing.
The docstring of `Theorem21Prime.lean`, also changed, is right: it says now what the hypotheses of `theorem2_1_prime` are. The names in the new texts exist. No local paths or session links.

# Part F: singular cohomology
26 Dec 2026. Review of part F of `M50_GeneralData.md` and of the draft of its statements, before the implementation. This time I also ran Lean on one test file, which is not in the repository.

**Result.** The definition, the statements and the proof F1-F6 are right; I found no error of sign. To be sure, I wrote the whole proof in Lean, with the drafted definitions and `CechH2Zero` of `Defs.lean`: it is accepted, with the three standard axioms. One must-fix finding (P1, a claim that should be a theorem) and minor ones.
If the implementation uses my test file, somebody else must make its final review: for that file I am not independent.

## Must fix
**P1. "It is the usual definition of `H²(X;ℤ) = 0`, written without categories" should be proved, not said.** The aim of part F is to use the hypothesis of the thesis; a definition of our own, with no comparison, only moves the restriction of the README from "Čech" to "our definition". It is cheap, because Mathlib has the singular chains and Tau Ceti the singular cohomology (`TopCat.singularCohomology`) and the values of cochains on simplices (`TauCeti.cochainValuesEquiv`, `cochainValuesEquiv_d`). Accepted by Lean, about 45 lines:
```lean
/-- `SingularH2Zero X` says that the singular cohomology group `H²(X, ℤ)` is zero. -/
theorem singularH2Zero_iff_isZero {X : Type u} [TopologicalSpace X] : SingularH2Zero X ↔
    IsZero ((TopCat.of X).singularCohomology (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
      (ULift.{u} ℤ) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) 2)
```
`ULift` only moves `ℤ` to the universe of `X`. `TopCat.singularCohomology` is an abbreviation of `(((TopCat.toSSet.obj X).chainComplex R).linearYonedaObj k M).homology n`, all from Mathlib: in this form it can also go to the challenge file.
From it, in four lines with `TauCeti.isZero_singularCohomology_of_contractibleSpace`: `singularH2Zero_of_contractibleSpace : [ContractibleSpace X] → SingularH2Zero X`. This shows that the hypothesis of the new theorems can be satisfied. Add both.
*Text*, last sentence of the definition: "It is the usual definition of `H²(X;ℤ) = 0`, written without categories; `singularH2Zero_iff_isZero` proves that it agrees with the singular cohomology of Tau Ceti."

## Minor
**P2. `hΩ : IsOpen Ω` is not needed in `cechH2Zero_of_singularH2Zero`.** If `Ω` is not open it has no cover by open sets, and `CechH2Zero Ω` is empty; if there is a cover, `Ω` is open. The proof does not use it. *Statement:* `theorem cechH2Zero_of_singularH2Zero {Ω : Set E} (h : SingularH2Zero Ω) : CechH2Zero Ω`. In M50: "`Ω` a set in a normed space (if it is not open, `CechH2Zero` is empty)".

**P3. `SingularH2Zero.exists_small`: the index type of the cover can be in any universe** (`κ : Type v`). Tau Ceti asks for nothing.

**P4. Conventions that the text leaves to the reader.** Add after the definition: "The faces: `∂_iσ` is opposite to the vertex `i`; so `∂_0σ` is the end of a 1-simplex and `∂_1σ` its origin, and `(de)(σ) = e(end) - e(origin)`. `∂_0, ∂_1, ∂_2` of `(a,x,y)` are `[x,y]`, `[a,y]`, `[a,x]`." In F2, `e_ab` is a function of points, seen as a 0-cochain; `f_a` depends on the choice of `s`, and this does no harm.

**P5. F4, coefficients.** `g` has values in `ℤ` and `C_n` is a coproduct in a category of modules. *Text*, add at the end of F4: "Coefficients: modules over `ULift ℤ`, in the universe of `Ω`; `TauCeti.cochainValuesEquiv` identifies `Hom(C_n, ℤ)` with the functions on the `n`-simplices, for `C` and for `C^small`, and `cochainValuesEquiv_d` gives the coboundary."

**P6. Two meanings of F3 and F4 in M50.** The implementation notes of D1-D3 say "(F4)" and "(F3)": they mean findings of rv15. Now F1-F6 are also the steps of part F. Delete them in the notes, or write "(rv15, F4)", "(rv15, F3)".

**P7. Small texts.** Line 2: "This module removes five restrictions". In the table, row F after row E. "Searched": add "Tau Ceti has the small singular chains and the singular cohomology, not the comparison with the Čech group". Docstring of `cechH2Zero_of_singularH2Zero`: "If the singular group `H²(Ω, ℤ)` is zero, so is the Čech group."

**P8. Sentences to change when part F is done.**
* `README.md`, first item of "Not formalized, or restricted": "Ch. 0, Theorem 1.3: with singular cohomology, as in the thesis (`theorem1_3_singular`, `theorem1_3_components_singular`), and with Čech cohomology. Proved: if the singular `H²(Ω, ℤ)` is zero, so is the Čech group; the converse, which is not needed, is not formalized. Convex and contractible sets satisfy both conditions, so the theorem holds in balls and polydiscs without conditions."
  (The word "both" needs P1. Theorems 3.1 and 3.2 stay as they are.)
* `formalization.yaml`, `status.scope`: delete "chapter 0, Theorem 1.3 is stated with Čech cohomology;".
* `NOTEBOOK.md:13`, last sentence: "`H²` is singular cohomology; the proof passes to Čech cohomology (`cechH2Zero_of_singularH2Zero`)."
* `M41_CousinGeneral.md`, the line that calls the comparison "a standard fact, not formalized": add "the direction that is needed is proved in `M50_GeneralData.md`, part F".
* `TABLE.md`, row of Theorem 1.3: add `theorem1_3_singular`, `theorem1_3_components_singular`, `cechH2Zero_of_singularH2Zero`.

**P9. Size.** 600 lines is more than enough. My test has 355 lines, with the definitions, P1 and the contractible case; with docstrings and shorter proofs, 400-450. The proof of the main theorem is one block of about 120 lines: it must be split (limit 100), for example into F1-F3, F5 and F6. The affine simplices (definition, faces, range) take 35 lines, F4 takes 75.

## Checked
* *F1.* The relation of `CechH2Zero` at `(x,a,b,c)` is `c_abc - c_xbc + c_xac - c_xab = 0`: this is F1. The point `x` is in `V_x`, so it is in the four sets.
* *F2.* `c_abc` is continuous with values in a discrete space and a simplex is connected. With `(s,a,b)`: `de_ab - de_sb + de_sa = 0`, so `f_b - f_a = de_ab`.
* *F3.* The faces of a simplex in `V_a` are in `V_a`; `dd = 0`.
* *F4.* The chain homotopy equivalence of Tau Ceti has as inverse a chain map `r` with `ri = 1`, equal and not only homotopic (`chainComplexMap_comp_smallSingularChainHomotopyEquiv_inv`), for a cover by open sets, with coefficients in any preadditive category with coproducts. This is the form that is needed: with `r` only up to homotopy, `g = h∂` on the small simplices would need a correction term. Its small simplices are those with image in one set of the cover, as here.
* *F5, F6.* Only affine 1- and 2-simplices with vertices in a ball, or in the intersection of two balls, are used. Convexity gives that they stay there, and it is used only for this. `b_bc - b_ac + b_ab`: the terms with `k` cancel, and the result is the right side of `CechH2Zero` with its signs.
* *Special cases.* `Ω` empty: no index and no simplex, all is trivial. `Ω` not connected: nothing is used. `V_a ∩ V_b` empty: `b_ab` has no condition. The indices of the refinement are the points of `Ω`, in the universe of `E`, as `CechH2Zero` asks.
* *Statements.* `singularFace` and `singularCoboundary` agree with the faces and the differential of Mathlib (used in P1). `SingularH2Zero Ω` is about the subspace `Ω` with its topology. The sums are finite and in `ℤ`: no junk value. `theorem1_3_singular` and `theorem1_3_components_singular` are the old theorems with the new hypothesis; the hypothesis implies the old one, so they are not stronger. They are the statements of the thesis.

## Not checked
The proofs of Tau Ceti (Lean checks them). The final files, which do not exist yet.
