# rv12: final referee report

Status: COMPLETE. State read: the Lean code of commit `edbe7a5` and the documents of commit `7519838`; the line numbers of the documents refer to the latter (of `README.md`, to its draft, which has the same text there).
While this report was being written, its repairs began to be applied in the working tree; the section "State of the repairs" says what had been done at the end.
Source: the text of the thesis (pages are the printed ones). The aim was to refute. Nothing was compiled in this review.

**Verdict.** No main statement was found to be vacuous, false, or resting on an undeclared hypothesis. The defects are in the documentation and in one script:
two blockers and three major points, all repairable without touching a Lean statement.

## Blockers

### B1. A statement of the thesis is wrongly called false: chapter 3, Theorem 3.4 a)
`README.md:44,49`, `NOTEBOOK.md:70`; it also enters through `formalization.yaml`, `sources.note` ("false as printed are listed in README.md").

The thesis (ch. 3 §3) says: `Γ` is interpolating if, "per a tota `r < 1` i `δ > 0`", `ν ⋆ ξ_r < Δ̃φ ⋆ ξ_r - δ` on `𝔻`. "For every" makes the *hypothesis stronger*, so the
printed theorem follows from the corrected one. It is not false. Read literally it is empty: `ν ⋆ ξ_r ≥ 0` and `Δ̃φ` is bounded, so the inequality cannot hold for every `δ > 0`.
It is a misprint that makes the statement useless; b) has "per a alguna".

Repair, `README.md:49`: take 3.4 a) out of the list of false statements (new text in M1).
Repair, `NOTEBOOK.md:70`:
> - **Theorem 3.4 a). Misprint:** "per a tota `r < 1` i `δ > 0`" must be "per a alguna". As printed the statement is not false but empty: `Δ̃φ` is bounded, so no sequence satisfies the condition for every `δ`.

The docstrings (`TesiOrtegaCerdaChallenge.lean:3642-3644`, `Chapter3/Results.lean:28,56-58`) only report what is printed and are correct.

### B2. Local paths in a tracked script, and in the history
`scripts/setup_packages.sh:7` and `:8` have absolute paths of the build machine as default values of `TOOLKIT_STORE` and `TOOLKIT_RELEASES`. They entered in the first commit (`ec42d4b`)
and are in every later one. There is no other local path in the tracked files, in the drafts, in the history or in the commit messages.

Repair of the file:
```sh
store="${TOOLKIT_STORE:?set TOOLKIT_STORE to the folder with the shared packages}"
rel="${TOOLKIT_RELEASES:?set TOOLKIT_RELEASES to the folder with the AnalysisToolkit releases}/$tag"
```
(and set the two variables in the local environment, because `scripts/new_worktree.sh:14` calls the script). For the history: rewrite it for this file, or publish from a squashed commit, *before* the
repository becomes public (it is private now). This needs a decision of the author. The content is only two folder names; if that is acceptable, repairing the file is enough.

## Major points

### M1. The list of false statements (`README.md:44-49`) has two more wrong entries and omits several true ones
Wrong or imprecise:
* **Ch. 2, Proposition 3.2** is not false. The printed right sides are `≲ log(1-|z_i|)`, which is `≤ 0`, and is `0` at `z = 0`. So the hypotheses at `z = 0` force `θ₁₁ = θ₂₂ = 0`, hence `Θ = 0`, and the statement is
  trivially true. It is empty as printed, like 3.4 a).
* **Ch. 2, Lemma 2.5**: the lemma does not say how `Δ` is oriented (`NOTEBOOK.md:62` says so). The sign is wrong for the orientation used in the proof of the thesis, `Δ = ∂{|ζ₂| < |ζ₁|}`, and right for the opposite one.

Missing (they are in `NOTEBOOK.md`, and the displayed formula is false as printed):
* ch. 1, Proposition 8.1: `u = T₂μ`; it is `u = -c_n T₂μ` (`T₂μ ≥ 0` and `u ≤ 0`);
* ch. 2, Theorem 1.4 with the kernels (33): sign of `k`;
* ch. 2, Lemma 3.3: the constant `π/2` and the sign of `θ₁₂`;
* ch. 3, Proposition 4.4: the signs of the exponents. As printed it is false: with `ψ = |z|²` and `f` smooth with compact support and `∫ f ≠ 0`, `u` would be holomorphic near infinity with Gaussian decay, so `0` there, and then `∫ f = 0`.

Repair, replace `README.md:44-49` by:
> [`NOTEBOOK.md`](NOTEBOOK.md) lists the errors, gaps, clarifications and simplifications. The statements that are false as printed are:
> - **Ch. 1, Theorem 4.1**: (4) is not equivalent to the other items with the area measure; it is with the invariant measure. Item (5) does not follow from (1) if `p = 1`.
> - **Ch. 1, Proposition 8.1**: `u = -c_n T₂μ`, not `T₂μ`. **Proposition 9.6** is false for `f = 1`; true for test functions, the case used.
> - **Ch. 2, Theorem 1.4 and Lemma 3.3**: a sign in the kernel `k`; a sign and a constant in the current of a graph.
> - **Ch. 2, the example of a divisor of finite area**: as worded, for functions that vanish on `E`, it is false for some sequences `a_i`; it is true for functions whose zero set is `E`.
> - **Ch. 3, Proposition 4.4**: the signs of the exponents. **Theorem 4.5**: once the hypothesis of 3.4 a) is corrected, a factor in the condition on the data makes it false for every infinite sequence.
>
> Two statements are empty as printed, because of a misprint in the hypotheses: **ch. 2, Proposition 3.2** (`log(1-|z|)` for `log(e/(1-|z|))`) and **ch. 3, Theorem 3.4 a)** ("for every `r`" for "for some `r`").
> In **ch. 2, Lemma 2.5** the orientation of `Δ` is missing, and the sign is wrong for the one used in the proof.

Repair, `NOTEBOOK.md:52`: "**Proposition 3.2. Misprint in the hypotheses:** the right sides must be `log(e/(1-|z|))`; as printed they are `≤ 0` and force `Θ = 0`."
Repair, `NOTEBOOK.md:44`: "**Lemma 2.5, (71), (72). Error of sign** in the term with `Δ`, for the orientation used in the proof (the statement gives none)."

### M2. "The case that the thesis uses" is not true for Theorem 1.3 of chapter 0, and this hides a restriction of Proposition 2.2
`README.md:36`, `NOTEBOOK.md:11`, `blueprint/M00_Cousin.md:22`: "only for the bidisc, the case that the thesis uses".
Proposition 2.2 of chapter 2 and Rudin's theorem are about divisors of `Dⁿ`, and the proof of the thesis uses that divisors of `Dⁿ` are principal
(the header of `Chapter2/Torus/Proposition22.lean` and `M22_RudinDn.md` say so). The remark after Theorem 1.3 also states it for the ball and the polydisc.
In Lean, `Torus.proposition2_2*` and `Torus.rudin_polydisc*` start from a global `H` in `Dⁿ` with the given divisor. For `n = 2` Theorem 1.3 gives it; for `n ≥ 3` it is a restriction. It is declared in the file but not in
`README.md`, `NOTEBOOK.md`, `TABLE.md:44` or `formalization.yaml` (which speaks only of "divisors of the bidisc").

Repair: `README.md:36`, see M3. `NOTEBOOK.md:11`: "formalized in the bidisc, for divisors given by a Cousin datum, with Cousin's original method. The thesis also uses it in `Dⁿ`, in Proposition 2.2; there the formal statement starts from a function `H` with the given divisor."
`blueprint/M00_Cousin.md:22`: "it uses it in the bidisc and, in Proposition 2.2, in `Dⁿ`". `formalization.yaml`, `fidelity.divergences`: "Divisors of the bidisc and of the polydisc are given by a holomorphic function".

### M3. The list "Not formalized, or restricted" (`README.md:34-40`, `formalization.yaml`, `status.scope`) is not complete
`status.scope` says "The numbered results of the thesis and the precise claims of its text". Not in the list:
* **Ch. 0, Theorem 3.1**: for *closed* positive currents of the bidisc; the thesis has any positive `(1,1)`-current. **Theorem 3.2**: in the bidisc, with `u` a real locally integrable function; the thesis has a
  pseudoconvex domain and a distribution. (Both are in the docstrings; `README.md:16` says "bidisc" only for Lelong–Poincaré.)
* **Ch. 2, Proposition 2.2 and Rudin's theorem** for `n ≥ 3` (M2).
* **Ch. 2, Theorem 1.4**: `u` of class `C²` near the closed bidisc. **Lemma 2.5**: `Θ = i∂∂̄u` with `u` smooth in `ℂ²`; the thesis starts from a closed real form smooth in the closed bidisc.
* **Ch. 3, Proposition 4.4**: `ψ ∈ C²` (only in `NOTEBOOK.md:85`).
* **Areas** (ch. 2, example of finite area, Corollary 3.5): the area is given by its formula or by the trace of the current; its identification with the area of the variety is not formalized.
* **Claims without number**, quoted or stated in passing: Cousin I and `H²(Ω,ℤ) = 0` give Cousin II, and the general facts on plurisubharmonic functions and currents of chapter 0; Zarantonello's and Chee's theorems in `Dⁿ`
  (only `n = 2`); that finite area gives a function of the Nevanlinna class, and the converse for the example; the results on the ball; Barrett's theorem on Bell domains and the remark on `1/(1-z₁)`; the theorem of Lyubarskii and Seip for homogeneous weights;
  the reformulation of the densities `D^±` of chapter 3 with one large `r`, or with `ν ⋆ ξ_r`; the equivalence of the two radial conditions of chapter 1 §7 (its ingredient is in the library, `BrunaOrtegaCerda/Zeros/Hardy.lean`, but it is not stated). The list was made by reading and by searches of names; it may not be exhaustive.

Repair, replace `README.md:35-40` by:
> - Ch. 0, Theorem 1.2 for a general domain of holomorphy: proved for open sets of `ℂ` and for the bidisc, and in general under the solvability of `∂̄` (Hörmander's theorem in several variables is not available).
>   Theorem 1.3: only for the bidisc. Theorem 3.1: for closed positive currents of the bidisc. Theorem 3.2: in the bidisc, for locally integrable `u`.
> - Ch. 2, Proposition 2.2 and Rudin's theorem in `Dⁿ`: the divisor is given by a holomorphic function (for `n = 2` this is no restriction, by Theorem 1.3).
> - Ch. 2, Theorem 1.4: for `u` of class `C²` near the closed bidisc. Lemma 2.5: for `Θ = i∂∂̄u` with `u` smooth in `ℂ²`. The area of a variety is given by its formula or by the trace of its current.
> - Ch. 3, Theorem 4.2 (Berndtsson, quoted): one variable, finitely many logarithmic poles, smooth data with compact support. Proposition 4.4: weights of class `C²`.
> - Ch. 3, Theorem 4.6 (Berndtsson, quoted): not formalized. *(keep the present explanation)*
> - Among the facts that the thesis states or quotes in passing, without number: the topological condition for the second Cousin problem, general facts on plurisubharmonic functions, Zarantonello's and Chee's theorems for `n > 2`, area and the Nevanlinna class,
>   the results on the ball, Barrett's theorem on Bell domains, the theorem of Lyubarskii and Seip, the reformulations of the densities `D^±`, the equivalence of the two radial conditions of chapter 1, §7.
> - The historical comments and the parts of the introduction without precise statements.

`formalization.yaml`, `status.scope`: "The numbered results of the thesis and most of the precise claims of its text. The restrictions are listed in README.md. The main ones: ..." and then the present text.

## Minor points

1. `NOTEBOOK.md:54`, wrong attribution. The exponent on p. 89 and the comparison of p. 90 (`|w₁-ζ₁| ≃ |z₁-ζ₁|` for `ζ₁ ∉ D_{z₁}`) are in the proof of **Proposition 3.2**, not of Theorem 3.4. Both accusations are right. Repair:
   "**Proposition 3.2, proof. Errors:** in the integrability condition on `θ₁₂` (p. 89) the exponents are `α+1`; the comparison of p. 90 is false for `ζ₁` near `∂D_{z₁}`. **Theorem 3.4, proof. Simplification:** the pointwise bound `ρ(ζ_j) ≤ 2|1-ζ̄_j z_j|` holds everywhere, and the auxiliary point `λ` is not needed."
2. `NOTEBOOK.md:50`, "false as worded" does not say why. Repair: "**Error:** no bounded function has zero *set* `E`, but a bounded function `≢ 0` can vanish on `E`: `f((z₁+z₂)/2)(z₁-z₂)²`, if the `a_i` are zeros of some `f ≢ 0` in `L²(𝔻) ∩ H(𝔻)` (`example_finiteArea_vanishing`; the zeros of the function of `exists_amar_function` are such a sequence: `∑(1-|a_i|)^{3/2} < ∞` by a direct computation, not formalized)."
3. Theorem 4.5 of chapter 3 takes the hypothesis of 3.4 a), which is empty as printed; so 4.5 is false only after that hypothesis is corrected. `NOTEBOOK.md:74`: add "(with the hypothesis of 3.4 a) corrected)". `blueprint/TABLE.md:67`:
   "Thm 4.5 (false as printed, with the hypothesis of 3.4 a) corrected)". `README.md`: see the text of M1. The Lean statement `theorem4_5_printed_false` is right: it says that the conclusion fails for every infinite `Γ`.
4. `README.md:57`: "they are checked with comparator" is supported by `comparator/last_run.log`, whose last lines are "Lean default kernel accepts the solution" and "Your solution is okay!" (the run ended during this review; it was not started by the reviewer).
   No repair needed.
5. `VENDORED.md:3`: "the papers that came out of the thesis" does not agree with `README.md:8` (five papers): the table has six repositories, plus MR2754834 for one file. Repair: "from the formalizations of the five papers that came out of the thesis, and from those of two later papers (MR2439653, MR2754834)".
   (That these two are the later ones was inferred from the numbers and the subjects; the author should confirm.) `README.md:77` has the same wording: "libraries of the finished papers" is fine.
6. `blueprint/M22_RudinDn.md:37`: the title says that Theorem 2.3 is "pending". It is proved (`Alexander.theorem2_3`). Repair: "proved in `M00_Cousin.md`, section F".
7. `README.md:16`: write "coefficients of closed positive currents and Lelong–Poincaré, in the bidisc". `blueprint/TABLE.md` does not show the restrictions of M3. Repairs of the first column:
   * line 14: "Thm 3.1: coefficients of closed positive `(1,1)`-currents, in the bidisc";
   * line 41: "Thm 1.4 (Andersson's formula, quoted), for `u` of class `C²` near the closed bidisc";
   * line 44: "Prop 2.2, in `Dⁿ`, and Rudin's theorem (divisors given by a function)";
   * line 47: "Lemma 2.5 (for `Θ = i∂∂̄u`, `u` smooth in `ℂ²`), Lemmas 2.6, 2.7, Thm 2.1' (general currents)";
   * line 66: "Prop 4.4 (weights of class `C²`)".
8. `fixed/tesi_corregida.pdf`:
   * §2 of chapter 3, before the Riesz formula: "fòrmula" must be "fórmula" (already in the source);
   * optional: Proposition 4.4 and Theorem 4.3 of chapter 3 leave the range `p ≥ 2` to the paragraph before them; it could be repeated in the statements;
   * the first page of the file is empty and has the number 1; the title is on the second page. Remove it.

## State of the repairs at the end of this review (working tree, not committed)

* Applied, and read again: B1; B2 for the file (the new default paths are relative; the script was not run); M1, except the words "once the hypothesis of 3.4 a) is corrected" for Theorem 4.5 in `README.md`; M2;
  M3, in an earlier form without the densities `D^±`, the radial conditions and the word "Among"; minor points 1, 2, 5, 6, 8 (the corrected thesis was compiled again: 134 pages, no other change in the text);
  the `NOTEBOOK.md` part of 3; `README.md:16` and `TABLE.md:44` of 7.
* **Open:** the history (B2), a decision of the author; the words on Theorem 4.5 in `README.md` and `TABLE.md:67`; the additions to the last list of `README.md` (M3); lines 14, 41, 47, 66 of `TABLE.md` (point 7).
* One text of an earlier version of this report was applied and should be corrected: in `NOTEBOOK.md`, finite-area example, the end "(…; the function of `exists_amar_function` gives such a sequence)" should be
  "(…; the zeros of the function of `exists_amar_function` are such a sequence: `∑(1-|a_i|)^{3/2} < ∞` by a direct computation, not formalized)".

## What was checked

* **Statements.** The whole of `TesiOrtegaCerdaChallenge.lean`, definitions included, against the text of chapters 0 to 3: all the results named in the request, and the other numbered ones. Looked for empty hypotheses, junk values
  (`log 0`, division by 0, integrals of non-integrable functions, `⊤.toReal`, unbounded suprema), order of quantifiers, missing conclusions, undeclared hypotheses. Only the restrictions in M2 and M3 were found. The only main theorem with a hypothesis from the literature is
  `Cousin.theorem1_2`, and it is declared; so "No hypothesis is taken from the literature" is true with the exception that the next sentence of `README.md` gives.
* **Accusations of the notebook**, recomputed or checked against the source, and right: ch. 1: 4.1 (4) and (5), 9.6, proof of 1.1, bound `1/9` of 1.2, §3, proof of 7.1, 8.1, 9.2, the cut-off, the example of §7; ch. 2: kernel `k`, Lemma 2.5 (for its orientation), 2.6, the
  finite-area example, 3.1, proof of 3.2, 3.3; ch. 3: 4.4, 4.5, `c_r` (recomputed: `c_r = r²/(1-r²) log(1/r²) + log(1/(1-r²)) - (1/3)log 4 - log(4/3)`, as in the corrected thesis), the Riesz formula of 2.4, `ψ = φ + πv` in 4.1 and 4.3, 6.4, 6.5. Wrong: 3.4 a) (B1); 3.2 and 2.5 need the rewording of M1.
* **Corrected thesis.** The statements 4.1, 8.1, 9.6 (ch. 1), 1.4, the finite-area example, 2.5, 3.2, 3.3 (ch. 2), 3.4, 4.1, 4.3, 4.4, 4.5 (ch. 3) agree with Lean, up to the restrictions of M3. All the pages seen as thumbnails, five at reading size; one overfull box of 3 pt; no unresolved reference. Automatic spelling check.
* **Figures of the drafts**, recounted: 120 files, 38327 lines; 132 theorems in the challenge file, in `config.json` and in `formalization.yaml`, the same names; every Lean file named in the yaml exists and contains the theorem; no `sorry`, `axiom`, `native_decide`, `set_option`, `nolint`, `maxHeartbeats`, `have _ :=` in `TesiOrtegaCerda/`; no line over 100 characters;
  longest file 1108 lines; no proof over 100 lines; the challenge file imports only Mathlib; all the Lean names in `TABLE.md` are main theorems; all the relative links work.
* **Files.** Tracked files, drafts and the whole history: no TeX source, no original PDF, no `literature/`, no `STATE.md`; only PDF, the corrected thesis. All the addresses are no-reply ones. The reviews name source files (`CHAP2.TEX`) but do not contain them.

## What was not checked

* No proof was read, and nothing was compiled: axioms, warnings, `#lint` (1968 declarations), the 478 constants of `check_constants.sh` and the claim "no main statement changed" are taken from the project.
* The theorems that the thesis quotes were compared with the thesis, not with the original papers.
* The accusations on proofs other than those listed above; the proofs of the corrected thesis were not reviewed line by line.
* The statements in the vendored libraries that are not in the challenge file, and `VENDORED.md` against the sibling repositories (commits, number of files).
* That each listed misprint is one; the pages of the corrected thesis at reading size, except five.

## Response of the coordinator
The findings on numbered results (3.4 a), 4.3, 4.4 of chapter 3; 2.5, 3.2, 3.3 of chapter 2; 8.1 of chapter 1) and the presence in the thesis of the quoted facts of M3 were checked against its text;
the rest was applied on the reading of the referee. Remarks:
* B2: the script is repaired (tested in a new clone). The history is not rewritten: it contains only the names of two folders. The author decides before the repository becomes public.
* Theorem 4.3: the thesis gives the range `p ≥ 2` in the paragraph before the statement, so only Proposition 4.4 is changed.
* No Lean file was changed after this review.
