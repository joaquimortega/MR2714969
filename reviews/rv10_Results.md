# rv10: statements of Chapter1-3/Results.lean against the thesis

Status: COMPLETE. 49 theorems checked. No Lean file changed, nothing built. Proofs not reviewed.

Summary: one statement literally weaker than it should be (P1, `theorem4_2`, repairable from itself at the price of the constant); the rest are faithful, up to documentation items (P2, P5-P7) and optional strengthenings (P3, P4). No vacuity found. Harmless junk value in `lemma1_7`: at `ζ₂ = z₂` the logarithm is `0` instead of `+∞`, which matters only for the countably many `z₂` with `μ{ζ₂ = z₂} > 0`, a null set. The three known weak statements (2.8, Amar, 3.5) are not counted.

The Gauss, Amar and Ohsawa rows concern results that are being replaced.

## Table

| file | theorem | verdict |
|---|---|---|
| Ch1 | `proposition1_2` | faithful (any δ, ε; p≥1) |
| Ch1 | `theorem1_1` | faithful (p=1 added, stated) |
| Ch1 | `lemma1_3` | faithful after listed misprint; adds s-finiteness (P7) |
| Ch1 | `theorem2_1` | faithful |
| Ch1 | `proposition2_2` | faithful after listed 1/4π |
| Ch1 | `dyadic_form` | faithful |
| Ch1 | `corollary5_1` | faithful |
| Ch1 | `theorem5_2` | faithful |
| Ch1 | `zeros_subsequence` | faithful |
| Ch1 | `theorem6_1_necessity` | faithful |
| Ch1 | `theorem6_1_sufficiency` | faithful after a correction **not in NOTEBOOK** (P5) |
| Ch1 | `theorem7_1` | faithful after a correction **not in NOTEBOOK** (P5) |
| Ch1 | `corollary7_2_necessity` | faithful |
| Ch1 | `corollary7_2_sufficiency` | faithful after a correction **not in NOTEBOOK** (P5) |
| Ch1 | `theorem7_3` | faithful |
| Ch1 | `proposition8_1` | faithful after listed sign/constant |
| Ch1 | `proposition8_1_iff` | faithful |
| Ch1 | `theorem8_2` | faithful after listed 1<p, 0<α<n |
| Ch1 | `corollary8_3` | faithful after listed u≢0 |
| Ch1 | `theorem9_1` | faithful (p=1 added, stated) |
| Ch1 | `lemma9_2` | faithful |
| Ch1 | `lemma9_3` | faithful after listed dependence on q |
| Ch1 | `theorem9_7` | faithful |
| Ch1 | `lemma9_8` | faithful |
| Ch2 | `theorem1_1_slices` | faithful |
| Ch2 | `theorem1_1` | faithful (p=1 added, stated) |
| Ch2 | `corollary1_2` | faithful |
| Ch2 | `theorem1_3` | faithful |
| Ch2 | `theorem1_3_remark` | faithful |
| Ch2 | `proposition1_5` | faithful |
| Ch2 | `proposition1_6` | faithful |
| Ch2 | `lemma1_7` | faithful; the two corrections (p>1 listed; `|D_z²|`→`|D_z|` **not in NOTEBOOK**, P6) |
| Ch2 | `theorem2_1` | faithful |
| Ch2 | `theorem2_1_rudin` | faithful (n=2) |
| Ch2 | `theorem2_1_chee` | faithful (n=2) |
| Ch2 | `example_finiteArea` | faithful after listed correction |
| Ch2 | `example_finiteArea_area` | faithful |
| Ch2 | `example_finiteArea_vanishing` | faithful |
| Ch2 | `example_amar_not_zeroSet` | faithful (f as hypothesis: being replaced) |
| Ch2 | `example_amar_bounded` | faithful |
| Ch2 | `theorem2_8` | weaker (known, being replaced); no other problem found |
| Ch3 | `theorem3_3a` | faithful |
| Ch3 | `theorem3_3b` | faithful |
| Ch3 | `theorem3_4a` | faithful after listed correction |
| Ch3 | `theorem3_4b` | faithful |
| Ch3 | `theorem3_5` | faithful for C² weights (known, being replaced) |
| Ch3 | `theorem4_2` | **problem**: conclusion weaker than the restricted statement announced (P1); data restricted (P2) |
| Ch3 | `theorem4_5` | faithful after listed correction |
| Ch3 | `theorem4_5_printed_false` | faithful |

## Problems (by severity)

### P1. `theorem4_2`: the junk value of `log` at the poles weakens the conclusion (statement)
`BOC.logPoleWeight ψ₀ S` uses `Real.log 0 = 0`, so at a pole `s` its value is `ψ₀ s + ∑_{s' ≠ s} log ‖s - s'‖²` instead of `-∞`, and `supBall` (the thesis' `ψ̃`)
takes this value into its supremum. It can be larger than the true supremum, by an unbounded amount: `ψ₀ = M Re z + δ|z|²`, `S = {0.999}`, `z = 0`, `M = 1000`:
the value at the pole is about `M s ≈ 999`, the true supremum over the unit disc about `993` (in general the gap is about `log(M/2) - M(1-s)`, unbounded as `M → ∞` with `M(1-s)` bounded).
Hence `e^{-supBall/2}` is too small and the inequality is weaker than Berndtsson's by an unbounded factor. (The comment in `BerndtssonOrtegaCerda/Defs.lean` notes
that the junk "weakens the conclusion"; this is recorded neither in the header of `Chapter3/Results` nor in NOTEBOOK.)
**But the correct statement follows from the present one**, with another constant. Let `g = ψ₀ + ∑_{s'≠s} log|· - s'|²` (subharmonic; `g s` is the junk value at `s`).
For `s ∈ B(z, 1/2)` and `r < 1/2` one has `ψ = g + log r²` on `|ζ - s| = r`, so the mean value inequality gives `g s ≤ sup_{B(z,1)∖S} ψ - log r²`, i.e. the junk sup over radius `1/2`
is at most the true sup over radius `1` plus `log 4`. The radius-`1/2` version of the present theorem follows by dilation (apply it to `ψ(w/2)`, with `δ/4`, the constants `log(1/4)` going into `ψ₀`).
**Proposed change** (in `Chapter3/Results`, no edit of the vendored library): for every `R > 0` there is `C = C(δ, R)` such that the conclusion holds with `⨆ ζ : ↥(ball z R \ ↑S), logPoleWeight ψ₀ S ζ`
in place of `supBall … 1 z`; derive it from `theoremF_holds` by dilation and the mean value inequality. This also removes the "radius 1" restriction of P2.

### P2. `theorem4_2`: restrictions not announced
Besides "one variable, finitely many poles, radius 1": `ψ₀` must be `C²` on all of `ℂ`, and `f` smooth with **compact support** (the thesis takes any `∂̄`-closed `f` with finite right side).
**Change**: say so in the docstring and header, and in NOTEBOOK. (Radius 1 versus the radius `ε₀/2` used in the proof of 4.1: other radii follow by dilation, with a constant depending on `δ R²`; not stated.)

### P3. Docstrings / headers that claim more than the statement
- `example_finiteArea_area` gives the area of the lens only; "the area of the line is twice that" and hence "`E` has finite area" are not formal statements, and no theorem gives a sequence with `∑(1-|a_i|) = ∞` and `∑(1-|a_i|)^{3/2} < ∞`.
  **Change** (optional): one existential statement with such a sequence, or say in the docstring that only the lens estimate is formal.

### P4. `lemma1_3`: integrability of `K(x,·) f` not asserted
`Tf` is a Bochner integral (`0` if not integrable), so the displayed inequality alone does not say that `Tf` is defined a.e. It follows from the same Schur bound applied to `|f|`.
**Change** (optional): add the conjunct `∫⁻ x, (∫⁻ y, ENNReal.ofReal (K x y) * ‖f y‖ₑ ∂μ) ^ p ∂μ ≤ C^p ∫⁻ ‖f‖ₑ^p` (this is exactly what `ZB.lemma26` gives).

### P5. Correction missing from NOTEBOOK: points equal to `0` (Theorems 6.1, 7.1, Corollary 7.2)
"Only finitely many points (radii) may be 0" is needed (the annuli do not count the origin, so infinitely many zeros at 0 satisfy the condition) and is only in the header of `Chapter1/Results`.
**Change**: add the line to NOTEBOOK, chapter 1.

### P6. Correction missing from NOTEBOOK: Lemma 1.7 of chapter 2
The hypothesis `μ(D_z)/|D_z²|` must be `μ(D_z)/|D_z|`; NOTEBOOK records only `p > 1`. **Change**: add it.

### P7. Minor deviation recorded only in the docstring
`lemma1_3` assumes `μ` s-finite (the thesis: any measure space). Harmless; a line in NOTEBOOK would do.

## Missing numbered results

All numbered theorems, propositions, lemmas and corollaries of chapters 1-3 were found in `Results` or in the other modules listed in the task, **except**:
- Stated but **not yet proved** (only in `Chapter2/Bounded/Statements.lean`, with `sorry`, at the time of this review): `lemma2_4_slices`, `lemma2_4_blaschke`, `lemma2_6`, `theorem2_1_prime`.
- Chapter 3, Theorem 4.6 (Berndtsson, the disc; quoted by the thesis, not needed for 4.5; TABLE says "quoted"). Not formalized anywhere: say so in README/report.

(Found by grepping declaration names and bold docstrings; the statements outside the three `Results` files were not reviewed. `Chapter2/Bounded` (2.1', Lemmas 2.4-2.7) and
`Chapter3/Interpolation` were in progress; their `Statements.lean` contain `sorry` by design and were not checked for proofs.)

Stated examples and unnumbered claims not found:
- Ch. 2 §2: the variety of infinite area far from the torus (planned, M40 C2).
- Ch. 1 §7: the example `f = exp(-(1+z)/(1-z))` (`log⁺|f| = 0`, `log|f| ∉ L²`).
- Ch. 1 §7: `RB_p ⊂ B_p ⊂ AB_p`, and the three classes coincide for `p = 1`: proved in the library (`MemA.memB`, `MemB.memW`, `memA_one_iff_memW_one`) but not restated under thesis numbering. Also "subsequences for `AB_p`" (immediate from 7.1).
- Ch. 1, remark after the proof of 1.1 (p. of `pagnota`): equivalence with `∫ μ(D_z)^{p-1} (1-|z|²)² dμ < ∞` (inside the library, not restated).
- Ch. 3 §3: `c_r / log(1/(1-r)) → 1` and the reformulation of Seip's densities with `ν ⋆ ξ_r` (only bounds used inside proofs, unless `Interpolation` states it under another name).
