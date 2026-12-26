# The results of the thesis and where they are proved

Numbers are those of the PDF of the thesis; each chapter has its own numbering. The Lean names are in the namespace `Tesi`.
"Library" = proved in the formalization of one of the papers that came out of the thesis (copied here, see `VENDORED.md`) and restated
with the numbers of the thesis. "New" = proved here. The documents `M*.md` contain the proofs of the new modules.

## Chapter 0: preliminaries (known results; the thesis gives short proofs of some of them, and none of Theorem 1.3)

| Result | Lean | Origin |
|---|---|---|
| Thm 1.1: Cousin II solvable ⇒ every divisor is principal | `Cousin.theorem1_1` | new, M00 |
| Thm 1.2: Cousin I in domains of holomorphy | `Cousin.theorem1_2`; `theorem1_2_pseudoconvex`, `theorem1_2_plane`, `theorem1_2_bidisc`; `∂̄` in pseudoconvex sets: `IsPseudoconvex.dbarSolvable`, with `IsDomainOfHolomorphy.isPseudoconvex` | new, M41 (PaperLib), M00 |
| Thm 1.3: analytic sets of dimension `n-1` are zero sets if `H²(Ω,ℤ) = 0`; the remark on ball and polydisc | `Cousin.theorem1_3`, `theorem1_3_divisor`, `cousinTwo_of_cechH2Zero`, `IsAnalyticHypersurface.exists_isCousinDatum`; `theorem1_3_singular`, `theorem1_3_components_singular`, `cechH2Zero_of_singularH2Zero`, `singularH2Zero_iff_isZero_homology`, `singularH2Zero_of_convex` (singular cohomology), `theorem1_3_convex`, `cechH2Zero_of_contractibleSpace`; `theorem1_3_bidisc` (elementary) | new, M41, M50, M00 |
| Thm 1.3 for divisors `(X_i, m_i)`; the irreducible components are hypersurfaces; divisors and Cousin data | `Cousin.theorem1_3_components`, `theorem1_3_components_convex`, `irreducibleComponents_spec`, `IsCousinDatum.exists_isDivisor`, `IsDivisor.exists_isCousinDatum`, `IsCousinDatum.equivalent_iff`, `multiplicity_unique` | new, M50, M51 |
| Thm 3.1: coefficients of positive `(1,1)`-currents (closed currents of the bidisc) | `Cousin.theorem3_1`, `theorem3_1_positive`, `theorem3_1_inequality` | new, M00 |
| Thm 3.2: Lelong–Poincaré, in the bidisc | `Cousin.theorem3_2`, `existsUnique_isDivisorCurrent` | new, M00 |

## Chapter 1: zeros in the disc

| Result | Lean | Origin |
|---|---|---|
| Thm 1.1 and the remark after it | `Chapter1.theorem1_1`, `remark_theorem1_1` | library; the remark is new |
| Prop 1.2 (Luecking), Lemma 1.3 (Schur) | `Chapter1.proposition1_2`, `lemma1_3`, `lemma1_3_lintegral` | library |
| Thm 2.1, Prop 2.2 (energy) | `Chapter1.theorem2_1`, `proposition2_2` | library |
| §3, dyadic form | `Chapter1.dyadic_form` | library |
| Thm 4.1 (five equivalences) | `Toeplitz.theorem4_1`, `theorem4_1_pseudoDisc`, `theorem4_1_berezin`, `theorem4_1_five_one`, `theorem4_1_schatten`, `theorem4_1_four_one`, `theorem4_1_four_five`, `theorem4_1_one_four_false` | new, M14 |
| Cor 5.1, Thm 5.2, subsequences | `Chapter1.corollary5_1`, `theorem5_2`, `zeros_subsequence`, `zeros_subsequence_memW` | library; the last one is new |
| Thm 6.1 (random zeros) | `Chapter1.theorem6_1_necessity`, `theorem6_1_sufficiency` | library |
| §7, the classes of Beller | `Chapter1.beller_inclusions`, `beller_classes_one`, `beller_strict`, `beller_example` | new |
| Thm 7.1, Cor 7.2, Thm 7.3 | `Chapter1.theorem7_1`, `corollary7_2_necessity`, `corollary7_2_sufficiency`, `theorem7_3` | library |
| Prop 8.1, Thm 8.2, Cor 8.3 | `Chapter1.proposition8_1`, `proposition8_1_iff`, `theorem8_2`, `corollary8_3` | library |
| Thm 9.1, Lemmas 9.2, 9.3, Thm 9.7, Lemma 9.8 | `Chapter1.theorem9_1`, `lemma9_2`, `lemma9_3`, `theorem9_7`, `lemma9_8` | library |
| Thm 9.4 (Coifman–Meyer–Stein, quoted) | `theorem9_4` | new, M19 |
| Prop 9.5 (quoted) | `proposition9_5` | new, M19 |
| Prop 9.6 (Triebel, quoted; false as printed) | `proposition9_6` (corrected) | new, M19 |

## Chapter 2: zeros in the bidisc

| Result | Lean | Origin |
|---|---|---|
| Thm 1.1, Cor 1.2, Thm 1.3 (Charpentier) | `Chapter2.theorem1_1`, `theorem1_1_slices`, `corollary1_2`, `theorem1_3`, `theorem1_3_remark` | library |
| Thm 1.4 (Andersson's formula, quoted), for plurisubharmonic `u ∈ L¹(𝔻²)`, almost everywhere; for `u` of class `C²` near the closed bidisc, everywhere | `Andersson.theorem1_4_psh`, `theorem1_4_current`, `IsPlurisubharmonicOn.exists_isSolution`; `theorem1_4`, `pluriharmonicPart_isProjection`, `pluriharmonicPart_orthogonal` | new, M50; M21 |
| Prop 1.5, Prop 1.6, Lemma 1.7 | `Chapter2.proposition1_5`, `proposition1_6`, `lemma1_7` | library |
| Thm 2.1 | `Chapter2.theorem2_1`, `theorem2_1_rudin`, `theorem2_1_chee` | library |
| Prop 2.2, in `Dⁿ`, and Rudin's theorem (divisors given by a function) | `Torus.proposition2_2`, `proposition2_2_nhds`, `rudin_polydisc`, `rudin_polydisc_nhds` | new, M22 |
| Thm 2.3 | `Alexander.theorem2_3`, `exists_coprime_factorization` | new, M00 |
| Lemma 2.4 | `Bounded.lemma2_4_slices`, `lemma2_4_blaschke` | new, M24 |
| Lemma 2.5, for closed real forms with coefficients in `C^∞(D̄²)`; for `Θ = i∂∂̄u` | `Bounded.lemma2_5_form`; `lemma2_5` | new, M50; M24 |
| Lemmas 2.6, 2.7, Thm 2.1' (general currents) | `Bounded.lemma2_6`, `lemma2_7`, `theorem2_1_prime` | new, M24 |
| Thm 2.8 (Gauss) | `Chapter2.theorem2_8`, `theorem2_8_measure`, `theorem2_8_log` | new, M40 |
| Example: a variety of infinite area | `Chapter2.example_infiniteArea`, `exists_innerFunction_not_finiteBlaschke` | new, M40 |
| Example: finite area (corrected) | `Chapter2.example_finiteArea*` | library and new |
| Amar's example | `Chapter2.example_amar_bounded`, `example_amar_not_zeroSet`, `exists_amar_function`, `exists_amar_example` | library; the existence of the function is new, M40 |
| Prop 3.1, 3.2, Lemma 3.3 and example, Thm 3.4, Cor 3.5 | `Growth.proposition3_1`, `proposition3_2`, `lemma3_3`, `example3_*`, `exists_not_integrable_deriv`, `exists_solution_average_le`, `theorem3_4`, `corollary3_5` | new, M23 |

## Chapter 3: interpolation and sampling

| Result | Lean | Origin |
|---|---|---|
| Thm 2.1, 2.2 (Seip–Wallstén, quoted) | `Interpolation.theorem2_1`, `theorem2_2` | new, M31 |
| Thm 2.3, 2.4 | `Interpolation.theorem2_3a`, `theorem2_3b`, `theorem2_4a`, `theorem2_4b` | new, M31, from the case of `C²` weights of the library |
| Thm 3.1, 3.2 (Seip, quoted) | `Interpolation.theorem3_1`, `theorem3_2`, `bergman_isInterpolating_iff` | new, M31 |
| Thm 3.3, 3.4 | `Chapter3.theorem3_3a`, `theorem3_3b`, `theorem3_4a`, `theorem3_4b` | library |
| Thm 3.5 (Ohsawa, quoted) | `Chapter3.theorem3_5`, `hasInvLapGE_of_contDiffOn` | new, M40 |
| §3, growth of the constant `c_r` | `Chapter3.xiConst_div_log_tendsto` | new |
| Thm 4.1, 4.3 | `Interpolation.theorem4_1`, `theorem4_3`, `theorem4_3_avg` | new, M31 |
| Thm 4.2 (Berndtsson, quoted) | `Chapter3.theorem4_2`: one variable, finitely many logarithmic poles | library |
| Prop 4.4, for every subharmonic weight and discs of any radius; for weights of class `C²` | `Interpolation.proposition4_4_subharmonic`; `proposition4_4` | new, M50; M31 |
| Thm 4.5 (false as printed, with the hypothesis of 3.4 a) corrected) | `Chapter3.theorem4_5` (corrected), `theorem4_5_printed_false` | library |
| Thm 4.6 (Berndtsson, quoted) | not formalized (see `README.md`); not needed for 4.5 | |
| Thm 6.1, Lemma 6.2, Prop 6.3, Lemmas 6.4–6.6 | `Bergman.theorem6_1`, `lemma6_2`, `proposition6_3`, `lemma6_4`, `lemma6_5_sum`, `lemma6_5_count`, `lemma6_6`, `exists_interpolatesWith` | new, M36 |
