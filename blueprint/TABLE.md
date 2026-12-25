# The results of the thesis and where they are proved

Numbers are those of the PDF. **Status**: `done` = proved in a finished project, to be vendored and restated here;
`part` = a part is proved there; `new` = to be formalized here; `quoted` = the thesis quotes it from the literature.
The projects were read, not modified. Commits read: MR1612330 `2c01c60`, MR1405591 `70df5e7`, MR1340337 `2d0a020`,
MR1655834 `bfc86e0`, MR1611181 `cb24cf6`. The entries under "Plan" are intentions, not results.

## Chapter 0: preliminaries (all quoted, without proof, in the thesis)

| Result | Status | Where / plan |
|---|---|---|
| Thm 1.1: Cousin II solvable ⇒ every divisor is principal | new | short, from the definition with Cousin data |
| Thm 1.2: domain of holomorphy ⇒ Cousin I | part | open sets of `ℂ`: `TauCeti.exists_differentiableOn_sub_eq_of_cocycle`. Polydisc: from `IsOfType.exists_delBar_eq_of_polydisc`. General domain: needs Hörmander on pseudoconvex domains; candidate for "not proved" |
| Thm 1.3: pseudoconvex and `H²(Ω,ℤ)=0` ⇒ every divisor is principal | new | Čech form with `∂̄`-solvability as in 1.2; the bidisc case is the one used in chapter 2 |
| Thm 3.1: coefficients of positive (1,1)-currents are measures | part | bidisc: `ZB.ClosedPositiveCurrent.exists_density` |
| Thm 3.2: Lelong–Poincaré | part | bidisc, through slices, inside `ZB.corollary23`; to be stated |

## Chapter 1: zeros in the disc

| Result | Status | Where / plan |
|---|---|---|
| Thm 1.1 (`Δu=μ` in `L^p` iff `μ(D_w)∈L^p`) | done | `BrOC.theorem4_4` |
| Prop 1.2 (Luecking), Lemma 1.3 (Schur) | done | in `BrOC.theorem4_4`; `ZB.lemma26` |
| Thm 2.1 (energy, `p=2`), Prop 2.2 | done | `BrOC.Disc.l2_criterion` (in `Disc/Energy.lean`, not in its comparator), `BrOC.lemma4_3` |
| §3, dyadic form | done | `BrOC.dyadic_iff` |
| Thm 4.1 (five equivalences) | part | (1)⟺(2), (5)⇒(1), (1)⇒(3) in `BrOC.theorem4_4`; false for (5) at `p=1`: `theorem4_4_e_one_counterexample`. New: (3)⇒(1), and (4) (Schatten, with the invariant measure). Schatten tools: `MR2754834/FockHankel/Schatten.lean` |
| Cor 5.1, Thm 5.2 (hyperbolic stability), subsequences | done | `BrOC.theorem5_1_A`, `zeroSeq_A_hyperbolic`, `zeroSeq_A_subtype` |
| Thm 6.1 (random zeros) | done | `BrOC.theorem5_2` (all real `p`) |
| Thm 7.1, Cor 7.2, Thm 7.3 (`B_p`) | done | `BrOC.theorem5_1_W`, `radialCondition_iff_exists_memA/memB`, `theorem5_3` |
| Prop 8.1, Thm 8.2, Cor 8.3 | done | `BrOC.exists_subharmonic_Lp_iff`, `theorem2_1` |
| Thm 9.1, Lemmas 9.2, 9.3, Thm 9.7, Lemma 9.8 | done | `BrOC.theorem3_1`, `lemma3_2`, `theorem3_4`, `theorem3_1_one`, `theorem3_3` |
| Thm 9.4 (Coifman–Meyer–Stein) | quoted, part | the case used is inside MR1612330; the general equivalence is new |
| Prop 9.5 (`‖∂j∂k f‖_p ≤ A_p‖Δf‖_p`) | quoted | new, from Tau Ceti `Analysis/Fourier/RieszTransform` |
| Prop 9.6 (Triebel) | quoted | false as printed (`f=1`); corrected version new |

## Chapter 2: zeros in the bidisc

| Result | Status | Where / plan |
|---|---|---|
| Thm 1.1, Cor 1.2, Thm 1.3 (Charpentier) | done | `ZB.theorem21`, `corollary23`, `theorem24` |
| Thm 1.4 (Andersson's formula) | quoted | M21, proved here; signs to be corrected |
| Prop 1.5, 1.6, Lemma 1.7 | done | `ZB.proposition22`, `lemma27`, `lemma28` (`p>1`; false for `p=1`) |
| Thm 2.1 | done | `COC.theorem1` |
| Prop 2.2 (`D^n`) | part | M22: complete proof for every `n`, without components and without quoting Rudin |
| Thm 2.3 | part | `COC.theorem3_core` (splitting as hypothesis); plan for the rest in M22 |
| Lemma 2.4 | part | `COC.lemma1`, `lemma2_jensen`, `lemma2`; the Blaschke condition is new |
| Thm 2.1' and Lemmas 2.5–2.7 for general currents | part | divisors: `COC.theorem1'`, `lemma3`, `lemma4`; general currents new |
| Thm 2.8 (Gauss), examples | part | examples in MR1405591, finite area corrected; the variety of infinite area is new |
| Prop 3.1, 3.2, Lemma 3.3 and example, Thm 3.4, Cor 3.5 (`A^{-∞}(D²)`) | new | M23. The solution `ZB.sol` does not suffice: its `θ₁₁` term is a slice; a symmetric form is needed (Andersson). `kerM` of MR1611181 is reused |

## Chapter 3: interpolation and sampling

| Result | Status | Where / plan |
|---|---|---|
| Thm 2.1, 2.2 (Seip–Wallstén) | done | special case of `BD.theorem1`, `theorem1_top`, `theorem2` |
| Thm 2.3, 2.4 | done, `C²` weights | `BOC.theorem1a/1b`, `theorem2a/2b`; bounded distributional Laplacian by mollification: new |
| Thm 3.1, 3.2 (Seip, disc) | part | `FRS.Disc.disc_interpWith_iff` (`1≤p≤∞`), `disc_sampling_iff` (`p=∞`) of MR2439653; new: translation to `B^p_α` and to the density of the thesis; sampling for `p<∞` to be checked there |
| Thm 3.3, 3.4 | done, `C²` weights | `BOC.theorem3a/3b`, `theorem4a/4b` |
| Thm 3.5 (Ohsawa) | done, `C²` weights | `BOC.theoremE` |
| Thm 4.1, 4.5 | done | `BOC.theorem5`, `theorem6` (corrected definition) |
| Thm 4.2 (Berndtsson, `ℂⁿ`) | quoted, part | one variable: `BOC.theoremF_holds` |
| Thm 4.3 (`F^p_φ`) | part | from `BD.theorem2`, after comparing the density conditions |
| Prop 4.4 | new | Riesz–Thorin (Tau Ceti) between Hörmander and Theorem F |
| Thm 4.6 (Berndtsson) | quoted | not proved in MR1340337 and not needed for 4.5 |
| Thm 6.1 (necessity in `B^p_α`) | part | `p=∞`, non-strict: `DHM.upperDensity_le_of_isInterpolatingBergman`; strict, all `p`: `FRS.Disc.disc_interpWith_iff`, after translation |
| Lemmas 6.2, 6.4–6.6, Prop 6.3 | new | elementary; follow the proof of the thesis |

## Order of work

1. Chapter 3, §6 (self-contained, M36) and chapter 1, Thm 4.1 (M14). 2. Chapter 2, §3. 3. Lemmas 2.4–2.7 and Thm 2.1'.
4. Andersson's formula, Prop 2.2 in `D^n`. 5. Chapter 0. 6. Quoted theorems 9.4–9.6, 4.2.
A quoted theorem that turns out to be too heavy is reported as not proved; it is not assumed in another theorem without
being named.
