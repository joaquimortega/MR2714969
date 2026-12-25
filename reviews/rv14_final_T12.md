# rv14. Final review of Theorems 1.2 and 1.3 of chapter 0

Scope: the final Lean statements, their definitions, the steps D2 and D3 of `blueprint/M41_CousinGeneral.md`, the text of the documents on chapter 0,
PaperLib and Hörmander, and the points of `rv13_M41.md`. The files were being edited during the review; the findings are those that still hold at its end.

## Findings

| # | Place | Severity | What | Proposed repair |
|---|---|---|---|---|
| 1 | `TesiOrtegaCerda/Chapter0/CousinTwo.lean`, module docstring and docstring of `theorem1_3_bidisc`; the latter is copied into `TesiOrtegaCerdaChallenge.lean` | error | Both say that reduced local equations of an analytic set are "not formalized". They are now: `exists_reduced_equation`, `IsAnalyticHypersurface.exists_isCousinDatum`, `theorem1_3`. | Rewrite both (point to `Theorem13`), then regenerate the challenge file. |
| 2 | `formalization.yaml` | error | Old text. The scope says that Theorem 1.2 has the solvability of `∂̄` as a hypothesis and that Theorem 1.3 is only for the bidisc. The entry `theorem1_2` gives the file `CousinOne.lean` and a literature dependency (Hörmander, "explicit hypothesis"); both are false. `theorem1_3`, `theorem1_3_divisor`, `theorem1_3_convex` and the other new theorems are missing. It says 120 files, 38300 lines, 132 theorems. | Regenerate, and correct the template of the scope text. |
| 3 | `blueprint/QUALITY_PASS.md`, mechanical checks | error | "the 478 constants in the statements of the 144 main theorems": 478 is the number for 132 theorems. The log `scratch/t12_c5.log` says 494 constants, 144 theorems, 0 different. | Write 494. |
| 4 | `VENDORED.md`, PaperLib, first item | error (small) | It says that the imports of `PseudoconvexDomain` were replaced. A diff shows that only one theorem was removed from that file; its imports did not change. | Remove `PseudoconvexDomain` from the list of files with changed imports. |
| 5 | `VENDORED.md`, "The module docstrings of these files describe what is left"; `PaperLib/.../PseudoconvexHormander.lean` | error (small) | The module docstring still announces "additive Cousin splitting", but that theorem was removed. | Delete these words in the docstring. |
| 6 | `blueprint/TABLE.md`, title of chapter 0 | error (small) | "quoted, without proof, in the thesis": the thesis proves Theorems 1.1 and 1.2 and gives a proof of 3.2. | Say that Theorem 1.3 is stated without proof, and the others are proved briefly or quoted. |
| 7 | `README.md` (Status), `blueprint/QUALITY_PASS.md` | remark | "comparator accepts all of them / the 144 theorems". At the end of this review `comparator/last_run.log` was still running (kernel check of the solution), without a final success line. | Keep the sentence only if the run ends with success. |
| 8 | `blueprint/M00_Cousin.md`, lines 3-4 | remark | Names files that do not exist: `Chapter0/Statements`, `Merge`, `Exhaustion`, `Bidisc`, `Chapter2/Alexander/Statements`. | Update the list. |
| 9 | `CousinTwo.lean`, "It uses it only in the bidisc" | remark | `M00_Cousin.md`, C, says that Proposition 2.2 of chapter 2 also uses Theorem 1.3 in `Dⁿ`. | Align the two (repair with point 1). |
| 10 | `README.md`, "Not formalized"; chapter 0, §1 | remark | The thesis also says that divisors `(X_k, m_k)` correspond one to one to classes of Cousin data (with irreducible components). Lean only uses Cousin data; this correspondence is not formalized and not listed. It does not affect Theorem 1.3 for sets. | Add it to the list. |
| 11 | `README.md`, table "Repository" | remark | No row for `PaperLib/`. | Add it. |
| 12 | `blueprint/M41_CousinGeneral.md`, D1 and D3 | remark | The open set `U` of the Proposition is never written (rest of point 4 of rv13). | Say `U = B × Δ` inside the given neighbourhood, with `f = W u`, `u ≠ 0` on `U`. |
| 13 | `CechH2Zero` | remark | No Lean example shows that the condition can fail. By hand: `(ℂ∖{0})²` is pseudoconvex and has `H² = ℤ`, so it does not satisfy it. This is not a defect. | None needed. |
| 14 | Docstring of `Chapter2/Torus/Proposition22.lean`; `blueprint/M22_RudinDn.md`, line 16 | remark | Both say that the existence of a function `H` with a given divisor is the second Cousin problem in `Dⁿ` (part of the encoding). Not false, but this is now proved: `theorem1_3_divisor` with `isPseudoconvex_of_convex` and `cechH2Zero_of_convex` (`README.md` and `NOTEBOOK.md` say so). | Add the pointer. |

There is no gap in the mathematics of the statements.

## The Lean statements

* `theorem1_2`: finite-dimensional complex normed space, `IsDomainOfHolomorphy Ω` implies `CousinOne Ω`, for index sets in every universe. It says the thesis, and more (any such space, `Ω` not necessarily
  connected). `theorem1_2_pseudoconvex` is an addition.
* `theorem1_3`: `IsPseudoconvex Ω`, `CechH2Zero Ω`, `IsAnalyticHypersurface Ω X` imply `X = {z ∈ Ω | F z = 0}` with `F` holomorphic in `Ω`. It says the thesis. `theorem1_3_divisor` gives it with
  multiplicities, for Cousin data. `theorem1_3_convex` gives the remark on the ball and the polydisc.
* No hidden hypothesis: the only extra assumption is finite dimension. Printed axioms of `theorem1_2`, `theorem1_3`, `theorem1_3_divisor`, `theorem1_3_convex`, `cechH2Zero_of_contractibleSpace`:
  `propext`, `Classical.choice`, `Quot.sound`.
* The eleven definitions of `Defs.lean` used here have the same text in the challenge file.

## The definitions

* `IsDomainOfHolomorphy` is Hörmander's Definition 2.5.1. The empty set and the whole space are domains of holomorphy (checked in Lean, `scratch/rv14_x.lean`). Disconnected sets are allowed, and `U₂` must be connected.
  In dimension 0 the only open sets are these two. In dimension 1 every open set qualifies (PaperLib, dimension-one lemmas).
* `IsPseudoconvex` is the usual definition with a continuous psh exhaustion. The circle mean is taken only on circles whose disc is in `Ω`, so there is no junk value. It is not trivially true: for `n ≥ 2` the punctured
  polydisc is not pseudoconvex (`Complex.not_isPseudoconvex_punctured_polydisc` with `isPseudoconvex_iff`), hence not a domain of holomorphy.
* `IsAnalyticHypersurface` is a relatively closed set, locally the zeros of one function that vanishes on no open set. This is "pure dimension `n-1` or empty". In dimension 0 only `∅`, in dimension 1 the discrete closed subsets.
* `CechH2Zero`: all 2-cocycles die on a refinement, with the right signs. This is `Ȟ²(Ω,ℤ) = 0`. The universe of the index sets is harmless: every cover has a refinement indexed by the points of `Ω`, of the universe of `E`,
  and the cocycle can be pulled back to it. For `Ω` not open it is empty, as the docstring says; in Theorem 1.3 `Ω` is open.

## Blueprint D2 and D3

Both are correct. D2: a quotient integral over `R` is locally bounded where defined, extends by Riemann's theorem, and the identity `a = bh` holds everywhere by density. D3: `S` is the radical of `W` in `K[w]`;
monic factors of monic polynomials of `R[w]` are in `R[w]`, so `S | W | S^d` in `R[w]` and `W_x`, `S_x` have the same roots for all `x`; `δ` from Bézout gives a dense set where `S_x` is separable.

## PaperLib

Commit `da9b15ab…` as stated. 20 files: 13 are identical to the source, 7 differ. The differences are imports, module docstrings and the removal of whole declarations; no kept statement or proof changed.
There is no `axiom`, `sorry`, `native_decide` or megatheorem tag in the copy. Only `DomainOfHolomorphy.lean` imports it.

## The points of rv13

| rv13 | Status |
|---|---|
| 1 (empty set in E), 2 (dimension 0 in D), 3 (`theorem1_3_convex`) | repaired |
| 4 (neighbourhoods in D) | partly: D4 is repaired, `U` is still not named (point 12) |
| 5, 7, 8, 9, 10 | repaired |
| 6 (`VENDORED.md` and PaperLib) | repaired; two small inaccuracies (points 4, 5) |

## Not checked

No build of the library. The proofs of PaperLib and of the module were not reread line by line (Lean checks them). The counts of files and lines in `README.md` (126, about 39800) and the absence of `sorry`, `native_decide` and `axiom` in `TesiOrtegaCerda/` were checked and agree; the linter claims were not rerun.

## Verdict

**The final statements of Theorems 1.2 and 1.3 are correct: they say what the thesis says, or more, with no hidden hypothesis, no empty statement and no wrong definition.**
The documents still have old or inexact sentences (points 1-6); the most important are the docstrings of `CousinTwo.lean` and `formalization.yaml`, which say that proved results are missing.

## Response (coordinator)

Points 1-6, 8-12 and 14 are repaired; 7: the comparator was run again on the final text; 13 needs nothing.
