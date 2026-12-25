# Formalization of the thesis *Varietats de zeros i successions d'interpolació* (1995)

A Lean 4 / Mathlib formalization of

> J. Ortega Cerdà, *Varietats de zeros i successions d'interpolació*, doctoral thesis, Universitat Autònoma de Barcelona, 1995 (in Catalan). MR2714969.

Numbers are those of the PDF of the thesis; each chapter has its own numbering. The formalization was directed by the author.
Part of the thesis was published in five papers whose formalizations already existed; those libraries are copied here ([`VENDORED.md`](VENDORED.md)). What is
new here is the rest of the thesis, and most of the theorems that it quotes from the literature.

## What is proved

| Thesis | Content | Lean (namespace `Tesi`) |
|---|---|---|
| **Ch. 0** 1.1-1.3 | Cousin problems, principal divisors | `Cousin.theorem1_1`, `theorem1_2`, `theorem1_2_plane`, `theorem1_2_bidisc`, `theorem1_3_bidisc` |
| 3.1, 3.2 | coefficients of closed positive currents and Lelong–Poincaré, in the bidisc | `Cousin.theorem3_1*`, `theorem3_2`, `existsUnique_isDivisorCurrent` |
| **Ch. 1** 1.1-1.3, 2.1, 2.2, §3 | `Δu = μ` in `L^p(𝔻)`; Luecking; Schur; energy; dyadic form | `Chapter1.theorem1_1`, … |
| 4.1 | Toeplitz operators, Carleson measures, Berezin transform, Schatten classes | `Toeplitz.theorem4_1*` |
| 5.1-7.3 | zero sequences of functions with `log\|f\| ∈ L^p` or `log⁺\|f\| ∈ L^p`; stability; random zeros; the classes of Beller | `Chapter1.corollary5_1`, … `theorem7_3` |
| 8.1-8.3 | subharmonic functions in `L^p(ℝⁿ)`, Riesz potentials | `Chapter1.proposition8_1`, `theorem8_2`, `corollary8_3` |
| 9.1-9.8 | bounded `C²` domains; also the quoted Coifman–Meyer–Stein theorem and Calderón–Zygmund estimate | `Chapter1.theorem9_1`, …, `theorem9_4`, `proposition9_5`, `proposition9_6` |
| **Ch. 2** 1.1-1.7 | zeros with `log\|f\| ∈ L^p(𝔻²)`; Charpentier; Andersson's formula | `Chapter2.theorem1_1`, …, `Andersson.theorem1_4` |
| 2.1, 2.1', 2.4-2.8 | divisors of `H^∞(𝔻²)`, negative solutions of `i∂∂̄u = Θ`, Gauss' formula | `Chapter2.theorem2_1`, `Bounded.*`, `Chapter2.theorem2_8` |
| 2.2, 2.3 | the condition near the torus in `𝔻ⁿ`, with the theorem of Rudin; divisors of polynomial type | `Torus.proposition2_2`, `Torus.rudin_polydisc`, `Alexander.theorem2_3` |
| examples of §2 | finite and infinite area, Amar's example | `Chapter2.example_*`, `exists_amar_*` |
| 3.1-3.5 | zeros of `A^{-∞}(𝔻²)` | `Growth.*` |
| **Ch. 3** 2.1-2.4, 4.1, 4.3 | interpolation and sampling in weighted Fock spaces, with the theorems of Seip and Wallstén | `Interpolation.theorem2_1`, … |
| 3.1-3.5 | the disc: Seip's theorems, weighted Bergman spaces, Ohsawa's theorem | `Interpolation.theorem3_1`, `theorem3_2`, `Chapter3.theorem3_3a`, …, `theorem3_5` |
| 4.2, 4.4, 4.5 | uniform and `L^p` estimates for `∂̄` | `Chapter3.theorem4_2`, `Interpolation.proposition4_4`, `Chapter3.theorem4_5` |
| 6.1-6.6 | a necessary condition for interpolation in `B^p_α` | `Bergman.*`; the converse is `Interpolation.bergman_isInterpolating_iff` |

**No hypothesis is taken from the literature** in the numbered results. The general form of Theorem 1.2 of chapter 0 has the solvability of `∂̄` as an explicit hypothesis (see below).

**Not formalized, or restricted:**
- Ch. 0, Theorem 1.2 for a general domain of holomorphy: proved for open sets of `ℂ` and for the bidisc, and in general under the solvability of `∂̄`
  (Hörmander's theorem in several variables is not available). Theorem 1.3: only for the bidisc. Theorem 3.1: for closed positive currents of the bidisc.
  Theorem 3.2: in the bidisc, for locally integrable `u`.
- Ch. 2, Proposition 2.2 and Rudin's theorem in `𝔻ⁿ`: the divisor is given by a holomorphic function (for `n = 2` this is no restriction, by Theorem 1.3 of chapter 0).
- Ch. 2, Theorem 1.4: for `u` of class `C²` near the closed bidisc. Lemma 2.5: for `Θ = i∂∂̄u` with `u` smooth in `ℂ²`. The area of a variety is given by its
  formula or by the trace of its current.
- Ch. 3, Theorem 4.2 (Berndtsson, quoted): one variable, finitely many logarithmic poles, smooth data with compact support. Proposition 4.4: weights of class `C²`.
- Ch. 3, Theorem 4.6 (Berndtsson, quoted): not formalized. Its proof needs estimates of the `∂̄`-Neumann kernel, which depend on the boundary
  regularity of the Dirichlet problem, not available in Mathlib. Theorem 4.5, for which the thesis uses it, is proved without it.
- Among the facts that the thesis states or quotes in passing, without number: the reformulations of the densities `D^±`, the equivalence of the two radial
  conditions of ch. 1, §7, the topological condition for the second Cousin problem, general facts on plurisubharmonic
  functions and currents, the theorems of Zarantonello and Chee for `n > 2`, the relation between finite area and the Nevanlinna class, the results on the ball,
  Barrett's theorem on Bell domains, the theorem of Lyubarskii and Seip.
- The historical comments and the parts of the introduction without precise statements.

## What the formalization found

[`NOTEBOOK.md`](NOTEBOOK.md) lists the errors, gaps, clarifications and simplifications. The statements that are false as printed are:
- **Ch. 1, Theorem 4.1**: (4) is not equivalent to the other items with the area measure; it is with the invariant measure. Item (5) does not follow from (1) if `p = 1`.
- **Ch. 1, Proposition 8.1**: `u = -c_n T₂μ`, not `T₂μ`. **Proposition 9.6** is false for `f = 1`; true for test functions, the case used.
- **Ch. 2, Theorem 1.4 and Lemma 3.3**: a sign in the kernel `k`; a sign and a constant in the current of a graph.
- **Ch. 2, the example of a divisor of finite area**: as worded, for functions that vanish on `E`, it is false for some sequences `a_i`; it is true for functions whose zero set is `E`.
- **Ch. 3, Proposition 4.4**: the signs of the exponents. **Theorem 4.5**: once the hypothesis of 3.4 a) is corrected (see below), a factor in the condition on the data makes it false for every infinite sequence.

Two statements are empty as printed, because of a misprint in the hypotheses: **ch. 2, Proposition 3.2** (`log(1-|z|)` for `log(e/(1-|z|))`) and
**ch. 3, Theorem 3.4 a)** ("for every `r`" for "for some `r`"). In **ch. 2, Lemma 2.5** the orientation of `Δ` is missing, and the sign is wrong for the one used in the proof.

A corrected version of the thesis is [`fixed/tesi_corregida.pdf`](fixed/tesi_corregida.pdf) (in Catalan).

## Status

- `TesiOrtegaCerda/`: 120 files, about 38300 lines, without `sorry`, `native_decide` or additional axioms, and without linter warnings (Mathlib's
  standard set). Every main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The 132 main statements are in the self-contained file `TesiOrtegaCerdaChallenge.lean`, which imports only Mathlib; [comparator](https://github.com/leanprover/comparator)
  accepts all of them ([`comparator/`](comparator/README.md)).
- [`blueprint/TABLE.md`](blueprint/TABLE.md) gives the Lean name of every numbered result, and [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md)
  the final checks of the code.

## Building

Lean `v4.37.0-rc2`, [AnalysisToolkit](https://github.com/joaquimortega/AnalysisToolkit) `v0.4.0` (private), which brings Mathlib `a7bad5ae` and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`.

```sh
lake exe cache get
lake build TesiOrtegaCerda   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `TesiOrtegaCerda/` | the thesis: `Chapter0` to `Chapter3`, `Foundations` |
| `BrunaOrtegaCerda/`, `ZeroSetsBidisk/`, `CharpentierOrtegaCerda/`, `BerndtssonOrtegaCerda/`, `BeurlingDensity/`, `FiniteRiemannSurfaces/`, `OrtegaCerdaMultipliers/` | libraries of the finished papers ([`VENDORED.md`](VENDORED.md)) |
| `TesiOrtegaCerdaChallenge.lean`, `TesiOrtegaCerdaSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | table of results, a proof document for each new module |
| `reviews/` | independent reviews of documents and statements |
| `NOTEBOOK.md`, `fixed/` | errors found; the corrected thesis |

Made with Claude Code: design and final review by Claude Opus 5.6, implementation and the other reviews by Claude Sonnet 5.6. License: Apache-2.0.
