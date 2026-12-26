# rv16. Review of the statements of module M50 (a draft that is not in the repository)
26 Dec 2026. Independent referee; I did not write the statements or the plan. Only statements and definitions; the proofs of the plan were not refereed again.
Compared with `blueprint/M50_GeneralData.md`, the thesis and the definitions of the repository. The tests are three Lean files that are not in the repository (`x.lean`, `y.lean` and `z.lean`); all three elaborate without errors.
Except where "by hand" is written, "tested" means a Lean proof without `sorry` of its own.

**Result.** No false statement, no vacuous statement, no junk value that matters, no numeral read as ℕ by mistake. One defect that blocks later files (S1, a name), two places weaker than the plan or the thesis (S2, S3), two optional remarks (S4, S5).

## Defects
**S1. `IsAnalyticHypersurface.irreducibleComponents` hides the definition `irreducibleComponents`. Must fix.**
Lean opens the namespace `Tesi.Cousin.IsAnalyticHypersurface` in every `theorem IsAnalyticHypersurface.foo`. After this theorem, `irreducibleComponents Ω X` in such a statement is read as the theorem. Counterexample (fails: "Ω has type Set E but is expected to have type IsOpen ?m"):
```lean
theorem IsAnalyticHypersurface.test_clash {Ω X : Set E} (_ : IsAnalyticHypersurface Ω X) :
    ∀ Y ∈ irreducibleComponents Ω X, Y ⊆ Ω
```
The statement of the theorem itself is read correctly (printed: `Tesi.Cousin.irreducibleComponents`). Correction, tested: `protected`, or another name.
```lean
protected theorem IsAnalyticHypersurface.irreducibleComponents [FiniteDimensional ℂ E] {Ω X : Set E}
    (hΩ : IsOpen Ω) (hX : IsAnalyticHypersurface Ω X) :
    (∀ Y ∈ irreducibleComponents Ω X, IsIrreducibleHypersurface Ω Y) ∧
      (∀ p ∈ Ω, ∃ V ∈ 𝓝 p, {Y ∈ irreducibleComponents Ω X | (Y ∩ V).Nonempty}.Finite) ∧
      ⋃₀ irreducibleComponents Ω X = X
```
Mathlib also has a root `irreducibleComponents` (of a topological space). There is no conflict inside `Tesi.Cousin`; outside, write `Cousin.irreducibleComponents`.

**S2. The convex case of the plan is missing.** Plan, D: "In convex sets there is no condition on `Ω`". No declaration says it. Add (tested; uses `theorem1_3_components`; imports `Chapter0.Contractible`, `Chapter0.DomainOfHolomorphy`):
```lean
/-- **Theorem 1.3** for divisors `(X_i, m_i)` of a convex open set, such as a ball or a polydisc. -/
theorem theorem1_3_components_convex [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hc : Convex ℝ Ω) {ι : Type v} {X : ι → Set E} {m : ι → ℕ} (hX : IsDivisor Ω X m) :
    ∃ F : E → ℂ, DefinesDivisor Ω X m F :=
  theorem1_3_components (isPseudoconvex_of_convex hΩ hc) (cechH2Zero_of_convex hc) hX
```

**S3. `IsCousinDatum.exists_isDivisor` does not say that the `X_k` are the irreducible components. Recommended.** The statement is true. But the thesis (Def. 1.2 and the text after Def. 1.3) and D4 of the plan attach the `m_k` to the irreducible components of `X = ⋃ {f_i = 0}`; in Lean the family `X` is only "some" divisor.
That it is the family of the components is true, but it needs a further lemma that is not in the file. The proof of D4 uses exactly this family, so the stronger form costs nothing. It elaborates, and the present statement follows from it by `⟨_, _, m, h⟩` (tested):
```lean
/-- Every Cousin datum is given by a divisor: the irreducible components `Y` of its set of zeros, with
multiplicities `m Y`; each `f_i` defines it in `U_i`. -/
theorem IsCousinDatum.exists_isDivisor [FiniteDimensional ℂ E] {ι : Type v} {Ω : Set E}
    {U : ι → Set E} {f : ι → E → ℂ} (hf : IsCousinDatum Ω U f) :
    ∃ m : irreducibleComponents Ω (⋃ i, {z ∈ U i | f i z = 0}) → ℕ,
      IsDivisor Ω Subtype.val m ∧
        ∀ i, DefinesDivisor (U i) (fun Y ↦ Y.val ∩ U i) m (f i)
```

**S4. Docstring of `HasLapGE`. Optional.** "The value `-∞` is taken only on a null set" holds for subharmonic `ψ ≢ -∞`, not for every `ψ` in the definition; and if `ψ` is not locally integrable the integral on the right can be the junk value `0`. In the theorem neither happens. Text:
`Δψ ≥ δ` in `ℂ` in the sense of distributions, `Δ = ∂²/∂z∂z̄`, for `ψ` with values in `[-∞, ∞)`. It is meant for `ψ` locally integrable, such as a subharmonic `ψ ≢ -∞`; then `ψ = -∞` only on a null set, where `toReal` is `0`.

**S5. `IsPlurisubharmonicOn` repeats a definition. Optional.** `Complex.IsPlurisubharmonicOn` (PaperLib, already in the repository) is the same notion with the arguments in the other order. The equivalence, for every set `Ω`, is proved in `x.lean` (`test_psh`, about 35 lines, standard axioms). Use the old one, or keep the new one and add this lemma.

## Declaration by declaration
**A. `HasLapGE`: PASS** (S4). Printed form: `δ * ∫ χ ≤ ∫ (ψ z).toReal * lap χ z`, the integral does not take in the `≤`. `lap` is `∂²/∂z∂z̄`, as in `proposition4_4`. Tested: if `ψ ∈ C²` and `δ ≤ lap ψ` everywhere, then `HasLapGE ψ δ`. So it is not vacuous (`|z|²`, `δ = 1`) and it contains the old hypothesis. A constant `ψ` does not satisfy it for `δ > 0`.

**A. `proposition4_4_subharmonic`: PASS.** `p`, `δ`, `r` real; `C` is chosen before `ψ` and `f`; a negative `C` would only make the claim stronger. `S_r = ⨆ ζ ∈ ball z r, ψ ζ` is finite: `ψ` is bounded above on the closed disc (semicontinuity and `< ⊤`), and a disc is not a null set; for `ζ` outside the ball the inner supremum is `⊥`, harmless.
`toReal` at `⊥` only on a null set. `S_r` is lower semicontinuous, so the `∫⁻` is that of a measurable function. `f ∈ L¹_loc` follows from the hypothesis, because `ψ` is locally bounded above, so `IsWeakDbarSol` can hold. Every hypothesis is used. The theorem already proved in `Prop44General.lean` has the same statement.

**B. `IsClosedRealForm`: PASS.** `∂Θ = 0` is `∂_l θ_jk = ∂_j θ_lk`, as in `ZB.ClosedPositiveCurrent.closed_dz`; `∂̄Θ = 0` follows by conjugation (`∂̄_l θ_jk = conj ∂_l θ_kj = conj ∂_k θ_lj = ∂̄_k θ_jl`), in the open bidisc and by continuity on its boundary.
`fderiv` is that of a function smooth on `ℂ × ℂ`, so it is not junk, and at a boundary point it is determined by the values in the bidisc. Tested: `leviCoeff u` satisfies it for every real `u ∈ C^∞(ℂ²)`; so the indices and conjugates are right and it is not vacuous.

**B. `formSlicePotential`, `formTorusTerm`: PASS.** With `θ = leviCoeff u` they are `slicePotential u z` and `torusTerm u z` by `rfl` (tested). For `z ∈ D̄²` they use `θ` only in the closed bidisc.

**B. `lemma2_5_form`: PASS.** `closedBall 0 1` in `ℂ × ℂ` is the closed bidisc; `leviCoeff v` is taken only in the open one, where `v` is smooth. Same formula and sign as `lemma2_5`. The logarithms vanish or are singular only on null sets of the integrals.

**C. `currentSolution`: PASS.** Tested: for `σ` = Lebesgue measure on the bidisc, `H_jk = ∂_j∂̄_k u`, and `κ₁ z₂ = θ₁₁(·,z₂) dm` (only through the value of the fourth integral) it is `anderssonSolution u z`, after unfolding, with no other step. So the six terms, signs, conjugates, indices and `1/π` agree. `σ` and `κ₁ z₂` give no mass to the complement of the bidisc and of the disc, so no restriction is missing. `κ₁` is applied to `z.2`, right for `θ₁₁(·, z₂)`.

**C. `HasCurrentSolution`: PASS.** The integrands are those of `currentSolution` (tested: with the six fields the five integrals over `σ` can be added into one).

**C. `theorem1_4_current`: PASS.** The hypotheses are consistent (`isSolution_logCurrent`, `exists_isSlicing` and the existence of a density). `κ₂` occurs only because `IsSlicing` has it. The slices are determined for a.e. `z₂`, so "a.e. `z`" is right for every choice of `κ₁`. `Π[u](z)` converges for each `z ∈ D²`, the kernel being bounded.

**C. `IsPlurisubharmonicOn`: PASS** (S5). It is the usual notion: see `test_psh`. `z ∉ Ω` is no problem: `{l | z + l v ∈ Ω}` is then the same slice with another origin. For `v = 0` it is `univ` or `∅`, and gives only `u z < ⊤` for `z ∈ Ω`, which is wanted. `u ≡ -∞` is allowed, as the docstring says.

**C. `IsPlurisubharmonicOn.exists_isSolution`: PASS.** `hne` is not needed for the truth: without it `u ≡ -∞`, `toReal = 0`, `Θ = 0` (by hand). It excludes this empty case; keep it. The positivity of `Θ` is part of its type, so the conclusion has content.

**C. `theorem1_4_psh`: PASS.** The `∃` is not weak: `IsSolution` determines `Θ`, and `IsDensity`, `IsSlicing` fix the rest up to null sets; for another choice of `σ, H, κ` use `theorem1_4_current`. `hne` is part of `u ∈ L¹`.

**D. `IsRegularEquation`, `regularPart`: PASS.** For `z ∈ X` it gives `g z = 0`. Equivalent to the definition of the thesis by the inverse function theorem (by hand). `AnalyticAt` excludes a junk `fderiv`. If `z ∉ X` it can hold with `g z ≠ 0`; `regularPart` and `order` ask `z ∈ X`.

**D. `IsIrreducibleHypersurface`: PASS.** `X = ∅` is excluded by `IsConnected`; `X = Ω ≠ ∅` by the condition on `f` in `IsAnalyticHypersurface` (tested). In dimension 0 and for `Ω = ∅` there are none (tested). In dimension 1 they are the points; tested for `{0} ⊂ ℂ`. `subset_closure` holds for every analytic hypersurface (step (a) of D4): redundant, harmless.

**D. `IsDivisor`: PASS.** Tested for `2·{0}` in `ℂ`, and for `irreducibleComponents Ω X` with multiplicities 1. `ι = ∅` is allowed, with `F = 1`. The family is countable by local finiteness; it need not be assumed.

**D. `IsReducedEquation`: PASS.** If `p ∉ X`, `f` is a unit. Not vacuous: `exists_reduced_equation` gives one at each point; tested for `z` and `{0}`.

**D. `DefinesDivisor`: PASS.** Tested: `z²` defines `2·{0}` in `ℂ`, `z³` does not. A point `p ∈ Ω` in no `X_i`: `s = ∅`, and `local_form` gives `F p ≠ 0` (tested). Several `X_i` through `p`: the product. For a divisor `s` exists by local finiteness and the `f_i` by `exists_reduced_equation`, so `local_form` is not vacuous.
`order` follows from `local_form` (a regular equation is reduced), and `zeros` too if the `X_i ⊆ Ω` form a divisor: redundant, good for the reader.

**D. `theorem1_3_components`: PASS** (S2). True for `Ω = ∅`, dimension 0 and 1, `ι = ∅`. The universes are those of `theorem1_3_divisor`.

**D. `irreducibleComponents`: PASS.** The base point is in the regular part, so `connectedComponentIn` is not the junk `∅`. The closure is cut with `Ω`.

**D. `IsAnalyticHypersurface.irreducibleComponents`: PASS as mathematics, S1 for the name.** `hΩ` follows from `hX` (tested: the `V` of `IsAnalyticHypersurface` are open and contained in `Ω`). Redundant, harmless; it can be removed. `X = ∅`: no components, union `∅`.

**D. `IsCousinDatum.exists_isDivisor`: PASS** (S3). In `U i` the sets `X k ∩ U i` can be empty, equal for different `k`, or not irreducible. This is no problem: `DefinesDivisor` does not ask for `IsDivisor`. If two of them were equal and not empty `X k`, `X l` would have an open piece in common and be equal; if both are empty, `order` says nothing.
`z ∈ X k ∩ U i` is interior to `U i`, so regular and reduced equations of `X k` and `X k ∩ U i` at `z` are the same, and values of `f i` outside `U i` do not matter. `U i = ∅` is trivial. `κ : Type u` is right (a set of subsets of `E`). Multiplicities `≥ 1` because `f i = 0` on `X k ∩ U i`, and each `X k` meets some `U i`.

## Weaker than the plan
S2 and S3 only. Part E (`lemma3_current`, `lemma4_current`, `theorem1'_current` of MR1405591) is not in this file.

## Not checked
The proofs of the plan; the truth of the statements beyond that plan and the degenerate cases above; the older definitions `IsPseudoconvex`, `CechH2Zero`, `IsCousinDatum`, `ClosedPositiveCurrent`, `IsDensity`, `IsSlicing`, and the kernels, against the thesis (I used them as reviewed before); the statements of part E;
the stronger form in S3 has no proof, only its elaboration was tested.
