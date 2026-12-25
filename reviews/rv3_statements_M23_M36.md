# rv3: review of the Lean statements of M23 (chapter 2, §3) and M36 (chapter 3, §6)

Independent review, 2026-12-25, of `Chapter3/Bergman/{Defs,Statements}.lean` (equal to `reviews/frozen/`) and `Chapter2/Growth/{Defs,Statements}.lean`.
Sources: `CHAP2.TEX`, `CHAP3.TEX`; page images of the printed pages 89, 93, 94, 117, 120, 122; both proof documents; rv1 and rv2.
Severity: **error** = false statement or wrong meaning; **gap** = something of the thesis is not stated; **remark**.

## Verdict
**No false statement and no wrong meaning was found in either module. No statement has to be changed for the proofs in progress.**
There is one gap (G1, the conclusion of the example of chapter 2, §3). The rest are remarks: hypotheses that can be removed, stronger forms, differences with the thesis.

| No. | Statement | Severity |
|---|---|---|
| G1 | the example of §3: `∫|θ₁₂| = ∞` is not stated | gap |
| B1 | `lemma6_4`: `h ≤ δ/4` and `δ ≤ 1` are not needed | remark, checked in Lean |
| B2 | `lemma6_5_count`, `lemma6_5_sum`: `δ ≤ 1` is not needed | remark, checked in Lean |
| B3 | `exists_transform` loses the phase, so it does not imply `image_mobius` | remark |
| B4 | other hypotheses not needed; differences with the thesis (M36) | remark |
| G2 | `proposition3_2`: `0 < α` is not needed | remark, main step checked in Lean |
| G3 | `exists_solution_average_le`: the hypothesis on `mixedIntegral` is not needed | remark |
| G4 | `lemma3_3`: `MapsTo g` is not needed; `corollary3_5`: `h ≢ 0` is not needed | remark |
| G5 | `example3_graph`: the constant can be uniform in `g` | remark |
| G6 | differences with the thesis (M23) | remark |

`scratch/rv3_b.lean` (new, compiles without errors) has the Lean proofs for B1, B2, G2, G4 (second part) and the equivalence for `MemAInfty`.

## M36, chapter 3, §6

### The four interface statements
| Statement | True as written | Enough for its uses |
|---|---|---|
| `exists_normalized_rpow_le` | yes; `C` depends on `p, α, r` only | 6.2, 6.4, Montel in `exists_interpolatesWith` |
| `exists_normalized_sub_rpow_le` | yes; at `w = z` it is `0 ≤ 0`, as `p > 0` | 6.2 (`r = 1/2`), 6.4 (`r = δ/2`, `ρ ≤ δ/4 = r/2`) |
| `exists_transform` | yes | 6.6, see below; not `image_mobius` (B3) |
| `InterpolatesWith.image_mobius` | yes, also for `M = 0` and `Γ = ∅` | 6.6 and 6.1 |

`Local.lean` already has proofs of the four and of `lemma6_2`; `#print axioms` gives no `sorryAx`. The same holds for `lemma6_5_count` and `lemma6_5_sum` in `Counting.lean`.
`exists_interpolatesWith'`, `proposition6_3'`, `lemma6_4'` in `Stability.lean` still show `sorryAx`: that file imports `Statements.lean`, whose proofs are `sorry`.

*Use of `exists_transform` in 6.6.* Let `Γ' = mobius z '' Γ`; there is `g₀` in the unit ball with `g₀ = 0` on `Γ'` and `|g₀(0)| ≥ c`. For its transform `g`:
at `a ∈ Γ`, `‖normalized g a‖ = ‖normalized g₀ (mobius z a)‖ = 0`, so `g a = 0` because the weight is positive; at `z`, `mobius z z = 0`, so `‖normalized g z‖ = |g₀(0)|`. Moduli are enough.
*In 6.1*: `rho z a = ‖mobius z a‖`, `rho 0 b = ‖b‖` and `mobius z` is injective on the disc, so `logSum Γ r z = logSum (mobius z '' Γ) r 0`; with `image_mobius` this reduces the claim to `z = 0`.

### The other statements
* `exists_interpolatesWith`: true. `IsInterpolating` asks only that the data be attained, not that `R_Γ` be bounded, which is weaker than the thesis (its `R_Γ` has values in `ℓ^p_α`). So the Lean theorem is
  slightly stronger, and the Baire argument does not use the boundedness. An uncountable `Γ` is excluded by the hypothesis (it accumulates in the disc).
* `lemma6_2`, `proposition6_3`: true, `K = K(p,α)` as in the thesis. `toReal` is harmless, because `MemBergman` gives a finite norm.
* `lemma6_4`: true. `e` is injective on `Γ` (`2h ≤ δ/2 < δ`). For `M = 0`, `Γ = ∅`. The denominator is positive by hypothesis, so `toNNReal` does not cut anything.
* `lemma6_5_count`, `lemma6_5_sum`: true; `C` is chosen before `Γ`, `r`, `ε`; `Γ ⊆ disc` keeps the base of the power positive.
* `lemma6_6`: true. If `δ ≥ 1` then `Γ = ∅`, and the transform of a constant works; `l = 0` also forces `Γ = ∅`. `c` depends on `p, α, δ, l`, as in the thesis.
* `theorem6_1`: true. For `r ∈ (0,1)` the denominator is positive and finite, all the terms of `logSum` are positive, and the right side is `ofReal` of a positive number, so `<` is strict.
  The sums over `Γ_z` and over `{a ∈ Γ | 1/2 < ρ(z,a) < r}` are the same.

### B1. `lemma6_4`: two hypotheses can be removed. Remark
For `Γ ≠ ∅` there is `c = c(p,α) > 0` with `c ≤ M`: interpolate the value of normalized modulus 1 at one point and use the pointwise estimate. If `K ≥ 4/(cδ)`, then `MKh < 1` already gives `h ≤ δ/4`.
Replacing `δ` by `min δ 1` removes `δ ≤ 1`. This is closer to the thesis, whose hypothesis is only `K h < 1/M(Γ)`. Proved from the present `lemma6_4` in `scratch/rv3_b.lean` (`exists_pos_le`, `lemma6_4_strong`):
```lean
theorem lemma6_4 (hp : 1 ≤ p) (hα : -1 < α) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧
    ∀ Γ ⊆ disc, SeparatedBy δ Γ → ∀ M : ℝ≥0, InterpolatesWith p α Γ M → ∀ (e : ℂ → ℂ) (h : ℝ),
      0 ≤ h → M * K * h < 1 → (∀ a ∈ Γ, e a ∈ disc ∧ rho a (e a) ≤ h) →
        InterpolatesWith p α (e '' Γ) (Real.toNNReal (M / (1 - M * K * h)))
```
The present form is enough for 6.1. The strong form can be added at the end as a corollary, without touching the work in progress.

### B2. `lemma6_5_count`, `lemma6_5_sum`: `hδ1 : δ ≤ 1` can be deleted. Remark
Apply the present form to `min δ 1` (`count'`, `sum'` in the scratch file). The thesis has no upper bound for `δ`.

### B3. `exists_transform` gives moduli only. Remark
`image_mobius` needs the exact values on `mobius z '' Γ`, with phases; it does not follow from `exists_transform`. The author proves it with the private function `transform`, so nothing is missing.
If the isometry `T_φ` of the thesis (p. 118) is wanted as a public statement, this form keeps the phase (it elaborates; not proved here):
```lean
theorem exists_transform_eq (hp : 1 ≤ p) {z : ℂ} (hz : z ∈ disc) : ∃ F : ℂ → ℂ,
    (∀ w ∈ disc, F w ≠ 0 ∧ ‖F w‖ = ((1 - ‖z‖ ^ 2) / ‖1 - conj z * w‖ ^ 2) ^ ((α + 2) / p)) ∧
      ∀ f, MemBergman p α f → MemBergman p α (fun w ↦ F w * f (mobius z w)) ∧
        bergmanNorm p α (fun w ↦ F w * f (mobius z w)) = bergmanNorm p α f
```

### B4. Small points. Remark
* Not needed: `-1 < α` in the local estimates and in the invariance (the author says so in the code); `r < 1` in `exists_normalized_rpow_le`; `0 < M` in 6.3 (`M = 0` gives `Γ = ∅`).
* The proofs of 6.1 and 6.6 use that `InterpolatesWith` is monotone in `M` and passes to subsets of `Γ` (extend the data by 0). Both are easy, but neither is in the scaffold.
* Differences with the thesis: sequences are sets (a sequence with a repeated point is not interpolating, so nothing is lost); the norm has the power `1/p`; "constant at most `M`" replaces `M(Γ)`
  (equivalent: the infimum is attained, by Montel and Fatou); 6.4 has `K = K(p,α,δ)` instead of the `K` of 6.2, `h ≤ δ/4`, and `ρ ≤ h` instead of `ρ < h`; `M(Γ) = M(φ(Γ))` is one inequality, applied twice since `mobius z` is an involution.

## M23, chapter 2, §3

### Definitions
`deltaTop`, `deltaDist`, `halfDisc` are `δ_{∂D²}`, `δ_{T²}`, `D_z` of the thesis. `σ` is null outside the bidisc by `IsDensity`, so the integrals over all of `ℂ × ℂ` have no terms with negative bases.
`|θ_jk| = |H_jk| σ` is the total variation. The exponents in the three integrals are those of (79)–(81), p. 89.
* `MemAInfty` is the first line of the proof of 3.1. It is equivalent to the definition of the thesis, `log|f| ≤ C log(e/δ)` with `C ≥ 0` (`memAInfty_iff`, proved in the scratch file; `Real.log 0 = 0` is harmless).
* `GrowthBound` is almost everywhere. For the plurisubharmonic representative it is equivalent to the bound at every point (means over small balls, and `log(e/δ)` is continuous).
* `CylinderCondition` has `C : ℝ` and `ENNReal.ofReal C`, so it is not empty: finding F1 of rv2 is corrected. A negative `C` only makes the hypothesis stronger. The same holds for `KernelCondition`.

### The statements
* `exists_solution_average_le`: true, by the proof document §1–2 and rv2. `C` depends on `n` only and `u` is chosen before `z`. `n : ℕ` is cast to `ℝ` in the three integrals.
  Numerical check of the means of the kernels `s, t, m` over `D_z`, `n = 1, 2, 3`, at most 600 random pairs for each `n` (for `m` only those with `ρ|q| > 10⁻²`, because of cancellation): the quotients by the right sides stay below 3.4, 9.9 and 1.9.
  **Strong enough for 3.2**: finiteness at `0` is `KernelCondition` at `z = 0` (`log(e/1) = 1`); in §3 of the document the bound is used only at `|w₁| = |w₂| = R`, where each of the three integrals is at most
  `C log(e/ρ(R))`; `u_η ≤ C mean|u|`, the monotonicity in `η` and the maximum principle use only `IsSolution`.
* `proposition3_1`: true, `n = 0` included.
* `proposition3_2`: true. It holds for every `α > 0`; the thesis asks "for some `α` large enough".
* `lemma3_3`: true. `θ_jk = ∂_j∂̄_k u` and `∂_j∂̄_k log|F| = (π/2) δ_F ∂_jF conj(∂_kF)` with `F = z₂ - g(z₁)`, so `θ₁₂ = -(π/2) g'`; `graphNormal = (g', -1)` gives the same products.
* `example3_graph`: true for every `α ≥ 0`. Numerically, for `g = (z²+z⁵)/2` and `α = 0, .5, 1, 3`, the quotients are bounded up to `|z| = .997`.
* `exists_not_integrable_deriv`: true (rv2, §B).
* `theorem3_4`: true. The union `(D × D_z) ∪ (D_z × D)` is the one of Figure 5. The proof needs only `KernelCondition 1`.
* `corollary3_5`: true.
* The hypotheses `hΘ`, `hH` are not empty: `ZB.logCurrent` gives `Θ`, and `ZB.ClosedPositiveCurrent.exists_density` gives `σ`, `H`.

### G1. The conclusion of the example. Gap
On p. 93 the point of the example is that `M` satisfies the hypotheses of 3.2 but not Andersson's condition: `∫|θ₁₂| = ∫|g'| = ∞`. The scaffold has the hypotheses (`example3_graph`) and the function
(`exists_not_integrable_deriv`), but no statement joins the second to the current. Add (it elaborates; the value is a hand computation, the total variation of the image of `(π/2) g' dm` under the injective map `w ↦ (w, g w)`):
```lean
theorem example3_mixed_eq {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g ZB.disc)
    (hgd : MapsTo g ZB.disc ZB.disc) (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖z.2 - g z.1‖)
    (hH : ZB.IsDensity Θ σ H) :
    ∫⁻ ζ, ‖H 0 1 ζ‖ₑ ∂σ = ENNReal.ofReal (Real.pi / 2) * ∫⁻ w in ZB.disc, ‖deriv g w‖ₑ
```
Its proof is a step that `example3_graph` needs anyway (from `Θ.coeff 0 1` to `|H 0 1| σ`).

### G2. `proposition3_2`: `hα : 0 < α` can be deleted. Remark
For every real `α ≤ 1` the condition for `α` implies the one for `1`, since `ρ(ζ) ≤ 2|1-ζ̄z|` and `ρ ≤ 1` (`kernelCondition_one`, proved in the scratch file). For `α > 1` take `n = ⌈α⌉`, by the same computation (by hand).
So `n = max 1 ⌈α⌉` works for every real `α`. Keeping `hα` is faithful to the thesis.

### G3. `exists_solution_average_le`: `mixedIntegral n σ H 0 < ∞` follows from the other two. Remark
`2 (ρ₁ρ₂)^{n+1} |H₀₁| ≤ ρ₁^{n+2}ρ₂ⁿ|H₀₀| + ρ₁ⁿρ₂^{n+2}|H₁₁|`, by `norm_sq_le`. The hypothesis can be dropped; for 3.2 it makes no difference.

### G4. `lemma3_3` and `corollary3_5`. Remark
* `lemma3_3` does not need `hgd`: if `g w ∉ D` then `φ (w, g w) = 0` (checked in Lean); the rest of the argument is local (by hand). `example3_graph` does need `g(D) ⊆ D`.
* `corollary3_5` is also true for `h ≡ 0`, with `f = 0` (`cor35_zero`, checked in Lean). Keep `h0`: without it `log‖h‖` has no meaning.

### G5. `example3_graph`: uniform constant. Remark
The proof gives `C = C(α)`, independent of `g`: `∃ C, ∀ g Θ σ H, … → KernelCondition α σ H C`. Optional; the thesis does not claim it.

### G6. Differences with the thesis. Remark
* 3.2: `log(e/ρ)` replaces the printed `log(1-|z|)`, which is negative; every `α > 0`; "almost everywhere" in the conclusion.
* 3.3: the constant `π/2` and the sign of `θ₁₂` are corrected.
* 3.5: the variety is given by a global holomorphic `h` (in the bidisc every divisor has one, by Cousin II; this is not in the statement), and the integral over `V` is taken against `θ₁₁ + θ₂₂`, which is the area
  measure with multiplicities up to a constant factor. Say both in the docstring.
* p. 86: the remark that `1/(1-z₁)` is not in the class defined with `δ_{T²}` is not formalized.

## What was checked and what was only read
*In Lean* (`scratch/rv3_b.lean`, no errors): `memAInfty_iff`, `kernelCondition_one`, `cor35_zero`, the vanishing of `φ (w, g w)`; `count'`, `sum'`, `lemma6_4_strong`, deduced from the frozen statements. The proposed texts of G1, G5 and B3 were elaborated with `sorry`.
*By `#print axioms`*: the proved statements of `Local.lean`, `Counting.lean`, `Stability.lean`, in the build of today.
*By hand*: every definition and statement on degenerate cases and on the dependence of constants; the uses of the interface in 3.2, 6.6, 6.1; the index conventions of 3.3; G2 for `α > 1`; G3; G5.
*Numerically*: the means of the kernels; the example for four values of `α`; the isometry and the modulus identity of `T` for `p = 3`, `α = .7` (norms equal to 4·10⁻⁶ relative, moduli to 10⁻¹⁴).
*Only read, not checked again*: the proof that `v` solves `i∂∂̄u = Θ` (rv2 verified it), the construction of `g`, the proofs inside `ZeroSetsBidisk`, the papers of Andersson and Rudin. The truth of `exists_solution_average_le` as a
solution of the equation therefore rests on rv2; here only its averages were tested again. The other printed pages were read in the TeX, not in the images.
