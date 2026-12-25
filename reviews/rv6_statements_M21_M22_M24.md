# rv6: review of the Lean statements of M21, M22 and M24

Independent review of `Chapter2/Bounded/{Defs,Statements}.lean`, `Chapter2/Andersson/{Defs,Statements}.lean`, `Chapter2/Torus/Statements.lean`, 2026-12-25 (the proofs are `sorry`).
Thesis read as page images: PDF pp. 58, 59, 75, 77, 79, 80, 86, 87, 89 (printed 53, 54, 70, 72, 74, 75, 81, 82, 84); the rest in `CHAP2.TEX`.

**Verdict.** No statement is false as written, and no constant or sign is wrong. There are **no errors**, two gaps (G1, G2) and remarks. G1 is the only one that matters for the proofs of M24.

| | severity | where | finding |
|---|---|---|---|
| G1 | gap | `lemma2_7` | the thesis has `r ≤ 1` for `u` regular on `D̄²`, also `r₀ = 0`; Lean needs `u` of class `C²` beyond radius `r`, so it does not apply at `r = 1` to the `v` of `lemma2_5`, which is its only use |
| G2 | gap | `pluriharmonicPart_isProjection` | orthogonality only to `f + ḡ` with `f, g ∈ A²`; the thesis says "pluriharmonic functions" of `L²(D²)` |
| R1 | remark | `lemma2_5` | starts from a potential `u` smooth on `ℂ²`; the thesis from a real form `Θ` smooth on `D̄²` (and forgets "closed") |
| R2 | remark | `theorem2_1_prime` | the proof gives a bound with an absolute constant; `0 ≤ r_n` is not needed |
| R3 | remark | `theorem1_4` | differences with the thesis that the docstrings do not record: `1/π²`, `L[i∂∂̄u]`, `u ∈ C²` |
| R4 | remark | `lemma2_4_*` | small differences; more is true |
| R5 | remark | `rudin_polydisc` | no version for an arbitrary neighbourhood of `Tⁿ`; `proposition2_2` is a case of `proposition2_2_nhds` |
| R6 | remark | `lemma2_7` | `r₀ ≤ r` is not needed in the present form |

## Gaps, with corrected text

**G1. `lemma2_7`.** The hypothesis `ContDiffOn ℝ 2 u (ball 0 R)`, `r < R`, excludes the case `r = 1`, `u ∈ C^∞(D̄²)`, which the statement (74) contains ("corrent regular", `r₀ ≤ r ≤ 1`) and which Lemma 2.6 uses. `lemma2_5` gives `v` with `ContDiffOn ℝ ∞ v (closedBall 0 1)`, and nothing outside.
The proof of 2.6 could apply the present form for `r < 1` and pass to the limit, but it is better to put this in the lemma. Proposed text:
```lean
theorem lemma2_7 {u : ℂ × ℂ → ℝ} {r₀ r : ℝ} (hu : ContDiffOn ℝ 2 u (closedBall 0 r)) (h0 : 0 ≤ r₀)
    (hr : r₀ ≤ r) :
    crossIntegral u r = 2 * (∫ t in r₀..r, t * torusIntegral u t) + crossIntegral u r₀ +
      4 * ∫ t in r₀..r, (∫ z in ball (0 : ℂ × ℂ) t,
        ((leviCoeff u 0 0 z).re + (leviCoeff u 1 1 z).re)) / t := by sorry
```
*It is true.* `leviCoeff` is only evaluated in the open bidisc of radius `r`, where `fderiv` is the derivative within `closedBall 0 r`; the second derivatives are bounded, by continuity up to the boundary (`closedBall 0 r` is convex with interior if `r > 0`). So the formula for `r' < r` passes to `r' → r` by dominated convergence.
For `r₀ = 0`: `crossIntegral u 0 = 0` (empty ball), and the integrand of the last term is `O(t³)`; the value at `t = 0` is `0/0 = 0`. *Compiled* (`rv6_a.lean`): it implies the present form, and it applies to the function of `lemma2_5` with `r₀ = ½`, `r = 1`. (An alternative is the version of rv4 F5: continuous on the closed bidisc, `C²` inside, `θ_jj ≥ 0`.)

**G2. `pluriharmonicPart_isProjection`.** The two conjuncts say exactly: `Πu ∈ A² + conj A²` and `u - Πu ⟂ A² + conj A²`. So `Π` is the orthogonal projection on `A² + conj A²`, as the docstring says. The thesis projects on all the pluriharmonic functions of `L²(D²)`, and says that `L` gives the solution of minimal norm. For this one needs that
`f + ḡ ∈ L²` implies `f, g ∈ A²`, which is not in the statement. It is true (rv5 A2: normalize `g(0) = 0`; on `rD²`, `f ⟂ ḡ`, so `‖f‖, ‖g‖ ≤ ‖f+ḡ‖`; `r → 1`). Add as a third conjunct, or as a separate theorem (it elaborates):
```lean
theorem pluriharmonicPart_orthogonal {u f g : ℂ × ℂ → ℂ}
    (hu : MemLp u 2 (volume.restrict ZB.bidisc)) (hf : DifferentiableOn ℂ f ZB.bidisc)
    (hg : DifferentiableOn ℂ g ZB.bidisc)
    (hfg : MemLp (fun z ↦ f z + conj (g z)) 2 (volume.restrict ZB.bidisc)) :
    ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * conj (f z + conj (g z)) = 0
```
With `theorem1_4` this gives the minimality of `L[i∂∂̄u]`. That a pluriharmonic function is `f + ḡ` is the usual fact on simply connected domains; it is a choice of encoding.

## Statement by statement

### `Bounded/Defs.lean`
* `VanishesOn`: right. The index `0 1` is `θ₁₂`; `θ₂₁` vanishes at the same time (positivity). `U` may leave the bidisc: only test functions of the bidisc count.
* `blaschkeMass`: right. `min_j (1-|z_j|)` is the distance to `∂D²`. In the first integral `ζ = z₁`, `w = z₂`; in the second `w = z₁`, `ζ = z₂`. The kernels vanish off the disc (`measure_compl`), and `ofReal` is `0` there. It is comparable to, not equal to, `∫δ|Θ|`; only the constants change.
* `leviCoeff u j k = ∂_j∂̄_k u`: right (finite differences of the literal definition). The parts `.re` lose nothing, `θ_jj` is real.
* `torusIntegral`, `crossIntegral`: measures `dθ₁dθ₂` and `dm×dθ`, as in 2.7; no normalization.
* `slicePotential`: `2/π` is right: `(1/π) i dζ∧dζ̄ = (2/π) dm`. The integrand is not singular for `z ∈ D²`, and has an integrable logarithm for `z ∈ T²`.
* `torusTerm`: `1/(2π²)`, the conjugations and the sign are right. For `|ζ_j| = |z_j| = 1`, `Re(1-w) ≥ 0`, so `Complex.log` is the right branch; at `w = 1` the value `log 0 = 0` is on a null set. The product of two logarithms is integrable on `T²`.

### `lemma2_5`: true
`∞` is `(⊤ : ℕ∞) : WithTop ℕ∞`, not analyticity (compiled). `ContDiffOn` on `closedBall 0 1` is smoothness up to the boundary. The second conjunct says that `i∂∂̄v = i∂∂̄u`. Quantifiers are right; `v` is unique on the closed bidisc.
Differences with the thesis: **(1)** the sign of the `Δ`-term (with the printed sign it is false, table below; recorded in the docstring), written as an integral over `T²`; **(2)** R1.
**R1.** A closed `Θ` smooth on `D̄²` has a potential, so both forms are equivalent, but this is not proved. Record it in the docstring: "for `Θ = i∂∂̄u`, `u` smooth on `ℂ²`; the thesis starts from a real form `Θ` with coefficients in `C^∞(D̄²)`, which has to be closed". A form with less hypotheses at no cost (cutoff): `{R : ℝ} (hR : 1 < R) (hu : ContDiffOn ℝ ∞ u (ball 0 R))`.

### `lemma2_7`: true
See G1. **R6:** in the present form `hr : r₀ ≤ r` can be replaced by `r₀ < R`, because both sides change sign together (tested with `r₀ = 0.9`, `r = 0.4`). Not needed.

### `lemma2_4_slices`, `lemma2_4_blaschke`: true
* `π/2` is right: `θ₁₁ = ¼Δ₁ log|h|` and `Δ log|ζ-a| = 2πδ_a`; the library agrees (`ZB.sliceMass_ae_eq`). `M` goes with `κ₁`, `N` with `κ₂`, as printed. `M`, `N` do not depend on `t`.
* `η_j(t) = 0` is allowed: the ball is empty, the mass `0`, and then `M = 0`; this agrees with the constancy of the number of zeros. `h ≡ 0` is excluded by `hE` at `t = 0`.
* The restriction to `U ∩ ball 0 1` is necessary: outside the bidisc the kernels are arbitrary. "Almost everywhere" is the only possible meaning for slices.
* `blaschke`: the first two parts are stronger than the thesis; the third follows from them (`min ≤`).
* **R4.** Differences: `M, N ≥ 0` and not `> 0` (the thesis is false for `h` without zeros); factor `π/2`. More is true and cheap: all the `Θ.coeff j k` vanish on `U`, not only `θ₁₂`, and one can ask `U ⊆ ball 0 1` as `COC.lemma1` does. Then the second gives `volume.restrict U`, the form of `hb` in 2.1'. Optional.

### `lemma2_6`: true
* `∃ C` is before `∀ Θ κ₁ κ₂ r M A`: absolute constant. `C : ℝ≥0`, so the statement is not trivial. `∫⁻ … ≤ …` parses as intended.
* `r < 1` without `0 < r`: for `r < 0` the corner is `D²` and the hypotheses are stronger. For `r = 0` nothing changes. `r < 1` is necessary.
* It is a little stronger than the thesis: `θ₁₂ = 0` is asked on the open corner, (b') almost everywhere, `A` is any bound, `M = 0` is allowed. `u ≤ 0` almost everywhere, not everywhere; the same for a class in `L¹`.
* `IsSlicing` as a hypothesis loses nothing (`ZB.exists_isSlicing`, `ZB.IsSlicing.ae_eq`).

### `theorem2_1_prime`: true
* `U` may leave the bidisc, where `κ` is arbitrary; `U` is existential, so this only makes the hypothesis stronger. `r_n < 1` is necessary: otherwise the torus is outside `D²` and (a), (b) say nothing.
* `IntegrableOn u` is more than the thesis states (its proof gives it).
* **R2.** `0 ≤ r_n` is unnecessary (`r_n → 1`, tail). The proof gives a quantitative form, with the same constant as 2.6 (`A_n ≤ r_n^{-2}A` in the limit). It costs nothing and contains the present statement (elaborated, not proved):
```lean
theorem theorem2_1_prime_bound : ∃ C : ℝ≥0, ∀ (Θ : ZB.ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ)
    (r₁ r₂ : ℕ → ℝ) (M A : ℝ≥0), ZB.IsSlicing Θ κ₁ κ₂ → (∀ n, r₁ n < 1) → (∀ n, r₂ n < 1) →
      Tendsto r₁ atTop (𝓝 1) → Tendsto r₂ atTop (𝓝 1) →
      (∀ n, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus (r₁ n) (r₂ n) ⊆ U ∧ VanishesOn Θ U) →
      (∀ n, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus (r₁ n) (r₂ n) ⊆ U ∧
        ∀ᵐ z ∂volume.restrict U, κ₁ z.2 (ball 0 (r₁ n)) + κ₂ z.1 (ball 0 (r₂ n)) ≤ M) →
      blaschkeMass κ₁ κ₂ ≤ A → ∃ u, ZB.IsSolution Θ u ∧
        (∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0) ∧
          ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ C * (M + A)
```

### `Andersson`: `theorem1_4` true
* The eight terms are those of (32) with `T̄₁ = tKer`, `K₂ = -sKer`, `P̄ = conj bKer`, `Π⁰ = 1/π`, `I₂` = slice; `mKer` is twice the printed `m` because `i dζ∧dζ̄ = 2dm`, and `ρ(1-|z|²)+|z|²ρ² = ρ(1-|ζz|²)`.
* All integrals converge: `z` is in the open bidisc, `sKer` has the singularity `1/|z-ζ|` and `mKer` a logarithm; `log 0` and `1/0` are on null sets. Outside `D̄²`, `u` is not used.
* **R3.** The docstrings record only the sign of `k`. Add: "`Π` has the constant `1/π²`; the thesis prints `1/π`" (false for `u = 1`), and "`L` is applied to `i∂∂̄u`; the thesis writes `∂∂̄u`". The thesis states (31) for `u ∈ PSH ∩ L^p` and says it holds for `u ∈ L¹(D²)`; Lean has `u ∈ C²` near `D̄²`.
  Complex `u` is allowed (more general). A stronger form at small cost (dilation `u(rz)`, `r → 1`): `hu : ContDiffOn ℝ 2 u (closedBall 0 1)`, without `R`.
* `pluriharmonicPart_isProjection`: true; see G2. For `u ∈ L²` the integral converges for every `z ∈ D²`. `f = B₁B₂u`, `g = B₁B₂ū - conj(mean of u)`.

### `Torus`: all true
* `ball 0 1` in `Fin n → ℂ` is the polydisc. `n = 0`: one point, `corner` and `{z | ∀ j, ‖z j‖ = 1}` are everything; the three statements hold with `e = 1`. `n = 1`: right.
* `h ≡ 0` gives `H ≡ 0` and `f = 0`; harmless, as in this case there is no divisor. `r < 0` or `r = 0`: the corner is larger; true. `r < 1` is necessary.
* The conclusion `f = He`, `e` holomorphic without zeros, is "the divisor of `f` is that of `H`"; `f` is holomorphic by this. The hypothesis on `q` is equality of the divisors with multiplicities on the neighbourhood.
* Difference with 2.2: `X = div H` with a global `H` (second Cousin problem in `Dⁿ`) is in the encoding; the module docstring says that a divisor is given by `H`, but not that this is a theorem. Say it.
* `rudin_polydisc` contains the lower bound used in the thesis for `1/h₂`. It is Rudin's theorem as quoted there.
* **R5.** `proposition2_2` follows from `proposition2_2_nhds` in five lines (compiled), so only the second needs a proof if the reduction to `corner` is made inside. For Rudin's theorem the thesis has any neighbourhood; add:
```lean
theorem rudin_polydisc_nhds {H : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hTU : {z | ∀ j, ‖z j‖ = 1} ⊆ U)
    (h0 : ∀ z ∈ U ∩ ball 0 1, H z ≠ 0) : -- the conclusion of `rudin_polydisc`
```

## (d) Do the statements fit?
* **2.5 → 2.6: yes.** `w_ε = ((w·1_{D²}) * χ_ε)((1-2ε)·)` is real and `ContDiff ℝ ∞` on `ℂ²`, so `lemma2_5` applies. `θ₁₂^ε = 0` near `T²` makes `torusTerm = 0`; `v` is continuous on `D̄²`, which the maximum principle and the limits `|z₂| → 1` need; `v - w_ε = Re G` gives the pluriharmonic functions `h_ε`. Nothing is missing.
* **2.7 → 2.6: not directly at `r = 1`** (G1).
* **2.6 → 2.1': yes.** The slices of the pull-back `Θⁿ` satisfy `κ₁ⁿ(z₂)(D) = κ₁(r₂z₂)(D_{r₁})`, so `hb` is (b') for a corner (by compactness) with the same `M`; `A_n ≤ 4A < ∞` if `r_n ≥ ½`; and `C` before `∀ Θ` gives the bound uniform in `n`. `κⁿ` must be defined as `0` off the disc, because `IsSliceKernel` asks its conditions for every `w`.
* **2.4 → 2.1' → Theorem 2.1 for currents: yes, compiled** (`rv6_a.lean`, second `example`, with `r_n = η(1-1/(n+1))`; it uses the `sorry` of the statements only).

## What was checked and what was only read
*Numerically, with the Lean definitions written literally in python* (`u` = random sums of exponentials of `z₁, z̄₁, z₂, z̄₂`, so not polynomials):
| test | error | control |
|---|---|---|
| `leviCoeff`, finite differences against exact derivatives | `≤ 7·10⁻¹⁰` | |
| 2.5: coefficients `mn < 0` of `u - slicePotential - torusTerm` on `T²` | `4·10⁻¹⁰` (one function, fine grid), `≤ 4·10⁻⁵` (three functions, coarse grid) | opposite sign of `torusTerm`: `0.9` to `1.5`; without it: `0.45` to `0.75`; half of either term: `0.05` to `0.38` |
| 2.7: three functions, `(r₀,r)` = `(0.4,0.9)`, `(10⁻⁹,1)`, `(0.5,1.3)`, `(0.9,0.4)` | `≤ 10⁻¹³` | |
| 1.4: quadrature in four dimensions, two functions (complex, real), three points | `≤ 10⁻⁷` (one point needed a finer grid: `10⁻⁴`, then `4·10⁻⁸`) | printed sign of `k`: `0.2` to `0.8`; opposite sign of `t`: the same; `1/π` in `Π`: up to `3.8` |
| `Π` on 256 monomials against the projection | `2·10⁻⁹` | |
| `∫(u-Πu)w̄` and `∫(u-Πu)w`, four holomorphic `w` | `≤ 2·10⁻¹⁴` | |
| 2.6 for `z₁z₂ = c`, five values of `c` (closed formulas for the slices and the solution) | `sup u < 0`, `∫|u| ≤ 4.8 (M+A)` | |

The coefficients `mn < 0` are the only ones that `lemma2_5` constrains (the rest are absorbed by `Re G`); the smoothness of `v` was checked by hand (rapid decay of the coefficients, rv4 B.1), not numerically.
*Compiled:* the statements elaborate (their `.olean` files exist), and `scratch/rv6_a.lean` compiles with no errors; its `sorry`s are the proposed statements only.
*By hand:* the degenerate cases, the junk values, the quantifiers, the truth of the proposed forms (sketches above, not formal proofs).
*Only read:* the proofs in `rv4` and `rv5`, on which the truth of 2.4 (Blaschke), 2.6, 2.1' and 2.2 rests: I followed the arguments and found no objection, but did not redo them. No new numerical test for M22 (that of rv5 was not repeated), nor for 2.4 and 2.1'.
No file was modified except this report and `scratch/rv6_a.lean`. No command was denied.
