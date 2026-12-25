# M40. Complements to the restated results
The files `Chapter1/Results.lean`, `Chapter2/Results.lean`, `Chapter3/Results.lean` restate, with the numbers of the thesis, what is proved in the vendored libraries.
Four points were weaker than the thesis. Their proofs:

## Statements
Binding, with the definitions: `reviews/frozen/Complements/Statements.lean` (local copy; the same statements are in the Lean files).

## C1. Theorem 2.8 of chapter 2 (Gauss), for every subharmonic function
`u` subharmonic in the disc, `μ = Δu` its Riesz measure (usual Laplacian), `0 < r₀ < r < 1`:
`∫₀^{2π}u(re^{it})dt - ∫₀^{2π}u(r₀e^{it})dt = ∫_{r₀}^r μ(D_t) dt/t = log(r/r₀) μ(D_{r₀}) + ∫_{D_r∖D_{r₀}} log(r/|ζ|) dμ(ζ)`.
**Proof.** The second equality is Fubini. For the first let `G(ζ) = ∫_{r₀}^r 1_{|ζ|<t} dt/t = min(log(r/r₀), log(r/|ζ|))` for `|ζ| < r`, and 0 outside. For `u` smooth it is Green's formula.
In general mollify: `u_ε = u * η_ε` is smooth, `Δu_ε = μ * η_ε`, and `u_ε ↓ u` everywhere (`u` upper semicontinuous with the mean value inequality), so the means over the two circles converge by
monotone convergence (they are finite); `∫G d(μ*η_ε) → ∫G dμ` because `G` is continuous with compact support. If the definition of subharmonic function in use only determines `u` almost
everywhere, state the theorem for the upper semicontinuous representative.

## C2. A zero variety of infinite area far from the torus (chapter 2, section 2)
`g` inner in the disc, not a finite Blaschke product; the variety is `{z₂ = g(z₁)/2}`, of area `∫_𝔻 (1 + |g'|²/4) dm`, and `|z₂| ≤ 1/2` on it. The thesis quotes Frostman's theorem; here is an elementary proof that
`∫_𝔻|g'|²dm = ∞`. Suppose it is finite. For `z ∈ 𝔻` the formula of Littlewood and Paley for `g ∘ φ_z`, with `|g| = 1` a.e. on the circle, gives
`1 - |g(z)|² = (2/π)∫_𝔻 |g'(w)|² log(1/|φ_z(w)|) dm(w)`. This tends to 0 when `|z| → 1`: in `ρ(z,w) ≥ 1/2` the logarithm is at most `C(1-ρ²)`, bounded and tending to 0 for each `w`: dominated
convergence. In `ρ(z,w) < 1/2` use `|g'(w)|² ≤ C|D|^{-1}∫_{ρ(·,z)<3/4}|g'|²` and `∫_{ρ<1/2} log(1/|φ_z|)dm ≤ C|D|`, with `|D|` the area of the pseudo-hyperbolic disc; the integral of `|g'|²` over
`{ρ(·,z)<3/4}` tends to 0. So `|g(z)| → 1` uniformly at the circle: `g` has finitely many zeros; with `B` their Blaschke product, `g/B` and `B/g` are holomorphic with modulus tending to 1, so
by the maximum principle `g/B` is a constant of modulus 1: a contradiction. State also that such a `g` exists: `exp(-(1+z)/(1-z))` has no zeros and is not constant.

## C3. Amar's example: a function of `L²(𝔻) ∩ H(𝔻)` whose zeros do not satisfy the condition of Blaschke
`f(z) = ∏_{k≥0}(1 + c z^{4^k})`, `1 < c < √3`. The product converges uniformly on compact sets of the disc. The coefficients: `f = ∑ c^{s(n)} z^n` over the `n` whose digits in base 4 are 0 or 1, `s(n)` = number of digits 1.
`‖f‖² = π∑ c^{2s(n)}/(n+1)`; the `n` whose highest digit is at place `N` contribute at most `4^{-N}c²(1+c²)^N`, and `1 + c² < 4`. Zeros: for each `k` the `4^k` roots of `z^{4^k} = -1/c`, distinct, of modulus
`c^{-4^{-k}}`, so `1-|z| ≥ C 4^{-k}`, `C > 0`, and each `k` contributes at least `C` to the sum. Zeros of different `k` have different moduli.

## C4. Theorem 3.5 of chapter 3 (Ohsawa), for every subharmonic `ψ`
`ψ` subharmonic in the disc (upper semicontinuous, `ψ ≢ -∞`, values `-∞` allowed or excluded according to the definition used) with `Δψ ≥ δ(1-|z|²)⁻²dm` as measures, `Δ = ∂²/∂z∂z̄`.
**Proof.** `BOC.ohsawa_on` holds on every open subset of the disc. Let `r_n ↑ 1`, `ψ_n = ψ * η_{ε_n}` on `D_{r_n}`, `ε_n < 1 - r_n` decreasing: smooth, `ψ_n ≥ ψ`, decreasing to `ψ`, and
`Δ̃ψ_n ≥ δ_n` in `D_{r_n}`, `δ_n → δ` for `ε_n` small. So there is `U_n` in `D_{r_n}` with `∫|U_n|²e^{-ψ_n}/(1-|z|²) ≤ C(δ_n)∫|g|²e^{-ψ_n}(1-|z|²) ≤ C(δ_n)∫|g|²e^{-ψ}(1-|z|²)`, `C(δ) = 2/δ+4/δ²`. For fixed `m` the
`U_n`, `n ≥ m`, are bounded in `L²(D_{r_m}, e^{-ψ_m}/(1-|z|²))`: diagonal weakly convergent subsequence, `U` its limit; it solves `∂̄U = g` weakly, and `∫_{D_{r_m}}|U|²e^{-ψ_m}/(1-|z|²) ≤ C(δ)∫…`. Let
`m → ∞`: monotone convergence.

## Implementation notes (T2)
* `Chapter3/OhsawaRegularization.lean` repaired and compiling (mollifications of `ψ`, `Δ̃` bound,
  monotonicity, a.e. convergence). Next: `Chapter3/Ohsawa.lean`.

## Implementation notes (G2)
- `Chapter2/Complements/GaussBasic.lean` compiles: definition `IsSubharmonicOn`, area sub-mean inequality, local integrability of `u.toReal`, `u ≠ ⊥` a.e.
- SIMPLIFICATION: C1 is proved without mollifying `u` or `μ`: radial test functions give `M' = μ(D_t)/t` in distributions; lower semicontinuity and the area sub-mean inequality give it on every circle.
- `GaussRadial.lean` compiles: radial test functions, `∫φ dμ`, and the second (Fubini) equality.
- DONE (C1): `theorem2_8` (`Gauss.lean`) and `theorem2_8_measure` (`GaussMeasure.lean`) proved as frozen; `IsSubharmonicOn` is in `GaussBasic.lean`. The root should import `Gauss` and `GaussMeasure`.
- SIMPLIFICATION: positivity of `Δu` uses the potential of `k_s - δ₀` (`AnalysisToolkit`), then `ZB.exists_measure_of_nonneg`.
- `Chapter2/Results.lean` still has the older `Tesi.Chapter2.theorem2_8` (name clash): remove it before importing both.
* `Chapter3/Ohsawa.lean` DONE: `hasInvLapGE_of_contDiffOn` and `theorem3_5` as frozen, building
  without warnings; axioms `propext`, `Classical.choice`, `Quot.sound`.
* SIMPLIFICATION (NOTEBOOK) of C4: no diagonal subsequence and no monotone convergence. The functions
  `V_n = 1_{D_{r_n}} U_n e^{-ψ_n/2} (1-|z|²)^{-1/2}` are bounded in `L²(ℂ)`; one weak limit `V`
  (along an ultrafilter) gives `U = V e^{ψ/2} (1-|z|²)^{1/2}` with the sharp constant.
* To do by the coordinator: remove the older `theorem3_5` of `Chapter3/Results.lean` (same name), and regenerate `TesiOrtegaCerdaChallenge.lean` (old C² statement, about line 2950).

## Implementation notes (S2)
* C3 done: `Complements/CircleSum.lean`, `Complements/AmarFunction.lean` compile (`exists_amar_function`, `exists_amar_example`); standard axioms only. `amarBound` is public now.
* C2 done: `Complements/InfiniteAreaParseval.lean`, `Complements/InfiniteArea.lean` (`example_infiniteArea`, `exists_innerFunction_not_finiteBlaschke`, statements as frozen);
  standard axioms only.
* NOTEBOOK (SIMPLIFICATION of C2): neither Littlewood–Paley nor the pseudo-hyperbolic splitting is used. For `h(η) = g(rφ_z η) - g(rz)`, `φ_z η = (z - η)/(1 - z̄η)`, Parseval gives
  `mean |h|² ≤ 4^N max_{|η|=1/2}|h|² + D/(π(N+1))`, `D = ∫|g'|²`; the first term is small near the circle since finite `D` implies little Bloch; `mean |g(rφ_z η)|² → 1` as `r → 1`
  (the approach to `φ_z η` is radial), and `mean |g(rφ_z η)|² = |g(rz)|² + mean |h|²`. Hence `|g| → 1` uniformly; then as in the text.
