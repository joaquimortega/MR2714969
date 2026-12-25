# M36. Necessity for interpolation in `B^p_α` (chapter 3, §6)

Lean: `TesiOrtegaCerda/Chapter3/Bergman/{Defs,Pointwise,Separation,Stability,Counting,FarPoints,Theorem61}.lean`.
Depends on Mathlib, AnalysisToolkit (`sum_log_div_norm_add_le_circleAverage`, pseudohyperbolic distance). `1 ≤ p < ∞`, `α > -1`,
`s = (α+2)/p`, `ρ(z,w) = |z-w|/|1-z̄w|`, `Δ(z,r) = {ρ(z,·) < r}`, `dμ_α = (1-|z|²)^α dm`.

## Definitions and statements
In Lean: `Bergman/Defs.lean` and `Bergman/Statements.lean` (the binding form; reviewed in `reviews/rv1_M36_M14.md`). `bergmanNorm p α f = ‖f‖_{L^p(μ_α)}`,
`seqNorm`, `InterpolatesWith p α Γ M`, `IsInterpolating`, `rho`, `SeparatedBy δ Γ`, `logSum Γ r z`, `upperDensity Γ`.

## Proofs
**0. Local estimate (new; closes the gap N-1).** For `f` holomorphic on `disc`, `z ∈ disc`, `0<r<1`:
`((1-|z|²)^s |f(z)|)^p ≤ C(r) ∫_{Δ(z,r)} |f|^p dμ_α`. `Δ(z,r)` contains the Euclidean ball `B(z, r(1-|z|)/2)`, where
`1-|w|² ≃_r 1-|z|²`; use the sub-mean value of `|f|^p`. More: for `ρ(z,w) ≤ r/2`,
`|S f(z) - S f(w)|^p ≤ C(r) ρ(z,w)^p ∫_{Δ(z,r)} |f|^p dμ_α`, `S f = (1-|·|²)^s f`. Write
`S f(z)-S f(w) = (1-|z|²)^s (f(z)-f(w)) + ((1-|z|²)^s-(1-|w|²)^s) f(w)`; for the first, Cauchy's estimate on the segment
(`|f'| ≤ C sup |f| /(1-|z|)`) and `|z-w| ≤ C ρ(z,w)(1-|z|²)`; for the second, the mean value theorem for `x^s`. Do it first for `ρ(z,w) ≤ c r`, `c` small, where
`[z,w]` lies in `B(z, r(1-|z|)/8)`; for `c r < ρ ≤ r/2` use the first estimate at `z` and at `w` (`Δ(w,r/2) ⊆ Δ(z,r)`). No convexity of `Δ` is needed.

**6.2.** `ρ ≤ 1/4`: step 0 with `r = 1/2`. `ρ > 1/4`: the pointwise bound twice, `2C ≤ 8Cρ`.

**Constant.** `exists_interpolatesWith`: Baire on `ℓ^p(Γ)` with Montel. `F_n = {v ∈ ℓ^p : ∃ f holomorphic, ‖f‖ ≤ n, S f = v on Γ}` is closed (a bounded sequence of
`B^p_α` has a locally uniformly convergent subsequence; Fatou) and `⋃F_n = ℓ^p`; some `F_n` contains a ball `B(v₀,r)`, and differences of two solutions give `M = 4n/r`.
Model for `p = 2`, `α = 0`: `MR2277823/DensitiesHarmonicMeasure/Bergman.lean`, `exists_subseq_tendsto_bergman`, `exists_dual_of_isInterpolatingBergman` (read only).

**6.3.** `f_k` with `S f_k(z_j) = δ_{jk}`, `‖f_k‖ ≤ M`; 6.2 gives `1 ≤ K ρ(z_j,z_k) M`.

**6.4.** Identify data on `Γ` and on `e(Γ)` with `ℓ^p` by `c ↦ (c(a)(1-|a|²)^s)`; `e` is injective on `Γ` because `h ≤ δ/4`.
Step 0 with `r = δ/2` and the disjointness of the `Δ(a,δ/2)` give `(∑_a |S f(a) - S f(e a)|^p)^{1/p} ≤ K h ‖f‖`, `K = K(δ,p,α)`.
Then the iteration of the thesis: `‖a^{(j)}‖ ≤ (MKh)^j`, `‖f_j‖ ≤ M(MKh)^{j-1}`, `f = ∑ f_j` converges locally uniformly by step 0, and Fatou with Minkowski gives its norm.
`0 < δ ≤ 1` is assumed (step 0 needs `δ/2 < 1`).

**6.5.** `δ ≤ 1`. As in the thesis: the Euclidean discs `D(a,(δ/2)(1-|a|)) ⊆ Δ(a,δ/2)` are disjoint; integrate `(1-|z|)^{-2}` over those with `|a| ≤ r`:
`((δ/2)/(1+δ/2))² N(r) ≤ 2/((1-δ/2)(1-r))`. The sum: layers `2^{-k-1} < 1-|a|² ≤ 2^{-k}` (of `1-|a|²`, not of `1-|a|`); there `1-|a| ≥ 2^{-k-2}`, so at most `C2^{k+2}`
points, and `∑ ≤ 4C∑2^{-kε} = 4C/(1-2^{-ε}) ≤ (4C/log 2)(1+ε)/ε`, as `1-e^{-x} ≥ x/(1+x)`.

**Invariance.** For `φ_z(w) = (z-w)/(1-z̄w)`: `T f = (φ_z')^s f∘φ_z`, the power defined by `φ_z'(w) = -(1-|z|²)(1-z̄w)^{-2}`, that is
`T f(w) = (1-|z|²)^s (1-z̄w)^{-2s} f(φ_z(w))` (principal branch, `Re(1-z̄w) > 0`; the constant of modulus 1 is dropped).
`‖T f‖ = ‖f‖` by change of variables, `|S(T f)(w)| = |S f(φ_z w)|`; so `InterpolatesWith p α Γ M ↔ InterpolatesWith p α (φ_z '' Γ) M`.

**6.6.** Replace `l` by `max l 1` (so 6.3 applies). By invariance `z = 0`, `|a| ≥ δ` on `Γ`. `b(a) = 1/a`: `seqNorm b ≤ δ^{-1}(∑(1-|a|²)^{α+2})^{1/p} ≤ C` by 6.5 with `ε = α+1 > 0`
(`Γ` is separated by 6.3). Take `f`, `f = b` on `Γ`, `‖f‖ ≤ lC`, `g = 1 - w f(w)`: `g|_Γ = 0`, `g(0) = 1`, `‖g‖ ≤ ‖1‖ + lC`. Normalize.

**6.1.** Separation: 6.3. Let `M` be the constant, `δ ≤ 1` the separation, `0 < δ₀ ≤ min(δ,1)/4` with `M K δ₀ ≤ 1/2`, `K` of 6.4. *Claim*: there is `C` with
`(1+δ₀) logSum Γ r z ≤ C + ((α+1)/p) log(1/(1-r))` for all `z ∈ disc`, `1/2 < r < 1`. By invariance `z = 0`.
Let `Γ₁ = {a ∈ Γ : |a| > 1/2}` (a subset interpolates with the same constant) and `e(a) = (a/|a|)(|a|-δ₀)/(1-δ₀|a|)`: `ρ(a,e a) = δ₀`,
`1/4 ≤ |e a| < |a|`. By 6.4 `Γ' = e(Γ₁)` interpolates with constant `2M`; by 6.6 with `δ = 1/4` there is `g`, `‖g‖ ≤ 1`, `g|_{Γ'} = 0`,
`|g(0)| ≥ c`. Jensen on `|w| = t`, `r ≤ t < 1`, for the finite set `Z = e({a ∈ Γ₁ : |a| < r})`:
`L := ∑_Z log(r/|ζ|) ≤ log(1/c) + mean_t log|g| ≤ log(1/c) + (1/p) log(mean_t |g|^p)`.
So `(c e^L)^p ≤ mean_t |g|^p`; multiply by `2πt(1-t²)^α` and integrate over `(r,1)`: `(c e^L)^p π (1-r²)^{α+1}/(α+1) ≤ 1`, that is
`L ≤ C + ((α+1)/p) log(1/(1-r))`. (No monotonicity of the means is needed.) Moreover `∑_Z log(1/|ζ|) = L + #Z log(1/r)` and
`#Z log(1/r) ≤ (C/(1-r))·2(1-r)` by 6.5. Finally `log(1/|e a|) ≥ (1+δ₀) log(1/|a|)`: for `F(x) = log((x-δ₀)/(1-δ₀x)) - (1+δ₀)log x`,
`F(1) = 0` and `F'(x) = δ₀/(x(x-δ₀)) + δ₀/(1-δ₀x) - δ₀/x ≥ 0` on `(δ₀,1)` since `x-δ₀ < 1`.
From the claim `upperDensity Γ ≤ (α+1)/(p(1+δ₀)) < (α+1)/p`.

## Differences with the thesis (for NOTEBOOK)
* N-1 (gap). In 6.4 the bound `‖R_Γ f - R_{Γ'} f‖ ≤ K h ‖f‖` in `ℓ^p` does not follow from 6.2, which is a bound for each point. It needs the
  local estimate and the separation of `Γ`; `K` depends on the separation constant (controlled by `M(Γ)` through 6.3).
* N-2. `‖f‖` is printed without the power `1/p`. N-3. In 6.4 the data on `Γ` and `Γ'` have different weights: normalized values are used.
* N-4 (small). The perturbation of 6.1 is not defined at `a = 0`; only the points with `|a| > 1/2` are moved, which are the only ones that count.
* N-5. In the second part of 6.5 the thesis replaces `(1-|z|²)^{1+ε}` by `(1-|z|)^{1+ε}`, which loses `2^{1+ε}`; layers of `1-|z|²` repair it.
* N-6. In 6.1 the bound `((α+1)/p) log 1/(1-r)` for the means of `log|f_j|` has no proof in the thesis; the pointwise bound gives only `(α+2)/p`.
