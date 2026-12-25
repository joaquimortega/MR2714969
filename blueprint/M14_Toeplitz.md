# M14. Theorem 4.1 of chapter 1: the five equivalences

Lean: `TesiOrtegaCerda/Chapter1/{CarlesonLp,ToeplitzSchatten,Theorem41}.lean`. Depends on `BrunaOrtegaCerda` (`theorem4_4`, `lemma4_1`) and on the
general part of `FockHankel/Schatten.lean` (MR2754834): `memSchatten_iff_forall_hilbertBasis`, `memSchatten_iff_eigenvalues`,
`memSchatten_adjoint_comp_self_iff`. `ν` = the measure `μ` of the thesis, `A(z) = ν(Δ(z,ε))/|Δ(z,ε)|`, `dλ = dm/(1-|z|²)²`.

> The last section has the final statements and the binding argument for the Schatten part; from the earlier sections only "Proof of (3) ⇒ (1)" is used.

## What is proved
1. (1) ⟺ (2), (5) ⇒ (1), and (1) ⇒ (5) for `p > 1`: `BrOC.theorem4_4`; (5) fails for `p = 1` (counterexample there).
2. (1) ⟺ (3), `1 ≤ p < ∞`: (1) ⇒ (3) is in `theorem4_4`; (3) ⇒ (1) is new.
3. (4) is **false as printed**: for `ν = dm` the operator of the thesis (kernel `(1-z w̄)^{-2}`) is `T_ν = π·Id`, not compact, while `A = 1 ∈ L^p(dm)`.
   Only the implications towards (4) fail: (4) ⇒ (1), (5) hold because `dm ≤ dλ`. With the invariant measure, for `1 ≤ p < ∞`:
   `T_ν ∈ S_p ⟺ ν̃ ∈ L^p(dλ) ⟺ A ∈ L^p(dλ)`.
```lean
theorem theorem4_1_three_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hpq : p.HolderConjugate q) {ν : Measure ℂ}
  (h : ∃ C : ℝ≥0, ∀ f, DifferentiableOn ℂ f disc → ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ C * eLpNorm f q (volume.restrict disc)) :
  ∫⁻ z in disc, (ν (ball z ((1 - ‖z‖) / 2)) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p.toReal < ∞
theorem theorem4_1_schatten {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ} (hν : ∀ K ⊆ disc, IsCompact K → ν K < ∞) : List.TFAE
  [∃ T, IsToeplitz ν T ∧ MemSchatten p T,
   ∫⁻ z in disc, berezin ν z ^ p ∂invMeasure < ∞,
   ∫⁻ z in disc, (ν (ball z ((1 - ‖z‖) / 2)) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p ∂invMeasure < ∞]
theorem theorem4_1_four_printed_false : ∃ ν, IsFiniteMeasure ν ∧ (item 1 for ν, every p) ∧ ∃ T, IsToeplitz ν T ∧ ¬ IsCompactOperator T
```
`IsToeplitz ν T`: `T` is a bounded operator of the Bergman space `A²` (inner product of `L²(dm)`) with `⟪g, T f⟫ = π ∫ f conj g dν` and `A² ⊆ L²(ν)`; the factor
`π` makes it the operator of the thesis. `invMeasure = (volume.restrict disc).withDensity (1-|z|²)^{-2}`.

## Proof of (3) ⇒ (1)
`f = 1` gives `ν(disc) < ∞`. `p = 1`: `BrOC.lintegral_bergmanRatio_le`. `p > 1`: the dyadic regions `T_{kj}` (`BrOC.dyadicRegion`: disjoint, they cover `disc \ {0}`),
`z_{kj} ∈ T_{kj}`, `g_{kj}(w) = (1-|z_{kj}|²)^{2-2/q}(1-z̄_{kj}w)^{-2}`, `x ≥ 0` finitely supported.
*Upper bound*: for `z ∈ T_{kj}`, `|1-z̄w| ≤ |1-z̄_{kj}w| + 7·2^{-k} ≤ 15|1-z̄_{kj}w|`, so `∑x_{kj}|g_{kj}(w)| ≤ C∫X(z)|1-z̄w|^{-2}dm(z)`,
`X = ∑x_{kj}(1-|z_{kj}|²)^{-2/q}1_{T_{kj}}`, `‖X‖_q ≃ ‖x‖_q`; `lemma4_1` with exponent `q`.
*Lower bound*: `2^{-n}∑_σ|∑_iσ_iy_i| ≥ |y_j|` over signs; on `T_{kj}`, `|g_{kj}| ≥ c(1-|z_{kj}|²)^{-2/q}`. Average (3) over `σ`: `∑x_{kj}b_{kj} ≤ C‖x‖_q`,
`b_{kj} = (1-|z_{kj}|²)^{-2/q}ν(T_{kj})`. On a finite set take `x = b^{p-1}`: `∑b^p ≤ C(∑b^p)^{1/q}`, all finite. As `-2p/q = 2-2p`, `∑b^p ≃ ∑(ν(T_{kj})2^{2k})^p2^{-2k}`: the dyadic
condition; `dyadic_iff` and `lintegral_localMaximal_weightedMeasure_lt_top_iff` give (1).

## Proof of the Schatten part
`J : A² → L²(ν)` the inclusion, `T = π J*J`; `T ∈ S_p ⟺ J ∈ S_{2p}` and `2p ≥ 2`. `A = bergmanRatio ν (1/2)`, the ball of the statement, everywhere.
* `A ∈ L^p(dλ)` ⇒ `J` bounded, in `S_{2p}`. `BrOC.lintegral_enorm_le_bergmanRatio` for `f²`: `∫|f|²dν ≤ C∫|f|²A dm`. If `‖f‖ = 1`, Jensen and `|f(z)|² ≤ C(1-|z|²)^{-2}`:
  `(∫|f|²A dm)^p ≤ ∫|f|²A^p dm ≤ C∫A^p dλ`, so `J` is bounded. The same for an orthonormal basis `e_i`, with `∑|e_i(z)|² ≤ C(1-|z|²)^{-2}` (point evaluation and Bessel; bound finite sums).
* `T ∈ S_p` ⇒ `ν̃ ∈ L^p(dλ)`. `k̂_z` = unit kernel, `e_i` the singular vectors with `s_i ≠ 0` (countable): `ν̃(z) = π‖J k̂_z‖² = π∑s_i²|⟪e_i,k̂_z⟫|²`, `∑|⟪e_i,k̂_z⟫|² ≤ 1`; Jensen, and
  `∫|⟪e_i,k̂_z⟫|²dλ = π∫|e_i|²dm = π`.
* `ν̃ ∈ L^p(dλ)` ⇒ `A ∈ L^p(dλ)`: `A ≤ Cν̃` pointwise.
Needed: the space `A²(disc)` with kernel `1/(π(1-z w̄)²)`; look at `MR2538941/WeightedFock/BergmanSpace.lean` and Tau Ceti `HolomorphicFunctions/Bergman/Kernel`.

## Final form of the Lean statements and of the Schatten part (this section is the one to follow)
`Chapter1/Toeplitz/{Defs,Statements}.lean`. `IsToeplitz ν T` is the formula of the thesis: `f ∈ L²(ν)` and `(T f)(z) = ∫ f(w)(1-z w̄)⁻² dν(w)`.
1. *Reproducing kernel.* `k_z(w) = 1/(π(1-w z̄)²) ∈ A²`, `⟪k_z, f⟫ = f(z)`, `‖k_z‖² = 1/(π(1-|z|²)²)`.
2. *`T = π J*J`.* If `A² ⊆ L²(ν)`, the inclusion `J : A² → L²(ν)` is bounded by the closed graph theorem (point evaluations are continuous). Then
   `(J*J f)(z) = ⟪k_z, J*J f⟫ = ⟪J k_z, J f⟫ = (1/π) ∫ f(w)(1-z w̄)⁻² dν(w)`. So `IsToeplitz ν T ⟺ A² ⊆ L²(ν)` and `T = π J*J`. No Fubini.
   By `memSchatten_adjoint_comp_self_iff`, `T ∈ S_p ⟺ J ∈ S_{2p}`. Also `ν̃(z) = π ‖J k̂_z‖²`, `k̂_z = k_z/‖k_z‖`.
3. *(1) ⇒ (4).* `Disc.lintegral_enorm_le_bergmanRatio` for `f²`: `∫|f|² dν ≤ C ∫|f|² A dm`. For `‖f‖ = 1`, Jensen for the probability `|f|² dm`:
   `(∫|f|² A dm)^p ≤ ∫|f|² A^p dm`. With `|f(z)|² ≤ ‖k_z‖²` this gives `A² ⊆ L²(ν)`, and for an orthonormal basis
   `∑‖J e_i‖^{2p} ≤ C ∫ ∑|e_i|² A^p dm ≤ C' ∫ A^p dλ < ∞`: `J ∈ S_{2p}` by `memSchatten_iff_forall_hilbertBasis` (`2p ≥ 2`).
4. *(4) ⇒ (5).* In a basis of singular vectors `e_i` of `J`, `‖J k̂_z‖² = ∑ s_i² |⟪e_i,k̂_z⟫|²`, Jensen (`ofReal_norm_apply_rpow_le` with exponent `2p`) gives
   `ν̃(z)^p ≤ π^p ∑ s_i^{2p} |⟪e_i,k̂_z⟫|²`, and `∫ |⟪e_i,k̂_z⟫|² dλ = π ∫|e_i|² dm = π`.
5. *(5) ⇒ (1).* `Disc.bergmanRatio_le_berezin`, pointwise.
6. *(4) ⇒ (1) as printed:* `dm ≤ dλ`. *(1) ⇒ (4) false:* `ν = dm|_𝔻`, `T = π Id`, and `A²` has infinite dimension.
7. *(3) ⇒ (1), new.* The argument with random signs above; `p = 1` (`q = ∞`): `f = 1` gives `ν(𝔻) < ∞`, and `∫ ν(D_z)(1-|z|)⁻² dm ≤ C ν(𝔻)` by Fubini.
In 4 the sum over the singular basis and the integral are exchanged; the basis is countable because `A²` is separable (rv7 R5). `BrOC.theorem4_4_e_one_counterexample` gives the failure of (1) ⇒ (5) at `p = 1`.
