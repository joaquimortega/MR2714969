# M23. Zeros of `A^{-∞}(D²)` (chapter 2, §3)
Reviewed: `reviews/rv2_M23.md` (all the findings applied here; its tables and section C are part of this blueprint).

Lean: `TesiOrtegaCerda/Chapter2/Growth/{Defs,Prop31,SymmetricSolution,Averages,MaximumPrinciple,Prop32,Graph,Example,Theorem34,Corollary35}.lean`.
Depends on the vendored `ZeroSetsBidisk` (namespace `ZB`): `ClosedPositiveCurrent`, `IsDensity`, `IsSolution`, `rho ζ = 1-|ζ|²`, `mKer`, `tKer`,
extended closedness (M06 there), `corollary23` technique (M12 there). Notation: `a = ζ̄z`, `∂_j`, `∂̄_k`, `Θ = i∑θ_jk dz_j∧dz̄_k`, `∂_j∂̄_k u = θ_jk`.

## Statements
`δ(z) = min(ρ(z₁),ρ(z₂))` (topological boundary), `Δ(z) = max(ρ(z₁),ρ(z₂))` (distinguished boundary); `|θ_jk| = |H_jk| σ`.
```lean
def GrowthBound (u : ℂ × ℂ → ℝ) : Prop := ∃ C : ℝ, ∀ᵐ z ∂volume.restrict bidisc, u z ≤ C * Real.log (Real.exp 1 / deltaTop z)
def MemAInfty (f) : Prop := DifferentiableOn ℂ f bidisc ∧ ∃ C, ∀ z ∈ bidisc, Real.log ‖f z‖ ≤ C * Real.log (Real.exp 1 / deltaTop z)
theorem proposition3_1 {f} (hf : DifferentiableOn ℂ f bidisc) : MemAInfty f ↔ ∃ α : ℝ, 0 < α ∧ ∫⁻ z in bidisc, ‖f z‖ₑ ^ α < ∞
theorem proposition3_2 {Θ σ H} (hH : IsDensity Θ σ H) {α : ℝ} (hα : 0 < α) (C : ℝ)
  (h₁₂ : ∀ z ∈ bidisc, ‖z.1‖ = ‖z.2‖ → ∫⁻ ζ, ofReal (ρ ζ₁^(α+1)/‖1-ζ̄₁z₁‖^(α+2) * (ρ ζ₂^(α+1)/‖1-ζ̄₂z₂‖^(α+2))) * ‖H 0 1 ζ‖ₑ ∂σ ≤ ofReal (C * log (e/ρ z₁)))
  (h₁₁ : ∀ z ∈ disc, ∫⁻ ζ, ofReal (ρ ζ₁^(α+2)/‖1-ζ̄₁z‖^(α+2) * ρ ζ₂^α) * ‖H 0 0 ζ‖ₑ ∂σ ≤ ofReal (C * log (e/ρ z)))
  (h₂₂ : symmetric) : ∃ u, IsSolution Θ u ∧ GrowthBound u
theorem lemma3_3 {g} (hg : DifferentiableOn ℂ g disc) (hgd : MapsTo g disc disc) (j k φ) : (current of z₂ - g z₁).coeff j k φ
  = (π/2) * ∫ λ in disc, φ (λ, g λ) * v j λ * conj (v k λ)          -- v 0 = g', v 1 = -1
theorem example3 : ∃ g holomorphic D → D, ∫ |g'| = ∞ ∧ the hypotheses of 3.2 hold for the graph
theorem theorem3_4 (hH : IsDensity Θ σ H) (h : ∃ C : ℝ≥0, ∀ z ∈ disc, ∫⁻ ζ in (disc ×ˢ D z) ∪ (D z ×ˢ disc), ofReal (δ ζ/Δ ζ) * (‖H 0 0 ζ‖ₑ+‖H 1 1 ζ‖ₑ) ∂σ ≤ C * volume (D z)) :
  ∃ u, IsSolution Θ u ∧ GrowthBound u
theorem corollary3_5 {h} (hol., h ≢ 0) (hypothesis of 3.4 for the current of h) : ∃ f, SameZeros f h ∧ MemAInfty f
```
`C : ℝ≥0` in 3.4 is essential: with `C : ℝ≥0∞` the hypothesis is empty (`C = ⊤`) and the theorem false. The exponents of 3.2 are those of the thesis (the misprint of p. 89 is only in the
condition quoted from Andersson). 3.2 for real `α`: as `ρ ≤ 2|1-a|`, the hypotheses for `α` imply, up to constants, those for the integer `n = ⌈α⌉ ≥ 1`, and
everything below is done for the weight `((n+1)/π)ρⁿdm`, `n : ℕ`, `n ≥ 1`. 3.4, 3.5 and the example use `n = 1`.

## 1. The symmetric solution (weight `ρ(ζ₁)ⁿρ(ζ₂)ⁿdm`; replaces the quotation of Andersson)
`ZB.sol` has the term `∫ m(ζ₁,z₁) dκ₁^{z₂}`, a slice, which 3.2 and 3.4 do not control. One-variable kernels, integrated in `ζ` against `u`; `q = (1-ζ̄z)^{-1}`:
`B` = Bergman projection, `b = ((n+1)/π)ρⁿq^{n+2}`; `E` = mean for the weight, `e = ((n+1)/π)ρⁿ`; `P = B-E`, `P' = B̄-E`, `N = I-B-B̄+E`;
`s = (1/π)(ρq)^{n+1}/(z-ζ)`: `S∂̄u = u-Bu`; `t = -(1/π)ρ^{n+1}(q^{n+2}-1)/ζ̄` (the sign of `ZB.tKer`), and **`T`, `T̄` are the operators with kernels `-t`, `-t̄`**: `T∂u = Pu`, `T̄∂̄u = P'u` (rv5 A1);
`πm = log|(ζ-z)q|² + ∑_{k=1}^{n+1}(ρ^k/k)(2Re q^k - 1)`: `M∂∂̄u = Nu`.
Pointwise relations: `∂_ζt = b-e` (sign of `ZB.tKer`), `∂̄_ζs = b` off the diagonal, `s = -∂_ζm - t̄` (use it as the definition of `s`), `∂̄_ζ∂_zm = -∂_zt`. For `n = 1` they are `ZB.tKer`, `ZB.mKer`.
With `I = E+P+P'+N` in each variable, `I - (pluriharmonic part) = N₁E₂ + E₁N₂ + (I-B)₁(I-B̄)₂ + (I-B̄)₁(I-B)₂ - N₁N₂` and `N = (I-B̄)-P = (I-B)-P'`, so
```
v = E₂M₁θ₁₁ + E₁M₂θ₂₂ + S₁S̄₂θ₂₁ + (S̄₁T̄₂ + T₁S₂ - T₁T̄₂)θ₁₂ ,   u = Re v.
```
*Verification for arbitrary closed positive `Θ` with `W = ∫ρ₁^{n+2}ρ₂ⁿ|θ₁₁| + ρ₁ⁿρ₂^{n+2}|θ₂₂| + (ρ₁ρ₂)^{n+1}|θ₁₂| < ∞`.* `K*F(ζ) = ∫ k(ζ,z)F(z)dm(z)`, `φ` a test function.
One-variable identities: `S*∂̄F = -F`, `∂̄S*F = -(F-B*F)`; `T*∂̄F = 0`, `∂T*F = -P*F`; `E*∂F = E*∂̄F = 0`; `M*∂∂̄F = F`;
`S* = -∂M* + T̄*` and `∂̄M*∂F = F + T*∂F`, with their conjugates. In `ZB` the operator `T` of (O1)–(O4) is `-T*`, and `M`, `T̄` are `M*`, `-T̄*`.
* `(1,1)`: `Θ₁₁(E₂*φ)`; `S₁S̄₂`: `-Θ₂₁(∂₁S̄₂*φ) = -Θ₁₁(∂₂S̄₂*φ) = Θ₁₁(φ-B̄₂*φ)`; `S̄₁T̄₂`: `-Θ₁₂(∂̄₁T̄₂*φ) = -Θ₁₁(∂̄₂T̄₂*φ) = Θ₁₁(P'₂*φ)`; the rest `0`. Sum `Θ₁₁(φ)`.
* `(2,2)`: `Θ₂₂(E₁*φ) + Θ₂₂(φ-B₁*φ) + Θ₂₂(P₁*φ) = Θ₂₂(φ)`, in the same way.
* `(2,1)`: only `S₁S̄₂` contributes: `S₁*∂̄₁ = -I`, `S̄₂*∂₂ = -I`; `T₁*∂̄₁ = T̄₂*∂₂ = 0`. Sum `Θ₂₁(φ)`.
* `(1,2)`: `S₁*∂₁φ = -∂₁M₁*∂₁φ`, `S̄₂*∂̄₂φ = -∂̄₂M₂*∂̄₂φ`, so `S₁S̄₂` gives `Θ₂₁(∂₁∂̄₂G) = Θ₁₂(∂₂∂̄₁G)`, `G = M₁*M₂*∂₁∂̄₂φ`, that is
  `Θ₁₂((I+T₁*∂₁)(I+T̄₂*∂̄₂)φ)`; the other three give `Θ₁₂(-T̄₂*∂̄₂φ - T₁*∂₁φ - T₁*T̄₂*∂₁∂̄₂φ)`. Sum `Θ₁₂(φ)`.
Closedness is used for functions that are not compactly supported (`ZB.IsDensity.integral_dz_eq`, extended closedness). The decay needed by each use is the table F3 of the review; besides
`S*φ, T*φ = O(ρ^{n+1})`, `E*φ = O(ρⁿ)`, `M*φ = O(ρ^{n+2})` it needs the derivatives `∂M*F = T̄*F-S*F = O(ρ^{n+1})` (for `n = 1` from `ZB.exists_norm_dzM_le`), and
`∂̄∂M*F`, `∂̄S*F`, `∂T*F = O(ρⁿ)`, uniformly for two operators applied in succession. Fubini in `∫vψ = Θ(K*ψ)`: `sup_ζ ρ(ζ)^{-n-1}∫_K|s(ζ,z)|dm(z) < ∞` and the analogues.
`conj v` satisfies `(1,1),(2,2)` and exchanges `(1,2),(2,1)` because `θ_jk` is Hermitian, so `u = Re v` is a solution.

## 2. Averages
`|s| ≤ π^{-1}(ρ|q|)^{n+1}|ζ-z|^{-1}`, `|t| ≤ Cρ^{n+1}|q|^{n+2}`, `|m| ≤ C(ρ|q|)^{n+2}(1+log(1/|φ|²))`, `|φ| = |ζ-z||q|` (for `n = 1`: `ZB.abs_mKer_le`).
*Bound of `m`.* With `p = ρq`: `1-p = ζ̄(ζ-z)q`, `1-ρ = |ζ|²`, so `πm = 2L(p)-L(ρ)`, `L(x) = log|1-x|+∑_{k≤n+1}Re x^k/k`. If `|p| ≤ ½`, then `ρ ≤ 2|p|`, `ρ ≤ ¾`, and Taylor's remainder
gives `|L(p)|,|L(ρ)| ≤ C|p|^{n+2}`; if `|p| > ½`, use the definition.
*Means over `D_z = B(z,r)`, `r = (1-|z|)/2`.* `½|1-ζ̄z| ≤ |1-ζ̄w| ≤ 3/2|1-ζ̄z|` for `w ∈ D_z`. Split at `|ζ-z| = 2r` (not at `∂D_z` as the thesis does, which is false):
`|ζ-z| < 2r`: `|1-ζ̄z| ≤ 6r`, the mean of `|ζ-w|^{-1}` is `≤ 2/r`, that of `log(Cr/|ζ-w|)` is bounded. `|ζ-z| ≥ 2r`: `|w-ζ| ≥ |ζ-z|/2`, `|1-ζ̄z| ≤ 3|ζ-z|`.
So the means are `≤ C` times `ρ^{n+1}|q|^{n+2}` (`s`, `t`) and `(ρ|q|)^{n+2}` (`m`), and `|D_{z₁}×D_{z₂}|^{-1}∫|u| ≤ C(I₁₂+I₁₁+I₂₂)(z)` for **every** `z`. The right side is
`≤ C(1-|z₁|)^{-n-2}(1-|z₂|)^{-n-2}W < ∞`, hence `u ∈ L¹_loc`; `W < ∞` is the hypothesis at `0` (the term `θ₁₂` also follows from the diagonal ones).

## 3. From `|z₁| = |z₂|` to every `z`
Let `u_η = u * χ_η`, `χ_η` a product of radial mollifiers. `u_η → u` a.e., and `u_η` decreases as `η ↓ 0`:
`v_ε = u*χ_ε` is smooth with `∂_j∂̄_jv_ε ≥ 0`, so `η ↦ v_ε*χ_η = u_η*χ_ε` is increasing (one variable at a time); let `ε → 0`.
For `|z₁| ≥ |z₂|`, `R = |z₁|`, `η < (1-R)/8`: the maximum principle in `z₂` gives `u_η(z) ≤ sup_{|w₁|=|w₂|=R} u_η(w)`, and
`u_η(w) ≤ u_{(1-R)/8}(w) ≤ C mean_{D_{w₁}×D_{w₂}}|u| ≤ C' log(e/ρ(z₁))`, `ρ(z₁) = δ(z)`.

## 4. Theorem 3.4
Put `dμ = (δ/Δ)(θ₁₁+θ₂₂)`; `2|θ₁₂| ≤ θ₁₁+θ₂₂`. The hypothesis says that both marginals `μ_j` satisfy `μ_j(D_z) ≤ C|D_z|`, so
`∫|1-ζ̄z|^{-2}dμ_j ≤ C∫_D|1-w̄z|^{-2}dm(w) ≤ C'log(e/ρ(z))` (Fubini with the
average over `D'_ζ = B(ζ,(1-|ζ|)/4)`: `w ∈ D'_ζ` implies `ζ ∈ D_w` and `|1-w̄z| ≤ 5/4|1-ζ̄z|`; the last integral is `π|z|^{-2}log(1/(1-|z|²))`).
* `h₁₁`: `ρ₁³ρ₂|1-a₁|^{-3} ≤ C(δ/Δ)|1-a₁|^{-2}`. If `ρ₂ ≤ ρ₁`: `ρ₁⁴|1-a₁|^{-3} ≤ C|1-a₁| ≤ C'|1-a₁|^{-2}`. If `ρ₁ ≤ ρ₂`: `ρ₁²ρ₂²|1-a₁|^{-3} ≤ 4|1-a₁|^{-1} ≤ 8|1-a₁|^{-2}`.
* `h₁₂`: `z₂ = λz₁`, `|λ| = 1`. `|1-λζ₁ζ̄₂| ≤ |1-ζ₁z̄₁| + |1-ζ₂z̄₂|` and `Δ(ζ) ≤ C|1-λζ₁ζ̄₂|`; as in the thesis,
  `ρ₁²ρ₂²|1-a₁|^{-3}|1-a₂|^{-3} ≤ C(δ/Δ)(|1-a₁|^{-2}+|1-a₂|^{-2})`.

## 5. The rest
* **3.1.** `⇒`: `|f| ≤ δ^{-n}e^{n}`, `α < 1/n`. `⇐`: `α log|f(z)| ≤ mean(α log|f|) ≤ log mean|f|^α` (Jensen); `ρ₁ρ₂ ≥ δ²` (the thesis uses `ρ₁ρ₂ ≃ δ`, which is false; the exponent becomes `4/α`).
* **3.3.** Limit of `log(|z₂-g|²+ε)` as in the thesis, or the Lelong–Poincaré formula on lines of `ZB` M11. `θ₁₂` has the sign `-` that the thesis omits.
* **Example.** `h₁₁`: `(1-|λ|²)|g'| ≤ 1-|g|²` (Schwarz–Pick). `h₁₂`: `ρ(λ)²ρ(g)²|g'|/(|1-λ̄z₁|³|1-ḡz₂|³) ≤ ρ(λ)ρ(g)³/(…) ≤ C|1-λ̄z₁|^{-2}`. `h₂₂`: `ρ(g)³|1-ḡz|^{-3}ρ(λ) ≤ 8`.
  *The function `g`* (section B of the review: Rudin–Shapiro with decreasing coefficients; lacunary series cannot work). `a_k = 1/(k+1)`, `P₀ = 0`, `B₀ = 1`,
  `P_{k+1} = P_k+a_kz^{2^k}B_k`, `B_{k+1} = z^{2^k}B_k-a_kP_k`; `|P_k|²+|B_k|² ≤ ∏(1+(j+1)^{-2}) ≤ 4` on `D`; `g = lim P_k`, `|g| ≤ 2`, use `g/3`; the coefficient of `g` at `N_k = 2^{k+1}-1` is
  `a_k`, so on `1-2^{-k-1} ≤ r < 1-2^{-k-2}` the integral of `|g'|` is `≥ πa_k/8`, and `∑a_k = ∞`.
* **3.5.** `Θ = i∂∂̄log|h|`; `u` of 3.4; `u - log|h|` is pluriharmonic a.e., `= Re G`; `f = he^G`; then `log|f| ≤ C log(e/δ)` a.e., and everywhere because both sides are continuous
  (`C ≥ 0`, as `Real.log 0 = 0`).

## Errata found (for NOTEBOOK)
Right-hand sides of the hypotheses of 3.2 (`log(1-|z|)` must be `log(e/(1-|z|))`); `≃` in 3.1; sign of `θ₁₂` in 3.3; `ε`, `ε²` mixed in the proof of 3.3;
`φ(z₁,g(z₂))` for `φ(z₁,g(z₁))`; in the example the kernels are those of `α = 0`, while 3.2 asks `α > 0`.
From the review: p. 90, `|w₁-ζ₁| ≃ |z₁-ζ₁|` for `ζ₁ ∉ D_{z₁}` is false; p. 92, the kernels `ε²/(|z₂-a|²+ε²)` need the square of the denominator, and the constant `π/2` is missing in 3.3; p. 93, the factor
`(1-|λ|²)/|1-λ̄z₁|²` is missing in the first integral; p. 87, `|f(z)|` for `f(z)`; p. 89, the exponent `α` in the condition on `θ₁₂` should be `α+1`.
