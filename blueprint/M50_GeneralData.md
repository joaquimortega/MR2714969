# M50. General weights, general currents, divisors with components, singular cohomology
This module removes five restrictions of the first version. Notation: `Δ = ∂²/∂z∂z̄` (`BOC.lap`), `m` = area, `D` the unit disc, `k_s` = `mollifierKernel s`,
`B(z,r)` a disc. "Now" = what was proved before; those theorems stay. Reviewed in `reviews/rv15_M50_plan.md` (findings F1-F11 applied here); part F in `reviews/rv17_final_general.md`, section "Part F". Sizes are estimates of new lines of Lean.

| Part | Result | Now | Aim | Size |
|---|---|---|---|---|
| A | Ch. 3, Prop. 4.4 | `ψ ∈ C²`, radius 1 in `ψ̃` | every subharmonic `ψ` with `Δψ ≥ δ`, every radius | 450 |
| B | Ch. 2, Lemma 2.5 | `Θ = i∂∂̄u`, `u ∈ C^∞(ℂ²)` | every closed real form with coefficients in `C^∞(D̄²)` | 1100 |
| C | Ch. 2, Thm 1.4 | `u ∈ C²` near `D̄²`, every `z` | `u ∈ L¹(D²)` plurisubharmonic, almost every `z` | 1400 |
| D | Ch. 0, Thm 1.3 | divisors as Cousin data | families `(X_i, m_i)` of irreducible hypersurfaces; every hypersurface and every Cousin datum gives one (D4) | 600 + 1200 |
| E | MR1405591: Thm 1', Lemmas 3, 4 | divisors only | the general currents of the paper | copy + 150 |
| F | Ch. 0, Thm 1.3 | `H²(Ω,ℤ) = 0` in Čech cohomology | `H²(Ω,ℤ) = 0` in singular cohomology | 600 |

E is the same mathematics as chapter 2: the text of Theorem 1' is that of Theorem 2.1', Lemma 4 is Lemma 2.6, Lemma 3 is Lemma 2.5. The first two are proved for general currents
(`Bounded.theorem2_1_prime`, `lemma2_6`). So E is a copy of `Chapter2/Bounded/` and of the library `ZeroSetsBidisk`, after B.

## A. Proposition 4.4 for subharmonic weights
**Statement.** `2 ≤ p < ∞`, `δ > 0`, `r > 0`. There is `C = C(p, δ, r)` such that, for `ψ : ℂ → [-∞, ∞)` subharmonic (`IsSubharmonicOn univ`), `ψ ≢ -∞`, with `δ∫χ ≤ ∫ψ Δχ` for the test functions
`χ ≥ 0`, and every measurable `f` with `I = ∫|f|^p e^{-pψ/2} < ∞`, there is a weak solution of `∂̄u = f` in `ℂ` with `∫|u|^p e^{-pS_r/2} ≤ C I`, `S_r(z) = sup_{B(z,r)} ψ`.
`S_r` is finite: `ψ` is bounded above on compact sets and is `-∞` only on a null set. The thesis has the radius `ε₀/2`, so "every `r`" contains it.

**Proof.**
A1. *Radius `ρ` for `C²` weights.* Apply `proposition4_4` to `ψ(ρz)`, `ρ f(ρz)`: `Δ[ψ(ρ·)] = ρ²(Δψ)(ρ·) ≥ ρ²δ`, and `sup_{B(z,1)} ψ(ρ·) = S_ρ(ρz)`. If `∂̄v = ρ f(ρ·)`, then `u = v(·/ρ)`
solves `∂̄u = f`. The factors `ρ²` of the area cancel; the constant is `ρ^p C(p, ρ²δ)`. Use `ρ = r/2`.
A2. *Local integrability* of `ψ` in `ℂ`: `locallyIntegrableOn_toReal` for `ψ(R·)` in the unit disc, all `R`.
A3. *Mollification.* `ψ_s = ψ * k_s`, `0 < s ≤ r/2`. Smooth; `Δψ_s(z) = ∫ψ(w)Δ_w k_s(z-w)dm(w) ≥ δ∫k_s = δ`; `ψ ≤ ψ_s` where `ψ ≠ -∞` (a.e., enough for A4), by the mean value inequality on circles, `k_s` being radial
(`lintegral_radial_defect_le`); `sup_{B(z,r/2)} ψ_s ≤ S_r(z)`, since `ψ_s(ζ)` is a mean of `ψ` over `B(ζ,s)`.
A4. Let `s_n → 0`, `ψ_n = ψ_{s_n}`. By A1 there is `u_n` with `∂̄u_n = f` and, by A3, `∫|u_n|^p e^{-pS_r/2} ≤ ∫|u_n|^p e^{-(p/2) sup_{B(z,r/2)}ψ_n} ≤ C∫|f|^p e^{-pψ_n/2} ≤ C I`.
A5. *Limit.* `u_n - u_0` is weakly holomorphic, so it is a.e. an entire function `h_n`. `S_r` is bounded above on `B(0,R)`, hence `∫_{B(0,R)}|h_n|^p` is bounded in `n`, and by the mean value property `h_n`
is locally bounded. Montel: a subsequence converges to `h`, locally uniformly. `u = u_0 + h` is a solution, `u_n → u` a.e. along it, and Fatou's lemma gives `∫|u|^p e^{-pS_r/2} ≤ C I`. ∎

## B. Lemma 2.5 for closed forms
**Statement.** `θ_jk ∈ C^∞(D̄²)`, that is, restrictions of functions of `C^∞(ℂ²)`. In `D̄²`: `θ_kj = conj θ_jk`, `∂_l θ_jk = ∂_j θ_lk` (closed; the condition with `∂̄` follows). Then there is
`v`, smooth up to the boundary of `D²` (`ContDiffOn` on `D̄²`), with `∂_j∂̄_k v = θ_jk` in `D²` and, on the torus, `v = ` the formula of `lemma2_5` (`slicePotential + torusTerm`; the printed one has a wrong sign), with `θ_jk` in the place of `∂_j∂̄_k u`.
**Reduction.** It is enough to find a real `u ∈ C^∞(ℂ²)` with `∂_j∂̄_k u = θ_jk` in `D̄²`, and to apply `lemma2_5` to `u`: its formula only uses `∂_j∂̄_k u` in `D̄²`.

B1. *Homotopy.* `a_k(z) = ∫₀¹ t Σ_j z_j θ_jk(tz) dt ∈ C^∞(ℂ²)`. In `D̄²` (star-shaped):
(i) `∂̄_l a_k = ∂̄_k a_l`, since `∂̄_l θ_jk = ∂̄_k θ_jl`; (ii) `∂_j a_k + conj(∂_k a_j) = θ_jk`: with `∂_jθ_lk = ∂_lθ_jk` the left side is `∫₀¹ (2tθ_jk(tz) + t² d/dt[θ_jk(tz)])dt = ∫₀¹ d/dt[t²θ_jk(tz)]dt`.
If `v ∈ C^∞(ℂ²)` has `∂̄_k v = a_k` in `D̄²`, then `u = 2 Re v` has `∂_j∂̄_k u = ∂_j a_k + conj(∂_k a_j) = θ_jk` there.
B2. *`∂̄v = a`.* Let `χ ∈ C_c^∞(ℂ)`, `χ = 1` near `D̄`, and `C` the Cauchy transform. `v₁(z) = C[χ a₁(·,z₂)](z₁)` is in `C^∞(ℂ²)` (convolution with a parameter) and `∂̄₁v₁ = a₁` for `|z₁| ≤ 1`.
`b = a₂ - ∂̄₂v₁` satisfies `∂̄₁b = ∂̄₁a₂ - ∂̄₂a₁ = 0` in `D̄²`. A second Cauchy transform cannot be applied to `b` directly: outside `|z₂| ≤ 1` it is not holomorphic in `z₁`.
B3. *Extension of `b`.* `b_n(z₂) = (2π)⁻¹∫₀^{2π} b(e^{it}, z₂)e^{-int}dt`, `n ≥ 0`, for all `z₂ ∈ ℂ`. In `D̄²`, `b = Σ b_n(z₂)z₁ⁿ`. Let `η ∈ C^∞(ℝ)`, `η = 1` on `(-∞,0]`, `0` on `[1,∞)`, and
`e_n(z₁) = z₁ⁿ η(n(|z₁|²-1))` for `n ≥ 1`, `e_0 = 1`. On its support `|z₁|ⁿ ≤ (1+1/n)^{n/2} ≤ e`, so each derivative of `e_n` of order `k` is at most `C_k n^{2k}`. The derivatives of `χb_n` of each order are
`O(n^{-N})` for all `N`, by parts in `t`. So `β = Σ χ(z₂)b_n(z₂)e_n(z₁) ∈ C^∞(ℂ²)`, `β = b` in `D̄²`, and `∂̄₁β = 0` for `|z₁| ≤ 1` and **every** `z₂`.
B is also needed in MR1405591: the files do not import `BerndtssonOrtegaCerda`; use `contDiffOn_convolution_right_with_param` (Mathlib) and `dbar_cauchyTransform` (AnalysisToolkit).
B4. `v₂(z) = C[χβ(z₁,·)](z₂)`: `∂̄₂v₂ = β = b` in `D̄²`, `∂̄₁v₂ = C[χ∂̄₁β(z₁,·)](z₂) = 0` for `|z₁| ≤ 1`. `v = v₁ + v₂`: `∂̄₁v = a₁`, `∂̄₂v = ∂̄₂v₁ + b = a₂` in `D̄²`. ∎

## C. Theorem 1.4 for plurisubharmonic functions of `L¹`
**Statement.** `Θ` a closed positive current of `D²`, `u ∈ L¹(D²)`, `i∂∂̄u = Θ`; `θ_jk = H_jk σ` (`IsDensity`), `κ₁` the slices of `θ₁₁`. For almost every `z ∈ D²` the integrals of `L[Θ](z)` converge
absolutely and `u(z) = Π[u](z) + L[Θ](z)`. `L[Θ]` is `anderssonSolution` with `H_jk dσ` for `θ_jk dm` and `κ₁(z₂)` for `θ₁₁(·,z₂)dm` in the term `M₁I₂`. The thesis uses the formula for `u ∈ PSH ∩ L^p ⊂ L¹`.
"Almost every" cannot be avoided: `u` is given a.e. and the slices exist for a.e. `z₂`.
C0. *Finiteness.* With `ω₁ = (1-|ζ₁|²)²`, `ω₂ = (1-|ζ₂|²)²`: `∫ω₁dθ₁₁ + ∫ω₂dθ₂₂ < ∞` (`ZB.theorem24`), and `(1-|ζ₁|²)(1-|ζ₂|²)|θ₁₂| ≤ (ω₁θ₁₁ + ω₂θ₂₂)/2`.
C1. *Kernels.* `φ ∈ C_c(D²)`, `K = supp φ`. For each term `k(ζ,z)` of `L`, `Kφ(ζ) = ∫k(ζ,z)φ(z)dm(z)` is continuous in `D²` and bounded by `C_K sup|φ|` times: `ω₁` or `ω₂` for the terms with `m` (for `z ∈ K`,
`πm = log(1-x) + x + |z|²(1-|ζ|²)²/|1-ζ̄z|²`, `x = (1-|ζ|²)(1-|z|²)/|1-ζ̄z|²`; near `ζ = z` the logarithm is integrable); `(1-|ζ₁|²)(1-|ζ₂|²)` for the terms with `ts`, `s̄t̄`, `tt̄`, because `|t| ≤ C_K(1-|ζ|²)`,
`|s| ≤ C_K(1-|ζ|²)/|z-ζ|`. The same bounds hold for `∫|k||φ|dm`. Continuity: the singular factor is a function of `z - ζ` in `L¹_loc`; translate. For `M₁I₂`: `Kφ(ζ) = ∫m(ζ₁,z₁)φ(z₁,ζ₂)dm(z₁)`.
C2. *Regularization* (that of Lemma 2.6): `u_n(z) = (u * bump_ε)(lz)`, `l = 1-2ε`, `ε = ε_n → 0`, smooth in `ℂ²`; in `D̄²`, `∂_j∂̄_k u_n(z) = l²∫bump_ε(t-lz)H_jk(t)dσ(t)`.
C3. *Transfer.* Let `g` be continuous in `D²` with `|g| ≤ Cω`, `ω` one of the weights of C1 or `1`, and `ν` a measure, `F` a function with `∫ω|F|dν < ∞`. Then
`∫_{D²}g(z)(∫bump_ε(t-lz)F(t)dν(t))dm(z) = ∫g_n F dν`, `g_n(t) = ∫_{D²}g(z)bump_ε(t-lz)dm(z)`. If `|t-lz| < ε`, then `1-|t_i| ≥ 1-l|z_i|-ε = ε + l(1-|z_i|) ≥ l(1-|z_i|)`: so `|g_n| ≤ C'ω`, and `g_n → g` in `D²` by continuity.
Dominated convergence: the integrals tend to `∫gF dν`.
C4. `theorem1_4` for `u_n`, multiplied by `φ` and integrated in `z`; Fubini: `∫u_nφ = ∫Π[u_n]φ + Σ ± ∫Kφ ∂_j∂̄_k u_n dm`. By C3 (with `F = u`, `ν = m`, for the first two; the kernel of `Π` is bounded for `z ∈ K`) and C0, C1
the limit is `∫uφ = ∫Π[u]φ + Σ ± ∫Kφ H_jk dσ`. Fubini again, with the bounds of `∫|k||φ|`: the integrals of `L[Θ](z)` converge for a.e. `z`, and the sum is `∫L[Θ]φ`; for `M₁I₂` Fubini is
`IsSlicing.lintegral_left`. So `∫(u - Π[u] - L[Θ])φ = 0` for all `φ ∈ C_c(D²)`. ∎
C5. *Plurisubharmonic functions* (needed: `ZB.isSolution_currentOf` assumes the positivity). `u : D² → [-∞,∞)` upper semicontinuous, subharmonic on each complex line, `u ≠ -∞` a.e., `u ∈ L¹(D²)`. For a test function
`φ ≥ 0`, a direction `v` and small `r`, `A_r g(z) = (2π)⁻¹∫g(z+re^{it}v)dt`. `A_r u ≥ u`, so `∫u(A_rφ - φ) = ∫φ(A_r u - u) ≥ 0` (Fubini, translation). Taylor: `A_rφ - φ = r²∂_v∂̄_vφ + O(r³)` uniformly, with supports in a fixed compact set. Divide by
`r²`, `r → 0`: `∫u ∂_v∂̄_vφ ≥ 0`, which is the hypothesis `hpos` of `ZB.currentOf` for `v = (1, c)` and its limits. Then C0-C4 apply. ∎

## D. Theorem 1.3 for divisors `(X_i, m_i)`
**Definitions** (those of the thesis; for regular points, an equivalent form). `z ∈ X` is regular if near `z` `X = {g = 0}`, `g` holomorphic, `dg(z) ≠ 0`; `R(X)` the regular points; `X` irreducible if `R(X)` is connected and not empty and `X` is its closure in `Ω`.
A divisor: a family of distinct irreducible hypersurfaces `X_i`, locally finite in `Ω`, and `m_i ≥ 1`.
**Statement.** `Ω` pseudoconvex, `H²(Ω,ℤ) = 0`. Every divisor `(X_i, m_i)` is principal: there is `F ∈ H(Ω)` with `{F = 0} = ⋃X_i`, and if `z ∈ X_i` is a regular point of `X_i` that is in no other `X_j`, with local equation `g`, `dg(z) ≠ 0`, then
`F = h g^{m_i}` near `z`, `h(z) ≠ 0`. Moreover (local form at every point) `F = h∏f_i^{m_i}` with `f_i` reduced equations. In convex sets there is no condition on `Ω`.
D1. For each `i` and `p ∈ Ω`, `exists_reduced_equation` gives an equation `f_{i,p}` of `X_i` in a neighbourhood of `p` that divides, at each point `q` of it, every germ vanishing on `X_i`. So two such equations differ by a unit where both are defined.
D2. `p` has a neighbourhood `U_p` that meets only finitely many `X_i`, on which their `f_{i,p}` are defined. `F_p = ∏f_{i,p}^{m_i}`. By D1 `(U_p, F_p)` is a Cousin datum (`F_p` is not zero on any open set: a finite product of functions with that property, holomorphic). If `X_i` meets `U_p` and not `U_q`, `f_{i,p}` has no zeros in `U_p ∩ U_q`: a unit there.
D3. `theorem1_3_divisor` gives `F` with `F = h_pF_p`, `h_p` without zeros. The zero set is clear. At the regular point `z`: near `z` the other factors are units, and `g = k f_{i,z}` by D1; `dg(z) = k(z) df_{i,z}(z) ≠ 0` gives `k(z) ≠ 0`. ∎
D4. *Every hypersurface and every Cousin datum has a divisor.* `X` a hypersurface of `Ω`. For a connected component `C` of `R(X)` let `Y = Ω ∩ closure C`. Then each `Y` is an irreducible hypersurface, the family is locally finite, and `⋃Y = X`.
Locally (`Reduced.lean`): coordinates `(x,w)`, `X = {P = 0}` over a ball `B`, `P` a Weierstrass polynomial of degree `d` in `w`, with simple roots where `δ(x) ≠ 0`, `δ ≢ 0` holomorphic (`exists_reduced_coeff`).
(a) `X' = X ∩ {δ ≠ 0}` consists of regular points (`∂_wP ≠ 0`) and is dense in `X`: if `P(x₀,a₀) = 0` and `x → x₀` with `δ(x) ≠ 0`, `min_i|a₀-a_i(x)|^d ≤ |P(x,a₀)| → 0`.
(b) `C' = C ∩ X'` is open and closed in `X'`; locally over `{δ ≠ 0}` `X'` is a union of `d` graphs, so the number of sheets of `C'` is locally constant, hence constant (`B ∖ {δ=0}` is connected), at most `d`.
(c) `Q(x,w) = ∏_{(x,a)∈C'}(w-a)` has holomorphic bounded coefficients on `B ∖ {δ=0}`: they extend to `B` (Riemann). `{Q = 0}` is closed and contains `C'`; by (a) for `Q`, each of its points is a limit of `C'`. So `{Q=0} = closure C` over `B`.
(d) Different components have disjoint `C'`, each with at least one sheet if it meets the neighbourhood: at most `d` of them. `⋃Y = X` by (a). (e) `C ⊆ R(Y) ⊆ closure C`: `R(Y)` is connected and dense in `Y`.
For a Cousin datum `(U_i,f_i)`: `X` its zero set. Near a regular point `z` of `X` with equation `g`, `f_i = h g^m`, `h(z) ≠ 0` (divide by `g` while the quotient vanishes on `X`, `D1`); `m` does not depend on `i`, `g`, and is locally constant on `R(X)`: constant `m_C ≥ 1` on `C`.
The local form at the singular points: `f_i` and `∏f_{Y,p}^{m_Y}` have a quotient holomorphic and without zeros outside the singular points of `X`, bounded with its inverse near `p` by Riemann extension along `{δ=0}` as in (c). ∎ This is a sketch; the complete proof, with two corrections, is `M51_Components.md`.

## E. MR1405591
The files `ZeroSetsBidisk/` and those of `Chapter2/Bounded/` for 2.5-2.7 and 2.1' are copied in the repository of MR1405591; the theorems there are `lemma3_current`, `lemma4_current`, `theorem1'_current`.

## F. The condition `H²(Ω, ℤ) = 0` with singular cohomology
**Definition** (`SingularH2Zero X`): every function `g` on the singular 2-simplices of `X` with values in `ℤ` and `dg = 0` is `dh`, `h` a function on the singular 1-simplices; `(dg)(σ) = Σ_i (-1)^i g(∂_iσ)`. It is the usual definition of `H²(X;ℤ) = 0`, written without categories: `singularH2Zero_iff_isZero_homology` proves that it is the vanishing of the cohomology in degree 2 of `Hom(C_•(X), ℤ)`, with the singular chains of Mathlib,
and `singularH2Zero_iff_isZero` that it agrees with the singular cohomology of Tau Ceti.
The faces: `∂_iσ` is opposite to the vertex `i`; so `∂_0σ` is the end of a 1-simplex and `∂_1σ` its origin, and `(de)(σ) = e(end) - e(origin)`. `∂_0, ∂_1, ∂_2` of `(a,x,y)` are `[x,y]`, `[a,y]`, `[a,x]`.
**Statement.** `Ω` a set in a normed space (if it is not open, `CechH2Zero` is empty), `H²_sing(Ω,ℤ) = 0`. Then `Ȟ²(Ω,ℤ) = 0` (`CechH2Zero`). So Theorem 1.3, also for divisors `(X_i, m_i)`, holds if the singular group `H²(Ω,ℤ)` is zero. Only this direction is needed; the converse is not stated.
**Proof.** Let `c_ijk` be a cocycle on the cover `(U_i)`. Refine it by balls `V_a ⊆ U_τ(a)`, `a ∈ Ω` the centre of `V_a`; write `c_abc` for `c_{τa τb τc}`. A simplex is *small* if its image is in some `V_a`.
F1. For `x ∈ V_a ∩ V_b` let `e_ab(x) = c_{x a b}(x)` (`x` is also an index, and `x ∈ V_x`). The cocycle relation at `(x,a,b,c)` is `c_abc = e_bc - e_ac + e_ab` in `V_a ∩ V_b ∩ V_c`.
F2. For each small `σ` choose an index `s(σ)` with `σ ⊆ V_{s(σ)}`. For a 1-simplex `σ ⊆ V_a` put `f_a(σ) = (de_{s(σ)a})(σ)`. As `c_abc` is continuous with integer values, it is constant on `σ`, so F1 gives `de_bc - de_ac + de_ab = 0` on the 1-simplices in `V_a ∩ V_b ∩ V_c`. With the indices
`s(σ), a, b`: `f_b(σ) - f_a(σ) = (de_ab)(σ)` if `σ ⊆ V_a ∩ V_b`.
F3. For a small 2-simplex `τ` let `g(τ) = (df_a)(τ)`, `a = s(τ)`. If also `τ ⊆ V_b`, `df_b(τ) - df_a(τ) = dde_ab(τ) = 0`: `g(τ) = (df_a)(τ)` for every `a` with `τ ⊆ V_a`. So `dg = 0` on the small 3-simplices (`ddf_a = 0`).
F4. *Small simplices.* There is `h` on the 1-simplices of `Ω` with `g = dh` on the small 2-simplices. Let `i : C^small → C` be the inclusion of the small singular chains and `r : C → C^small` the chain map with `ri = 1` (Tau Ceti: `smallSingularChainHomotopyEquiv`, `chainComplexMap_comp_smallSingularChainHomotopyEquiv_inv`).
`g` is a homomorphism `C_2^small → ℤ` with `g∂ = 0`; `g r_2 : C_2 → ℤ` is a cocycle, so `g r_2 = h∂`, `h : C_1 → ℤ`, by `H²_sing = 0`; on small simplices `g = g r_2 i_2 = h∂i_2 = h∂`. Coefficients: modules over `ULift ℤ`, in the universe of `Ω`; `TauCeti.cochainValuesEquiv` identifies `Hom(C_n, ℤ)` with the functions on the `n`-simplices,
for `C` and for `C^small`, and `cochainValuesEquiv_d` gives the coboundary.
F5. `φ_a = f_a - h` on the 1-simplices in `V_a`: `dφ_a = 0` on the 2-simplices in `V_a`. Let `k_a(x) = φ_a([a,x])`, `x ∈ V_a`, with `[a,x]` the affine 1-simplex. The affine 2-simplex `(a,x,y)` is in the convex set `V_a`, and gives `φ_a([x,y]) = k_a(y) - k_a(x)`.
F6. `b_ab = e_ab - k_b + k_a` on `V_a ∩ V_b`. For `x, y ∈ V_a ∩ V_b`, which is convex, `[x,y] ⊆ V_a ∩ V_b` and `e_ab(y) - e_ab(x) = f_b([x,y]) - f_a([x,y]) = φ_b([x,y]) - φ_a([x,y])`: so `b_ab(y) = b_ab(x)`. Thus `b_ab` is constant, and `b_bc - b_ac + b_ab = e_bc - e_ac + e_ab = c_abc`. ∎

## Searched
AnalysisToolkit (Cauchy transform, Montel, mollifiers), Mathlib (convolution with a parameter; no Whitney or Seeley extension: hence B3), Tau Ceti and PaperLib (no irreducible components of analytic sets; Tau Ceti has the small singular chains, the singular cohomology, and the Čech–singular double complex of an open cover for homology (`quasiIso_cechTotalAugmentation`), not the comparison of the groups `H²` in cohomology), MR1340337 and `Chapter3/Ohsawa` (mollified weights),
`ZeroSetsBidisk` and `Bounded/Lemma26*` (regularized currents, slices).

## Implementation notes (M50, part A)
* `Foundations/Dilation.lean`, `Chapter3/SubharmonicPlane.lean` (A2, A3), `Interpolation/Prop44Radius.lean` (A1), `Prop44General.lean` (A4, A5), `WeightDefs.lean` (`HasLapGE`).
* SIMPLIFICATION: no weak limits and no monotonicity in `s`. The solutions for the regularized weights differ from one of them by entire functions, and Montel's theorem gives a subsequence that converges a.e.

## Implementation notes (M50, part B)
- `lemma2_5_form` proved with the reviewed statement; files `Chapter2/Bounded/Form/*.lean`, no import
  of `BerndtssonOrtegaCerda`. SIMPLIFICATION: `u = 2 Re v` and then `lemma2_5` for `u`.
- B3: the bounds used are `O(n^k)` for `D^k e_n` (not `n^{2k}`); the decay of `D^i (χ b_n)` comes from
  integration by parts and bounds of iterated derivatives under the integral (`ParamIntegral`).
- `b = Σ b_n z₁ⁿ`: Cauchy power series on the open disc (`DiffContOnCl`), then continuity.
- `∂̄₁β = 0`: `β` is a convergent power series in `z₁` on `|z₁| < 1`, then continuity (no termwise
  differentiation of the series on the boundary).
- `lemma2_5` only gives `v = u + Re G`; `G` is smooth by Tau Ceti
  `DifferentiableOn.contDiffOn_of_finiteDimensional` (module `Analysis.Complex.CauchyIntegralPolydisc`).

## Implementation notes (M50, part D1-D3)
* `Chapter0/Components/ReducedEquation.lean` (D1) and `Components/Divisor.lean` (D2, D3).
* D1: a reduced equation stays reduced at nearby points and differs from any other one by a unit,
  also when it is locally zero. A regular equation is itself reduced (rv15, F4).
* D2: the reduced equations of the `X_i` which miss the chart are taken equal to `1`, so two local
  products are compared over the union of their index sets (rv15, F3).
* D3: `definesDivisor_of_local_form` gets the zeros and the orders from the local form; it only
  needs that the `X_i` are hypersurfaces, finitely many through each point, and `m_i >= 1`.
* SIMPLIFICATION: irreducibility, distinctness of the `X_i` are not used.

## Implementation notes (M50, part C)
* Proved: `theorem1_4_current`, `IsPlurisubharmonicOn.exists_isSolution`, `theorem1_4_psh`, with
  the reviewed text, in `Chapter2/Andersson/Current/`.
* C1: every kernel of `L` except the slice term, and every kernel of `Π`, is a product
  `a(ζ₁,z₁) b(ζ₂,z₂)`. So only one-variable facts are needed (weighted `L¹` bound and continuity of
  `ζ ↦ a(ζ,·)` in `L¹`, class `NiceKer`); `Π` is treated as three such terms of weight `1`.
* C3 uses one lemma for `u dm` and for `H_jk dσ`.
* C5: not the circle means of the plan. On each line of direction `(1,c)` the positivity comes from
  `Gauss.integral_mul_laplacian_nonneg`, after a partition of unity and affine maps to the unit
  disc; then Fubini over the lines. It uses `import all` of `Complements/GaussMeasure` to unfold
  `realExt`.

## Implementation notes (M50, part D4)
* Proved: `irreducibleComponents_spec`, `IsCousinDatum.exists_isDivisor`
  (`Chapter0/Components/Irreducible/`). Full proof: `M51_Components.md`.
* SIMPLIFICATION: the equation of a component is extended by Riemann's theorem in `(x, w)`; no
  coefficients, no number of sheets; "`B \ {δ=0}` is connected" is replaced by: a bounded locally
  constant function there is constant.
* CORRECTION: `{Q = 0} = closure C` also needs that `C` is relatively open in `X`; the local form
  needs that `Q_Y` divides the given reduced equation, and the bound of the quotient comes from the
  maximum principle in `w`.
* The lemmas on the square-free part, with `δ` holomorphic, are now in `Chapter0/SquarefreePart.lean`, used also by `Reduced.lean`.
* `Equivalence.lean`: two Cousin data are equivalent if and only if they have the same divisor. If they are equivalent, the zero sets agree, and the multiplicities agree at a regular point of each component (6 of `M51_Components.md`).
  Conversely, the local forms with the same reduced equations give the unit `f_i/g_j` near each point. Every divisor comes from the Cousin datum of D2 (`IsDivisor.exists_isCousinDatum`).

## Implementation notes (M50, part F)
* `Chapter0/Singular/`: `Defs` (the definition, only Mathlib), `Cochains` (F4 and the comparison with Tau Ceti), `Affine` (F5), `Cech` (F1-F3, F6 and Theorem 1.3).
* The first Lean proof was written by the referee of the plan (rv17), who checked it in this way; it was then split into modules. The final review of this part is by another referee (rv18).
* `singularH2Zero_of_contractibleSpace`, `singularH2Zero_of_convex`: the condition is not empty.
