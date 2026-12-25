# M00. Chapter 0 (Cousin problems, Lelong-Poincaré) and Theorem 2.3 of chapter 2

Lean: `TesiOrtegaCerda/Chapter0/{Defs,Principal,CousinOne,Splitting,CousinTwo,Currents}.lean` (namespace `Tesi.Cousin`);
`TesiOrtegaCerda/Chapter2/Alexander/` (namespace `Tesi.Alexander`).
Used: `ZB.exists_sameZeros_of_isSolution`, `ZB.ClosedPositiveCurrent.exists_density`, `COC.theorem1`, `COC.Theorem1.rudinRadius`,
`TauCeti.exists_differentiableOn_sub_eq_of_cocycle` (Cousin I in open sets of `ℂ`, values in a Banach space).
In `ℂ × ℂ` the norm is the maximum: `ball 0 r` is a polydisc.

## A. Theorem 1.1: Cousin II ⇒ every divisor is principal
A Cousin datum is a cover `U i` of `Ω` with `f i` holomorphic in `U i`, not zero in any open subset, and `f i = g f j` on `U i ∩ U j` with `g` holomorphic without zeros.
Choose `g i j`. On `U i ∩ U j ∩ U k` the relation `g i j · g j k · g k i = 1` holds where `f i ≠ 0`, a dense set, so everywhere by continuity; likewise
`g i j · g j i = 1`. Cousin II gives `G i` with `g i j = G i / G j`; `F = f i / G i` is well defined, holomorphic, and `F ∼ f i` on `U i`.

## B. Theorem 1.2: Cousin I
1. `Ω ⊆ ℂ` open: the theorem of Tau Ceti.
2. The proof of the thesis, for `Ω` in a finite-dimensional space where `∂̄u = ω` is solvable for every smooth closed `(0,1)`-form (`DbarSolvable Ω`): partition of unity
   `ρ_k`, `g_i = ∑_k ρ_k f_{ik}` (sign: in the thesis `g_i = ∑ρ_k f_{ki}` gives `g_i - g_j = -f_{ij}`), `ω = ∂̄g_i`, `∂̄u = ω`, `g_i - u`.
   That domains of holomorphy have this property (Oka, Hörmander) is proved in [`M41_CousinGeneral.md`](M41_CousinGeneral.md), as well as the general Theorem 1.3.
3. The bidisc, unconditionally: section C.

## C. Cousin I and II in the bidisc, without `∂̄` and without cohomology
The thesis quotes Theorem 1.3 (`H²(Ω,ℤ) = 0`); it uses it in the bidisc and, in Proposition 2.2 of chapter 2, in `Dⁿ`. Proof with Cousin's original method. We write the multiplicative case;
the additive one is the same, with differences and without logarithms.
For `K ⊆ D²` compact, **`Solved K`**: there are `N` open, `K ⊆ N ⊆ D²`, and `g i` holomorphic without zeros on `U i ∩ N` with `f i j = g i / g j` on `U i ∩ U j ∩ N`.
1. *Local.* If `K ⊆ U k`, then `Solved K`: `N = U k`, `g i = f i k`.
2. *Splitting.* Let `D₁, D₂ ⊆ ℂ` be open, `W` open, `W'` with compact closure in `W`, `h` holomorphic in `(D₁ ∩ D₂) × W`. Then `h = h₁ - h₂` on `(D₁ ∩ D₂) × W'`,
   `h_j` holomorphic in `D_j × W'`. Proof: `ζ ↦ h(ζ,·)|_{W'}` is continuous with values in the bounded continuous functions on `W'` (uniform continuity on compact
   sets), satisfies Cauchy's formula, so it is holomorphic; it takes values in the closed subspace `E` of functions that are holomorphic on `W'`. Apply the theorem of Tau Ceti
   to the cover `{D₁, D₂}` with values in `E`. The functions obtained are holomorphic in each variable and continuous, so holomorphic (Osgood, in `CharpentierOrtegaCerda/Osgood`).
3. *Merging.* Let `A, B ⊆ D` be compact and convex, `a ∈ ℝ`, `A₁ = A ∩ {Re ≤ a}`, `A₂ = A ∩ {Re ≥ a}`. If `Solved (A₁ × B)` and `Solved (A₂ × B)`, then
   `Solved (A × B)`. Proof: for a small `δ`, `D_j` = the `δ`-neighbourhood of `A_j` (convex) and `W` = that of `B` satisfy `D_j × W ⊆ N_j`. On the convex set
   `(D₁ ∩ D₂) × W`, `u = g_i¹/g_i²` does not depend on `i` and has no zeros: `u = e^h`. Split `h` with `W'` = the `δ/2`-neighbourhood of `B`, and take
   `g_i = g_i¹ e^{-h₁}` on `D₁ × W'`, `g_i² e^{-h₂}` on `D₂ × W'`, `N = (D₁ ∪ D₂) × W'`. The same with `Im`, and with the second variable (by the symmetry `(z,w) ↦ (w,z)`).
4. *Compact products.* `Solved (A × B)` for all `A, B ⊆ D` compact convex. If not, cut `A` and `B` by `Re` and `Im` through the centre of a square that contains them: one of the 16
   pieces is not solved, and it is contained in squares of half the side. The nested pieces have a common point `p ∈ U k`, and a piece of small diameter is
   contained in `U k`: contradiction with 1.
5. *Exhaustion.* `r_n = 1 - 1/(n+2)`, `P_n = ball 0 r_n`, solutions `gⁿ` on neighbourhoods of the closed polydiscs. On `P_n`, `g^{n+1}_i/gⁿ_i = e^{h_n}`, `h_n` independent of `i`.
   Let `q_n` be a polynomial (Taylor) with `|h_n - q_n| ≤ 2^{-n}` on `P_{n-1}`. `G^n = gⁿ e^{-(q_0+…+q_{n-1})}` satisfies `G^{n+1}/G^n = e^{h_n-q_n}` on `P_n`, so
   `G^n_i` converges uniformly on `P_{m-1} ∩ U_i`, `m ≤ n`, up to the factor `G^m_i`, to a function `G^m_i exp(∑_{n≥m}(h_n-q_n))`, holomorphic without zeros, and `f i j = G_i/G_j`.

## D. Theorems 3.1 and 3.2 in the bidisc
3.1: `ZB.ClosedPositiveCurrent.exists_density`; the inequality `|(t_{12},ψ)|² ≤ (t_{11},ψ)(t_{22},ψ)`, `ψ ≥ 0`, is Cauchy-Schwarz for the positive form
`ξ ↦ ∑ξ_j ξ̄_k Θ.coeff j k ψ` on `ℂ²`. 3.2: with `h` from A and C, `ZB.exists_sameZeros_of_isSolution`. The equality is a.e., because `u` is a locally integrable function.

## E. Factorization without common factors
**Proposition.** `F, h` holomorphic in `D²`, `≢ 0`. There are `A, B` holomorphic in `D²`, `≢ 0`, with `F B = h A`, whose common zeros are isolated.
1. *Local.* At `p`, after a linear change of variables `F(p₁,·) ≢ 0`, `h(p₁,·) ≢ 0` near `p₂`. By Weierstrass `F = u P`, `h = v Q` in a small bidisc, `P, Q` monic polynomials in `z₂`, with
   coefficients holomorphic near `p₁` (symmetric functions of the zeros, by integrals of `z₂^k ∂₂F/F`), `u, v` without zeros. Let `R` be the ring of germs at `p₁` of
   holomorphic functions of one variable: every germ `≠ 0` is a power of `z - p₁` times a unit, so `R` is a discrete valuation ring, and `R[X]` is a unique factorization domain. Let `G = gcd(P,Q)`,
   `P = G A`, `Q = G B`, `A, B` monic up to units. They are coprime in `Frac(R)[X]` (Gauss), so `U A + V B = ρ(z₁) ≠ 0` in `R`. Then the common zeros of `A, B` have `z₁ = p₁` in a smaller
   bidisc, and there are finitely many. Local functions `A_p = u A`, `B_p = v B`.
2. *Compatibility.* Two pairs `(A,B)`, `(A',B')` with isolated common zeros on the same open set satisfy `A B' = A' B`. The function `A/A' = B/B'` is holomorphic without zeros outside a set of isolated points; by Hartogs
   it extends to them, and so does its inverse. So the `A_p` form a Cousin datum.
3. *Global.* `A` from A and C, `A = c_p A_p` with units `c_p`; `B := c_p B_p` is well defined because `B = h A / F` where `F ≠ 0`.
*Hartogs at an isolated point:* `g` holomorphic in `B(p,r) \ {p}` extends: `(1/2πi)∮_{|ζ-p₂|=r/2} g(z₁,ζ)/(ζ-z₂) dζ` is holomorphic for `|z₂-p₂| < r/2` and agrees with `g` for `z₁ ≠ p₁`.
*Consequence:* the zeros of a holomorphic function `A` of two variables are not isolated (otherwise `1/A` would extend).

## F. Theorem 2.3
`h ≢ 0` bounded, and each point of `Δ_r = {r < |z₁| = |z₂| < 1}` has a neighbourhood where `F` and `h` have the same divisor. By connectedness `F ≢ 0`. Take `A, B` from E. At `p ∈ Δ_r`,
`F = g h` with `g(p) ≠ 0`, so `g B = A` near `p`: if `A(p) = 0`, all the zeros of `A` near `p` are common zeros, and they are not isolated: contradiction with E. So `A ≠ 0` on `Δ_r`, and `COC.theorem1`
with the radii `Theorem1.rudinRadius r` gives a bounded `a = c A`, `c` without zeros. `f = h a = c h A = c F B` is bounded, `≢ 0`, and `F` divides it.
**Difference with the thesis.** The thesis writes `X = X' + X''`, where `X'` contains the components that meet `Δ_r`. By the hypothesis such a component is also a component of
`Y`: its intersection with `Δ_r` is a curve, not a point, because `log|z₁/z₂|` is harmonic on it, and a curve determines the component. This is correct for `r ≥ 0`. Here the irreducible
components, which Mathlib does not have, are replaced by the factorization of E. The only correction to the thesis is that `h ≢ 0` is necessary.

## G. Changes after the review rv8 (binding for the implementation)
Section 4 of `reviews/rv8_M00.md` (S1 to S11) replaces the longer arguments above: Cousin I in the bidisc from `dbarSolvable_bidisc`; C2 with `∂̄` near compact products; C5 with Cousin I for the
exhaustion; E1 over the field of meromorphic germs; E3 with Cousin II directly. The first item of Theorem 3.2 is now the local definition of the thesis, `Θ = i∂∂̄ log|f_i|` in `U_i`
(`IsDivisorCurrent`): existence with `ZB.logCurrent h`, `h` from Theorem 1.3, because `log|h| = log|f_i| + log|g_i|` in `U_i` with a unit `g_i`, whose logarithm is pluriharmonic; uniqueness with a partition of unity.
