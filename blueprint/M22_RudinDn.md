# M22. Divisors that agree near the torus (chapter 2, Proposition 2.2, in `Dⁿ`; Rudin's theorem in `Dⁿ`)

Reviewed: `reviews/rv5_M21_M22.md`. **Its section C is the binding proof** (it replaces §§1–3 below, which remain as a summary of the idea).

Lean: `TesiOrtegaCerda/Chapter2/Torus/{SlicePoles,Projection,Proposition22}.lean`. `corner r = {z : r < |z_j| < 1 for all j}`. Read first `CharpentierOrtegaCerda/{Laurent,Polydisc,OneVar}`.

## Statement
```lean
theorem proposition2_2 {n : ℕ} {H h : (Fin n → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) (hh : DifferentiableOn ℂ h (ball 0 1)) (hb : ∃ C, ∀ z ∈ ball 0 1, ‖h z‖ ≤ C)
  {r : ℝ} (hr : r < 1) {q} (hq : DifferentiableOn ℂ q (corner r)) (hq0 : ∀ z ∈ corner r, q z ≠ 0 ∧ H z = h z * q z) :
  ∃ f e, DifferentiableOn ℂ e (ball 0 1) ∧ (∀ z ∈ ball 0 1, e z ≠ 0 ∧ f z = H z * e z) ∧ ∃ C, ∀ z ∈ ball 0 1, ‖f z‖ ≤ C
theorem proposition2_2_nhds: the same with an arbitrary open neighbourhood of the torus Tⁿ instead of corner r
theorem rudin_polydisc (h = 1): and moreover ∃ c > 0, r' < 1, ∀ z ∈ corner r', c ≤ ‖f z‖
```
`X = div H`, `Y = div h`; "`X = Y` near `Tⁿ`" is the hypothesis on `q`. The thesis separates irreducible components and uses twice that divisors of `Dⁿ` are principal, and Rudin's theorem as a
quotation. The following proof needs no components and proves Rudin's theorem; that `X = div H` with a global `H` is Theorem 1.3 of chapter 0 in `Dⁿ` (`Cousin.theorem1_3_divisor`, `isPseudoconvex_of_convex`, `cechH2Zero_of_convex`).

## 1. The number of zeros and poles of the slices is bounded
Fix `j`, say `j = 1`, `z = (z₁,z')`, `z' ∈ C' = corner r ⊆ ℂ^{n-1}`, `r > 0`, `r < s < 1`. If `h(·,z') ≢ 0`, then `q(·,z') = H/h` is meromorphic in `D`, holomorphic without zeros on `r < |z₁| < 1`.
Let `N₋(z')` be the number of its poles. Laurent coefficients `c_k(z') = (1/2πi)∫_{|ζ|=s}q(ζ,z')ζ^{k-1}dζ`, `k ≥ 1`, are holomorphic in `C'`. **Kronecker**: the principal part
`∑_{k≥1}c_kζ^{-k}` is a rational function with at most `N` poles iff all the minors of order `N+1` of the Hankel matrix `(c_{i+j+1})` are `0` (`N₋ ≤ N` ⇒ all minors of order
`N+1` vanish, by the linear recurrence; and conversely all of them vanish ⇒ `N₋ ≤ N`, because `ℓ` poles give a Hankel matrix of rank `ℓ`).
`C'* = {z' ∈ C' : h(·,z') ≢ 0}` is open and nonempty, `= ⋃_N(C'* ∩ Z_N)`, `Z_N` = the set where all the minors of order `N+1` vanish, closed in `C'*`: by Baire one of them has interior, and by the identity theorem in the connected set `C'`
(product of annuli) the minors vanish in all of `C'`. So `N₋ ≤ N` on `C'*`, and `C'*` is dense in `C'`. The same for `1/q`: the number of zeros is `≤ N`.
## 2. Projections
The winding number `m_j` of `q` in `z_j` is constant on the corner; `q = z^m e^g`, `g` holomorphic in `corner r` (a product of annuli). `Q_j` = projection of the Laurent series on `k_j < 0`:
`Q_jg(z) = -(1/2πi)∫_{|ζ|=s}g(…,ζ,…)/(ζ-z_j)dζ`, `|z_j| > s`; any `s ∈ (r,|z_j|)` gives the same.
* `Q₁g` is bounded on `{|z₁| > s, z' ∈ C'}`: for `z' ∈ C'*`, let `a_i`, `b_i` be the zeros and poles of `q(·,z')` in `|·| ≤ r`; then `q(z₁,z')z₁^{-m₁} = [∏(1-a_i/z₁)/∏(1-b_i/z₁)]·(holomorphic without zeros in D)`,
  so `Q₁g = ∑log(1-a_i/z₁) - ∑log(1-b_i/z₁)`, `|Q₁g| ≤ 2N log(1/(1-r/s))`; by density and continuity for all `z'`.
* If `F` is bounded on `{|z_k| > s} ∩ corner r`, `Q_kF` is bounded on `|z_k| > s'`, for `s' > s` (integrate over `|ζ| = (s+s')/2`), and the other variables are not touched. So all the
  `Q_S = ∏_{j∈S}Q_j`, `S ≠ ∅`, are bounded on `corner r'` for some `r' < 1`.
## 3. End
`g₊ = ∏_j(1-Q_j)g` has only exponents `≥ 0`, so it extends to a holomorphic function in `Dⁿ`; `g-g₊ = ∑_{S≠∅}±Q_Sg` is bounded on `corner r'`. Let `e = e^{-g₊}`, `f = He`. On `corner r'`,
`|f| = |h||z^m||e^{g-g₊}| ≤ C|h|`; it is bounded there, and in `Dⁿ` by the maximum principle in each variable. If `h = 1`, also `|f| ≥ c > 0` on `corner r'`. ∎
`n = 0, 1` are allowed: for `n = 1` the space of `z'` is a point.

## Theorem 2.3 (bidisc, equality only near `Δ_r = {r < |z₁| = |z₂| < 1}`): proved in `M00_Cousin.md`, section F
MR1405591 has `theorem3_core` (vendored), where the splitting of the divisors is a hypothesis. A complete proof needs: `H/h = A/B` with `A`, `B` holomorphic in `D²` without common factors (then `A ≠ 0` on `Δ_r`, and
`f = h·a`, `a` bounded with `div a = div A` by Theorem 2.1). Plan: local quotients by Weierstrass; the second Cousin problem in `D²` from a potential of the current of `A` (`ZB.theorem24` on smaller bidiscs).
Reviewed (rv5 D): the plan is sound. `h ≢ 0` is a necessary hypothesis and `f ≢ 0` belongs to the conclusion. Route: local factorization in `𝒪[z₁]` (unique factorization domain), definition of
"without common factors" = the common zeros are isolated, and Cousin II in the bidisc from chapter 0, Theorem 1.3. The version with equality only on `Δ_r` follows by Hurwitz.

## Differences with the thesis (for NOTEBOOK)
SIMPLIFICATION: no components, no quotation of Rudin's theorem. In the thesis `X''` and `Y''` are associated with functions of `Dⁿ` without comment.
