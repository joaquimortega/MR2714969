# M41. Theorems 1.2 and 1.3 of chapter 0 in every domain of holomorphy

Lean: `TesiOrtegaCerda/Chapter0/` (namespace `Tesi.Cousin`): `Defs` (definitions), `DomainOfHolomorphy` (A), `CechH2` (B), `Contractible` (C), `Reduced`, `Hypersurface` (D),
`Theorem13` (the final statements). `E` is a complex normed space, of finite dimension where it is said, and `Ω ⊆ E`.
Used: PaperLib (`VENDORED.md`), Tau Ceti (Weierstrass preparation and division, Riemann extension), and `theorem1_1`, `theorem1_2_of_dbarSolvable` of module M00.

## Definitions
- **Domain of holomorphy** (Hörmander, Definition 2.5.1): `Ω` open, and there are no open sets `∅ ≠ U₁ ⊆ Ω ∩ U₂`, `U₂` connected, `U₂ ⊄ Ω`, such that every `f ∈ H(Ω)` agrees on `U₁` with some `g ∈ H(U₂)`.
- **Pseudoconvex**: `Ω` open with a continuous plurisubharmonic exhaustion `ψ : Ω → ℝ` (`ψ(z) ≤` the mean of `ψ` on every circle whose closed affine disc is in `Ω`; `{ψ ≤ c}` compact).
- **`Ȟ²(Ω,ℤ) = 0`** (`CechH2Zero`): for every open cover `(U_i)` and every cocycle of locally constant functions `c_{ijk} : U_i ∩ U_j ∩ U_k → ℤ`, `c_{jkl} - c_{ikl} + c_{ijl} - c_{ijk} = 0`, there are a
  refinement `V_a ⊆ U_{τ(a)}` and locally constant `b_{aa'}` with `c_{τ(a)τ(a')τ(a'')} = b_{a'a''} - b_{aa''} + b_{aa'}`. This says that the direct limit of the groups `H²(𝒰,ℤ)` is zero. For open sets of `ℂⁿ` it is the
  usual `H²(Ω,ℤ)` (a standard fact, not formalized; that `Ȟ²(Ω,ℤ) = 0` if the singular group is zero is proved in `M50_GeneralData.md`, part F).
- **Analytic set of pure dimension `n-1`** (Definition 1.1 of the thesis, with `X ⊂ Ω`): every `p ∈ Ω` has a neighbourhood `V ⊆ Ω` and `f ∈ H(V)`, not identically zero on any nonempty open subset of `V`, with `X ∩ V = {f = 0}`. The empty set is allowed. The condition on the open subsets is not written in the thesis; it is implied by "dimension `n-1`", and without it `X = Ω` would qualify.

The thesis speaks of a "domini" `Ω`. Here `Ω` need not be connected. If `Ω` is not open it has no open covers, and the statements on the Cousin problems and on `Ȟ²` are empty.

## A. `∂̄` in pseudoconvex domains; Theorem 1.2
1. PaperLib, for `Ω ⊆ ℂⁿ`: domain of holomorphy ⇒ holomorphically convex (Cartan-Thullen) ⇒ plurisubharmonically convex ⇒ smooth strictly plurisubharmonic exhaustion ⇒ every smooth closed family
   `(f_j)` is `(∂u/∂z̄_j)` with `u` smooth in `Ω` (Hörmander's `L²` theorem with a weight that grows fast enough, and interior regularity). Pseudoconvex ⇒ plurisubharmonically convex is immediate.
   The three notions of domain are invariant under linear isomorphisms, so in `E` a domain of holomorphy also has such an exhaustion; hence it is pseudoconvex.
2. *Transport.* Let `e : ℂⁿ ≃ E` be linear, and suppose that the system is solvable in `e⁻¹(Ω)`. For a closed `(0,1)`-form `η` in `Ω` take `f_j(w) = η(e w)(e e_j)`, solve, and put `u∘e⁻¹`. Both sides of
   `∂̄(u∘e⁻¹)(z)(v) = η(z)(v)` are antilinear in `v` and agree on the basis `e e_j`. The proof of `dbarSolvable_bidisc` is the case `n = 2`; it becomes a corollary.
3. So `DbarSolvable Ω` for `Ω` pseudoconvex or a domain of holomorphy, and `theorem1_2_of_dbarSolvable` (the argument of the thesis) gives Theorem 1.2.

## B. Cousin I and `Ȟ²(Ω,ℤ) = 0` imply Cousin II
Let `f_{ij} ∈ H*(U_i ∩ U_j)`, `f_{ij} f_{jk} = f_{ik}`.
1. *Balls.* For `x ∈ Ω` choose `σ(x)` with `x ∈ U_{σ(x)}` and a ball `B_x ∋ x`, centred at `x`, inside `U_{σ(x)}`. The intersections `B_x ∩ B_y` are convex, so `f_{σ(x)σ(y)} = exp(2πi h_{xy})` there, `h_{xy}` holomorphic
   (`COC.exists_log_of_convex`).
2. `c_{xyz} = h_{yz} - h_{xz} + h_{xy}` satisfies `exp(2πi c) = 1`: it is a continuous integer, and a cocycle.
3. Take `V_a ⊆ B_{τ(a)}` and `b` from the hypothesis. `h'_{aa'} = h_{τ(a)τ(a')} - b_{aa'}` is holomorphic in `V_a ∩ V_{a'}` (an integer-valued continuous function is locally constant) and `h'_{a'a''} - h'_{aa''} + h'_{aa'} = 0`.
   Hence `h'_{aa} = 0`, `h'_{aa'} = -h'_{a'a}`, and Cousin I gives `h'_{aa'} = g_a - g_{a'}`.
4. With `s = σ∘τ`, `e_a = exp(2πi g_a)`: `f_{s(a)s(a')} = e_a/e_{a'}` in `V_a ∩ V_{a'}`.
5. *Back to `(U_i)`.* `G_i = f_{i s(a)} e_a` in `U_i ∩ V_a` does not depend on `a`: `f_{i s(a')} e_{a'} = f_{i s(a)} f_{s(a)s(a')} e_{a'} = f_{i s(a)} e_a`. It is holomorphic without zeros, and `G_i/G_j = f_{ij}`.

## C. Contractible sets have `Ȟ²(Ω,ℤ) = 0`
Let `H : [0,1] × Ω → Ω` be continuous, `H(0,·) = x₀`, `H(1,·) = id`; `(U_i)`, `c` as in the definition. Write `c_{ijk}(p)` for the value at `p ∈ U_i ∩ U_j ∩ U_k`.
1. *Normalization.* From the cocycle identity for `(i,i,i,j)` and `(i,j,j,j)`: `c_{iij} = c_{iii}`, `c_{ijj} = c_{jjj}`. Let `n_{ij} = c_{jjj}`; then `n_{jk} - n_{ik} + n_{ij} = c_{jjj}`, so `c' = c - δn`, `c'_{ijk} = c_{ijk} - c_{jjj}`,
   is a cocycle with `c'_{iij} = 0 = c'_{ijj}`. It is enough to solve the problem for `c'`. From now on `c = c'`.
2. *Subdivision.* For `x ∈ Ω` there are `m_x ∈ ℕ`, an open `N_x ∋ x`, `N_x ⊆ Ω`, and indices `α_x(j)`, `0 ≤ j < 2^{m_x}`, with `H([j/2^{m_x}, (j+1)/2^{m_x}] × N_x) ⊆ U_{α_x(j)}` (Lebesgue number on `[0,1] × {x}` and the tube lemma). For `M ≥ m_x` put
   `α_x^M(j) = α_x(⌊j/2^{M-m_x}⌋)`, `0 ≤ j < 2^M`; the same inclusion holds at level `M`. Let `ε_x = α_x(2^{m_x}-1)`, `σ_x = α_x(0)`: they are `α_x^M(2^M-1)` and `α_x^M(0)`, and `N_x = H(1,N_x) ⊆ U_{ε_x}`.
3. *Prism operator.* For `z ∈ N_x ∩ N_y`, `M ≥ m_x, m_y`, `t_j = j/2^M`, `p_j = H(t_j,z)`, `α = α_x^M`, `β = α_y^M`:
   `b^M_{xy}(z) = ∑_{j=1}^{2^M-1} [c_{α(j-1),α(j),β(j)}(p_j) - c_{α(j-1),β(j-1),β(j)}(p_j)]`. All the indices are of sets that contain `p_j`. It is continuous in `z`.
4. *It does not depend on `M`.* At level `M+1` the terms with odd `j` have `α(j-1) = α(j)`, `β(j-1) = β(j)`, so they are `c_{iik} - c_{ikk} = 0`; those with `j = 2i` are the terms `i` of level `M`. Define `b_{xy} = b^M_{xy}` with `M = max(m_x,m_y)`.
5. *Algebra.* If `i,j,k,i',j',k'` are indices of sets that contain `p`, and `h(i,j) = c_{ii'j'} - c_{ijj'}`, then `h(j,k) - h(i,k) + h(i,j) = c_{i'j'k'} - c_{ijk}`: the difference of the two sides is
   `-(i,i',j',k') + (i,j,j',k') - (i,j,k,k')`, where `(a,b,c,d) = c_{bcd} - c_{acd} + c_{abd} - c_{abc} = 0`.
6. *Telescoping.* For `z ∈ N_x ∩ N_y ∩ N_w` and `M` large, `(δb)_{xyw}(z) = ∑_{j=1}^{2^M-1} [C_j(t_j) - C_{j-1}(t_j)]` with `C_j(t) = c_{α(j)β(j)γ(j)}(H(t,z))`, continuous with integer values on `[t_j,t_{j+1}]`, so constant there. The sum is
   `C_{2^M-1}(1) - C_0(0) = c_{ε_xε_yε_w}(z) - c_{σ_xσ_yσ_w}(x₀)`.
7. Fix `i₀` with `x₀ ∈ U_{i₀}` and `d_{xy} = c_{i₀σ_xσ_y}(x₀)`, a constant: `(δd)_{xyw} = c_{σ_xσ_yσ_w}(x₀)`. The refinement `(N_x)`, `τ(x) = ε_x`, with `b + d` solves the problem.

## D. An analytic set of pure dimension `n-1` is given by a Cousin datum
Let `E = E' × ℂ` be the coordinates of step 1. For a monic polynomial with coefficients `s_k(x)` write `S(x,w)`, or `S_x ∈ ℂ[w]`.
**Proposition (reduced equation).** `f` holomorphic near `p`, `f ≢ 0` near `p`. There are an open `U ∋ p`, arbitrarily small, and `P ∈ H(U)`, not zero on any nonempty open subset, with `{P = 0} = {f = 0}` in `U` and
(R) for every `q ∈ U` and `g` holomorphic near `q` with `g = 0` on `{P = 0}` near `q`, there is `h` holomorphic near `q` with `g = hP` near `q`.
1. *Coordinates.* If `f(p) ≠ 0`, take `P = 1` where `f ≠ 0`. If `f(p) = 0`, then `E ≠ 0`, because `f ≢ 0` near `p`, and there is a direction `v` with `f(p + wv) ≢ 0` near `w = 0`; a complement `E'` of `ℂv` gives a linear isomorphism `E' × ℂ ≃ E`, and we may assume `p = (x₀,0)`. By Weierstrass' preparation theorem `f = W·u` near `p`,
   `u(p) ≠ 0`, `W_x` monic of degree `d` with coefficients holomorphic in a ball `B ∋ x₀`. So the zeros of `f` and `W` are the same in `U = B × Δ`, contained in the given neighbourhood, where `f = W·u` and `u ≠ 0`; this is the `U` of the proposition.
2. *The ring.* Let `R` be the ring of holomorphic functions on the ball `B`: a domain, by the identity theorem, of characteristic zero. It is integrally closed: if `a, b ∈ R`, `b ≠ 0`, and `a/b` is integral over `R`, then where `b ≠ 0` the value
   `a/b` is a root of a monic polynomial with holomorphic coefficients, so it is locally bounded, and it extends to `B` by Riemann's theorem (`TauCeti.Analysis.Complex.RiemannExtension`).
3. *Square-free part.* Let `K` be the field of fractions of `R`. In `K[w]`, `W = D S` with `D = gcd(W,W')`, `D, S` monic, `S` separable, `W | S^d`, and `A S + C S' = 1`. A monic factor in `K[w]` of a monic polynomial of `R[w]` has its coefficients in `R`, because
   `R` is integrally closed. So `S ∈ R[w]` and `S | W | S^d` in `R[w]`; hence `W_x` and `S_x` have the same roots for **all** `x ∈ B`. Clearing denominators in Bézout's identity there is `δ ∈ R`, `δ ≠ 0`, such that `S_x` is separable if `δ(x) ≠ 0`; the set `{δ ≠ 0}` is open and dense in `B`. Put `P = S(x,w)`.
4. *Property (R).* The next relations hold in one product neighbourhood `B₁ × Δ₁` of `q`, where also `g = 0` on `{P = 0}`; at the end `B₁` is made smaller, so that the roots of `V_x` are in `Δ₁`. Let `q = (x₁,w₁)`, `e` the order of the zero of `S_{x₁}` at `w₁` (finite: `S_{x₁}` is monic). Division: `g = P h + r`, `r(x,w) = ∑_{k<e} r_k(x)(w-w₁)^k` near `q`. Preparation at `q`: `P = V·u'`, `u' ≠ 0`, `V_x` monic of degree `e` in
   `w - w₁` with coefficients that vanish at `x₁`. For `x` near `x₁` all the roots of `V_x` are near `w₁` (Cauchy's bound), in the neighbourhood where `P = Vu'` holds. If moreover `δ(x) ≠ 0`, they are simple (a double root of `V_x` would be a double root of `S_x`), so
   there are `e` of them, they are zeros of `P`, so of `g`, and of `r(x,·)`, a polynomial of degree `< e`: `r(x,·) = 0`. By density and continuity `r_k = 0` near `x₁`.
5. *Cousin datum.* For `p ∈ Ω` apply the proposition to the `f` of the definition of `X`, which is not identically zero near `p`: `(U_p, P_p)`, `X ∩ U_p = {P_p = 0}`. On `U_p ∩ U_{p'}`, near each `q`, `P_p = h P_{p'}` and `P_{p'} = h' P_p` by (R), so `hh' = 1` where `P_p ≠ 0`, a dense set, hence near `q`. The germ
   of `h` is unique, by density, so the local functions `h` define a holomorphic function without zeros in `U_p ∩ U_{p'}`.

## E. Final statements
- `theorem1_3_divisor`: `Ω` pseudoconvex, `Ȟ²(Ω,ℤ) = 0`: every divisor, given by a Cousin datum, is principal (A, B, Theorem 1.1).
- `theorem1_3`: the same `Ω`; every analytic set `X ⊂ Ω` of pure dimension `n-1` is `{F = 0}` with `F ∈ H(Ω)` (D and the previous one: `F ∼ P_p` in `U_p`).
- The remark after Theorem 1.3 (ball and polydisc): a convex open set is pseudoconvex (PaperLib: it is holomorphically convex) and contractible or empty, so C applies: `cechH2Zero_of_convex`, `theorem1_3_convex`.
- The thesis passes from `H²(Ω,ℤ) = 0` to Cousin II without proof ("Si sabem que …"); B is the standard argument.
- The review `reviews/rv13_M41.md` found no false or empty statement; its three gaps (dimension 0 in D, the empty set in E, `theorem1_3_convex` missing in the scaffold) are repaired above.

Divisors `(X_i, m_i)`: `M50_GeneralData.md`, part D, and `M51_Components.md`. Singular cohomology: `M50_GeneralData.md`, part F.
