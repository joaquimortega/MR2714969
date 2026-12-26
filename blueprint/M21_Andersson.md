# M21. Andersson's formula (chapter 2, Theorem 1.4)
Reviewed: `reviews/rv5_M21_M22.md` (its section A3 has the complete proofs of the one-variable identities).

Lean: `TesiOrtegaCerda/Chapter2/Andersson.lean`. The thesis quotes it from [And85]; here it is proved. One-variable kernels: those of M23 §1 with `n = 0` (weight `dm/π`).

## Statement
`u` of class `C²` near `D̄²` (complex values). `q = (1-ζ̄z)^{-1}`, `ρ = 1-|ζ|²`; scalar kernels, integrated `dm(ζ)`:
`e = 1/π`, `b = q²/π`, `s = (1/π)ρq/(z-ζ)`, `t = (1/π)ρ(q²-1)/ζ̄ = (1/π)ρz(q+q²)`, `m = (1/π)(log|(ζ-z)q|² + ρ|q|²(1-|ζz|²))`.
`T₁₂u = B₁B₂u + B̄₁B̄₂u - E₁E₂u` (orthogonal projection on the pluriharmonic functions of `L²(D²)`: rv5 A2; a separate statement). Then for `z ∈ D²`, with `θ_jk = ∂_j∂̄_ku`,
```
u = T₁₂u + E₁M₂θ₂₂ + M₁E₂θ₁₁ + (T₁S₂ + S̄₁T̄₂ - T₁T̄₂)θ₁₂ + M₁(θ₁₁(·,z₂)) - M₁B̄₂θ₁₁ + T̄₁S̄₂θ₂₁ .
```
Correspondence with (Mats-nucli): `Π⁰ = E`, `P = B`, `T_thesis = T̄` with this sign of `t`, and the printed `k` gives `-S`: **the only wrong sign in (32)–(33) is that of `k`**,
which needs `z-ζ` in the denominator. The kernel `m` agrees with the printed one
(`2Re q-1 = |q|²(1-|ζz|²)`, `ρ(1-|z|²)+|z|²ρ² = ρ(1-|ζz|²)`, `i dζ∧dζ̄ = 2dm`). Read as wedge products, no convention of signs repairs the formula. Also in the thesis: `L[∂∂̄u]` should be `L[i∂∂̄u]`, `Π[u]` has the constant
`1/π²` and not `1/π`, and (34) lacks its kernel and constant.

## Proof
One variable, `v` smooth near `D̄`: `S∂̄v = v-Bv` (Cauchy–Pompeiu for `ζ ↦ v(ζ)ρq`), `T∂v = Bv-Ev`, `T̄∂̄v = B̄v-Ev` (integration by parts, `t = 0` on `T`, `∂_ζt = e-b`),
`M∂∂̄v = v-Bv-B̄v+Ev =: Nv`. With `P = B-E`, `P' = B̄-E`, `I = E+P+P'+N`, the sum of the right side is, in the order written,
`EN + NE + P(P'+N) + (P+N)P' - PP' + N(P+N) + ...`; precisely `T₁S₂θ₁₂ = P₁(I-B)₂u`, `S̄₁T̄₂θ₁₂ = (I-B̄)₁P'₂u`, `T₁T̄₂θ₁₂ = P₁P'₂u`, `M₁θ₁₁-M₁B̄₂θ₁₁ = N₁(I-B̄)₂u`, `T̄₁S̄₂θ₂₁ = P'₁(I-B̄)₂u`,
and the total is `I - (B₁B₂+B̄₁B̄₂-E₁E₂)`. (Exact check of the algebra on 256 monomials; quadrature with the kernels for a random polynomial: error `10^{-13}`, rv5.) Fubini: all the kernels are integrable, uniformly in `z` on compact sets.
Search in `ZeroSetsBidisk/{Kernels,Potentials}` for the case `n = 1` of the one-variable identities.

For plurisubharmonic `u ∈ L¹(D²)` see `M50_GeneralData.md`, part C.
