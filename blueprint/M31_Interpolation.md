# M31. Chapter 3, sections 2 to 5: interpolation and sampling
**The corrections and details of `reviews/rv9_M31_M19.md`, sections 1, 2 and 4, are binding and prevail over the proofs below.**
Files `TesiOrtegaCerda/Chapter3/Interpolation/`. Numbers are those of the PDF. `Δ = ∂²/∂z∂z̄` (a quarter of the usual Laplacian), `m` = area.
Vendored results used: `BOC` (MR1340337, the paper of sections 2-5, `C²` weights), `BD` (MR1655834), `FRS.Disc` (MR2439653).

## Definitions
* `IsBoundedWeight φ g`: `φ : ℂ → ℝ` continuous, `g` measurable, `0 ≤ g ≤ M`, `∫ φ Δχ = ∫ g χ` for all test functions `χ`. This is "φ subharmonic with
  `Δφ` uniformly bounded" (CLARIFICATION: a subharmonic function with bounded Laplacian has a continuous representative and is equal to it everywhere).
* `F^p_φ`: entire `f` with `∫ |f|^p e^{-φ} < ∞`; data `∑ |c|^p e^{-φ}`; interpolating, sampling as in the thesis; `p = 2` in sections 2-3.
* `IsThin g Γ`, `IsDenseFor g Γ`: Definition of section 2 with `Δφ = g`, **for almost every** `z` (CLARIFICATION: `Δφ` is defined a.e.).
  `IsThinAvg`, `IsDenseAvg`: the conditions of Theorem 2.4, for every `z`.
* `D⁺, D⁻` in the plane (limsup, liminf for `r → ∞` of the sup, inf in `z` of `n(Γ ∩ D(z,r))/(π r²)`), and in the disc
  (`r → 1`, of `∑_{1/2<ρ(z,a)<r} log(1/ρ(z,a)²) / log(1/(1-r))`; the automorphisms are `φ_z` up to a rotation, which does not change `|φ(a)|`).

## Statements
* **2.1, 2.2** (Seip-Wallstén), `φ = α|z|²`, `α > 0`. From `BD.theorem2`, `BD.theorem1` with `p = 2` and the weight `φ/2`, whose Laplacian is `(α/2) m`:
  `n/((α/2)πr²) < 2/π` iff `n/(πr²) < α/π`. The constants factor out of limsup and liminf.
* **2.3, 2.4** for `IsBoundedWeight φ g`.
* **4.3** for `1 ≤ p < ∞` (the thesis says `p ≥ 2`; CORRECTION: "`F²_φ`" in the statement is `F^p_φ`), thin with respect to `(2/p) g`; also the averaged form.
* **4.1** for `IsBoundedWeight`, with the hypothesis of 2.4a.
* **3.1** (Seip) and its form for `B^p_α`: for `1 ≤ p < ∞`, `α > -1`, `Γ ⊂ 𝔻`: interpolating iff separated and `D⁺_{log 1/|a|} < (α+1)/p`.
* **3.2** (Seip), both directions.
* **4.4** for `ψ ∈ C²`, `Δψ ≥ δ > 0`, `2 ≤ p < ∞`: a constant `C(δ,p)` such that each measurable `f` with `∫|f|^p e^{-pψ/2} < ∞` has a weak solution of
  `∂̄u = f` with `∫|u|^p e^{-pψ̃/2} ≤ C ∫|f|^p e^{-pψ/2}`, `ψ̃(z) = sup_{|ζ-z|<1} ψ`. CORRECTION: the signs of the exponents are missing in the thesis. CLARIFICATION: the thesis takes the supremum over an unspecified
  radius `ε₀/2`, and `ψ` subharmonic with `Δψ > δ`; here the radius is 1 and `ψ ∈ C²`.
* 3.3, 3.4, 3.5, 4.2 (`n = 1`), 4.5 are restated from `BOC` in the module of restatements. 4.6 is only quoted, not used: not proved.

## Proofs
**A. Smoothing.** Let `IsBoundedWeight φ g`, `η_s = mollifierKernel s` (library), `φ_s = φ * η_s`, `0 < s`.
A1. `φ_s ∈ C^∞`, and `Δφ_s = g * η_s` pointwise: `Δφ_s(z) = ∫ φ(w) Δ_w[η_s(z-w)] dw = ∫ g(w) η_s(z-w) dw`. So `0 ≤ Δφ_s ≤ M`: `BOC.GoodWeight φ_s`.
A2. `0 ≤ φ_s - φ ≤ 4CM s²` everywhere, where `∫|P_s| ≤ C s²`, `P_s = mollifierPotential s`. For `t > 0`, `φ_t` is smooth, and `integral_mollifierPotential_mul_laplacian` applied to
`φ_t` times a cut-off gives `(φ_t * η_s)(z) - φ_t(z) = ∫ P_s(w-z) 4Δφ_t(w) dw ∈ [0, 4M∫P_s]`. Let `t → 0`: `φ_t → φ` uniformly on compact sets.
A3. *Bounded change of the weight*: if `|φ' - φ| ≤ C`, the two spaces, sequence spaces, and the notions of interpolating, sampling and BF-interpolating are the same.
A4. *Thin passes to `φ_s`.* If `n(z,r)/r² < g(z) - δ` for a.e. `z`, convolve with `η_s`, `s < r`: `n(z, r-s) ≤ n(w, r)` when `|z-w| < s`, so
`n(z,r-s)/r² ≤ Δφ_s(z) - δ`, for every `z`. Then `n(z,r-s)/(r-s)² ≤ (r/(r-s))² (Δφ_s(z) - δ) ≤ Δφ_s(z) - δ + ((r/(r-s))² - 1) M`, and the last term is `< δ/2` for
small `s`. Hence `BOC.IsThin φ_s Γ`.
A5. *Dense*: the same with `n(z, r+s) ≥ n(w, r)`: `n(z,r+s)/(r+s)² ≥ (r/(r+s))² (Δφ_s(z)+δ) ≥ Δφ_s(z) + δ - (1-(r/(r+s))²)(M+δ)`.
(If some disc of radius `r+s` contains infinitely many points the condition holds there; with `Γ` separated this does not occur.)
A6. *Averages*: `avg_r(Δφ_s) = (avg_r g) * η_s`; apply A4, A5 to the function `avg_r g` in the place of `g`; the radius of the average must be that of the count: replace
`avg_r` by `avg_{r∓s}` with `|avg_r g - avg_{r∓s} g| ≤ 2M(1 - ((r-s)/r)²)`, resp. with `r+s`.
2.3, 2.4, 4.1 follow from `BOC.theorem1a, 1b, 2a, 2b, 5` for `φ_s` and A3.

**B. Theorem 4.3.** First the averaged form. By A, `φ ∈ C²` with `GoodWeight`, `n(z,r)/r² < (2/p) a(z) - δ`, `a = avg_r Δφ`. Let `φ' = phiAvg φ r`:
`Δφ' = a ≥ pδ/2`, `|φ' - φ|` bounded (`abs_phiAvg_sub_le`). `φ'/p` is a `BD.IsBoundedLapWeight` with `μ = (a/p) m`. Density: integrate the inequality for `z ∈ D(ζ,R)`:
`π n(ζ, R-r) ≤ ∫_{D(ζ,R)} n(z,r) r^{-2} dm(z) ≤ 2 μ(D(ζ,R)) - δπR²`. With `μ(D(ζ,R)) ≤ μ(D(ζ,R-r)) + (M/p)π(2Rr)` this gives for large `R`, uniformly in `ζ`,
`n(ζ,R')/μ(D(ζ,R')) ≤ 2/π - c`, `R' = R - r`, `c > 0`, since `μ(D) ≤ (M/p)πR²`. So `upperDensity < 2/π`, and `BD.theorem2_sufficiency` applies for the exponent `p`
(`∫|f|^p e^{-φ'} = ∫ (|f| e^{-φ'/p})^p`). The pointwise form is the same density computation with `ψ = φ/p`, `a = g`, without smoothing.

**C. Theorem 3.1 and `B^p_α`.** Weight `φ_0 = ((α+1)/p) log 1/(1-|z|²)`: `∫|f|^p (1-|z|²)^α dm = ∫ (|f|e^{-φ_0})^p dm/(1-|z|²)`, data `(1-|a|²)^{α+2}`
`= e^{-pφ_0(a)}(1-|a|²)`: exactly `FRS.Disc.IsInterpWith p φ_0`. The usual Laplacian of `φ_0` is `4((α+1)/p)(1-|z|²)^{-2}`. By `disc_interpWith_iff` (a separated set):
interpolating with some constant iff `FRS.upperDensity < 1`.
C1. With `t = tanh(R/2)` the FRS quotient at `z` is `∑_{ρ(z,a)<t, d(z,a) > 1/2} log(t/ρ(z,a))` over `((α+1)/p) log 1/(1-t²)`:
`(1/2π)∫_{|w|<t} log(t/|w|) 4κ(1-|w|²)^{-2}dm = κ log(1/(1-t²))`, by radial integration.
C2. For a `δ`-separated `Γ`, uniformly in `z`, the numerator differs from `∑_{1/2<ρ<t} log(1/ρ)` by a bounded quantity: `log(1/t)·n(z,t) ≤ C(1-t)/(1-t)` (Lemma 6.5),
and the points with `ρ ≤ 1/2` or `d ≤ 1/2` are boundedly many. And `log 1/(1-t²) - log 1/(1-t)` is bounded. So the density of the thesis is `κ` times that of FRS.
C3. Necessity is already Theorem 6.1 (`Tesi.Bergman.theorem6_1`), which also gives the separation; only the sufficiency needs C1, C2.
C4. Interpolating is the same with or without constant: the sufficiency gives a constant, and forgets it. 3.1 is `p = 2`, exponent `α - 1`, and `log 1/ρ² = 2 log 1/ρ`.

**D. Theorem 3.2, sufficiency.** `D⁻(Γ') > α` gives (as in C, thesis p. 101) for one `r` close to 1 the condition `(ν ⋆ ξ_r)(z) > α + δ`; `Δ̃φ = α`. So `BOC.theorem3b`
applies to `Γ'`: the lower inequality for `Γ'`, hence for `Γ ⊇ Γ'`; the upper one holds for each of the finitely many separated pieces.

**E. Theorem 3.2, necessity** (quoted in the thesis from Seip; this proof reduces it to the uniform norm). `Γ` sampling for `F²_α = B²_{α-1}` with constants `A, B`.
E1. `k_ζ(z) = (1-|ζ|²)^{(α+1)/2}(1-ζ̄z)^{-(α+1)}` has norm bounded independently of `ζ` and `|k_ζ|²(1-|z|²)^{α+1} ≥ c` for `ρ(z,ζ) ≤ 1/2`. The upper inequality gives
`#(Γ ∩ {ρ(·,ζ) ≤ 1/2}) ≤ N` for all `ζ`: `Γ` is a finite union of separated sequences.
E2. Local estimate: `|Sf(z) - Sf(w)|² ≤ C ρ(z,w)² ∫_{ρ(v,z)<1/2} |f|²(1-|v|²)^{α-1}dm(v)` for `ρ(z,w) ≤ 1/4`, `Sf(z) = (1-|z|²)^{(α+1)/2}f(z)` up to a unimodular
factor; compare the moduli.
E3. Stability: there is `h > 0` depending on `A, B, N, α` such that, if `T : Γ → 𝔻` has `ρ(a, Ta) ≤ h`, then `∑_{a∈Γ}|S f(Ta)|² ≥ (A/4)‖f‖²` for all `f` (E1, E2 and Minkowski).
In particular for a maximal `h`-separated `Γ' ⊆ Γ` (send `a` to a nearest point of `Γ'`; each point has at most `N` preimages): `Γ'` is sampling, with lower constant `A/(4N)`.
E4. *From `L²` to the uniform norm.* Let `Λ` be separated and `∑_{Λ}|Sf|² ≥ A'‖f‖²`. For `0 < ε < α` there is `K = K(A', α, ε, δ_Λ)` with
`sup |f|(1-|z|²)^{(α-ε)/2} ≤ K sup_Λ |f|(1-|z|²)^{(α-ε)/2}` when the left side is finite. Apply the inequality to `f k`, `k(z) = (1-|ζ|²)^{(1+ε)/2}/(1-ζ̄z)^{1+ε}`:
then `|k(ζ)|²(1-|ζ|²)^{1+ε} = 1`, `∫|k|²(1-|z|²)^{ε-1}dm ≤ C` (so `fk ∈ F²_α`) and `∑_{Λ}|k(a)|²(1-|a|²)^{1+ε} ≤ C`; and `|f(ζ)k(ζ)|²(1-|ζ|²)^{α+1} ≤ C‖fk‖²`. Subharmonicity compares the sum with the integral.
E5. Fix `z`, and let `T_z` move each point `a` of `Γ'` away from `z` along the geodesic, by the pseudohyperbolic distance `h`. By E3 `T_zΓ'` is sampling with a constant that does
not depend on `z`, and it is `h/2`-separated for `h` small with respect to the separation of `Γ'` (take the separation constant first, then a smaller step). By E4 and the
quantitative form of the necessity in `FRS.Disc` (used in `disc_sampling_iff`: mass at `z` at most the sum at `z` plus a constant),
`(α-ε) log 1/(1-r) ≤ ∑_{a∈T_zΓ', 1/2<ρ<r} log 1/ρ(z,a)² + C(ε)`. As in Theorem 6.1 (`one_add_mul_log_le`, with the roles exchanged), `log 1/ρ(z,Ta) ≤ (1-c h) log 1/ρ(z,a)`.
So `D⁻(Γ') ≥ (α-ε)/(1-ch) > α` when `ε < α c h`.

**F. Proposition 4.4.** `T f` = canonical solution for the weight `ψ` (`BOC.hormander`, `BOC.exists_canonicalSol`); unique, hence linear in `f`.
F1. `L²`: `∫|Tf|²e^{-ψ̃} ≤ ∫|Tf|²e^{-ψ} ≤ δ^{-1}∫|f|²e^{-ψ}`, as `ψ ≤ ψ̃`.
F2. `L^∞`: `BOC.theoremF_holds` with no poles for `f ∈ C_c^∞`. For `f` bounded, measurable, with support in `D(0,R)`: mollify, `f_n → f` in `L²(e^{-ψ})`,
`sup|f_n|e^{-ψ/2} ≤ (1+o(1)) sup|f|e^{-ψ/2}` by uniform continuity of `ψ`, `Tf_n → Tf` in `L²(e^{-ψ})`, a subsequence a.e.
F3. Riesz-Thorin (`TauCeti … RieszThorin.Bochner`, `norm_rieszThorin_apply_le`) between `L²→L²` and `L^∞→L^∞` for `F ↦ e^{-ψ̃/2}T(e^{ψ/2}F)`, source `L^•(D(0,R))` (finite
measure, so `L^∞ ⊂ L²` and `T` is defined on both), target `L^•(ℂ)`. The bound does not depend on `R`.
F4. General `f`: `f_R = f 1_{D(0,R)}` truncated also in height is Cauchy in the weighted `L^p`; by linearity so are the solutions; the limit is a weak solution since
convergence in the weighted `L^p` implies convergence in `L¹_loc` (`ψ̃` is locally bounded). The case `p = 2` is F1 alone.

## Implementation notes (4.4)
Files in `TesiOrtegaCerda/Chapter3/Interpolation/`; `proposition4_4` is proved in `Prop44.lean` with the frozen header.
* `Prop44Canonical.lean`: the canonical solution (existence with the `L²` estimate, uniqueness a.e., linearity); `p`-th powers of the weighted norms.
* `Prop44Bounded.lean` (`exists_sup_estimate`): the `L^∞` estimate for bounded data with compact support, from Theorem F (`BOC.theoremF_holds`, no poles) by mollification.
* `Prop44.lean`: `e^{-ψ̃/2}T(e^{ψ/2}·)` from `L^•(D(0,R))` to `L^•(ℂ)` is bounded for `• = 2, ∞` (`exists_clm`, `eLpNorm_vOp_two`, `eLpNorm_vOp_top`), hence, by
  Riesz-Thorin from TauCeti, for `• = p` with a constant independent of `R` (`eLpNorm_bounded`; `p = 2` directly). General data: the truncations of `F = e^{-ψ/2}f` in
  modulus and support converge in `L^p` (`tendsto_trunc`); the functions `e^{-ψ̃/2}u_n` are Cauchy in `L^p` (`eLpNorm_canonical_le`), and the limit gives a weak
  solution (`isWeakDbarSol_of_limit`).
* NOTEBOOK (error of the thesis): the signs of the exponents of the weights in 4.4 are missing.
* NOTEBOOK (deviations): `ψ̃` is the supremum over the radius `1` (the thesis: the unspecified `ε₀/2` of Theorem 4.2; a larger radius gives a weaker conclusion);
  `δ ≤ Δψ` with `ψ ∈ C²` (the thesis: `ψ` subharmonic with `Δψ > δ`). Both restrictions are removed in `M50_GeneralData.md`, part A.
