# M24. Negative solutions for general currents (chapter 2, Lemmas 2.4–2.7, Theorem 2.1')

Lean: `TesiOrtegaCerda/Chapter2/Bounded/{Defs,Smoothing,BoundaryValues,Jensen,Lemma26,Theorem21Prime}.lean`. Depends on `ZeroSetsBidisk` (`theorem24`,
slices, `IsDensity`), and on MR1405591 (`COC.lemma1`, `lemma2`) for divisors. `∂_j∂̄_k u = θ_jk`, so `Δ₁u = 4θ₁₁`. `D_j = r_j∂/∂r_j`.

Reviewed: `reviews/rv4_M24.md`. **Its section B is the binding text of the proofs of 2.4, of Lemma 2.6 (steps 1, 3, 4) and of 2.1'**; what follows is the frame.

## Statements
Binding form: `TesiOrtegaCerda/Chapter2/Bounded/{Defs,Statements}.lean`. `blaschkeMass κ₁ κ₂ = ∫∫ min(1-|ζ|,1-|z₂|) κ₁^{z₂}(dζ) dm(z₂) +` the symmetric term, for a slicing of `Θ`; it does not depend on
the slicing and is comparable to the thesis' `∫δ|Θ|`, because `2|θ₁₂| ≤ θ₁₁+θ₂₂`. Constants `M, A : ℝ≥0`, and `C` before `∀ Θ`.

## 1. Boundary values (Lemma 2.5)
The thesis takes the solution of minimal norm in `L²(T²)` and Stokes' theorem on `{|ζ₂|<|ζ₁|}`. Its term over `Δ = {|ζ₁|=|ζ₂|}` is the integral of the exact form
`d(log(1-ζ₁z̄₁)log(1-ζ̄₂z₂)∧Θ)`, that is an integral over `∂Δ = T²`, and with this remark there is a direct proof with Fourier series.
Put `D_j = r_j∂/∂r_j`, `W₁(z) = (2/π)∫_D log|1-ζ̄z₁|² θ₁₁(ζ,z₂)dm(ζ)`, `W₂` in the same way, `a = ζ₁ζ̄₂θ₁₂` on `T²`, and
`V(z) = 2Re (1/4π²)∫_{T²} log(1-ζ̄₁z₁) log(1-ζ₂z̄₂) (a-ā)(ζ) |dζ₁||dζ₂|`.
**Lemma A.** Let `u` be real and smooth near `D̄²`. The Fourier coefficients of `u - ½(W₁+W₂) - V` on `T²` vanish for the frequencies `(m,n)` with `mn < 0`.
*Proof.* (i) One variable: for `v` smooth near `D̄` and `W(z) = (1/2π)∫_D log|1-ζ̄z|²Δv dm`, `|z| = 1`: `Ŵ(m) = v̂(m) - |m|^{-1}(Dv)^(m)`, `m ≠ 0`. It is Green's formula with `ζ^m` or `ζ̄^m`
and `log|1-ζ̄z|² = -2Re∑(ζ̄z)^k/k`. (`Δ₁u = 4θ₁₁`.) (ii) `∂_j = e^{-iθ_j}(D_j+m)/2`, `∂̄_j = e^{iθ_j}(D_j-m)/2` on `T²` and the frequency `m`. So `4â = (D₁+m)(D₂-n)û`, and as `u` is real
`4(ā)^ = (D₁-m)(D₂+n)û`; hence `4(a-ā)^ = 2(mD₂-nD₁)û`. (iii) For `m > 0 > n`: `(D₁û/|m| + D₂û/|n|) = 2(a-ā)^/|mn|`, so `û = ½(Ŵ₁+Ŵ₂) + (a-ā)^/|mn|`, and `V̂ = (a-ā)^/|mn|` since the coefficients
of the two logarithms are `-1/m`, `-1/|n|`. For `m < 0 < n` take conjugates (all the functions are real). ∎  (Tested numerically: `10^{-15}` for a random real polynomial.)
**Lemma B.** There is `ũ` continuous on `D̄²`, with `ũ - u` the real part of a holomorphic function in `D²`, and `ũ = ½(W₁+W₂)+V` on `T²`. *Proof.* `g = u - ½(W₁+W₂) - V` on `T²`: its Fourier
coefficients are summable (integrate by parts in (i) and in `V`), so `h = ∑_{mn≥0} ĝ(m,n) r₁^{|m|}r₂^{|n|}e^{i(mθ₁+nθ₂)}` is continuous on `D̄²` and pluriharmonic; `ũ = u-h`. ∎
If `θ₁₂ = 0` near `T²`, then `V = 0`; if also `θ_jj ≥ 0`, `ũ ≤ (2 log 2/π)·sup_{T²}(κ₁(D)+κ₂(D))` on `T²`, and on `D̄²` by the maximum principle in each variable.

*Relation with the printed `Δ`-term.* On `T²`, `Θ = i(a-ā)dθ₁∧dθ₂`; with `Δ` oriented as the boundary of `{|ζ₂|<|ζ₁|}`, which (67)–(70) need, `V = +(1/2π²)Re{i∫_Δ d(LΘ)}`, `L = log(1-ζ₁z̄₁)log(1-ζ̄₂z₂)`;
the printed sign is `-`. `ũ ∈ C^∞(D̄²)` (the coefficients decrease faster than any power; explicit formulas in rv4 B.1). `Ŵ_j` vanishes for frequency `0` in `z_j`.

## 2. Lemma 2.7
`T_t`: integrals in `dθ`; `X_r = D_r×T_r ∪ T_r×D_r`. For `u` of class `C²` near `D̄_r²` (`ContDiffOn ℝ 2 u (ball 0 R)`, `r < R`), `0 < r₀ ≤ r`:
`∫_{X_r}u = 2∫_{r₀}^r t(∫_{T_t²}u)dt + ∫_{X_{r₀}}u + 4∫_{r₀}^r (∫_{D_t²}(θ₁₁+θ₂₂)dm)dt/t`. The proof is the one of the thesis (Gauss twice, Fubini); there a factor `4` is missing in the
equation after "és pel teorema de Gauss", and `D_r×D_t` must be `D_t×D_t`. It passes to `r = 1` for `u` continuous on `D̄²` and `C²` in `D²` with `θ_jj ≥ 0`, by monotone convergence, and then
the last term is `4∫_{D²}log(1/max(|z₁|,|z₂|,r₀))(θ₁₁+θ₂₂)`.

## 3. Lemma 2.6
1. *Smooth approximations.* By (b), (c) and `ZB.theorem24` there is `w ∈ L¹(D²)` with `i∂∂̄w = Θ` (rv4 B.2). `w_ε(z) = ((w1_{D²})*χ_ε)((1-2ε)z)` is smooth on `ℂ²` and near `D̄²` a potential of the pull-back
   `Θ_ε`; `θ₁₂ = 0` near `T²` for small `ε`; the Blaschke mass is `≤ (1-2ε)^{-3}A` (rv4 F7); for `z ∈ T²` the sum of the masses of the slices is an average of `κ₁^{w₂}(D)+κ₂^{w₁}(D)` over the corner,
   so `≤ M`: (b) for almost every `z` is enough, and it is the only meaning that (b) can have.
2. `ũ_ε ≤ C₀M` by Lemma B. Put `U = C₀M - ũ_ε ≥ 0`, superharmonic in each variable; `F(s,t)` = mean of `U` over `T_s×T_t`, nonincreasing in `s` and in `t`.
3. *`L¹` bound.* `∫_{T²}U ≤ CM`, as `∫_T|log|1-ζ̄z||dθ ≤ C`. `∫_{X_1}U ≤ CM`: for `z₂ ∈ T`, `∫_D U(·,z₂)dm ≤ C∫_T U(·,z₂) + C∫(1-|ζ|²)θ₁₁(dζ,z₂)` (Poisson–Jensen), and the mass is `≤ M`.
   In 2.7 with `r₀ = ½`, `r = 1` (the constant `C₀M` cancels: `|X_1| = 2∫_{r₀}^1 t|T²|dt + |X_{r₀}|`): `2∫_{½}^1 t∫_{T_t²}U dt + ∫_{X_{½}}U = ∫_{X_1}U + 4∫log(1/max(|z_j|,½))(θ₁₁+θ₂₂) ≤ C(M+A)`,
   because `log(1/max(x,½)) ≤ 2(1-x)`. (With `r₀ = ½` the reduction of the thesis to `Θ = 0` near `0` is not needed.) Now split `∫_{D²}U = 4π²∫∫st F(s,t)dsdt`:
   `s,t ≥ ½`: `F(s,t) ≤ F(m,m)`, `m = min(s,t)`, and `∫∫st F(m,m) ≤ ∫_{½}^1 tF(t,t)dt`. `s < ½ ≤ t`: `F(s,t) ≤ F(s,½)`, controlled by `∫_{X_{½}}U`; the same for `t < ½ ≤ s`.
   `s,t < ½`: Poisson–Jensen in `z₁` on `D_{½}` for each `z₂ ∈ D_{½}`: `∫_{D_½²}U ≤ C∫_{T_½×D_½}U + Cθ₁₁(D_½²) ≤ C(M+A)`. ∎ All the constants are absolute.
4. *Limit.* **Lemma K'** (rv4 B.2): pluriharmonic functions bounded in `L¹(D²)` converge locally uniformly along an ultrafilter. `h_ε = w_ε - ũ_ε` is pluriharmonic and bounded in `L¹`; `u = w - lim h_ε - C₀M`.
   `∫|u| ≤ (4π log 2+π)M + (9/2)A` (rv4 B.3, with explicit constants: use this version of step 3).
For `|z₂| = 1`, the facts about `ũ(·,z₂)` follow from those for `|z₂| < 1` by continuity (rv4 F6).

## 4. Theorem 2.1' and Lemma 2.4
Pull-back `θⁿ_jk(ζ) = r_n^jr_n^k θ_jk(r_n¹ζ₁,r_n²ζ₂)`; slices `κ₁ⁿ(z₂)` = image of `κ₁(r₂z₂)|_{D_{r₁}}` without factor, `A_n ≤ 4A` for `r_n ≥ ½` (rv4 F3). The solutions of 2.6 are scaled back to `D_{r_n¹}×D_{r_n²}`,
where they solve the equation exactly; limit along an ultrafilter by Lemma K' (rv4 B.5).
Lemma 2.4: one-variable Jensen on the slices, without 2.7 (rv4 B.4); it gives the stronger `∫(1-|ζ_j|)θ_jj < ∞`. Its first half for currents: `κ₁ z₂ (ball 0 (η₁ t)) = (π/2)M` for almost every `z` near the torus
(`COC.lemma1` and `ZB.ae_slice_eq`); it is also what gives Theorem 2.1 from 2.1'.

## Differences with the thesis (for NOTEBOOK)
* 2.5: Fourier series in place of the minimal solution and Stokes; the `Δ`-term is an integral over `T²`. 2.6: no reduction to `Θ = 0` near `0`; the limit does not use a global solution.
* 2.7 (proof): a factor `4` is missing in (78), `D_t×D_t` for `D_r×D_t` in the next display, and the last inner integral is `∫_{max(|z₁|,|z₂|,r₀)}^1 dt/t`. The statement (74) is right, and so is `u^ε ≤ M`.
* 2.5, (71), (72): sign of the `Δ`-term. 2.6: `χ_ε` needs `ε^{-4}`; `θ₁₁(z₁,ζ₁)` for `θ₂₂(z₁,ζ₂)`; a bar missing in `log(1-ζ₂z₂)`; `u(0,0) ≳ -M-…`; the reduction to `Θ = 0` near `0` is not justified.
* 2.4: `M, N ≥ 0`, and `∫θ₁₁dm = (π/2)·(number of zeros)`. 2.1': `Θⁿ` has to be the pull-back; read coefficient by coefficient it is not closed if `r_n¹ ≠ r_n²`.

## Implementation notes (F2)
* `lemma2_4_slices` (`Bounded/Lemma24Slices.lean`) and `lemma2_4_blaschke` (`Bounded/Lemma24.lean`, one-variable Jensen in `Lemma24Jensen.lean`).
* SIMPLIFICATION (2.4): no local integrability of `log|h|` is used for the lower bound: on `T_a×T_b` of the curve, Jensen gives `F(t,b) ≥ F(a,b) - M log⁺(a/t)` (rv4 B.4 step 2 is replaced). `θ₁₂ = 0` near the tori comes from the existence of the current of a divisor (`existsUnique_isDivisorCurrent`, `Chapter0/Currents`, for the cover bidisc, `U`): it is represented by `log|h|` on the bidisc and by `log 1` on `U`. The thesis applies the `C²` formula of 2.7 to `log|h|`.

## Implementation notes (F1)
* Files: `Lemma26Smooth` (regularisation and its current), `LemmaK` (mean value property, Lemma K' as a subsequence, weak pluriharmonicity of `Re G`), `Lemma26Core`, `Lemma26Integral`, `Lemma26Main` (`exists_solution_le`: Lemma 2.6 for a smooth potential).
* SIMPLIFICATION: the `L¹` bound is `∫_{D²}U = ∫₀¹ t·X_t(U) dt` and Lemma 2.7 with `r₀ = t`, `r = 1`; this gives `∫U ≤ ½X_1(U) + 4∫_{D²}(1-‖z‖)(θ₁₁+θ₂₂)` without the split of `F(s,t)`, `r₀ = ½` or the logarithm bound of rv4 B.3.
* `lemma2_6` is proved (`Lemma26.lean`, helpers in `Lemma26Slices.lean`), constant `12`.
* `theorem2_1_prime` is proved (`Theorem21Prime.lean`, pull-back of currents in `PullBack.lean`),
  constant `4 · 12`; both theorems use only the axioms `propext`, `Classical.choice`, `Quot.sound`.
* SIMPLIFICATION (Theorem 2.1'): the solutions of the dilated currents converge along one
  ultrafilter (`exists_tendstoUniformlyOn_ultrafilter`), so no diagonal subsequence is needed; the
  equation passes to the limit by uniform convergence of the potentials themselves.

Lemma 2.5 for general forms is in `M50_GeneralData.md`, part B.
