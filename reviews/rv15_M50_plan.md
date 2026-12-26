# rv15. Review of the plan `blueprint/M50_GeneralData.md` (parts A-E)
26 Dec 2026. Independent referee; I did not write the plan. Read only: no Lean, no lake. Compared with the thesis, the paper, the Lean files and (briefly) the draft of the statements (not in the repository).

**Result.** No blocker. Two must-fix findings (F1, F2), both about scope: the mathematics of the five proofs is right. Nine minor findings.

| Part | Verdict |
|---|---|
| A | Correct and complete. Size right. |
| B | Correct and complete. Size a bit low: 900-1300. |
| C | C0-C4 correct. C5 must be part of the work, not optional (F1). |
| D | Correct. The reason for leaving out the converse is a wrong estimate (F2). |
| E | Correct: the same theorems, covered by the Lean statements. |

## Must fix
**F1. C5 is needed for the generality of the text, and the sentence that replaces it is not right.** (C, C5.)
The thesis has `u ∈ PSH(D²) ∩ L^p(D²)`, and the job asks for "plurisubharmonic u". C has the hypothesis `i∂∂̄u ≥ 0` as a current. The plan makes PSH ⇒ `i∂∂̄u ≥ 0` optional ("only if it is cheap") because
"the statement with currents contains it by `ZB.isSolution_currentOf`". But `ZB.currentOf` takes the positivity (`hpos`: `0 ≤ ∫ u · levi c φ` for all `c` and `φ ≥ 0`) as a hypothesis. That is exactly what C5 has to prove.
*Correction:* include C5, with a proof that needs no slices, no Riesz measure and no "subharmonic or -∞ on each line". Let `φ ≥ 0` be a test function, `v ∈ ℂ²`, `A_r g(z) = (2π)⁻¹∫g(z + re^{it}v)dt`.
For `r` small the discs with centre in `supp φ` are in `D²`, so `∫φ(A_r u - u) ≥ 0` by the submean inequality. Fubini and translation (`t → t + π`) give `∫u(A_r φ - φ) ≥ 0`. By Taylor `A_r φ - φ = r²∂_v∂̄_v φ + O(r³)`
uniformly, with support in a fixed compact set. Divide by `r²`, `r → 0`: `∫u ∂_v∂̄_v φ ≥ 0`. I estimate 150-250 lines. The definition exists: `Complex.IsPlurisubharmonicOn` (PaperLib, already copied).
In the statement, `u ∈ L¹` for `u : D² → [-∞,∞)` must include `u ≠ -∞` a.e.: with `toReal` the function `u ≡ -∞` would be "integrable". With that hypothesis local integrability of PSH functions in `ℂ²` is not needed.

**F2. The estimate 2000-3000 lines for the components of a hypersurface is too high; the decision to leave them out rests on it.** (D, "Not included".)
The thesis defines a divisor as `(X, (m_k))` with `X_k` the irreducible components of `X`. D applies to it only if one knows that the `X_k` are hypersurfaces and locally finite. No factorial ring, germs or monodromy are needed:
- Take coordinates and the reduced Weierstrass polynomial `P(x,w)` of degree `d` over a ball `B`, with `δ ≢ 0` such that `P(x,·)` has simple roots if `δ(x) ≠ 0` (from the private lemma `exists_reduced_coeff` of `Reduced.lean`; that `δ` is holomorphic is in its proof, not in its statement: add it). `B' = {δ ≠ 0}`, `X' = X ∩ {x ∈ B'}`. `X' ⊆ R(X)`.
- `X'` is dense in `X` near `p`: if `P(x₀,a₀) = 0`, then `min_i |a₀ - a_i(x)|^d ≤ |P(x,a₀)| → 0` as `x → x₀` in `B'`.
- Let `C` be a component of `R(X)`; it is open and closed in `R(X)`, so `C' = C ∩ X'` is open and closed in `X'`. The number `e(x)` of points of `C'` over `x` is locally constant in `B'`, so constant: it is bounded and holomorphic in `B'`, and extends to `B` by Riemann's theorem, continuous with integer values.
- `Q(x,w) = ∏_{(x,a) ∈ C'}(w - a)` has bounded holomorphic coefficients in `B'`; they extend to `B`. By density (for `C`) and the same root inequality (for `Q`), `{Q = 0} = closure C` near `p`. So `closure C ∩ Ω` is a hypersurface.
- Each component that meets the neighbourhood has `e ≥ 1`, and the sum of the `e` is `d`: at most `d` components. Hence local finiteness and `X = ⋃ closure C`. `C ⊆ R(closure C) ⊆ closure C` gives irreducibility; `C` open in `X` gives that they are distinct.

I estimate 700-1200 lines, below the limit of the job. *Correction:* change the estimate and the reason, and either add this as D4 after D1-D3 or leave it out with the right size. I did not find an error in the steps above, but I have only sketched them.

## Minor
- **F3** (D2). "By D1 `(U_p, F_p)` is a Cousin datum" omits a case: on `U_p ∩ U_q` the finite index sets `I_p`, `I_q` can differ. If `i ∈ I_p \ I_q`, then `X_i ∩ U_q = ∅`, so `f_{i,p}` has no zeros in `U_p ∩ U_q` and is a unit there. Add it.
- **F4** (D3). Coordinates are not needed. `g` vanishes on `X_i` near `z`, so `g = k f_{i,z}` by `exists_reduced_equation`; `f_{i,z}(z) = 0` gives `dg(z) = k(z) df_{i,z}(z)`, so `dg(z) ≠ 0` forces `k(z) ≠ 0`. This removes the inverse function theorem.
- **F5** (D, draft). `DefinesDivisor` in the draft has only the condition at the regular points that are in no other `X_j`, and nothing proves that such points exist. Put the local form at every point (the "Moreover" of the plan) in the conclusion.
- **F6** (B, statement). Say "the formula of the Lean theorem `lemma2_5`, `slicePotential + torusTerm`". The printed formula has the wrong sign in the term with `Δ` for the orientation of its proof (NOTEBOOK, line 48).
- **F7** (B, generality). The hypothesis is "restrictions of `C^∞(ℂ²)`", the conclusion in Lean is `ContDiffOn` on the closed bidisc. The two notions agree by the extension theorem of Whitney-Seeley, which is not in Mathlib. This is the usual definition of `C^∞(D̄²)`; one line in the README is enough.
- **F8** (B and E). The smoothness of the Cauchy transform (`BOC.contDiff_cauchyTransform`) is in the library `BerndtssonOrtegaCerda`, which MR1405591 does not have. B is to be copied there, so use only Mathlib (`contDiffOn_convolution_right_with_param`)
  and `AnalysisToolkit.Complex.CauchyTransform` (`dbar_cauchyTransform`).
- **F9** (B3, size). The bounds of all `iteratedFDeriv` of `χ(z₂)b_n(z₂)e_n(z₁)` for `contDiff_tsum` are the longest part. 900-1300 lines for B is safer than 800. (`C_k n^k` is also true for the derivatives of `e_n`; `n^{2k}` is enough.)
- **F10** (A3, A2). In Lean `(ψ z).toReal = 0` where `ψ z = -∞`, so `ψ ≤ ψ_s` "everywhere" becomes "almost everywhere"; enough for A4. In A2 take `R` larger than the modulus of a point where `ψ ≠ -∞`.
- **F11** (rules of the job). Say that the old theorems stay. C does not contain `theorem1_4`: that one is for complex `u ∈ C²`, not plurisubharmonic, and every `z`. Also, `Tesi.Andersson.mKer` and `ZB.mKer` are different kernels; C1 is about the first.

## Checked and correct
**A.** Scaling: `∂̄[v(·/ρ)] = f`; `ρ²·ρ^p·ρ^{-2}` gives the constant `ρ^p C(p, ρ²δ)`; `sup_{B(z,1)} ψ(ρ·) = S_ρ(ρz)`. `Δψ_s ≥ δ` by the test function `k_s(z - ·)`. `ψ ≤ ψ_s`: `lintegral_radial_defect_le` says this for the unit disc, scale it.
`B(ζ,s) ⊆ B(z,r)` for `ζ` in the open disc `B(z,r/2)` and `s ≤ r/2`, so open discs are right. Directions of all inequalities in A4. `C` does not depend on `n`. A5: bound of `∫|h_n|^p` on discs, Montel, Fatou; `S_r` is lower semicontinuous, so measurable.
The sign of the exponents is the corrected one. The generality is that of the text (every radius contains `ε₀/2`).
**B.** B1 (i) and (ii) by hand and with a computer algebra system for a real polynomial of degree 6, with the conventions `θ_jk = ∂_j∂̄_k u`, `ZB.dz l (θ j k) = ZB.dz j (θ l k)`. The condition with `∂̄` follows by conjugation; on `∂D̄²` by continuity.
B2: `∂̄₁v₁ = a₁` for `|z₁| ≤ 1` and all `z₂`; `∂̄₁b = 0` in `D̄²`; the remark that `b` cannot be used directly is right. B3: support `|z₁|² ≤ 1 + 1/n`, `|z₁|ⁿ ≤ e^{1/2}`; rapid decrease of `χb_n`; `β = b` in `D̄²`; `∂̄₁β = 0` for `|z₁| ≤ 1` and **every** `z₂`,
because `e_n = z₁ⁿ` there. `n = 0` is harmless. B4. The formula of `lemma2_5` uses `u` only through `leviCoeff u 0 0`, `1 1`, `0 1` at points of `D̄²`; its `v` is `u + Re G` with `G` holomorphic, so `∂_j∂̄_k v = θ_jk` in `D²`.
**C.** C0: `ZB.theorem24` (⇒) gives the two integrals with `(1-|ζ|²)²`, `lintegral_left/right` moves them to `H_jj dσ`, `norm_sq_le` gives the mixed one. C1: the formula for `πm` agrees with `mKer`; the weights of the six terms, also for `M₁P̄₂` and `M₁I₂`;
continuity. C2: `l²`, and the support of the bump is in `D²` for `z ∈ D̄²`. C3: `1-|t_i| ≥ ε + l(1-|z_i|) ≥ l(1-|z_i|)` is right and it is the direction needed (`ω(z) ≤ C ω(t)`). C4: all Fubini steps; for `M₁I₂` the Bochner form needs `IsSlicing.compProd_left` besides `lintegral_left`.
"Almost every" is necessary. Test by hand: `u = log|z₁|`, and `u = log|z₁ - z₂/2 - 3/10|` at `z = 0` (`Π[u] = -0.3925`, `L[Θ] = -0.8115`, sum `log 0.3`): the formula with the slice term is right for singular currents.
**D.** `exists_reduced_equation` gives D1, also at points outside `X_i` (then the equation is a unit). `X = {g = 0}`, `dg ≠ 0` is equivalent to the definition of regular point of the thesis (a biholomorphism onto `{z_n = 0}`). "Irreducible" agrees with the thesis: closures of components of `R(X)`
satisfy it. No divisors (empty family): `F = 1`. The statement determines the `m_i` if F5 is applied.
**E.** Theorem 1' = Theorem 2.1', Lemma 3 = Lemma 2.5, Lemma 4 = Lemma 2.6, word by word up to notation. In Lean: (a) `VanishesOn` on an open set that contains the torus is `Supp θ₁₂ ∩ torus = ∅`; (b) "almost every" in a neighbourhood is weaker than the supremum of the text, so the theorem is stronger, and the slices exist only a.e.;
(c) `blaschkeMass` is `∫δ(θ₁₁+θ₂₂)`, comparable to `∫δ|Θ|`, and `δ = min(1-|z₁|, 1-|z₂|)`; constants only. `r_n = 0` is allowed (`ball 0 0 = ∅`). (a') and (b') are implied by the text (`COC.corner r`). "Negative" is `u ≤ 0` a.e.
`COC.torus` and `COC.corner` are the same in both projects; the differences of `Defs.lean` are in `SameDivisorOn`, `IsBoundedHolomorphicOn`, `DivisorLEOn` (now for every `E`) and `vanishingOrder`. The common files of `ZeroSetsBidisk` are identical.
**Sizes.** A 450: right. C 1200 plus 200 for C5: plausible. D1-D3 600: enough, less with F4. E: right.

## Not checked
That the Lean files compile; the proofs of the cited Lean theorems (only their statements); the proofs of the thesis; whether other libraries have parts of F2; the draft statements in detail (they need their own review).
