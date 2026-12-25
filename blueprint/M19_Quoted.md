# M19. Chapter 1, section 9: the theorems quoted from the literature (9.4, 9.5, 9.6)
Files `TesiOrtegaCerda/Chapter1/Quoted/`. `E` is a Euclidean space of dimension `n`. Theorems 9.1, 9.7 and the lemmas 9.2, 9.3, 9.8 are in `BrOC` (MR1612330).
More details and the lemmas to use: `reviews/rv9_M31_M19.md`, sections 3 and 4.

## 9.4 (Coifman-Meyer-Stein)
`Γ_x = {(z,y) : |z-x| < y}`, `A[ν](x) = ∫_{Γ_x} y^{-n} dν` (`BrOC.Harmonic.coneIntegral`), `C[ν](x) = sup_{r>0} ν(B(x,r) × (0,r)) / |B(x,r)|`.
**Statement.** `n ≥ 1`, `1 < p < ∞`: there is `K` with `∫ C[ν]^p ≤ K ∫ A[ν]^p` and `∫ A[ν]^p ≤ K ∫ C[ν]^p` for every s-finite `ν` on `E × ℝ` with no mass on
`y ≤ 0` (CLARIFICATION: `ν` lives in the upper half space). Both sides may be infinite.
**Proof.** `BrOC.Harmonic.carlesonFn ν(x) = sup_{B ∋ x} ν(T(B))/|B|`, `T(B)` the tent. (1) `carlesonFn ν ≤ 2^n C[ν]`: if `x ∈ B(c,r)` then `T(B(c,r)) ⊆ B(x,2r) × (0,2r)`; in fact
`(z,y) ∈ T(B(c,r))` gives `y ≤ r`. (2) `C[ν] ≤ 2^n carlesonFn ν`: `B(x,r) × (0,r) ⊆ T(B(x,2r))`.
(3) `A ≤ C`: `BrOC.Harmonic.lintegral_coneIntegral_rpow_le` with `U = E`. (4) `C ≤ A`: Tonelli gives
`ν(T(B)) = ∫_{T(B)} |B(z,y)|^{-1} ∫_{B(z,y)} dx dν(z,y) ≤ |B(0,1)|^{-1} ∫_B A[ν]`, because `x ∈ B(z,y)` iff `(z,y) ∈ Γ_x`, and `B(z,y) ⊆ B`. So `carlesonFn ν ≤ c M(A[ν])`, `M` the
uncentred Hardy-Littlewood maximal function (`BrOC.Harmonic.ballMaximal`), bounded in `L^p`.

## 9.5
**Statement.** `1 < p < ∞`: there is `A_p` with `‖∂_v∂_w f‖_p ≤ A_p |v| |w| ‖Δf‖_p` for all `v, w ∈ E` and `f ∈ C²` with compact support.
**Proof.** As in the thesis, `∂_v∂_w f = -R_vR_w Δf`. For `f` smooth with compact support this is an identity of Fourier transforms of Schwartz functions; the `L^p` bound of
the Riesz transforms is `TauCeti.exists_eLpNorm_rieszTransform_le`, and the identity is `SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_neg_rieszTransform`. For `f ∈ C²`: convolve
with a smooth approximate identity; `∂_v∂_w` and `Δ` commute with the convolution, and converge uniformly with supports in a fixed compact set.

## 9.6 (Triebel)
**As printed it is false**: `f = 1` is in `C^∞(Ω)`; the right side is `|ω|` and `∫_Ω δ^{-2p} = ∞` for `p ≥ 1`. (CORRECTION: for test functions, the only case used in 9.3.)
**Statement.** `n ≥ 2`, `Ω` a bounded `C²` domain, `1 < p < ∞`: there is `K` with `∫_Ω |f|^p δ^{-2p} ≤ K ∫_Ω ‖D²f‖^p` for every test function `f` of `Ω`; the term over `ω` is not
needed.
**Proof.** `BrOC.theorem3_4` (Lemma 9.3 of the thesis) and `|Δf| ≤ n ‖D²f‖`. The order is the opposite of that of the thesis, which gets 9.3 from 9.6; `BrOC` proves 9.3 with a
reflected Green kernel and not from 9.6, so there is no circle (SIMPLIFICATION).
