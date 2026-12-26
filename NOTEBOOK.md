# Notebook: errors, clarifications and simplifications

Numbers are those of the PDF of the thesis. "Error" is a false statement or step, "gap" a missing argument, "misprint" the rest.
The details and the corrected arguments are in the documents of `blueprint/`.

## Chapter 0
- **Definition 1.1. Misprint:** "Ω ⊂ X" must be `X ⊂ Ω`.
- **Theorem 1.2, proof. Sign:** `g_i = ∑ρ_k f_{ki}` gives `g_i - g_j = -f_{ij}`; it must be `∑ρ_k f_{ik}`.
- **§3. Misprints:** `∂∂̄|f_i/f_j| = 0` must be `∂∂̄ log|f_i/f_j| = 0`; the current of the bidisc is written without the factor `i`.
- **Theorem 3.2, proof. Misprint:** `μ` is pluriharmonic, not only plurisubharmonic; `u` must be real.
- **Theorem 1.2. Clarification:** `Ω` need not be connected. The solvability of `∂̄` (Hörmander) is proved for pseudoconvex sets of any finite-dimensional complex normed space.
- **Definition 1.1. Gap:** the local equation `f` must not vanish identically on any open set; otherwise `X = Ω` would be allowed.
- **Theorem 1.3. Gap:** the thesis states without proof that Cousin I and `H²(Ω,ℤ) = 0` give Cousin II, and it does not say why an analytic set of pure dimension `n-1` has local equations that form a Cousin datum (they must be reduced: `f` and `f²` have the same zeros). Both steps are proved: the first with logarithms on balls; the second with Weierstrass' theorems, the square-free part of a polynomial and Riemann's extension theorem. The thesis does not say which cohomology `H²` is: the theorem is proved for the singular one (`theorem1_3_singular`), and the proof passes to Čech cohomology (`cechH2Zero_of_singularH2Zero`).
- **§1, irreducible components. Gap:** the thesis states without proof that the closures of the connected components of `R(X)` are analytic sets of pure dimension `n-1`, finitely many near each compact set, and that divisors `(X_k, m_k)` and classes of Cousin data correspond. Proved: `irreducibleComponents_spec`,
  `IsCousinDatum.exists_isDivisor`, `theorem1_3_components`; also that two Cousin data are equivalent if and only if they have the same divisor (`IsCousinDatum.equivalent_iff`), that its multiplicities are unique (`multiplicity_unique`), and that every divisor comes from a Cousin datum (`IsDivisor.exists_isCousinDatum`): the correspondence holds in every open set `Ω`, without conditions. The hypothesis that the `X_i` are irreducible is not needed for Theorem 1.3.
- **Remark after Theorem 1.3. Gap:** that a ball and a polydisc have `H² = 0` is proved for contractible sets, with an explicit homotopy operator on Čech cocycles. For singular cohomology it is `singularH2Zero_of_contractibleSpace`, from Tau Ceti.
- **Theorem 1.3 in the bidisc** has also an elementary proof (`theorem1_3_bidisc`), with Cousin's original method. In Proposition 2.2 of chapter 2 the formal statement starts from a function `H` with the given divisor; by the general theorem this is no restriction in `Dⁿ`.
- **§1. Misprints:** "X ∈ Ω" must be `X ⊂ Ω`; "U_i ∩ U_j ≠ 0" must be `≠ ∅`. **Theorem 1.2, proof:** `w|_{U_i}` must be `ω|_{U_i}`.
- **Definition 2.2. Gap:** a plurisubharmonic function must be upper semicontinuous, with values in `[-∞, ∞)`.
- **§3. Misprints:** the differentials `dz^I ∧ dz̄^J` are missing in the expression of a current; positivity is that of `i∂∂̄u`; in the bidisc the trace is `2(θ₁₁+θ₂₂)` and `θ₁₁ = ¼Δ_z log|f|`, with the usual Laplacian.

## Chapter 1
- **Theorem 4.1, item 4. Error.** With the area measure it is false: for `μ = dm` the operator is `T_μ = π Id`, not compact, and item 1 holds for every `p`. It is true with the invariant measure `(1-|z|²)⁻² dm` in items 1 and 5. As printed, (4) still implies the other items.
- **Theorem 4.1, item 5. Error** for `p = 1`: (1) does not imply (5) (counterexample formalized in MR1612330). It is true for `p > 1`.
- **§4, misprint:** the symbol of Berezin is `⟨T k_z, k_z⟩` only up to the factor `π`, with the inner product of `L²(dm)`.
- **Theorem 8.2. Gap:** it needs `1 < p` and `0 < α < n`.
- **Lemma 9.3. Gap:** the constant depends on `p`.
- **Proposition 9.6. Error:** false for `f = 1`. It is true for test functions, the case used, and then without the integral over `ω`; it follows from Lemma 9.3, which is proved with a reflected Green kernel.
- **Proof of Theorem 6.1. Gap:** the argument with moments covers only integer `p`.
- Misprint: the constant of the kernel is `1/4π`, not `1/2π`, with the standard Laplacian.
- **Theorems 6.1, 7.1, Corollary 7.2. Clarification:** only finitely many of the points (or radii) may be `0`.
- **Proposition 1.2. Misprints:** `κ_ε(z) = μ(D_z(ε))`; the area of `D_z(ε)` has a factor `π`. **Proof, error:** the bound `1/9` is false for `ε` near 1; it is a constant `c(ε,δ) > 0`.
- **Lemma 1.3. Misprint:** the second condition of Schur's lemma integrates in the other variable. The formal statement is for σ-finite measures or, more generally, s-finite ones.
- **Theorem 1.1, proof. Error:** with `h = (1-|w|²)^{-1/2}` the integrals diverge; take `h = (1-|w|²)^{-1/(pq)}`.
- **Theorem 2.1, proof. Misprints:** the projection has a factor `1/π`; `G(ζ,η)` must depend on `η`. **Gap:** the interchange of integrals in `∫v² = ∬G dμdμ`, because `m` changes sign.
- **§3. Errors:** the union of the `T_{k+i,j+l}` is not the set of neighbours; the disc of radius `¾(1-|z|)` does not contain `T_{kj}`.
- **Theorem 4.1. Clarification:** `T` must be self-adjoint for the definition with eigenvalues.
- **§§6-7. Misprints:** summation indices in (17) and (22). **Example of §7, sign:** `f = exp(-(1+z)/(1-z))`.
- **Theorem 7.1, proof. Errors:** the logarithm can vanish for the generation `k-1`, take `m ≤ k-2`; the display (21) is garbled; the test function is `(1-s)^{-1/(pq)}`. **Gap:** `p = 1` in the sufficiency; it follows from Corollary 5.1.
- **Theorem 7.3, proof. Errors:** the constants of the kernels and of `R`; the final estimate of `v` puts an additive term inside `≲`. **Gap:** Schur's lemma fails for `p = 1`.
- **Proposition 8.1. Sign:** `u = -c_n T₂μ`, `c_n = 1/((n-2)σ_n)`; the same in Corollary 8.3, which is about functions `u ≢ 0`.
- **§9. Misprints:** the constant `1/((n-2)σ_n)` in (25), a factor 2 in `R[μ]`; the bound `|∇²φ| < 100` is impossible for that cut-off (it needs at least 256).
- **Lemma 9.2. Gaps:** `δ` is only Lipschitz, a regularized distance is needed; the radii of the local estimate and of the covering do not match. **Errors in the proof:** a boundary term is missing in the first formula; the measure is `μ × y dy`; the estimate of `C[μ̃]` is false near `|x| = 2ε`, and the decay `|x|^{2-n}` is not enough for `p ≤ n/(n-2)`.
- **Theorem 9.7, proof. Error:** the necessity only controls `μ(B(x, δ(x)/2))`; this is enough.

## Chapter 2
- **§1, kernels (32)-(33). Error of sign** in the kernel `k`; and `L[∂∂̄u]` must be `L[i∂∂̄u]`. The constant of the projection `Π` is `1/π²`.
- **Theorem 1.4. Clarification:** for `u ∈ PSH(𝔻²) ∩ L¹(𝔻²)` the formula holds for almost every `z`, and the term `M₁I₂` is an integral over the slice of `θ₁₁`, which exists for almost every `z₂`. The thesis states the operator without saying in what sense it acts on a current.
  It also says that the formula holds for functions of `L¹(𝔻²)`; for `u` neither plurisubharmonic nor smooth, `i∂∂̄u` need not be a measure, and nothing is formalized.
- **Lemma 2.5. Clarification:** the form must be closed (the statement does not say it). In the hypothesis, `C^∞(D̄²)` means restrictions of functions of `C^∞(ℂ²)`; in the conclusion, that all the derivatives are continuous up to the boundary (`ContDiffOn`). Both notions agree by the
  extension theorem of Whitney and Seeley, not formalized. **Gap:** the proof starts from a solution that is smooth up to the boundary, and does not prove that there is one; it is constructed in `M50_GeneralData.md`, B.
- **Lemma 1.7. Gap:** it needs `p > 1`. **Misprint:** the exponent in `|D_z²|`, it is `|D_z|`.
- **Lemma 2.4. Clarification:** `M, N ≥ 0`; the mass of a slice is `π/2` times the number of zeros.
- **Lemma 2.5, (71), (72). Error of sign** in the term with `Δ`, for the orientation used in the proof (the statement gives none). The formal proof is new, with Fourier series on the torus; the corrected thesis keeps the original proof, which is right after the change of sign.
- **Lemma 2.6. Errors and gaps:** the cut-off needs the factor `ε⁻⁴`; `θ₁₁(z₁,ζ₁)` must be `θ₂₂(z₁,ζ₂)`; a conjugate is missing; the reduction to `Θ = 0` near `0` is not justified.
- **Lemma 2.7. Misprints** in the proof: a factor 4, `D_t × D_t`, the inner integral.
- **Theorem 2.1'. Clarification:** `Θⁿ` must be the pull-back.
- **Proposition 2.2. New formal proof** in `Dⁿ` (the proof of the thesis is correct if one accepts its quotations), with Hankel determinants and the Laurent projection; it also gives the theorem of Rudin that the thesis quotes.
- **Theorem 2.3. Clarification:** `h ≢ 0` and `r ≥ 0` are tacit. The proof is correct; the formal proof uses a factorization without common factors instead of irreducible components.
- **Example of a divisor of finite area. Error:** no bounded function has zero *set* `E`, but a bounded function `≢ 0` can vanish on `E`: `f((z₁+z₂)/2)(z₁-z₂)²`, if the `a_i` are zeros of some `f ≢ 0` in `L²(𝔻) ∩ H(𝔻)` (`example_finiteArea_vanishing`; the zeros of the function of `exists_amar_function` are such a sequence: `∑(1-|a_i|)^{3/2} < ∞` by a direct computation, not formalized).
- **Proposition 3.1. Error in the proof:** `ρ₁ρ₂ ≃ min` is false; the argument works with the exponent `4/α`.
- **Proposition 3.2. Misprint in the hypotheses:** the right sides must be `log(e/(1-|z|))`; as printed they are `≤ 0` and force `Θ = 0`.
- **Lemma 3.3. Errors:** the sign of `θ₁₂`, the constant `π/2`, some squares.
- **Proposition 3.2, proof. Errors:** in the integrability condition on `θ₁₂` (p. 89) the exponents are `α+1`; the comparison of p. 90 is false for `ζ₁` near `∂D_{z₁}`.
- **Theorem 3.4, proof. Simplification:** the pointwise bound `ρ(ζ_j) ≤ 2|1-ζ̄_j z_j|` holds everywhere, and the auxiliary point `λ` is not needed.
- The function `g` with `∫|g'| = ∞` is constructed with Rudin-Shapiro polynomials.
- **§1, (34)-(35). Misprints:** (34) lacks the constant `1/π²` and has `u_z∘τ_z` for `u∘τ_z`; `R[u]` lacks `1/π²`; the `δ₀` term of (35) has `i/2`, not `i/2π`; `θ₂₂(D_{z₁},z₂)` for `θ₁₁`; the approximating `u_n` must be plurisubharmonic.
- **§1. Misprints:** `∂∂̄` for `i∂∂̄` in several formulas; `T̄₁T̄₂` for `T̄₁T₂` and reference (14) for the large part; the references to the small and the large part are exchanged after Lemma 1.7; the exponent `p-1` of `μ(D_ζ)` is missing twice; an integral in `z₂` is missing in the last estimate; `D_z` for `D` in Proposition 1.6; in the sufficiency, `P̄₁M₂` for `M₁P̄₂`.
- **Proposition 1.5. Errors:** the area of `D_{z₁}(ε)` lacks `π`, and the bound `1/9` must be a constant depending on `ε, δ`.
- **Proposition 1.6, Lemma 1.7. Misprints:** `≤` for `≲` (means over pseudo-hyperbolic discs); the radius `δ < ε` was not defined.
- **§2, introduction. Misprints:** the condition `r < |z_i|` is missing in the set of Zarantonello; the inner function must not be a *finite* Blaschke product.
- **Lemma 2.4, proof. Misprint:** `t₁` for `t` as upper limit of an integral.
- **Lemma 2.5. Gap:** the orientation of `Δ` is not stated (the boundary of `{|ζ₂|<|ζ₁|}`). **Proof, errors:** `I₁K₁` for `I₁K₂`; the kernel of `K` has `ζ-z` for `z-ζ`; the third and fourth terms of each bracket of `m₀` have the wrong sign (they cancel on `T²`).
- **Lemma 2.6. Misprints:** a factor 2 in the bound `u^ε ≤ (log 2/π)(sup ∫θ₁₁ + sup ∫θ₂₂)`; a parenthesis in (72).
- **Lemma 2.7. Gap:** the normalization of `dσ` is not said; (74) holds for `dθ`, not for the normalized measure.
- **Proposition 3.2, proof. Gap:** the step from `β > α+2` to the hypotheses with `α`. **Misprints, also in the example:** `≤` for `≲`.
- **Lemma 3.3, proof. Error:** a minus sign is missing in `∂̄₂∂₁u_ε`.
- **Theorem 3.4. Misprint and gap:** the integrand of the hypothesis is in `ζ`; the conditions on `θ₁₁`, `θ₂₂` of Proposition 3.2 were not checked.

## Chapter 3
- **Theorem 3.4 a). Misprint:** "per a tota `r < 1` i `δ > 0`" must be "per a alguna". As printed the statement is not false but empty: `Δ̃φ` is bounded, so no sequence satisfies the condition for every `δ`.
- **Theorem 4.2. Restriction:** formalized in one variable, for `ψ = ψ₀ + ∑_{s∈S} log|z-s|²` with `ψ₀ ∈ C²(ℂ)` and `S` finite, smooth data with compact support, and radius 1 in `ψ̃`. The supremum `ψ̃` is taken off the poles; the statement of MR1340337 uses there the value `log 0 = 0` of Lean, which weakens it (found in the review rv10, and repaired).
- **Theorem 4.3. Misprint:** `F²_φ` for `F^p_φ`.
- **Proposition 4.4. Error:** signs of the exponents.
- **Theorem 4.5. Error:** the factor `(1-|z_j|²)` in the condition on the data must be removed. With it the statement is false for every weight and every infinite uniformly separated sequence (`theorem4_5_printed_false`), with the hypothesis of 3.4 a) corrected.
- **§6, norm of `B^p_α`. Misprint:** the exponent `1/p` is missing.
- **Lemma 6.4. Gap:** the proof uses the bound of Lemma 6.2 for each term, not for the sum in `ℓ^p`; the constant depends on the separation. In the formal proof the hypotheses `δ ≤ 1` and `h ≤ δ/4` are not needed.
- **Lemma 6.5. Gap:** the integral that replaces the sum loses a factor `2^{1+ε}`; the constant is still uniform.
- **Theorem 6.1, proof. Gap:** the perturbation is not defined at `a = 0` (only the points with `|a| > 1/2` are moved); the bound `((α+1)/p) log 1/(1-r)` needs Jensen's inequality.
- **§3, constant `c_r`. Error:** the density of `dλ` is `(1-ρ²)⁻²`, and the closed formula is wrong; `c_r / log(1/(1-r)) → 1` is right.
- **Theorem 2.3, proof. Errors:** `U(z_j) = 0` needs the weight `e^{-ψ}`, not `e^{-φ}`; `G[Δφ]` must be compared with its value at `z_j`; a factor `π` in (88). **Gaps, sampling (also in 3.3):** smoothing `ν` loses mass at the edge of the kernel, a continuous majorant is needed; the upper inequality uses that the Laplacian is bounded.
- **Theorem 2.4, proof. Error:** the Riesz formula for `φ - φ_r` has the wrong sign and lacks two terms.
- **Theorem 3.3, proof. Errors:** `ν' ⋆ E` need not converge; a factor `1/(1-|z|²)` and the bound of `∂g_r`; wrong references to 3.4. **Theorem 3.4, proof. Gap:** `z ↦ φ_z(ζ)` is not an automorphism.
- **Theorem 4.1, proof. Errors:** `ψ = φ + πv`, and `φ_r` for `φ` with the averaged hypothesis; some exponents.
- **Theorem 4.3, proof. Error:** the weight is `(2/p)φ + πv`, and the estimate with `ψ̃` does not give `f ∈ F^p_φ`; `ψ̃` must be replaced by `(2/p)φ`. The formal proof uses MR1655834, for `1 ≤ p < ∞`.
- **Proposition 4.4. Clarification:** formalized for every subharmonic `ψ ≢ -∞` with `Δψ ≥ δ` in the sense of distributions, and with any radius `r` in `ψ̃` (`proposition4_4_subharmonic`); the constant depends on `p`, `δ`, `r`. The thesis proves it by interpolation, which needs the canonical
  solution for the weight; for a general weight the formal proof regularizes `ψ` and passes to the limit, so the solution need not be the canonical one.
- **Theorem 4.5, proof. Gap:** the weight has logarithmic poles, and Theorem 4.6 is for smooth weights.
- **Proposition 6.3. Clarification:** the separation constant is `1/(KM(Γ))` with the `K` of Lemma 6.2.

## Simplifications in the formal proofs
The statements are those of the thesis (corrected as above); these proofs differ from the ones of the thesis or of the references.
- **Ch. 1, Theorem 4.1.** `T_ν = π J* J`, with `J : A² → L²(ν)` the inclusion, so that `T_ν ∈ S_p` iff `J ∈ S_{2p}`.
- **Ch. 1, §7.** That `AB_p` is larger than `B_p` for `p > 1` is stated in the thesis without proof; the example used is `exp((1-z)^{-2/p})`.
- **Ch. 2, Lemma 2.4.** The thesis applies the `C²` formula of Lemma 2.7 to `log|h|`. The formal proof applies Jensen's formula in each variable: on a torus `T_a × T_b` of the curve it gives `F(t,b) ≥ F(a,b) - M log⁺(a/t)`, and no local integrability of `log|h|` is needed.
- **Ch. 2, Lemma 2.6.** The `L¹` bound is `∫_{D²}U = ∫₀¹ t X_t(U) dt`, with `X_t` the integral over `(D_t × T_t) ∪ (T_t × D_t)`, and Lemma 2.7 with `r₀ = t`, `r = 1`. The constant is 12.
- **Ch. 2, Theorem 2.1'.** The solutions of the dilated currents converge along one ultrafilter, without diagonal subsequences.
- **Ch. 2, Theorem 2.8.** Radial test functions give the derivative of the circle integrals in the sense of distributions, without mollifying `u`; semicontinuity and the area mean inequality give the formula on every circle.
- **Ch. 2, the variety of infinite area.** The thesis quotes Frostman's theorem. The formal proof is elementary: if `∫|g'|² < ∞`, then `g` is little Bloch, Parseval's identity for `g ∘ φ_z` gives `|g| → 1` uniformly at the circle, and `g` is a finite Blaschke product.
- **Ch. 2, Amar's example.** The function is `f(z) = ∏(1 + c z^{4^k})`, `1 < c < √3`.
- **Ch. 3, Theorem 3.5 (Ohsawa).** The case of smooth weights and mollification; the functions `1_{D_{r_n}} U_n e^{-ψ_n/2}(1-|z|²)^{-1/2}` are bounded in one space `L²(ℂ)`, and one weak limit gives the solution, with the constant `2/δ + 4/δ²`.
