# Notebook: errors, clarifications and simplifications

Numbers are those of the PDF of the thesis. "Error" is a false statement or step, "gap" a missing argument, "misprint" the rest.
The details and the corrected arguments are in the documents of `blueprint/`. The list grows with the work.

## Chapter 0
- **Definition 1.1. Misprint:** "Ω ⊂ X" must be `X ⊂ Ω`.
- **Theorem 1.2, proof. Sign:** `g_i = ∑ρ_k f_{ki}` gives `g_i - g_j = -f_{ij}`; it must be `∑ρ_k f_{ik}`.
- **§3. Misprints:** `∂∂̄|f_i/f_j| = 0` must be `∂∂̄ log|f_i/f_j| = 0`; the current of the bidisc is written without the factor `i`.
- **Theorem 3.2, proof. Misprint:** `μ` is pluriharmonic, not only plurisubharmonic; `u` must be real.
- **Theorem 1.3. Restriction and new proof:** formalized in the bidisc, the only case used, for divisors given by a Cousin datum, with Cousin's original method.

## Chapter 1
- **Theorem 4.1, item 4. Error.** With the area measure it is false: for `μ = dm` the operator is `T_μ = π Id`, not compact, and item 1 holds for every `p`. It is true with the invariant measure `(1-|z|²)⁻² dm` in items 1 and 5. As printed, (4) still implies the other items.
- **Theorem 4.1, item 5. Error** for `p = 1`: (1) does not imply (5) (counterexample formalized in MR1612330). It is true for `p > 1`.
- **§4, misprint:** the symbol of Berezin is `⟨T k_z, k_z⟩` only up to the factor `π`, with the inner product of `L²(dm)`.
- **Lemma 8.2. Gap:** it needs `1 < p` and `0 < α < n`.
- **Lemma 9.3. Gap:** the constant depends on `p`.
- **Proposition 9.6. Error:** false for `f = 1`; a condition at infinity is needed.
- **Proof of Theorem 6.1. Gap:** the argument with moments covers only integer `p`.
- Misprint: the constant of the kernel is `1/4π`, not `1/2π`, with the standard Laplacian.

## Chapter 2
- **§1, kernels (32)-(33). Error of sign** in the kernel `k`; and `L[∂∂̄u]` must be `L[i∂∂̄u]`. The constant of the projection `Π` is `1/π²`.
- **Lemma 1.7. Gap:** it needs `p > 1`.
- **Lemma 2.4. Clarification:** `M, N ≥ 0`; the mass of a slice is `π/2` times the number of zeros.
- **Lemma 2.5, (71), (72). Error of sign** in the term with `Δ`. New proof with Fourier series on the torus.
- **Lemma 2.6. Errors and gaps:** the cut-off needs the factor `ε⁻⁴`; `θ₁₁(z₁,ζ₁)` must be `θ₂₂(z₁,ζ₂)`; a conjugate is missing; the reduction to `Θ = 0` near `0` is not justified.
- **Lemma 2.7. Misprints** in the proof: a factor 4, `D_t × D_t`, the inner integral.
- **Theorem 2.1'. Clarification:** `Θⁿ` must be the pull-back.
- **Proposition 2.2. New proof** in `Dⁿ`, with Hankel determinants and the Laurent projection; it also gives the theorem of Rudin that the thesis quotes.
- **Theorem 2.3. Clarification:** `h ≢ 0` and `r ≥ 0` are tacit. The proof is correct; the formal proof uses a factorization without common factors instead of irreducible components.
- **Example of a divisor of finite area. Error:** false as worded.
- **Proposition 3.1. Error in the proof:** `ρ₁ρ₂ ≃ min` is false; the argument works with the exponent `4/α`.
- **Proposition 3.2. Error:** the right sides must be `log(e/(1-|z|))`.
- **Lemma 3.3. Errors:** the sign of `θ₁₂`, the constant `π/2`, some squares.
- **Theorem 3.4, proof. Errors:** the exponent on p. 89 is `α+1`; the comparison of p. 90 is false near `∂D_z`. In the formal proof the pointwise bound `ρ(ζ_j) ≤ 2|1-ζ̄_j z_j|` holds everywhere, and the auxiliary point `λ` is not needed.
- The function `g` with `∫|g'| = ∞` is constructed with Rudin-Shapiro polynomials.

## Chapter 3
- **3.4 (a). Error:** "per a tota r" must be "per a alguna r".
- **Theorem 4.3. Misprint:** `F²_φ` for `F^p_φ`.
- **Proposition 4.4. Error:** signs of the exponents.
- **Theorem 4.5. Misprint:** a superfluous factor.
- **§6, norm of `B^p_α`. Misprint:** the exponent `1/p` is missing.
- **Lemma 6.4. Gap:** the proof uses the bound of Lemma 6.2 for each term, not for the sum in `ℓ^p`; the constant depends on the separation. In the formal proof the hypotheses `δ ≤ 1` and `h ≤ δ/4` are not needed.
- **Lemma 6.5. Gap:** the integral that replaces the sum loses a factor `2^{1+ε}`; the constant is still uniform.
- **Theorem 6.1, proof. Gap:** the perturbation is not defined at `a = 0` (only the points with `|a| > 1/2` are moved); the bound `((α+1)/p) log 1/(1-r)` needs Jensen's inequality.
