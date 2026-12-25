/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Disc.Theorem3Interp
import BerndtssonOrtegaCerda.Disc.Theorem3Sampling
import BerndtssonOrtegaCerda.Disc.Theorem4
import BerndtssonOrtegaCerda.Uniform.TheoremFProof
import BerndtssonOrtegaCerda.Uniform.Theorem6Unconditional

/-!
# Chapter 3 of the thesis: interpolation and sampling in the disc and in uniform norms

Restatements, with the numbers of the thesis, of results of chapter 3 that are proved in the
library `BerndtssonOrtegaCerda` (formalization of Berndtsson – Ortega-Cerdà).  The rest of the
chapter is in `Chapter3/Interpolation` and `Chapter3/Bergman`.

Notation of the library.  `BOC.lap φ = ∂²φ/∂z∂z̄` (the convention of chapter 3),
`BOC.invLap φ = (1 - |z|²)² lap φ`, `F²_φ(𝔻)` is `BOC.MemBergman φ` with the norm
`∫ |f|² e^{-φ} / (1 - |z|²) dm`.  `BOC.GoodDiskWeight φ` says that `φ ∈ C²(𝔻)` is subharmonic with
bounded invariant Laplacian.  `BOC.nuConvXi Γ r` is `ν ⋆ ξ_r`, with `ν = π ∑ (1 - |z_j|²)² δ_{z_j}`,
and `BOC.invConvXi f r` is `f ⋆ ξ_r`.  So `BOC.IsDiskThin`, `BOC.IsDiskDense` are "thin" (*minsa*)
and "dense" with respect to `Δ̃φ`.  Sequences are sets (no repeated points).

## Implementation notes

* CORRECTION (Theorem 3.4 a)): "for every `r < 1` and `δ > 0`" must be "for some".
* CORRECTION (Theorem 4.5): the factor `(1 - |z_j|²)` in the condition on the data must be removed
  (`theorem4_5_printed_false`).
* Theorem 3.5 is proved for `C²` weights only (the thesis takes any subharmonic weight).
* Theorem 4.2 is proved in one variable, for weights with finitely many logarithmic poles and with
  the supremum of the weight taken over discs of radius `1`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace Tesi.Chapter3

open BOC

/-- **Theorem 3.3 a).** If `φ ∈ C²(𝔻)` is subharmonic with `Δ̃φ` bounded, a uniformly separated
`Γ` which is thin with respect to `Δ̃φ` is interpolating for `F²_φ(𝔻)`. -/
theorem theorem3_3a (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThin φ Γ) : IsDiskInterpolating φ Γ :=
  theorem3a φ hφ Γ hΓ ht

/-- **Theorem 3.3 b).** Under the same assumptions on `φ`, a uniformly separated `Γ` which is dense
with respect to `Δ̃φ` is sampling for `F²_φ(𝔻)`. -/
theorem theorem3_3b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDense φ Γ) : IsDiskSampling φ Γ :=
  theorem3b φ hφ Γ hΓ hd

/-- **Theorem 3.4 a)** (corrected). A uniformly separated `Γ` with
`ν ⋆ ξ_r < Δ̃φ ⋆ ξ_r - δ` on `𝔻` for *some* `r < 1` and `δ > 0` is interpolating for `F²_φ(𝔻)`.
The thesis says "for every `r` and `δ`". -/
theorem theorem3_4a (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThinAvg φ Γ) : IsDiskInterpolating φ Γ :=
  theorem4a φ hφ Γ hΓ ht

/-- **Theorem 3.4 b).** A uniformly separated `Γ` with `ν ⋆ ξ_r > Δ̃φ ⋆ ξ_r + δ` on `𝔻` for some
`r < 1` and `δ > 0` is sampling for `F²_φ(𝔻)`. -/
theorem theorem3_4b (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (hd : IsDiskDenseAvg φ Γ) : IsDiskSampling φ Γ :=
  theorem4b φ hφ Γ hΓ hd

/-- **Theorem 3.5.** (Ohsawa), for `C²` weights: if `Δ̃ψ ≥ δ > 0` on `𝔻`, then `∂̄U = g` (in the
sense of distributions) has a solution with
`∫ |U|² e^{-ψ} / (1 - |z|²) ≤ C_δ ∫ |g|² e^{-ψ} (1 - |z|²)`, `C_δ = 2/δ + 4/δ²`, whenever the right
side is finite. -/
theorem theorem3_5 {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ 𝔻)
    (hδψ : ∀ z ∈ 𝔻, δ ≤ invLap ψ z) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol 𝔻 U g :=
  theoremE hδ hψ hδψ hg hfin

/-- **Theorem 4.2.** (Berndtsson), in one variable, for `ψ = ψ₀ + ∑_{s ∈ S} log |z - s|²` with
`ψ₀ ∈ C²`, `Δψ₀ ≥ δ > 0` and `S` finite: there is `C`, depending only on `δ`, such that the
`L²(e^{-ψ})`-minimal solution `u` of `∂̄u = f`, `f` smooth with compact support, satisfies
`|u| e^{-ψ̃/2} ≤ C sup |f| e^{-ψ/2}` a.e., with `ψ̃(z) = sup_{|ζ - z| < 1} ψ(ζ)`. -/
theorem theorem4_2 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (ψ₀ : ℂ → ℝ) (S : Finset ℂ), ContDiff ℝ 2 ψ₀ → (∀ z, δ ≤ lap ψ₀ z) →
      ∀ (f u : ℂ → ℂ) (B : ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        (∀ z, ‖f z‖ * Real.exp (-logPoleWeight ψ₀ S z / 2) ≤ B) →
        IsCanonicalSol Set.univ (logPoleWeight ψ₀ S) u f →
        ∀ᵐ z, ‖u z‖ * Real.exp (-supBall (logPoleWeight ψ₀ S) 1 z / 2) ≤ C * B :=
  theoremF_holds δ hδ

/-- **Theorem 4.5** (corrected). If `Γ` satisfies the hypothesis of Theorem 3.4 a), then `Γ` is
interpolating for `BF_φ(𝔻)`: for every datum with `sup |c_j|² e^{-φ(z_j)} < ∞` there is
`f ∈ H(𝔻)` with `sup |f|² e^{-φ} < ∞` and `f(z_j) = c_j`.  The thesis puts a factor `1 - |z_j|²`
in the condition on the data; then the statement is false (`theorem4_5_printed_false`). -/
theorem theorem4_5 (φ : ℂ → ℝ) (hφ : GoodDiskWeight φ) (Γ : Set ℂ) (hΓ : IsDiskSeparated Γ)
    (ht : IsDiskThinAvg φ Γ) : IsDiskBFInterpolating φ Γ :=
  theorem6 φ hφ Γ hΓ ht

/-- **Theorem 4.5**, the statement as printed is false: for any weight `φ` and any infinite
uniformly separated `Γ` there is a datum with `sup |c_j|² e^{-φ(z_j)} (1 - |z_j|²) < ∞` that has no
interpolating function in `BF_φ(𝔻)`. -/
theorem theorem4_5_printed_false (φ : ℂ → ℝ) {Γ : Set ℂ} (hΓ : IsDiskSeparated Γ)
    (hinf : Γ.Infinite) :
    ¬ ∀ c : ℂ → ℂ, (∃ C : ℝ, ∀ z ∈ Γ, ‖c z‖ ^ 2 * Real.exp (-φ z) * (1 - ‖z‖ ^ 2) ≤ C) →
      ∃ f : ℂ → ℂ, MemDiskBF φ f ∧ ∀ z ∈ Γ, f z = c z := by
  intro H
  obtain ⟨hD, ε, hε, hsep⟩ := hΓ
  have h1 : ∀ z ∈ Γ, 0 < 1 - ‖z‖ ^ 2 := fun z hz ↦ by
    have : ‖z‖ < 1 := by simpa using hD hz
    nlinarith [norm_nonneg z]
  set c : ℂ → ℂ := fun z ↦ (Real.sqrt (Real.exp (φ z) / (1 - ‖z‖ ^ 2)) : ℝ) with hc
  have hc2 : ∀ z ∈ Γ, ‖c z‖ ^ 2 * Real.exp (-φ z) = (1 - ‖z‖ ^ 2)⁻¹ := fun z hz ↦ by
    have := h1 z hz
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), Real.exp_neg]
    field_simp
  obtain ⟨f, ⟨-, C, hC⟩, hf⟩ := H c ⟨1, fun z hz ↦ by
    rw [hc2 z hz, inv_mul_cancel₀ (h1 z hz).ne']⟩
  -- the points of `Γ` stay in a compact disc
  have hC0 : 0 < C := by
    obtain ⟨z, hz⟩ := hinf.nonempty
    have := hC z (hD hz)
    rw [hf z hz, hc2 z hz] at this
    exact lt_of_lt_of_le (inv_pos.2 (h1 z hz)) this
  have hsub : Γ ⊆ closedBall 0 (Real.sqrt (1 - C⁻¹)) := fun z hz ↦ by
    have := hC z (hD hz)
    rw [hf z hz, hc2 z hz, inv_le_comm₀ (h1 z hz) hC0] at this
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨x, hx, hacc⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall _ _) hsub
  have hx1 : ‖x‖ < 1 := by
    rw [mem_closedBall_zero_iff] at hx
    refine hx.trans_lt ((Real.sqrt_lt' one_pos).2 ?_)
    have := inv_pos.2 hC0
    linarith
  -- two distinct points of `Γ` close to the accumulation point
  set η := ε * (1 - ‖x‖) / 4 with hη
  have hη0 : 0 < η := by
    have : 0 < 1 - ‖x‖ := by linarith
    positivity
  have hI := (accPt_iff_nhds.1 hacc)
  obtain ⟨a, ⟨ha1, ha⟩, hax⟩ := hI _ (ball_mem_nhds x hη0)
  obtain ⟨b, ⟨hb1, hb⟩, hbx⟩ := hI _ (ball_mem_nhds x (lt_min hη0 (dist_pos.2 hax)))
  have hab : a ≠ b := fun h ↦ by
    rw [← h, mem_ball] at hb1
    exact lt_irrefl _ (hb1.trans_le (min_le_right _ _))
  have h2 := hsep a ha b hb hab
  have haD : ‖a‖ < 1 := by simpa using hD ha
  have hbD : ‖b‖ < 1 := by simpa using hD hb
  have hden : 1 - ‖x‖ - η ≤ ‖1 - conj a * b‖ := by
    have h3 := norm_sub_norm_le (1 : ℂ) (conj a * b)
    rw [norm_one, norm_mul, Complex.norm_conj] at h3
    have h4 : ‖a‖ ≤ ‖x‖ + η := by
      have := norm_le_norm_add_norm_sub' a x
      rw [mem_ball, dist_eq_norm] at ha1
      linarith
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hηx : η ≤ (1 - ‖x‖) / 4 * ε := le_of_eq (by rw [hη]; ring)
  have hε1 : ε < 1 := by
    have h5 : pseudoHyp a b < 1 := by
      have hadisc : a ∈ OC.𝔻 := hD ha
      have hbdisc : b ∈ OC.𝔻 := hD hb
      have := OC.mobius_mem_disc hadisc hbdisc
      simpa [pseudoHyp, BOC.mobius, OC.mobius] using this
    exact h2.trans_lt h5
  have hnum : ‖a - b‖ < 2 * η := by
    have h6 := dist_triangle_right a b x
    rw [mem_ball] at ha1 hb1
    have h7 := hb1.trans_le (min_le_left _ _)
    rw [← dist_eq_norm]
    linarith
  have hden0 : 0 < ‖1 - conj a * b‖ := by
    refine lt_of_lt_of_le ?_ hden
    nlinarith
  rw [pseudoHyp, BOC.mobius, norm_div, le_div_iff₀ hden0] at h2
  have h8 := (mul_le_mul_of_nonneg_left hden hε.le).trans h2
  nlinarith

end Tesi.Chapter3
