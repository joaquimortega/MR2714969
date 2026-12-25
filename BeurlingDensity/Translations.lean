/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Translations.WeakLimitLapAux

/-!
# M05 — Growth-normalized translates `φ_ζ` and the isometric translation operator `T_ζ`

Formalization of the first half of §4 (pp. 254–255) and the growth normalization at the start of §3
(pp. 250–251), using the corrected sign convention `Δ φ_ζ(z) = Δφ(z + ζ)` and
`(T_ζ f)(z) = e^{q(z, ζ)} f(z + ζ)` so that `Γ - ζ` pairs with `φ_ζ` (NOTEBOOK N-09).

See `blueprint/M05_Translations.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Public Theorems -/

/-- The translated potential `φ_ζ = phiTrans μ ζ` is a bounded-Laplacian weight with Laplacian
`translateMeasure μ ζ` and the same bounds `m, M`. -/
theorem phiTrans_isBoundedLapWeight {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    IsBoundedLapWeight (phiTrans μ ζ) (translateMeasure μ ζ) m M :=
  phiTrans_isBoundedLapWeight_aux hφ ζ

/-- Uniform growth bound `|φ_ζ(z)| ≤ C M (1 + |z|² log⁺ |z|)` (pp. 251, 254). -/
theorem phiTrans_growth {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ z : ℂ,
      |phiTrans μ ζ z| ≤ C * M * (1 + ‖z‖ ^ 2 * Real.log (max 1 ‖z‖)) :=
  phiTrans_growth_aux hφ

/-- Uniform equicontinuity (Lipschitz bound on every disc `closedBall 0 R`) of the family
`{phiTrans μ ζ : ζ ∈ ℂ}`. -/
theorem phiTrans_equicontinuous {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ ζ : ℂ, ∀ z w : ℂ, z ∈ closedBall 0 R → w ∈ closedBall 0 R →
      |phiTrans μ ζ z - phiTrans μ ζ w| ≤ L * dist z w :=
  phiTrans_equicontinuous_aux hφ hR

/-- Existence of the isometric translation operator `(T_ζ f)(z) = e^{q(z)} f(z + ζ)` from `𝓕^p_φ`
onto `𝓕^p_{φ_ζ}`, mapping `Γ` to `Γ - ζ` (pp. 254–255, corrected sign, NOTEBOOK N-09). -/
theorem exists_translation_holo {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z : ℂ, (q z).re = phiTrans μ ζ z - φ (z + ζ) := by
  let u : ℂ → ℝ := fun z ↦ phiTrans μ ζ z - φ (z + ζ)
  have hu_cont : Continuous u :=
    (continuous_phiTrans hφ ζ).sub
      (hφ.subharmonic.continuous.comp (continuous_id.add continuous_const))
  have hu_harm : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ z, u z * paperLap χ z = 0 := by
    intro χ hχ hχc
    have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
    have hχlap_cont : Continuous (paperLap χ) := continuous_paperLap hχ2
    have hχlap_cs : HasCompactSupport (paperLap χ) := hasCompactSupport_paperLap hχc
    have hi1 : Integrable (fun z ↦ phiTrans μ ζ z * paperLap χ z) volume :=
      ((continuous_phiTrans hφ ζ).mul hχlap_cont).integrable_of_hasCompactSupport hχlap_cs.mul_left
    have hi2 : Integrable (fun z ↦ φ (z + ζ) * paperLap χ z) volume :=
      ((hφ.subharmonic.continuous.comp (continuous_id.add continuous_const)).mul
        hχlap_cont).integrable_of_hasCompactSupport hχlap_cs.mul_left
    have h_trans := (phiTrans_isBoundedLapWeight hφ ζ).subharmonic.laplacian_eq χ hχ hχc
    have h_map : ∫ w, χ w ∂(translateMeasure μ ζ) = ∫ w, χ (w - ζ) ∂μ := by
      have := hφ.subharmonic.locallyFinite
      refine integral_map (measurable_id.sub_const ζ).aemeasurable
        hχ.continuous.aestronglyMeasurable
    let χ' : ℂ → ℝ := fun w ↦ χ (w - ζ)
    have hχ'_cd : ContDiff ℝ (⊤ : ℕ∞) χ' := hχ.comp (contDiff_id.sub contDiff_const)
    have hχ'_cs : HasCompactSupport χ' := hχc.comp_homeomorph (Homeomorph.subRight ζ)
    have h_phi : ∫ z, φ (z + ζ) * paperLap χ z = ∫ w, χ' w ∂μ := by
      have h_lap_sub : ∀ z, paperLap χ z = paperLap χ' (z + ζ) := fun z ↦ by
        simp only [χ', paperLap_eq_boc_lap, BOC.lap_comp_sub, add_sub_cancel_right]
      simp_rw [h_lap_sub]
      rw [integral_add_right_eq_self (fun w ↦ φ w * paperLap χ' w) ζ]
      exact hφ.subharmonic.laplacian_eq χ' hχ'_cd hχ'_cs
    simp_rw [u, sub_mul]
    rw [integral_sub hi1 hi2, h_trans, h_map, h_phi, sub_self]
  obtain ⟨Q, hQ_diff, hQ_re⟩ := conv_kernel_eq_of_weakly_harmonic hu_cont hu_harm zero_lt_one
  refine ⟨Q, hQ_diff, fun z ↦ ?_⟩
  rw [hQ_re z]
  have h_eq_all : ∀ δ : ℝ, 0 < δ →
      ∫ w, u w * BOC.kernel ((δ / 2) ^ 2) (δ ^ 2) (z - w) =
        ∫ w, u w * BOC.kernel ((1 / 2) ^ 2) (1 ^ 2) (z - w) := by
    intro δ hδ
    obtain ⟨Qδ, hQδ_diff, hQδ_re⟩ := conv_kernel_eq_of_weakly_harmonic hu_cont hu_harm hδ
    calc ∫ w, u w * BOC.kernel ((δ / 2) ^ 2) (δ ^ 2) (z - w)
        = ∫ y, (∫ w, u w * BOC.kernel ((δ / 2) ^ 2) (δ ^ 2) (y - w)) *
            BOC.kernel ((1 / 2) ^ 2) (1 ^ 2) (z - y) :=
          (conv_kernel_reproducing hQδ_diff hQδ_re zero_lt_one z).symm
      _ = ∫ y, (∫ w, u w * BOC.kernel ((1 / 2) ^ 2) (1 ^ 2) (y - w)) *
            BOC.kernel ((δ / 2) ^ 2) (δ ^ 2) (z - y) :=
          conv_kernel_comm hu_cont hδ zero_lt_one z
      _ = ∫ w, u w * BOC.kernel ((1 / 2) ^ 2) (1 ^ 2) (z - w) :=
          conv_kernel_reproducing hQ_diff hQ_re hδ z
  let ε : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have h_lim := tendsto_conv_kernel hu_cont z hε_pos tendsto_one_div_add_atTop_nhds_zero_nat
  have h_const : (fun n ↦ ∫ w, u w * BOC.kernel ((ε n / 2) ^ 2) (ε n ^ 2) (z - w)) =
      fun _ ↦ ∫ w, u w * BOC.kernel ((1 / 2) ^ 2) (1 ^ 2) (z - w) :=
    funext fun n ↦ h_eq_all (ε n) (hε_pos n)
  rw [h_const] at h_lim
  exact (tendsto_nhds_unique h_lim tendsto_const_nhds).symm

private lemma translation_isometry_pt {φ : ℂ → ℝ} {μ : Measure ℂ} {ζ : ℂ} {q : ℂ → ℂ}
    (hq : ∀ z : ℂ, (q z).re = phiTrans μ ζ z - φ (z + ζ)) (f : ℂ → ℂ) (z : ℂ) :
    ‖Complex.exp (q z) * f (z + ζ)‖ * Real.exp (-phiTrans μ ζ z) =
      ‖f (z + ζ)‖ * Real.exp (-φ (z + ζ)) := by
  rw [norm_mul, Complex.norm_exp, hq z, mul_right_comm _ ‖f (z + ζ)‖, ← Real.exp_add,
    mul_comm _ ‖f (z + ζ)‖]
  congr 2; ring

private lemma translation_isometry_fockNorm {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {ζ : ℂ} {q : ℂ → ℂ}
    (hq_diff : Differentiable ℂ q) (hq : ∀ z : ℂ, (q z).re = phiTrans μ ζ z - φ (z + ζ))
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm (phiTrans μ ζ) p (fun z ↦ Complex.exp (q z) * f (z + ζ)) = fockNorm φ p f := by
  have h_pt := translation_isometry_pt hq f
  by_cases hp : p = ∞
  · simp only [fockNorm, hp, ↓reduceIte]
    simp_rw [h_pt]
    exact (Equiv.addRight ζ).iSup_congr fun _ ↦ rfl
  · simp only [fockNorm, hp, ↓reduceIte]
    let F₁ : ℂ → ℂ := fun z ↦
      (Complex.exp (q z) * f (z + ζ)) * (Real.exp (-phiTrans μ ζ z) : ℂ)
    let F₂ : ℂ → ℂ := fun w ↦ f w * (Real.exp (-φ w) : ℂ)
    let G : ℂ → ℂ := fun z ↦
      Complex.exp (q z + ((φ (z + ζ) - phiTrans μ ζ z : ℝ) : ℂ))
    let G_inv : ℂ → ℂ := fun z ↦
      Complex.exp (-(q z + ((φ (z + ζ) - phiTrans μ ζ z : ℝ) : ℂ)))
    have hG_cont : Continuous G := by
      refine Complex.continuous_exp.comp (hq_diff.continuous.add ?_)
      exact Complex.continuous_ofReal.comp
        ((hφ.subharmonic.continuous.comp (continuous_id.add continuous_const)).sub
          (continuous_phiTrans hφ ζ))
    have hGinv_cont : Continuous G_inv := by
      refine Complex.continuous_exp.comp (Continuous.neg (hq_diff.continuous.add ?_))
      exact Complex.continuous_ofReal.comp
        ((hφ.subharmonic.continuous.comp (continuous_id.add continuous_const)).sub
          (continuous_phiTrans hφ ζ))
    have hF₁_eq : F₁ = fun z ↦ G z * F₂ (z + ζ) := funext fun z ↦ by
      dsimp [F₁, F₂, G]
      rw [Complex.ofReal_exp, Complex.ofReal_exp]
      have hexp : Complex.exp ((-phiTrans μ ζ z : ℝ) : ℂ) =
          Complex.exp ((φ (z + ζ) - phiTrans μ ζ z : ℝ) : ℂ) *
            Complex.exp ((-φ (z + ζ) : ℝ) : ℂ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]
      calc Complex.exp (q z) * f (z + ζ) *
            (Complex.exp ((φ (z + ζ) - phiTrans μ ζ z : ℝ) : ℂ) *
              Complex.exp ((-φ (z + ζ) : ℝ) : ℂ))
          = (Complex.exp (q z) * Complex.exp ((φ (z + ζ) - phiTrans μ ζ z : ℝ) : ℂ)) *
              (f (z + ζ) * Complex.exp ((-φ (z + ζ) : ℝ) : ℂ)) := by ring
        _ = Complex.exp (q z + ((φ (z + ζ) - phiTrans μ ζ z : ℝ) : ℂ)) *
              (f (z + ζ) * Complex.exp ((-φ (z + ζ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]
    have hF₂_eq : (fun z ↦ F₂ (z + ζ)) = fun z ↦ G_inv z * F₁ z := funext fun z ↦ by
      rw [congrFun hF₁_eq z, ← mul_assoc]
      dsimp [G_inv, G]
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have hmp := measurePreserving_add_right volume ζ
    have hemb : MeasurableEmbedding (fun z : ℂ ↦ z + ζ) :=
      (MeasurableEquiv.addRight ζ).measurableEmbedding
    have hae_iff : AEStronglyMeasurable F₁ volume ↔ AEStronglyMeasurable F₂ volume := by
      conv_rhs => rw [← hmp.aestronglyMeasurable_comp_iff hemb]
      constructor
      · intro h1
        change AEStronglyMeasurable (fun z ↦ F₂ (z + ζ)) volume
        rw [hF₂_eq]
        exact hGinv_cont.aestronglyMeasurable.mul h1
      · intro h2
        rw [hF₁_eq]
        exact hG_cont.aestronglyMeasurable.mul h2
    by_cases hf2 : AEStronglyMeasurable F₂ volume
    · have hf1 : AEStronglyMeasurable F₁ volume := hae_iff.mpr hf2
      have hf2ζ := (hmp.aestronglyMeasurable_comp_iff hemb).mpr hf2
      have hnorm : ∀ z, ‖F₁ z‖ = ‖(F₂ ∘ fun w ↦ w + ζ) z‖ := fun z ↦ by
        dsimp only [F₁, F₂, Function.comp_apply]
        simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [← norm_mul]
        exact h_pt z
      change eLpNorm F₁ p volume = eLpNorm F₂ p volume
      rw [eLpNorm_congr_norm_ae hf1 hf2ζ (ae_of_all _ hnorm)]
      exact eLpNorm_comp_measurePreserving hf2 hmp
    · have hf1 : ¬ AEStronglyMeasurable F₁ volume := fun h ↦ hf2 (hae_iff.mp h)
      change eLpNorm F₁ p volume = eLpNorm F₂ p volume
      rw [eLpNorm_of_not_aestronglyMeasurable hf1, eLpNorm_of_not_aestronglyMeasurable hf2]

private lemma translation_isometry_seqNorm {φ : ℂ → ℝ} {μ : Measure ℂ} {ζ : ℂ} {q : ℂ → ℂ}
    (hq : ∀ z : ℂ, (q z).re = phiTrans μ ζ z - φ (z + ζ))
    (p : ℝ≥0∞) (Γ : Set ℂ) (f : ℂ → ℂ) :
    seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) (fun z ↦ Complex.exp (q z) * f (z + ζ)) =
      seqNorm φ p Γ f := by
  let e : Γ ≃ ((· - ζ) '' Γ) :=
    { toFun := fun γ ↦ ⟨γ.1 - ζ, γ.1, γ.2, rfl⟩
      invFun := fun y ↦ ⟨y.1 + ζ, by
        rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy, sub_add_cancel]; exact hx⟩
      left_inv := fun γ ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  have he_pt : ∀ γ : Γ,
      ‖Complex.exp (q (e γ).1) * f ((e γ).1 + ζ)‖ * Real.exp (-phiTrans μ ζ (e γ).1) =
        ‖f γ.1‖ * Real.exp (-φ γ.1) := fun γ ↦ by
    simpa [e] using translation_isometry_pt hq f (γ.1 - ζ)
  by_cases hp : p = ∞
  · simp only [seqNorm, hp, ↓reduceIte]
    have h1 : (⨆ γ ∈ (· - ζ) '' Γ,
        ENNReal.ofReal (‖Complex.exp (q γ) * f (γ + ζ)‖ * Real.exp (-phiTrans μ ζ γ))) =
        ⨆ y : ((· - ζ) '' Γ),
          ENNReal.ofReal (‖Complex.exp (q y.1) * f (y.1 + ζ)‖ * Real.exp (-phiTrans μ ζ y.1)) :=
      iSup_subtype'
    have h2 : (⨆ γ ∈ Γ, ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ))) =
        ⨆ γ : Γ, ENNReal.ofReal (‖f γ.1‖ * Real.exp (-φ γ.1)) :=
      iSup_subtype'
    rw [h1, h2]
    exact e.symm.iSup_congr fun y ↦ by
      rw [← he_pt (e.symm y)]; simp
  · simp only [seqNorm, hp, ↓reduceIte]
    congr 1
    rw [← e.symm.tsum_eq (fun γ : Γ ↦
      ENNReal.ofReal (‖f γ.1‖ * Real.exp (-φ γ.1)) ^ p.toReal)]
    refine tsum_congr fun y ↦ ?_
    congr 2
    simpa [e] using he_pt (e.symm y)

/-- The translation operator `f ↦ (z ↦ exp (q z) * f (z + ζ))` is an isometry `𝓕^p_φ → 𝓕^p_{φ_ζ}`
preserving both `fockNorm` and `seqNorm` on `(· - ζ) '' Γ`. -/
theorem translation_isometry {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {ζ : ℂ} {q : ℂ → ℂ}
    (hq_diff : Differentiable ℂ q) (hq : ∀ z : ℂ, (q z).re = phiTrans μ ζ z - φ (z + ζ))
    (p : ℝ≥0∞) (Γ : Set ℂ) (f : ℂ → ℂ) :
    fockNorm (phiTrans μ ζ) p (fun z ↦ Complex.exp (q z) * f (z + ζ)) = fockNorm φ p f ∧
      seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) (fun z ↦ Complex.exp (q z) * f (z + ζ)) =
        seqNorm φ p Γ f ∧
      (MemFock (phiTrans μ ζ) p (fun z ↦ Complex.exp (q z) * f (z + ζ)) ↔ MemFock φ p f) := by
  have hfock := translation_isometry_fockNorm hφ hq_diff hq p f
  have hseq := translation_isometry_seqNorm hq p Γ f
  refine ⟨hfock, hseq, ?_⟩
  simp only [MemFock, hfock, and_congr_left_iff]
  intro _
  constructor
  · intro hT
    have hf_eq :
        f = fun w ↦ Complex.exp (-q (w - ζ)) * (Complex.exp (q (w - ζ)) * f ((w - ζ) + ζ)) := by
      ext w
      simp [← mul_assoc, ← Complex.exp_add]
    rw [hf_eq]
    exact ((hq_diff.comp (differentiable_id.sub_const ζ)).neg.cexp).mul
      (hT.comp (differentiable_id.sub_const ζ))
  · intro hf
    exact hq_diff.cexp.mul (hf.comp (differentiable_id.add_const ζ))

/-- Sampling is preserved with the exact same constant under translation `(Γ, φ) ↦ (Γ - ζ, φ_ζ)`. -/
theorem isSampling_translate_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) (p : ℝ≥0∞) (Γ : Set ℂ) (C : ℝ≥0) :
    (∀ f : ℂ → ℂ, MemFock φ p f →
      (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm φ p Γ f ≤ fockNorm φ p f) ∧
        fockNorm φ p f ≤ C * seqNorm φ p Γ f) ↔
    (∀ g : ℂ → ℂ, MemFock (phiTrans μ ζ) p g →
      (p ≠ ∞ → (C : ℝ≥0∞)⁻¹ * seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) g ≤
          fockNorm (phiTrans μ ζ) p g) ∧
        fockNorm (phiTrans μ ζ) p g ≤ C * seqNorm (phiTrans μ ζ) p ((· - ζ) '' Γ) g) := by
  obtain ⟨q, hq_diff, hq⟩ := exists_translation_holo hφ ζ
  let S : (ℂ → ℂ) → (ℂ → ℂ) := fun g w ↦ Complex.exp (-q (w - ζ)) * g (w - ζ)
  have hTS : ∀ g, (fun z ↦ Complex.exp (q z) * S g (z + ζ)) = g := fun g ↦ by
    ext z; simp [S, ← mul_assoc, ← Complex.exp_add]
  constructor
  · intro h g hg
    have hiso := translation_isometry hφ hq_diff hq p Γ (S g)
    rw [hTS g] at hiso
    obtain ⟨hfock, hseq, hmem⟩ := hiso
    have hS : MemFock φ p (S g) := hmem.mp hg
    simpa only [hfock, hseq] using h (S g) hS
  · intro h f hf
    obtain ⟨hfock, hseq, hmem⟩ := translation_isometry hφ hq_diff hq p Γ f
    have hT : MemFock (phiTrans μ ζ) p (fun z ↦ Complex.exp (q z) * f (z + ζ)) := hmem.mpr hf
    have hres := h (fun z ↦ Complex.exp (q z) * f (z + ζ)) hT
    rwa [hfock, hseq] at hres

/-- Quadratic normalization identity: `(μ + c·vol)_ζ` shifts `phiTrans` by `+ c |z|²` (used in
Proposition 4 and Lemma 8). -/
theorem phiTrans_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M c : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hc : 0 ≤ c) (ζ z : ℂ) :
    phiTrans (μ + ENNReal.ofReal c • volume) ζ z = phiTrans μ ζ z + c * ‖z‖ ^ 2 := by
  have hμ_eq : translateMeasure (μ + ENNReal.ofReal c • volume) ζ =
      translateMeasure μ ζ + ENNReal.ofReal c • volume := by
    unfold translateMeasure
    rw [Measure.map_add _ _ (by fun_prop : Measurable fun w : ℂ ↦ w - ζ),
      Measure.map_smul _ (by fun_prop : AEMeasurable (fun w : ℂ ↦ w - ζ) volume),
      (measurePreserving_sub_right volume ζ).map_eq]
  have hint1 := integrable_phiKernel_translateMeasure hφ ζ z
  have hint2 : Integrable (phiKernel z) (ENNReal.ofReal c • volume) :=
    (integrable_phiKernel_volume z).smul_measure ENNReal.ofReal_ne_top
  unfold phiTrans
  rw [hμ_eq, integral_add_measure hint1 hint2, integral_smul_measure, ENNReal.toReal_ofReal hc,
    smul_eq_mul, mul_add, mul_left_comm (2 / Real.pi) c, phiTrans_volume_zero z]

/-- Normal-family compactness (Arzelà–Ascoli) for `{phiTrans μ (a j)}`: every sequence has a
subsequence converging locally uniformly to a weight `ψ` satisfying `IsBoundedLapWeight ψ ν m M`
for some `ν`. -/
theorem exists_subseq_phiTrans_tendsto {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (a : ℕ → ℂ) :
    ∃ (σ : ℕ → ℕ) (ψ : ℂ → ℝ) (ν : Measure ℂ), StrictMono σ ∧
      TendstoLocallyUniformly (fun j ↦ phiTrans μ (a (σ j))) ψ atTop ∧
      IsBoundedLapWeight ψ ν m M := by
  let build := phiTransDiagBuild hφ a
  let τ_step (N : ℕ) : ℕ → ℕ :=
    (phiTransClosedBallStep hφ (N + 1) (fun j ↦ a ((build N).1 j))).1
  have hτ_mono : ∀ N, StrictMono (τ_step N) := fun N ↦
    (phiTransClosedBallStep hφ (N + 1) (fun j ↦ a ((build N).1 j))).2.2.1
  have h_build_succ : ∀ N, (build (N + 1)).1 = (build N).1 ∘ τ_step N := fun _ ↦ rfl
  let tailMap := phiTransTailMap hφ a
  have h_build_add : ∀ N d, (build (N + d)).1 = (build N).1 ∘ tailMap N d := fun N d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
        calc (build (N + (d + 1))).1 = (build (N + d + 1)).1 := rfl
          _ = (build (N + d)).1 ∘ τ_step (N + d) := h_build_succ (N + d)
          _ = (build N).1 ∘ tailMap N d ∘ τ_step (N + d) := by rw [ih]; rfl
          _ = (build N).1 ∘ tailMap N (d + 1) := rfl
  let σ : ℕ → ℕ := fun k ↦ (build k).1 k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    have hlt : k < τ_step k (k + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self k) ((hτ_mono k).id_le (k + 1))
    change (build k).1 k < (build (k + 1)).1 (k + 1)
    rw [h_build_succ k]
    exact (build k).2.2.1 hlt
  let idx (N k : ℕ) : ℕ := tailMap N (k - N) k
  have hσ_eq : ∀ N k, N ≤ k → σ k = (build N).1 (idx N k) := fun N k hNk ↦ by
    dsimp [σ, idx]
    have hk : N + (k - N) = k := Nat.add_sub_of_le hNk
    conv_lhs => rw [← hk]
    rw [h_build_add N (k - N)]
    dsimp only [Function.comp_def]
    rw [hk]
  have hidx_tendsto : ∀ N : ℕ, Tendsto (idx N) atTop atTop := fun N ↦ by
    rw [tendsto_atTop_atTop]
    intro M₀
    refine ⟨N + M₀, fun k hk ↦ ?_⟩
    have hNk : N ≤ k := by omega
    have hlt : ∀ m, N ≤ m → idx N m < idx N (m + 1) := fun m hm ↦ by
      rw [← (build N).2.2.1.lt_iff_lt, ← hσ_eq N m hm, ← hσ_eq N (m + 1) (by omega)]
      exact hσ_mono (Nat.lt_succ_self m)
    have hge : ∀ d, idx N (N + d) ≥ d := fun d ↦ by
      induction d with
      | zero => exact Nat.zero_le _
      | succ d ih =>
          have := hlt (N + d) (Nat.le_add_right N d)
          rw [Nat.add_assoc] at this
          omega
    have h1 := hge (k - N)
    rw [Nat.add_sub_of_le hNk] at h1
    omega
  classical
  have h_unif_N : ∀ N : ℕ, TendstoUniformlyOn (fun k ↦ phiTrans μ (a (σ k)))
      (fun z ↦ if hz : z ∈ closedBall (0 : ℂ) (N + 1) then (build N).2.1 ⟨z, hz⟩ else 0)
      atTop (closedBall (0 : ℂ) (N + 1)) := by
    intro N
    have hlim := ((build N).2.2.2.comp (hidx_tendsto N))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M₀, hM₀⟩ := hlim ε hε
    refine eventually_atTop.mpr ⟨max N M₀, fun k hk z hz ↦ ?_⟩
    have hNk : N ≤ k := le_of_max_le_left hk
    have hMk : M₀ ≤ k := le_of_max_le_right hk
    have hdist : dist
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun w : closedBall (0 : ℂ) (N + 1) ↦ phiTrans μ (a ((build N).1 (idx N k))) w.1,
            (continuous_phiTrans hφ (a ((build N).1 (idx N k)))).comp continuous_subtype_val⟩)
        (BoundedContinuousFunction.mkOfCompact (build N).2.1) < ε := hM₀ k hMk
    have hpt := (BoundedContinuousFunction.dist_coe_le_dist ⟨z, hz⟩).trans_lt hdist
    simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at hpt
    rw [dite_eq_left hz, dist_comm, hσ_eq N k hNk]
    exact hpt
  obtain ⟨ψ, hψ_tlu⟩ := exists_tendstoLocallyUniformly_of_closedBall (g := fun N z ↦
    if hz : z ∈ closedBall (0 : ℂ) (N + 1) then (build N).2.1 ⟨z, hz⟩ else 0) h_unif_N
  obtain ⟨ν, hν⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly_aux hφ hψ_tlu
  exact ⟨σ, ψ, ν, hσ_mono, hψ_tlu, hν⟩

/-- Any locally uniform limit of `phiTrans μ (a j)` is a bounded-Laplacian weight with the same
bounds `m, M`. -/
theorem exists_isBoundedLapWeight_of_tendstoLocallyUniformly {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {a : ℕ → ℂ} {ψ : ℂ → ℝ}
    (hψ : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    ∃ ν : Measure ℂ, IsBoundedLapWeight ψ ν m M :=
  exists_isBoundedLapWeight_of_tendstoLocallyUniformly_aux hφ hψ

end BD
