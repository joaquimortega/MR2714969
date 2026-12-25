/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Translations.RieszMeasureAux

/-!
# M05 Locally uniform limits of translated weights (`BeurlingDensity.Translations.WeakLimitLapAux`)

If `φ_{a_j} → ψ` locally uniformly, then `ψ` is again a bounded-Laplacian weight.  The Laplacian
measure is obtained by weak-* compactness in the following way: the pairing
`Λ χ = ∫ ψ Δχ` is the limit of `∫ χ d(Δφ_{a_j})`, hence a functional on test functions with
`m ∫ χ ≤ Λ χ ≤ M ∫ χ` (`χ ≥ 0`); it extends to `L¹` and is integration against a measure
`ν` with `m vol ≤ ν ≤ M vol` (Riesz representation).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Pairing with the Laplacian -/

/-- The pairing `χ ↦ ∫ ψ Δχ`. -/
def lapPairing (ψ : ℂ → ℝ) (χ : ℂ → ℝ) : ℝ := ∫ z, ψ z * paperLap χ z

lemma integrable_mul_paperLap {ψ : ℂ → ℝ} (hψ : Continuous ψ) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    Integrable (fun z ↦ ψ z * paperLap χ z) volume :=
  (hψ.mul (continuous_paperLap (hχ.of_le (by simp)))).integrable_of_hasCompactSupport
    (hasCompactSupport_paperLap hχc).mul_left

lemma lapPairing_add {ψ : ℂ → ℝ} (hψ : Continuous ψ) {χ₁ χ₂ : ℂ → ℝ}
    (h₁ : ContDiff ℝ (⊤ : ℕ∞) χ₁) (h₁c : HasCompactSupport χ₁) (h₂ : ContDiff ℝ (⊤ : ℕ∞) χ₂)
    (h₂c : HasCompactSupport χ₂) :
    lapPairing ψ (χ₁ + χ₂) = lapPairing ψ χ₁ + lapPairing ψ χ₂ := by
  have hlap_eq : ∀ z, paperLap (χ₁ + χ₂) z = paperLap χ₁ z + paperLap χ₂ z := fun z ↦ by
    rw [paperLap_eq_boc_lap]
    change BOC.lap (fun w ↦ χ₁ w + χ₂ w) z = _
    rw [BOC.lap_add ((h₁.of_le (by simp)).contDiffAt) ((h₂.of_le (by simp)).contDiffAt),
      ← paperLap_eq_boc_lap, ← paperLap_eq_boc_lap]
  dsimp only [lapPairing]
  simp_rw [hlap_eq, mul_add]
  exact integral_add (integrable_mul_paperLap hψ h₁ h₁c) (integrable_mul_paperLap hψ h₂ h₂c)

lemma lapPairing_smul {ψ : ℂ → ℝ} (c : ℝ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    lapPairing ψ (fun z ↦ c * χ z) = c * lapPairing ψ χ := by
  have hlap_eq : ∀ z, paperLap (fun w ↦ c * χ w) z = c * paperLap χ z := fun z ↦ by
    rw [paperLap_eq_boc_lap, BOC.lap_const_mul c ((hχ.of_le (by simp)).contDiffAt),
      ← paperLap_eq_boc_lap]
  dsimp only [lapPairing]
  simp_rw [hlap_eq, show ∀ z, ψ z * (c * paperLap χ z) = c * (ψ z * paperLap χ z) from
    fun _ ↦ by ring]
  exact integral_const_mul c _

/-- Locally uniform convergence of continuous `g j → ψ` passes to integrals against a compactly
supported continuous weight. -/
lemma tendsto_integral_mul_of_tendstoLocallyUniformly {g : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ}
    (hg : ∀ j, Continuous (g j)) (hψc : Continuous ψ) (hlu : TendstoLocallyUniformly g ψ atTop)
    {w : ℂ → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) :
    Tendsto (fun j ↦ ∫ z, g j z * w z) atTop (𝓝 (∫ z, ψ z * w z)) := by
  have hw_int : Integrable (fun z ↦ |w z|) volume := (hw.integrable_of_hasCompactSupport hwc).abs
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hwc.isCompact).mp
    ((tendstoLocallyUniformlyOn_univ.mpr hlu).mono (subset_univ (tsupport w)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let I : ℝ := ∫ z, |w z|
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  let δ : ℝ := ε / (I + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif δ hδ)
  refine ⟨N, fun j hj ↦ ?_⟩
  have hi1 : Integrable (fun z ↦ g j z * w z) volume :=
    ((hg j).mul hw).integrable_of_hasCompactSupport hwc.mul_left
  have hi2 : Integrable (fun z ↦ ψ z * w z) volume :=
    (hψc.mul hw).integrable_of_hasCompactSupport hwc.mul_left
  rw [Real.dist_eq, ← integral_sub hi1 hi2]
  have h_pt : ∀ z, |g j z * w z - ψ z * w z| ≤ δ * |w z| := fun z ↦ by
    by_cases hz : z ∈ tsupport w
    · have hdist : dist (ψ z) (g j z) < δ := hN j hj z hz
      rw [dist_comm, Real.dist_eq] at hdist
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hdist.le (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  calc |∫ z, (g j z * w z - ψ z * w z)|
      ≤ ∫ z, |g j z * w z - ψ z * w z| := abs_integral_le_integral_abs
    _ ≤ ∫ z, δ * |w z| := integral_mono (hi1.sub hi2).abs (hw_int.const_mul δ) h_pt
    _ = δ * I := integral_const_mul δ _
    _ < ε := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-! ### Translated weights -/

section Translates

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ} {a : ℕ → ℂ} {ψ : ℂ → ℝ}

lemma continuous_of_tendstoLocallyUniformly_phiTrans (hφ : IsBoundedLapWeight φ μ m M)
    (hψ : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) : Continuous ψ :=
  hψ.continuous (Eventually.of_forall fun j ↦ continuous_phiTrans hφ (a j)).frequently

/-- Integration against the Laplacian measure `Δφ_ζ` of a translate is an `L¹` functional. -/
lemma isL1Functional_integral_translateMeasure (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    IsL1Functional m M (fun f ↦ ∫ z, f z ∂(translateMeasure μ ζ)) :=
  isL1Functional_integral hφ.hm.le (hφ.hm.trans_le hφ.hmM).le
    (Measure.le_iff.mpr fun E hE ↦ by
      rw [smul_apply, smul_eq_mul]; exact le_translateMeasure hφ ζ hE)
    (translateMeasure_le_smul hφ ζ)

/-- `∫ χ d(Δφ_{a_j}) → ∫ ψ Δχ` for test functions `χ`. -/
lemma tendsto_integral_translateMeasure (hφ : IsBoundedLapWeight φ μ m M)
    (hψ : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    Tendsto (fun j ↦ ∫ z, χ z ∂(translateMeasure μ (a j))) atTop (𝓝 (lapPairing ψ χ)) := by
  have h_eq : ∀ j, ∫ z, χ z ∂(translateMeasure μ (a j)) =
      ∫ z, phiTrans μ (a j) z * paperLap χ z := fun j ↦
    ((phiTrans_isBoundedLapWeight_aux hφ (a j)).subharmonic.laplacian_eq χ hχ hχc).symm
  simp_rw [h_eq]
  exact tendsto_integral_mul_of_tendstoLocallyUniformly (fun j ↦ continuous_phiTrans hφ (a j))
    (continuous_of_tendstoLocallyUniformly_phiTrans hφ hψ) hψ
    (continuous_paperLap (hχ.of_le (by simp))) (hasCompactSupport_paperLap hχc)

/-- The pairing `χ ↦ ∫ ψ Δχ` is a functional on test functions with the bounds `m`, `M`. -/
lemma isTestFunctional_lapPairing (hφ : IsBoundedLapWeight φ μ m M)
    (hψ : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    IsTestFunctional m M (lapPairing ψ) where
  hm := hφ.hm.le
  hM := (hφ.hm.trans_le hφ.hmM).le
  add := lapPairing_add (continuous_of_tendstoLocallyUniformly_phiTrans hφ hψ)
  smul := fun c _ hχ _ ↦ lapPairing_smul c hχ
  bound := fun hχ hχc ↦ le_of_tendsto (tendsto_integral_translateMeasure hφ hψ hχ hχc).abs
    (Eventually.of_forall fun j ↦
      (isL1Functional_integral_translateMeasure hφ (a j)).bound
        (integrable_of_smooth_compact hχ hχc))
  pos_bounds := fun hχ hχc hχ0 ↦
    ⟨ge_of_tendsto (tendsto_integral_translateMeasure hφ hψ hχ hχc)
      (Eventually.of_forall fun j ↦
        ((isL1Functional_integral_translateMeasure hφ (a j)).pos_bounds
          (integrable_of_smooth_compact hχ hχc) hχ0).1),
    le_of_tendsto (tendsto_integral_translateMeasure hφ hψ hχ hχc)
      (Eventually.of_forall fun j ↦
        ((isL1Functional_integral_translateMeasure hφ (a j)).pos_bounds
          (integrable_of_smooth_compact hχ hχc) hχ0).2)⟩

lemma exists_isBoundedLapWeight_of_tendstoLocallyUniformly_aux
    {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ} (hφ : IsBoundedLapWeight φ μ m M)
    {a : ℕ → ℂ} {ψ : ℂ → ℝ}
    (hψ : TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) ψ atTop) :
    ∃ ν : Measure ℂ, IsBoundedLapWeight ψ ν m M := by
  have hΛ := isTestFunctional_lapPairing hφ hψ
  obtain ⟨ν, hν_loc, hν_ge, hν_le, hint⟩ := hΛ.isL1Functional_L1Ext.exists_measure
  refine ⟨ν, ⟨⟨continuous_of_tendstoLocallyUniformly_phiTrans hφ hψ, hν_loc, fun χ hχ hχc ↦ ?_⟩,
    hφ.hm, hφ.hmM, hν_ge, hν_le⟩⟩
  rw [hint χ (integrable_of_smooth_compact hχ hχc), hΛ.L1Ext_eq hχ hχc]
  rfl

end Translates

end BD
