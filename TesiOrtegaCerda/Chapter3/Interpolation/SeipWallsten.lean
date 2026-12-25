/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.PlaneDensity

/-!
# The theorems of Seip and Wallstén (chapter 3, Theorems 2.1 and 2.2)

They are the case `φ = α |z|²`, `p = 2`, of Theorems 1 and 2 of MR1655834, applied to the weight
`φ / 2`, whose Laplacian is the constant `α / 2`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Tesi.Interpolation

variable {φ g : ℂ → ℝ} {Γ : Set ℂ} {α p : ℝ}

/-- The measure `Δ(α|z|²/2) dm`. -/
private def gaussMeasure (α : ℝ) : Measure ℂ :=
  volume.withDensity fun _ ↦ ENNReal.ofReal (α / 2)

private lemma gauss_weight (hα : 0 < α) :
    BD.IsBoundedLapWeight (fun z ↦ (α * ‖z‖ ^ 2) / 2) (gaussMeasure α) (α / 2) (α / 2) := by
  have heq : (fun z : ℂ ↦ (α * ‖z‖ ^ 2) / 2) = fun z ↦ α / 2 * ‖z‖ ^ 2 := by
    funext z; ring
  have hlap : ∀ z, BD.paperLap (fun z : ℂ ↦ α / 2 * ‖z‖ ^ 2) z = α / 2 := fun z ↦ by
    rw [BD.paperLap_eq_boc_lap, BOC.lap_const_mul_normSq]
  have h := BD.isBoundedLapWeight_of_contDiff (φ := fun z : ℂ ↦ α / 2 * ‖z‖ ^ 2)
    (m := α / 2) (M := α / 2) (contDiff_const.mul (contDiff_norm_sq ℝ)) (half_pos hα) le_rfl
    (fun z ↦ by rw [hlap]; exact ⟨le_rfl, le_rfl⟩)
  simp only [hlap] at h
  rw [heq]
  exact h

private lemma densityQuot_gauss (hα : 0 < α) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    BD.densityQuot (gaussMeasure α) Γ r z
      = (ENNReal.ofReal (α / 2))⁻¹ * (count Γ r z / ENNReal.ofReal Real.pi) := by
  have hμ : gaussMeasure α (ball z r)
      = ENNReal.ofReal (α / 2) * (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal Real.pi) := by
    rw [gaussMeasure, withDensity_apply _ measurableSet_ball, setLIntegral_const,
      Complex.volume_ball, ENNReal.ofReal_pow hr.le, ← NNReal.coe_real_pi,
      ENNReal.ofReal_coe_nnreal]
  have h1 : ENNReal.ofReal (α / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hα)).ne'
  have h2 : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [BD.densityQuot, hμ, count]
  generalize ENNReal.ofReal (α / 2) = A at h1 ⊢
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h1) (Or.inr (mul_ne_zero h2 (ENNReal.ofReal_pos.2 Real.pi_pos).ne')),
    ENNReal.mul_inv (Or.inl h2) (Or.inl ENNReal.ofReal_ne_top)]
  ring

private lemma upperDensity_gauss (hα : 0 < α) (Γ : Set ℂ) :
    BD.upperDensity (gaussMeasure α) Γ = (ENNReal.ofReal (α / 2))⁻¹ * upperDensity Γ := by
  have h1 : (ENNReal.ofReal (α / 2))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (half_pos hα)).ne'
  rw [BD.upperDensity, upperDensity, ← ENNReal.limsup_const_mul_of_ne_top h1]
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [densityQuot_gauss hα hr, ENNReal.mul_iSup]

private lemma lowerDensity_gauss (hα : 0 < α) (Γ : Set ℂ) :
    BD.lowerDensity (gaussMeasure α) Γ = (ENNReal.ofReal (α / 2))⁻¹ * lowerDensity Γ := by
  have h1 : (ENNReal.ofReal (α / 2))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (half_pos hα)).ne'
  have h0 : (ENNReal.ofReal (α / 2))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [BD.lowerDensity, lowerDensity, ← ENNReal.liminf_const_mul_of_ne_top h1]
  refine liminf_congr ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [densityQuot_gauss hα hr, ENNReal.mul_iInf_of_ne h0 h1]

private lemma ofReal_half_mul_critical (hα : 0 < α) :
    ENNReal.ofReal (α / 2) * BD.criticalDensity = ENNReal.ofReal (α / Real.pi) := by
  rw [BD.criticalDensity, ← ENNReal.ofReal_mul (half_pos hα).le]
  congr 1
  field_simp

/-- **Theorem 2.1** (Seip, Wallstén). -/
theorem theorem2_1 (hα : 0 < α) (Γ : Set ℂ) :
    IsInterpolating 2 (fun z ↦ α * ‖z‖ ^ 2) Γ ↔
      BOC.IsSeparated Γ ∧ upperDensity Γ < ENNReal.ofReal (α / Real.pi) := by
  have hc : Continuous fun z : ℂ ↦ α * ‖z‖ ^ 2 := continuous_const.mul (continuous_norm.pow 2)
  have h2 : (0 : ℝ) < 2 := two_pos
  have hbd : IsInterpolating 2 (fun z ↦ α * ‖z‖ ^ 2) Γ ↔
      BD.IsInterpolating (fun z ↦ (α * ‖z‖ ^ 2) / 2) (ENNReal.ofReal 2) Γ := by
    refine ⟨fun h a ha ↦ ?_, isInterpolating_of_bd h2 hc⟩
    rw [seqNorm_div h2, ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at ha
    obtain ⟨f, hf, hfa⟩ := h a ha
    exact ⟨f, (memFock_div h2 hc f).2 hf, hfa⟩
  have h0 : ENNReal.ofReal (α / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hα)).ne'
  rw [hbd, BD.theorem2 (gauss_weight hα) (ENNReal.one_le_ofReal.2 one_le_two) Γ,
    upperDensity_gauss hα, ← ofReal_half_mul_critical hα, mul_comm (_⁻¹), ← div_eq_mul_inv,
    ENNReal.div_lt_iff (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), mul_comm BD.criticalDensity]
  rfl

private lemma isSampling_iff_bd {φ : ℂ → ℝ} (hc : Continuous φ) (Γ : Set ℂ) :
    IsSampling 2 φ Γ ↔ BD.IsSampling (fun z ↦ φ z / 2) (ENNReal.ofReal 2) Γ := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  have hmono : ∀ {x y : ℝ≥0∞} (c : ℝ≥0), x ^ (1 / 2 : ℝ) ≤ c * y ^ (1 / 2 : ℝ) →
      x ≤ (c : ℝ≥0∞) ^ (2 : ℝ) * y := fun {x y} c h ↦ by
    have := ENNReal.rpow_le_rpow h (z := 2) (by norm_num)
    rwa [hsq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hsq] at this
  have hroot : ∀ {x y : ℝ≥0∞} (c c' : ℝ≥0), x ≤ (c : ℝ≥0∞) * y → NNReal.sqrt c ≤ c' →
      x ^ (1 / 2 : ℝ) ≤ c' * y ^ (1 / 2 : ℝ) := fun {x y} c c' h hc' ↦ by
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    gcongr
    rw [← ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← NNReal.sqrt_eq_rpow]
    exact_mod_cast hc'
  constructor
  · rintro ⟨A, B, hA, h⟩
    set C : ℝ≥0 := max 1 (max (NNReal.sqrt B) (NNReal.sqrt A⁻¹))
    have hC0 : 0 < C := one_pos.trans_le (le_max_left _ _)
    refine ⟨C, hC0, fun f hf ↦ ?_⟩
    have hf' := (memFock_div h2 hc f).1 hf
    obtain ⟨h1, h1'⟩ := h f hf'
    rw [fockNorm_div h2 hc hf'.1.continuous, seqNorm_div h2]
    refine ⟨fun _ ↦ ?_, hroot A⁻¹ C ?_ ((le_max_right _ _).trans (le_max_right _ _))⟩
    · rw [ENNReal.inv_mul_le_iff (by exact_mod_cast hC0.ne') ENNReal.coe_ne_top]
      exact hroot B C h1' ((le_max_left _ _).trans (le_max_right _ _))
    · rw [ENNReal.coe_inv hA.ne', ← ENNReal.mul_le_iff_le_inv (by exact_mod_cast hA.ne')
        ENNReal.coe_ne_top]
      exact h1
  · rintro ⟨C, hC0, h⟩
    have hC2 : (C : ℝ≥0∞) ^ (2 : ℝ) = ((C ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.rpow_two, ENNReal.coe_pow]
    refine ⟨(C ^ 2)⁻¹, C ^ 2, inv_pos.2 (pow_pos hC0 2), fun f hf ↦ ?_⟩
    obtain ⟨h1, h1'⟩ := h f ((memFock_div h2 hc f).2 hf)
    rw [fockNorm_div h2 hc hf.1.continuous, seqNorm_div h2] at h1 h1'
    have h3 := h1 ENNReal.ofReal_ne_top
    rw [ENNReal.inv_mul_le_iff (by exact_mod_cast hC0.ne') ENNReal.coe_ne_top] at h3
    have h4 := hmono C h3
    have h5 := hmono C h1'
    rw [hC2] at h4 h5
    refine ⟨?_, h4⟩
    rw [ENNReal.coe_inv (pow_ne_zero 2 hC0.ne'),
      ENNReal.inv_mul_le_iff (by exact_mod_cast (pow_ne_zero 2 hC0.ne')) ENNReal.coe_ne_top]
    exact h5

/-- **Theorem 2.2** (Seip, Wallstén). -/
theorem theorem2_2 (hα : 0 < α) (Γ : Set ℂ) :
    IsSampling 2 (fun z ↦ α * ‖z‖ ^ 2) Γ ↔ IsFiniteUnionSeparated Γ ∧
      ∃ Γ' ⊆ Γ, BOC.IsSeparated Γ' ∧ ENNReal.ofReal (α / Real.pi) < lowerDensity Γ' := by
  have hc : Continuous fun z : ℂ ↦ α * ‖z‖ ^ 2 := continuous_const.mul (continuous_norm.pow 2)
  have h0 : ENNReal.ofReal (α / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hα)).ne'
  have hdens : ∀ Γ' : Set ℂ, BD.criticalDensity < BD.lowerDensity (gaussMeasure α) Γ' ↔
      ENNReal.ofReal (α / Real.pi) < lowerDensity Γ' := fun Γ' ↦ by
    rw [lowerDensity_gauss hα, ← ofReal_half_mul_critical hα, mul_comm (_⁻¹), ← div_eq_mul_inv,
      ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm BD.criticalDensity]
  rw [isSampling_iff_bd hc, BD.theorem1 (gauss_weight hα) (ENNReal.one_le_ofReal.2 one_le_two)
    ENNReal.ofReal_ne_top Γ]
  simp only [hdens]
  rfl

end Tesi.Interpolation
