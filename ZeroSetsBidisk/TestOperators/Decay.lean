/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.TestOperators.Identities

/-!
# Operators on test functions: the decay of `∂₀ M φ`

The one estimate at the boundary that the proof of sufficiency takes from the operator `M` beyond
the kernel bounds: `∂₀ M φ = O(ρ(ζ₁))` for a test function `φ` (`ZB.exists_norm_dz_opFst_kerM_le`).
It follows from the integral representation of `∂₀ M` with the weakly singular kernel `ZB.dzM`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter
open scoped NNReal ComplexConjugate ContDiff Topology Distributions

namespace ZB

/-! ## A weakly singular integral -/

theorem integrableOn_inv_norm (r : ℝ) : IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (Metric.ball 0 r) := by
  have h := (Complex.locallyIntegrable_inv.integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) r)).norm
  simp only [norm_inv] at h
  exact IntegrableOn.mono_set h Metric.ball_subset_closedBall

/-- `∫_D |z - w|⁻¹ dm(w)` is bounded for `z ∈ D`. -/
theorem exists_integral_inv_norm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ disc,
    IntegrableOn (fun w ↦ ‖z - w‖⁻¹) disc ∧ ∫ w in disc, ‖z - w‖⁻¹ ≤ C := by
  set g : ℂ → ℝ := (Metric.ball (0 : ℂ) 2).indicator fun z ↦ ‖z‖⁻¹
  have hgi : Integrable g := (integrableOn_inv_norm 2).integrable_indicator measurableSet_ball
  have hg0 (w : ℂ) : 0 ≤ g w := indicator_nonneg (fun _ _ ↦ by positivity) w
  refine ⟨∫ z, g z, integral_nonneg hg0, fun z hz ↦ ?_⟩
  have h1 : Integrable fun w ↦ g (z - w) := hgi.comp_sub_left z
  have h2 (w : ℂ) (hw : w ∈ disc) : g (z - w) = ‖z - w‖⁻¹ := by
    refine indicator_of_mem ?_ _
    rw [mem_ball_zero_iff]
    linarith [norm_sub_le z w, mem_disc.1 hz, mem_disc.1 hw]
  have h3 : ∫ w in disc, ‖z - w‖⁻¹ = ∫ w in disc, g (z - w) :=
    setIntegral_congr_fun isOpen_disc.measurableSet fun w hw ↦ (h2 w hw).symm
  refine ⟨h1.integrableOn.congr_fun h2 isOpen_disc.measurableSet, ?_⟩
  rw [h3, ← integral_sub_left_eq_self g volume z]
  exact setIntegral_le_integral h1 (.of_forall fun w ↦ hg0 _)

/-- The estimate used for all the kernels: a kernel bounded by `P (1 + |z - w|⁻¹)` on `K` maps a
function bounded by `A` and supported in `K` to a number of size `C P A`. -/
theorem exists_norm_integral_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Set ℂ) (z : ℂ) (κ f : ℂ → ℂ) (P A : ℝ),
    z ∈ disc → 0 ≤ P → (∀ w ∈ K, w ∈ disc → ‖κ w‖ ≤ P * (1 + ‖z - w‖⁻¹)) →
      (∀ w ∈ disc, ‖f w‖ ≤ A) → (∀ w ∉ K, f w = 0) →
        ‖∫ w in disc, κ w * f w‖ ≤ C * P * A := by
  obtain ⟨C, hC, h⟩ := exists_integral_inv_norm_le
  refine ⟨volume.real disc + C, by positivity, fun K z κ f P A hz hP hκ hf h0 ↦ ?_⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf 0 (by simp [disc]))
  have hfin : volume disc ≠ ⊤ := measure_ball_lt_top.ne
  have hc : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) disc := integrableOn_const hfin
  have hb : IntegrableOn (fun w ↦ P * A * (1 + ‖z - w‖⁻¹)) disc :=
    (hc.add (h z hz).1).const_mul (P * A)
  have h1 : ‖∫ w in disc, κ w * f w‖ ≤ ∫ w in disc, P * A * (1 + ‖z - w‖⁻¹) := by
    refine norm_integral_le_of_norm_le hb ?_
    filter_upwards [ae_restrict_mem isOpen_disc.measurableSet] with w hw
    by_cases hwK : w ∈ K
    · rw [norm_mul]
      calc _ ≤ P * (1 + ‖z - w‖⁻¹) * A :=
            mul_le_mul (hκ w hwK hw) (hf w hw) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [h0 w hwK, mul_zero, norm_zero]; positivity
  refine h1.trans ?_
  rw [integral_const_mul, integral_add hc (h z hz).1]
  have h2 : ∫ _ in disc, (1 : ℝ) = volume.real disc := by simp
  rw [h2]
  calc _ ≤ P * A * (volume.real disc + C) := by gcongr; exact (h z hz).2
    _ = _ := by ring

/-! ## The kernel of `∂₀ M` -/

/-- The kernel of `∂₀ M`: `∂_ζ m = ρ² u² / (π (ζ - w)) - t̄`. -/
def dzM (ζ w : ℂ) : ℂ := rho ζ ^ 2 / Real.pi * uKer ζ w ^ 2 * (ζ - w)⁻¹ - kerTbar ζ w

/-- Derivatives of `M F` as integrals: the derivative falls on the kernel. -/
theorem dz_zero_opFst_kerM_eq {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ} (hF : FstCompact F)
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : dz 0 (opFst kerM F) ζ = opFst dzM F ζ := by
  have h1 : Integrable (fun w ↦ (Real.pi : ℂ)⁻¹ * (ζ.1 - w)⁻¹ * F (w, ζ.2))
      (volume.restrict disc) := by
    obtain ⟨K, hKd, hK, hF⟩ := hF
    have h := ((hF.hasCompactSupport_slice hK hζ.2).convolutionExists_right (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℂ) Complex.locallyIntegrable_inv
      (hF.contDiff_slice hK.isClosed hKd hζ.2).continuous ζ.1).integrable_swap
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
    simpa only [mul_assoc] using (h.const_mul (Real.pi : ℂ)⁻¹).restrict
  rw [(dz_zero_opFst_kerM hF hζ).1, opFst_kerL_dz hF hζ.2, opFst, opFst,
    ← integral_add h1 (integrable_opFst_of_smooth contDiffOn_dzS hF hζ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isOpen_disc.measurableSet,
    ae_restrict_of_ae (Measure.ae_ne volume ζ.1)] with w hw hne
  rw [← add_mul, add_comm, dzS_add_inv hζ.1 hw hne.symm, dzM]

/-- `|∂_ζ m| ≤ C ρ² (1 + |ζ - w|⁻¹)` for `w` in a compact subset of the disc. -/
theorem exists_norm_dzM_le {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ disc) :
    ∃ C, 0 ≤ C ∧ ∀ ζ ∈ disc, ∀ w ∈ K, ‖dzM ζ w‖ ≤ C * rho ζ ^ 2 * (1 + ‖ζ - w‖⁻¹) := by
  obtain ⟨B, hB1, hB⟩ := exists_norm_uKer_le hK hKd
  have hB2 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB3 : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine ⟨4 * B ^ 4, by positivity, fun ζ hζ w hw ↦ ?_⟩
  have hr := rho_pos hζ
  have h1 : ‖(rho ζ ^ 2 / Real.pi * uKer ζ w ^ 2 * (ζ - w)⁻¹ : ℂ)‖ ≤
      rho ζ ^ 2 * B ^ 4 * ‖ζ - w‖⁻¹ := by
    have hrn : ‖(rho ζ : ℂ)‖ = rho ζ := by rw [norm_real, Real.norm_of_nonneg hr.le]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_inv, hpi, hrn, div_eq_mul_inv]
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) (hB ζ hζ w hw) 2).trans hB2
    have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    calc _ ≤ rho ζ ^ 2 * 1 * B ^ 4 * ‖ζ - w‖⁻¹ := by gcongr
      _ = _ := by ring
  have h3 : ‖kerTbar ζ w‖ ≤ 3 * (rho ζ ^ 2 * B ^ 4) := by
    rw [kerTbar, RCLike.norm_conj]
    refine (norm_tKer_le hζ (hKd hw)).trans ?_
    rw [div_eq_mul_inv, ← inv_pow, ← norm_uKer]
    gcongr
    exact (pow_le_pow_left₀ (norm_nonneg _) (hB ζ hζ w hw) 3).trans hB3
  refine (norm_sub_le _ _).trans ((add_le_add h1 h3).trans ?_)
  have h4 : 0 ≤ rho ζ ^ 2 * B ^ 4 := by positivity
  have h5 : 0 ≤ rho ζ ^ 2 * B ^ 4 * ‖ζ - w‖⁻¹ := by positivity
  nlinarith

/-- `∂₀ M₀ φ = O(ρ₀)`. -/
theorem exists_norm_dz_opFst_kerM_le (φ : 𝓓(bidisc, ℂ)) :
    ∃ C : ℝ≥0, ∀ ζ ∈ bidisc, ‖dz 0 (opFst kerM φ) ζ‖ ≤ C * rho ζ.1 := by
  obtain ⟨K, hKd, hK, hf, -⟩ := exists_suppFst_suppSnd φ
  obtain ⟨C, hC, hb⟩ := exists_norm_dzM_le hK hKd
  obtain ⟨D, hD, hi⟩ := exists_norm_integral_le
  obtain ⟨A, hA⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨⟨D * C * A, by positivity⟩, fun ζ hζ ↦ ?_⟩
  have hr := (rho_pos hζ.1).le
  rw [dz_zero_opFst_kerM_eq (FstCompact.of_testFunction φ) hζ]
  refine (hi K ζ.1 (dzM ζ.1) (fun w ↦ φ (w, ζ.2)) (C * rho ζ.1 ^ 2) A hζ.1 (by positivity)
    (fun w hw _ ↦ hb ζ.1 hζ.1 w hw) (fun w _ ↦ hA _)
    (fun w hw ↦ hf.eq_zero w hw ζ.2 hζ.2)).trans ?_
  have h2 : rho ζ.1 ^ 2 ≤ rho ζ.1 := by nlinarith [rho_le_one ζ.1]
  change _ ≤ D * C * A * rho ζ.1
  calc D * (C * rho ζ.1 ^ 2) * A = D * C * A * rho ζ.1 ^ 2 := by ring
    _ ≤ _ := by gcongr

end ZB
