/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.OneVariable
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# The identities `S ∂̄v = v - B v`, `T ∂v = B v - E v` and `M ∂∂̄v = v - B v - B̄ v + E v`

The kernels are those of `Andersson/Defs.lean`; `E v = (1 / π) ∫ v` is the mean.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter Metric
open scoped ComplexConjugate ContDiff Topology

namespace Tesi.Andersson

open ZB

/-! ## Radii and continuity -/

/-- A radius `R' ∈ (1, R]` on which `1 - ζ̄ z` does not vanish. -/
lemma exists_radius {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : z ∈ disc) :
    ∃ R', 1 < R' ∧ R' ≤ R ∧ ∀ ζ ∈ ball (0 : ℂ) R', 1 - conj ζ * z ≠ 0 := by
  rw [mem_disc] at hz
  refine ⟨min R (2 / (1 + ‖z‖)), lt_min hR ?_, min_le_left _ _, fun ζ hζ h ↦ ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith [norm_nonneg z]
  rw [mem_ball_zero_iff] at hζ
  have h1 := hζ.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h1
  have h2 : ‖conj ζ * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, Complex.norm_conj] at h2
  nlinarith [norm_nonneg ζ]

lemma contDiffOn_uKer_fst {z : ℂ} {s : Set ℂ} (h : ∀ ζ ∈ s, 1 - conj ζ * z ≠ 0) :
    ContDiffOn ℝ 1 (fun ζ ↦ uKer ζ z) s := by
  unfold uKer
  exact (contDiff_const.sub (conjCLE.contDiff.mul contDiff_const)).contDiffOn.inv h

lemma continuousOn_uKer_fst {z : ℂ} (hz : z ∈ disc) :
    ContinuousOn (fun ζ ↦ uKer ζ z) (closedBall 0 1) := by
  obtain ⟨R', hR', -, h⟩ := exists_radius one_lt_two hz
  exact (contDiffOn_uKer_fst h).continuousOn.mono (closedBall_subset_ball hR')

lemma continuous_ofReal_rho : Continuous fun ζ : ℂ ↦ (rho ζ : ℂ) :=
  continuous_ofReal.comp continuous_rho

lemma contDiff_ofReal_rho : ContDiff ℝ 1 fun ζ : ℂ ↦ (rho ζ : ℂ) :=
  ofRealCLM.contDiff.comp contDiff_rho_one

lemma bKer_eq (ζ z : ℂ) : bKer ζ z = uKer ζ z ^ 2 / Real.pi := by
  simp only [bKer, uKer, mul_inv, inv_pow, div_eq_mul_inv, one_mul, mul_comm]

lemma sKer_eq (ζ z : ℂ) : sKer ζ z = (z - ζ)⁻¹ * (rho ζ * uKer ζ z / Real.pi) := by
  unfold sKer uKer
  rw [div_eq_mul_inv, mul_inv, mul_inv]
  ring

lemma continuousOn_bKer {z : ℂ} (hz : z ∈ disc) :
    ContinuousOn (fun ζ ↦ bKer ζ z) (closedBall 0 1) := by
  simp only [bKer_eq]
  exact ((continuousOn_uKer_fst hz).pow 2).div_const _

lemma continuousOn_tKer {z : ℂ} (hz : z ∈ disc) :
    ContinuousOn (fun ζ ↦ tKer ζ z) (closedBall 0 1) := by
  have h : (fun ζ ↦ tKer ζ z) =
      fun ζ ↦ rho ζ * z * (uKer ζ z + uKer ζ z ^ 2) / Real.pi := by
    funext ζ
    simp only [tKer, uKer, one_div, inv_pow]
  rw [h]
  exact ((continuous_ofReal_rho.continuousOn.mul continuousOn_const).mul
    ((continuousOn_uKer_fst hz).add ((continuousOn_uKer_fst hz).pow 2))).div_const _

lemma integrableOn_sKer {z : ℂ} (hz : z ∈ disc) : IntegrableOn (fun ζ ↦ sKer ζ z) disc := by
  simp only [sKer_eq]
  exact integrableOn_disc_mul (integrableOn_inv_sub_disc z)
    ((continuous_ofReal_rho.continuousOn.mul (continuousOn_uKer_fst hz)).div_const _)

lemma continuousOn_dzbar₁ {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hv : ContDiffOn ℝ 1 v (ball 0 R)) :
    ContinuousOn (dzbar₁ v) (closedBall 0 1) :=
  ((continuousOn_fderiv_apply_closedBall hR hv 1).add
    (continuousOn_const.mul (continuousOn_fderiv_apply_closedBall hR hv I))).div_const 2

lemma continuousOn_dz₁ {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hv : ContDiffOn ℝ 1 v (ball 0 R)) :
    ContinuousOn (dz₁ v) (closedBall 0 1) :=
  ((continuousOn_fderiv_apply_closedBall hR hv 1).sub
    (continuousOn_const.mul (continuousOn_fderiv_apply_closedBall hR hv I))).div_const 2

lemma differentiableAt_of_mem_disc {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hv : ContDiffOn ℝ 1 v (ball 0 R)) {ζ : ℂ} (hζ : ζ ∈ disc) : DifferentiableAt ℝ v ζ :=
  (hv.contDiffAt (isOpen_ball.mem_nhds (disc_subset_ball hR hζ))).differentiableAt one_ne_zero

lemma ae_ne_disc (z : ℂ) : ∀ᵐ ζ ∂volume.restrict disc, ζ ≠ z :=
  ae_restrict_of_ae (Measure.ae_ne volume z)

/-! ## `S ∂̄v = v - B v` -/

/-- `S ∂̄v = v - B v` (Cauchy–Pompeiu for `ζ ↦ v(ζ) ρ(ζ) / (1 - ζ̄ z)`). -/
theorem integral_sKer_dzbar {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hv : ContDiffOn ℝ 1 v (ball 0 R))
    {z : ℂ} (hz : z ∈ disc) :
    ∫ ζ in disc, sKer ζ z * dzbar₁ v ζ = v z - ∫ ζ in disc, bKer ζ z * v ζ := by
  obtain ⟨R', hR', hRR, hq⟩ := exists_radius hR hz
  have hv' := hv.mono (ball_subset_ball hRR)
  set F : ℂ → ℂ := fun ζ ↦ v ζ * rho ζ * uKer ζ z with hFdef
  have hF : ContDiffOn ℝ 1 F (ball 0 R') :=
    (hv'.mul contDiff_ofReal_rho.contDiffOn).mul (contDiffOn_uKer_fst hq)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((hv.continuousOn.mono (closedBall_subset_ball hR)).mul (continuousOn_uKer_fst hz))
  have hFC : ∀ ζ ∈ disc, ‖F ζ‖ ≤ C * rho ζ := by
    intro ζ hζ
    have h : F ζ = (v ζ * uKer ζ z) * rho ζ := by simp only [hFdef]; ring
    rw [h, norm_mul, norm_real, Real.norm_of_nonneg (rho_pos hζ).le]
    exact mul_le_mul_of_nonneg_right (hC ζ (disc_subset_closedBall hζ)) (rho_pos hζ).le
  have hP := pompeiu_disc hR' hF hFC hz
  have hdbar : ∀ ζ ∈ disc, dzbar₁ F ζ =
      rho ζ * uKer ζ z * dzbar₁ v ζ + (z - ζ) * (uKer ζ z ^ 2 * v ζ) := by
    intro ζ hζ
    have h := ((HasWirtAt.of_differentiableAt (differentiableAt_of_mem_disc hR hv hζ)).mul
      (hasWirtAt_rho ζ)).mul (hasWirtAt_uKer_fst hζ hz)
    rw [h.dzbar_eq]
    have h1 : uKer ζ z * (1 - conj ζ * z) = 1 :=
      inv_mul_cancel₀ (one_sub_conj_mul_ne_zero hζ hz)
    rw [ofReal_rho]
    linear_combination (v ζ * ζ * uKer ζ z) * h1
  have hi1 : IntegrableOn (fun ζ ↦ sKer ζ z * dzbar₁ v ζ) disc :=
    integrableOn_disc_mul (integrableOn_sKer hz) (continuousOn_dzbar₁ hR hv)
  have hi2 : IntegrableOn (fun ζ ↦ bKer ζ z * v ζ) disc :=
    integrableOn_disc_of_continuousOn
      ((continuousOn_bKer hz).mul (hv.continuousOn.mono (closedBall_subset_ball hR)))
  have hFz : F z = v z := by
    have h1 : (rho z : ℂ) * uKer z z = 1 := by
      have h2 := one_sub_conj_mul_ne_zero hz hz
      have h3 : (rho z : ℂ) = 1 - conj z * z := by rw [ofReal_rho, mul_comm]
      rw [h3]
      exact mul_inv_cancel₀ h2
    simp only [hFdef, mul_assoc, h1, mul_one]
  have hint : ∫ ζ in disc, (z - ζ)⁻¹ * dzbar₁ F ζ =
      Real.pi * ((∫ ζ in disc, sKer ζ z * dzbar₁ v ζ) + ∫ ζ in disc, bKer ζ z * v ζ) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_disc, ae_ne_disc z] with ζ hζ hne
    have h0 : z - ζ ≠ 0 := sub_ne_zero.2 hne.symm
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hdbar ζ hζ, sKer_eq, bKer_eq]
    field_simp
  rw [hint, hFz] at hP
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  exact eq_sub_of_add_eq (mul_left_cancel₀ hpi hP)

lemma dzbar₁_conj {v : ℂ → ℂ} {ζ : ℂ} (hv : DifferentiableAt ℝ v ζ) :
    dzbar₁ (fun w ↦ conj (v w)) ζ = conj (dz₁ v ζ) :=
  (HasWirtAt.of_differentiableAt hv).star.dzbar_eq

lemma contDiffOn_conj {v : ℂ → ℂ} {s : Set ℂ} (hv : ContDiffOn ℝ 1 v s) :
    ContDiffOn ℝ 1 (fun w ↦ conj (v w)) s := conjCLE.contDiff.comp_contDiffOn hv

/-- `S̄ ∂v = v - B̄ v`. -/
theorem integral_conj_sKer_dz {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hv : ContDiffOn ℝ 1 v (ball 0 R)) {z : ℂ} (hz : z ∈ disc) :
    ∫ ζ in disc, conj (sKer ζ z) * dz₁ v ζ = v z - ∫ ζ in disc, conj (bKer ζ z) * v ζ := by
  have h := congrArg conj (integral_sKer_dzbar hR (contDiffOn_conj hv) hz)
  rw [map_sub, Complex.conj_conj, ← integral_conj, ← integral_conj] at h
  simp only [map_mul, Complex.conj_conj] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_disc fun ζ hζ ↦ ?_
  simp only [dzbar₁_conj (differentiableAt_of_mem_disc hR hv hζ), Complex.conj_conj]

/-! ## `T ∂v = B v - E v` -/

/-- `T ∂v = B v - E v`: the identity for `S̄` at the point `0`, applied to
`ζ ↦ ((1 - ζ̄ z)⁻² - 1) v(ζ)`. -/
theorem integral_tKer_dz {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hv : ContDiffOn ℝ 1 v (ball 0 R))
    {z : ℂ} (hz : z ∈ disc) :
    ∫ ζ in disc, tKer ζ z * dz₁ v ζ =
      (∫ ζ in disc, bKer ζ z * v ζ) - ∫ ζ in disc, (1 / Real.pi : ℂ) * v ζ := by
  obtain ⟨R', hR', hRR, hq⟩ := exists_radius hR hz
  have hv' := hv.mono (ball_subset_ball hRR)
  set w : ℂ → ℂ := fun ζ ↦ (uKer ζ z ^ 2 - 1) * v ζ with hwdef
  have hw : ContDiffOn ℝ 1 w (ball 0 R') :=
    (((contDiffOn_uKer_fst hq).pow 2).sub contDiffOn_const).mul hv'
  have h0 : (0 : ℂ) ∈ disc := by simp [mem_disc]
  have h := integral_conj_sKer_dz hR' hw h0
  have hw0 : w 0 = 0 := by simp [hwdef, uKer]
  have hb0 : ∀ ζ : ℂ, conj (bKer ζ 0) = 1 / Real.pi := by
    intro ζ
    simp [bKer, conj_ofReal]
  rw [hw0, zero_sub] at h
  simp only [hb0] at h
  have hdz : ∀ ζ ∈ disc, dz₁ w ζ = (uKer ζ z ^ 2 - 1) * dz₁ v ζ := by
    intro ζ hζ
    have h1 := (((hasWirtAt_uKer_fst hζ hz).pow 2).sub (HasWirtAt.const 1 ζ)).mul
      (HasWirtAt.of_differentiableAt (differentiableAt_of_mem_disc hR hv hζ))
    rw [h1.dz_eq]
    ring
  have hl : ∫ ζ in disc, conj (sKer ζ 0) * dz₁ w ζ =
      -∫ ζ in disc, tKer ζ z * dz₁ v ζ := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_disc, ae_ne_disc 0] with ζ hζ hne
    have hc : conj ζ ≠ 0 := (map_ne_zero _).2 hne
    have h1 : conj ζ * z * uKer ζ z = uKer ζ z - 1 := conj_mul_uKer hζ hz
    have h2 : uKer ζ z ^ 2 - 1 = conj ζ * (z * (uKer ζ z + uKer ζ z ^ 2)) := by
      linear_combination (-(uKer ζ z) - 1) * h1
    have h3 : tKer ζ z = rho ζ * z * (uKer ζ z + uKer ζ z ^ 2) / Real.pi := by
      simp only [tKer, uKer, one_div, inv_pow]
    have h4 : conj (sKer ζ 0) = -(rho ζ / (Real.pi * conj ζ)) := by
      simp [sKer, conj_ofReal, div_neg]
    rw [hdz ζ hζ, h2, h3, h4]
    field_simp
  have hr : ∫ ζ in disc, (1 / Real.pi : ℂ) * w ζ =
      (∫ ζ in disc, bKer ζ z * v ζ) - ∫ ζ in disc, (1 / Real.pi : ℂ) * v ζ := by
    have hvc := hv.continuousOn.mono (closedBall_subset_ball hR)
    rw [← integral_sub
      (integrableOn_disc_of_continuousOn (f := fun ζ ↦ bKer ζ z * v ζ)
        ((continuousOn_bKer hz).mul hvc))
      (integrableOn_disc_of_continuousOn (f := fun ζ ↦ (1 / Real.pi : ℂ) * v ζ)
        (continuousOn_const.mul hvc))]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [hwdef, bKer_eq]
    ring
  rw [hl, hr] at h
  exact neg_injective h

/-- `T̄ ∂̄v = B̄ v - E v`. -/
theorem integral_conj_tKer_dzbar {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hv : ContDiffOn ℝ 1 v (ball 0 R)) {z : ℂ} (hz : z ∈ disc) :
    ∫ ζ in disc, conj (tKer ζ z) * dzbar₁ v ζ =
      (∫ ζ in disc, conj (bKer ζ z) * v ζ) - ∫ ζ in disc, (1 / Real.pi : ℂ) * v ζ := by
  have h := congrArg conj (integral_tKer_dz hR (contDiffOn_conj hv) hz)
  rw [map_sub, ← integral_conj, ← integral_conj, ← integral_conj] at h
  simp only [map_mul, Complex.conj_conj, map_div₀, map_one, conj_ofReal] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_disc fun ζ hζ ↦ ?_
  have h1 : dz₁ (fun w ↦ conj (v w)) ζ = conj (dzbar₁ v ζ) :=
    (HasWirtAt.of_differentiableAt (differentiableAt_of_mem_disc hR hv hζ)).star.dz_eq
  simp only [h1, Complex.conj_conj]

end Tesi.Andersson
