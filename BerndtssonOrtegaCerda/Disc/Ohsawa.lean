/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Dbar.Duality
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Disc.Geometry

/-!
# M16 — Theorem E (Ohsawa's L²-estimate in the disc) and its proof from the Appendix

See `blueprint/M16_Ohsawa.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Auxiliary facts about `φ₀ = -log(1 - |z|²)` -/

/-- `t ↦ -log(1 - t)`, the radial profile of `φ₀`. -/
theorem ohsawa_contDiffAt_negLog {t : ℝ} (ht : t ≠ 1) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ -Real.log (1 - s)) t :=
  ((Real.contDiffAt_log.2 (sub_ne_zero.2 ht.symm)).comp t
    (contDiffAt_const.sub contDiffAt_id)).neg

/-- `φ₀ = -log(1 - |z|²)` is smooth on the disc. -/
theorem ohsawa_contDiffAt_phi0 {z : ℂ} (hz : z ∈ 𝔻) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ -Real.log (1 - ‖w‖ ^ 2)) z := by
  have h1 : ‖z‖ ^ 2 ≠ 1 := fun h ↦ (one_sub_normSq_pos hz).ne' (by rw [h]; ring)
  exact ContDiffAt.comp (g := fun s : ℝ ↦ -Real.log (1 - s)) (f := fun w : ℂ ↦ ‖w‖ ^ 2) z
    (ohsawa_contDiffAt_negLog h1) (contDiff_norm_sq ℝ).contDiffAt

/-- `∂̄(γ (1 - |z|²)) = (1 - |z|²) ∂̄γ - γ z`. -/
theorem ohsawa_dbar_mul_one_sub_normSq {γ : ℂ → ℂ} {z : ℂ} (hγ : DifferentiableAt ℝ γ z) :
    dbar (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * dbar γ z - γ z * z := by
  have hG : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - t) (‖z‖ ^ 2) :=
    (differentiableAt_const _).sub differentiableAt_id
  have hd : dbar (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z = -z := by
    have h : dbar (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z =
        ((deriv (fun t : ℝ ↦ 1 - t) (‖z‖ ^ 2) : ℝ) : ℂ) * z :=
      dbar_cplx_comp_normSq hG
    rw [h]
    simp
  have hsd : DifferentiableAt ℝ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z
      ((differentiableAt_const _).sub ((contDiff_norm_sq ℝ).differentiable two_ne_zero z))
  rw [dbar_mul hγ hsd, hd]
  ring

/-- `|a - b|² ≤ (1 + 2/δ)|a|² + (1 + δ/2)|b|²`. -/
theorem ohsawa_norm_sub_sq_le {δ : ℝ} (hδ : 0 < δ) (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ (1 + 2 / δ) * ‖a‖ ^ 2 + (1 + δ / 2) * ‖b‖ ^ 2 := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 2 / δ * ‖a‖ ^ 2 + δ / 2 * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ =
      2 / δ * (‖a‖ - δ / 2 * ‖b‖) ^ 2 := by
    field_simp
    ring
  have h4 : 0 ≤ 2 / δ * (‖a‖ - δ / 2 * ‖b‖) ^ 2 := by positivity
  nlinarith

/-! ### The two weighted integrands of Step 1 -/

theorem ohsawa_integrable_left {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {ψ : ℂ → ℝ}
    (hψ : ContinuousOn ψ Ω) {γ : ℂ → ℂ} (hγ : Continuous γ) (hc : HasCompactSupport γ)
    (hs : tsupport γ ⊆ Ω) :
    Integrable fun z ↦ ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) := by
  refine integrable_of_continuousOn_of_eq_zero hΩ hc hs ?_ fun z hz ↦ ?_
  · exact ((hγ.norm.pow 2).continuousOn.mul hψ.rexp).div
      (continuous_const.sub (continuous_norm.pow 2)).continuousOn
      fun z hz ↦ (one_sub_normSq_pos (hΩD hz)).ne'
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem ohsawa_integrable_right {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ}
    (hψ : ContinuousOn ψ Ω) {γ : ℂ → ℂ} (hγ : ContDiff ℝ 2 γ) (hc : HasCompactSupport γ)
    (hs : tsupport γ ⊆ Ω) :
    Integrable fun z ↦ ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z) := by
  refine integrable_of_continuousOn_of_eq_zero hΩ hc hs ?_ fun z hz ↦ ?_
  · exact (((contDiff_dbar hγ).continuous.norm.pow 2).continuousOn.mul
      (continuous_const.sub (continuous_norm.pow 2)).continuousOn).mul hψ.rexp
  · simp [dbar_eq_zero_of_notMem_tsupport hz]

theorem ohsawa_left_nonneg {Ω : Set ℂ} (hΩD : Ω ⊆ 𝔻) {ψ : ℂ → ℝ} {γ : ℂ → ℂ}
    (hs : tsupport γ ⊆ Ω) (z : ℂ) : 0 ≤ ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) := by
  by_cases hz : z ∈ Ω
  · exact div_nonneg (by positivity) (one_sub_normSq_pos (hΩD hz)).le
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)]

theorem ohsawa_right_nonneg {Ω : Set ℂ} (hΩD : Ω ⊆ 𝔻) {ψ : ℂ → ℝ} {γ : ℂ → ℂ}
    (hs : tsupport γ ⊆ Ω) (z : ℂ) : 0 ≤ ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z) := by
  by_cases hz : z ∈ Ω
  · have := (one_sub_normSq_pos (hΩD hz)).le
    positivity
  · simp [dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)]

/-- The pointwise upper bound for `|∂̄(γ (1 - |z|²))|² e^{ψ + φ₀}` at a point of the disc. -/
theorem ohsawa_ptR_of_mem {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} {γ : ℂ → ℂ} {z : ℂ} (hz : z ∈ 𝔻)
    (hγ : DifferentiableAt ℝ γ z) :
    ‖dbar (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z‖ ^ 2 *
        Real.exp (ψ z + -Real.log (1 - ‖z‖ ^ 2)) ≤
      (1 + 2 / δ) * (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
        (1 + δ / 2) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) := by
  have ht := one_sub_normSq_pos hz
  rw [ohsawa_dbar_mul_one_sub_normSq hγ, Real.exp_add,
    Real.exp_neg, Real.exp_log ht]
  have h1 := ohsawa_norm_sub_sq_le hδ (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * dbar γ z) (γ z * z)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h1
  have hw : 0 ≤ Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹ :=
    mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 ht.le)
  have h2 : (‖γ z‖ * ‖z‖) ^ 2 ≤ ‖γ z‖ ^ 2 := by
    rw [mul_pow]
    have : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    nlinarith [sq_nonneg ‖γ z‖]
  calc ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * dbar γ z - γ z * z‖ ^ 2 *
        (Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹)
      ≤ ((1 + 2 / δ) * ((1 - ‖z‖ ^ 2) * ‖dbar γ z‖) ^ 2 +
          (1 + δ / 2) * (‖γ z‖ * ‖z‖) ^ 2) * (Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right h1 hw
    _ ≤ ((1 + 2 / δ) * ((1 - ‖z‖ ^ 2) * ‖dbar γ z‖) ^ 2 +
          (1 + δ / 2) * ‖γ z‖ ^ 2) * (Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ hw
        have : 0 ≤ 1 + δ / 2 := by positivity
        nlinarith
    _ = (1 + 2 / δ) * (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
          (1 + δ / 2) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) := by
        field_simp

theorem ohsawa_apriori {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {γ : ℂ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hc : HasCompactSupport γ) (hs : tsupport γ ⊆ Ω) :
    δ / 2 * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) ≤
      (1 + 2 / δ) * ∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z) := by
  have hγ2 : ContDiff ℝ 2 γ := contDiff_two_of_contDiff_top hγ
  have hpos : ∀ z ∈ Ω, 0 < 1 - ‖z‖ ^ 2 := fun z hz ↦ one_sub_normSq_pos (hΩD hz)
  have hγ0 : ∀ z ∉ Ω, γ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)
  have hdγ0 : ∀ z ∉ Ω, dbar γ z = 0 := fun z hz ↦
    dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)
  -- the weight `Φ = ψ + φ₀`
  have hΦ : ContDiffOn ℝ 2 (fun w ↦ ψ w + -Real.log (1 - ‖w‖ ^ 2)) Ω :=
    hψ.add fun z hz ↦ (ohsawa_contDiffAt_phi0 (hΩD hz)).contDiffWithinAt
  -- the test function `α = γ (1 - |z|²) = γ e^{-φ₀}`
  have hsm : ContDiff ℝ 2 (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hα2 : ContDiff ℝ 2 (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) := hγ2.mul hsm
  have hαc : HasCompactSupport (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) := hc.mul_right
  have hαs : tsupport (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) ⊆ Ω :=
    (tsupport_mul_subset_left).trans hs
  have hdα0 : ∀ z ∉ Ω, dbar (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z = 0 := fun z hz ↦
    dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hαs h)
  have hAP := apriori_estimate hΩ hΦ hα2 hαc hαs
  -- integrability
  have ha := ohsawa_integrable_left hΩ hΩD hψ.continuousOn hγ2.continuous hc hs
  have hb := ohsawa_integrable_right hΩ hψ.continuousOn hγ2 hc hs
  have hL : Integrable fun z ↦ lap (fun w ↦ ψ w + -Real.log (1 - ‖w‖ ^ 2)) z *
      ‖γ z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 * Real.exp (ψ z + -Real.log (1 - ‖z‖ ^ 2)) := by
    refine integrable_of_continuousOn_of_eq_zero hΩ hc hs ?_ fun z hz ↦ ?_
    · exact ((continuousOn_lap hΩ hΦ).mul (hα2.continuous.norm.pow 2).continuousOn).mul
        hΦ.continuousOn.rexp
    · simp [image_eq_zero_of_notMem_tsupport hz]
  -- pointwise lower bound for the left-hand side
  have hptL : ∀ z, (δ + 1) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) ≤
      lap (fun w ↦ ψ w + -Real.log (1 - ‖w‖ ^ 2)) z *
        ‖γ z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 * Real.exp (ψ z + -Real.log (1 - ‖z‖ ^ 2)) := by
    intro z
    by_cases hz : z ∈ Ω
    · have ht := hpos z hz
      have hψz : ContDiffAt ℝ 2 ψ z := hψ.contDiffAt (hΩ.mem_nhds hz)
      rw [lap_add hψz (ohsawa_contDiffAt_phi0 (hΩD hz)), lap_neg_log_one_sub_normSq (hΩD hz),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Real.exp_add,
        Real.exp_neg, Real.exp_log ht]
      have heq : (lap ψ z + (1 - ‖z‖ ^ 2)⁻¹ ^ 2) * (‖γ z‖ * (1 - ‖z‖ ^ 2)) ^ 2 *
          (Real.exp (ψ z) * (1 - ‖z‖ ^ 2)⁻¹) =
          (invLap ψ z + 1) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) := by
        simp only [invLap]
        field_simp
      rw [heq]
      have hδz := hδψ z hz
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by positivity) ht.le)
    · simp [hγ0 z hz]
  -- pointwise upper bound for the right-hand side
  have hptR : ∀ z, ‖dbar (fun w ↦ γ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z‖ ^ 2 *
        Real.exp (ψ z + -Real.log (1 - ‖z‖ ^ 2)) ≤
      (1 + 2 / δ) * (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
        (1 + δ / 2) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) := by
    intro z
    by_cases hz : z ∈ Ω
    · exact ohsawa_ptR_of_mem hδ (hΩD hz) (hγ2.differentiable two_ne_zero z)
    · rw [hdα0 z hz, hγ0 z hz, hdγ0 z hz]
      simp
  -- integrate
  have hmain : (δ + 1) * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) ≤
      (1 + 2 / δ) * (∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
        (1 + δ / 2) * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2) := by
    have hbd : Integrable fun z ↦ (1 + 2 / δ) * (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
        (1 + δ / 2) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) :=
      (hb.const_mul _).add (ha.const_mul _)
    calc (δ + 1) * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)
        = ∫ z, (δ + 1) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) :=
          (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono (ha.const_mul _) hL hptL
      _ ≤ _ := hAP
      _ ≤ ∫ z, ((1 + 2 / δ) * (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) +
            (1 + δ / 2) * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2))) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ by positivity)
            hbd (Filter.Eventually.of_forall hptR)
      _ = _ := by
          rw [integral_add (hb.const_mul _) (ha.const_mul _), integral_const_mul,
            integral_const_mul]
  linarith

theorem ohsawa_on {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ 𝔻) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) (hδψ : ∀ z ∈ Ω, δ ≤ invLap ψ z)
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hfin : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol Ω U g := by
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = 2 / δ + 4 / δ ^ 2 := ⟨_, rfl⟩
  rw [← hC_eq]
  have hC : 0 < C := by rw [hC_eq]; positivity
  have hpos : ∀ z ∈ Ω, 0 < 1 - ‖z‖ ^ 2 := fun z hz ↦ one_sub_normSq_pos (hΩD hz)
  have hsc : Continuous fun w : ℂ ↦ 1 - ‖w‖ ^ 2 := continuous_const.sub (continuous_norm.pow 2)
  have hEc : ContinuousOn (fun z ↦ Real.exp (-ψ z)) Ω := hψ.continuousOn.neg.rexp
  -- the weights `w = e^{-ψ}/(1 - |z|²)` and `K = C e^{-ψ}(1 - |z|²)`
  have hw : ContinuousOn (fun z ↦ Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) Ω :=
    hEc.div hsc.continuousOn fun z hz ↦ (hpos z hz).ne'
  have hw0 : ∀ z ∈ Ω, 0 < Real.exp (-ψ z) / (1 - ‖z‖ ^ 2) := fun z hz ↦
    div_pos (Real.exp_pos _) (hpos z hz)
  have hK : ContinuousOn (fun z ↦ C * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) Ω :=
    (continuousOn_const.mul hEc).mul hsc.continuousOn
  have hK0 : ∀ z ∈ Ω, 0 < C * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2) := fun z hz ↦ by
    have := hpos z hz
    positivity
  have hgK : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * (C * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2))) =
      ENNReal.ofReal C *
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_mul hC.le]
    congr 1
    ring
  -- (AP) for the weights `w`, `K`: Step 1 divided by `δ/2`
  have hAP : ∀ γ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ → HasCompactSupport γ → tsupport γ ⊆ Ω →
      ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / (C * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2))) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / (Real.exp (-ψ z) / (1 - ‖z‖ ^ 2))) := by
    intro γ hγ hc hs
    have hγ2 : ContDiff ℝ 2 γ := contDiff_two_of_contDiff_top hγ
    have ha := ohsawa_integrable_left hΩ hΩD hψ.continuousOn hγ2.continuous hc hs
    have hb := ohsawa_integrable_right hΩ hψ.continuousOn hγ2 hc hs
    have key := ohsawa_apriori hΩ hΩD hδ hψ hδψ hγ hc hs
    have hreal : C⁻¹ * (∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z) := by
      rw [inv_mul_le_iff₀ hC]
      calc ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)
          = 2 / δ * (δ / 2 * ∫ z, ‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2)) := by
            field_simp
        _ ≤ 2 / δ * ((1 + 2 / δ) * ∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = C * ∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z) := by
            rw [hC_eq]
            ring
    have hsupp : Function.support
        (fun z ↦ ENNReal.ofReal (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z))) ⊆ Ω := by
      intro z hz
      by_contra hzΩ
      exact hz (by simp [dbar_eq_zero_of_notMem_tsupport fun h ↦ hzΩ (hs h)])
    calc ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / (C * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)))
        = ∫⁻ z in Ω, ENNReal.ofReal (C⁻¹ * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2))) := by
          refine setLIntegral_congr_fun hΩ.measurableSet fun z hz ↦ ?_
          have := (hpos z hz).ne'
          rw [Real.exp_neg]
          field_simp
      _ ≤ ∫⁻ z, ENNReal.ofReal (C⁻¹ * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2))) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ z, C⁻¹ * (‖γ z‖ ^ 2 * Real.exp (ψ z) / (1 - ‖z‖ ^ 2))) :=
          (ofReal_integral_eq_lintegral_ofReal (ha.const_mul _) (Filter.Eventually.of_forall
            fun z ↦ mul_nonneg (inv_nonneg.2 hC.le) (ohsawa_left_nonneg hΩD hs z))).symm
      _ ≤ ENNReal.ofReal (∫ z, ‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal hreal
      _ = ∫⁻ z, ENNReal.ofReal (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) :=
          ofReal_integral_eq_lintegral_ofReal hb
            (Filter.Eventually.of_forall (ohsawa_right_nonneg hΩD hs))
      _ = ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 * (1 - ‖z‖ ^ 2) * Real.exp (ψ z)) :=
          (setLIntegral_eq_of_support_subset hsupp).symm
      _ = ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / (Real.exp (-ψ z) / (1 - ‖z‖ ^ 2))) := by
          refine setLIntegral_congr_fun hΩ.measurableSet fun z hz ↦ ?_
          have := (hpos z hz).ne'
          rw [Real.exp_neg]
          field_simp
  obtain ⟨U, hU, hUsol⟩ := weighted_dbar_duality hΩ hw hw0 hK hK0 hAP hg
    (by rw [hgK]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  refine ⟨U, ?_, hUsol⟩
  rw [← hgK]
  refine le_of_eq_of_le ?_ hU
  simp_rw [mul_div_assoc]

/-- **Theorem E** (Ohsawa), for `C²` weights. -/
theorem theoremE {δ : ℝ} (hδ : 0 < δ) {ψ : ℂ → ℝ} (hψ : ContDiffOn ℝ 2 ψ 𝔻)
    (hδψ : ∀ z ∈ 𝔻, δ ≤ invLap ψ z) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hfin : ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in 𝔻, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ + 4 / δ ^ 2) *
          ∫⁻ z in 𝔻, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖z‖ ^ 2)) ∧
      IsWeakDbarSol 𝔻 U g :=
  ohsawa_on isOpen_ball subset_rfl hδ hψ hδψ hg hfin

end BOC
