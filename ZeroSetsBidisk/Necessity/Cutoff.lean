/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Slices

/-!
# Möbius invariant cutoffs

For `0 < ε < 1` there are `r < 1` and test functions `χ_z`, `z ∈ D`, with `χ_z = 1` on `D_z(ε)`,
`χ_z = 0` off `D_z(r)` and `|∂∂̄χ_z| ≤ C (1 - |z|²)⁻²` (`ZB.exists_moebiusCutoff`):
`χ_z = S ∘ φ_z`, where `S` is a cutoff and `φ_z(ζ) = (ζ - z) / (1 - z̄ζ)`.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Function Filter
open scoped Topology ENNReal ContDiff ComplexConjugate Distributions
open TauCeti (wirtingerDeriv conjWirtingerDeriv)

namespace ZB

/-- `∂∂̄f` in one variable. -/
@[expose] def ddbar (f : ℂ → ℂ) (ζ : ℂ) : ℂ := wirtingerDeriv (fun w ↦ conjWirtingerDeriv f w 1) ζ 1

theorem ddbar_congr {f g : ℂ → ℂ} {ζ : ℂ} (h : f =ᶠ[𝓝 ζ] g) : ddbar f ζ = ddbar g ζ := by
  have h1 : (fun w ↦ conjWirtingerDeriv f w 1) =ᶠ[𝓝 ζ] fun w ↦ conjWirtingerDeriv g w 1 := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [hw.conjWirtingerDeriv_eq]
  rw [ddbar, ddbar, h1.wirtingerDeriv_eq]

theorem contDiff_conjWirtingerDeriv {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun w ↦ conjWirtingerDeriv f w 1 := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  simp only [TauCeti.conjWirtingerDeriv_apply]
  exact ((h.clm_apply contDiff_const).add
    ((h.clm_apply contDiff_const).const_smul Complex.I)).const_smul (2⁻¹ : ℂ)

theorem continuous_ddbar {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : Continuous (ddbar f) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ fun w ↦ conjWirtingerDeriv f w 1) :=
    (contDiff_conjWirtingerDeriv hf).fderiv_right (by simp)
  unfold ddbar
  simp only [TauCeti.wirtingerDeriv_apply]
  have h1 := h.continuous
  fun_prop

/-- The automorphism `φ_z(ζ) = (ζ - z) / (1 - z̄ζ)`. -/
@[expose] def moebius (z ζ : ℂ) : ℂ := (ζ - z) / (1 - conj z * ζ)

theorem hasDerivAt_moebius {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    HasDerivAt (moebius z) ((rho z : ℂ) / (1 - conj z * ζ) ^ 2) ζ := by
  have h := one_sub_conj_mul_ne_zero hz hζ
  have h1 : HasDerivAt (fun ζ ↦ ζ - z) 1 ζ := (hasDerivAt_id ζ).sub_const z
  have h2 : HasDerivAt (fun ζ ↦ 1 - conj z * ζ) (-conj z) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (conj z)).const_sub 1
  refine (h1.div h2 h).congr_deriv ?_
  congr 1
  unfold rho
  push_cast
  rw [← Complex.mul_conj']
  ring

theorem norm_moebius {z ζ : ℂ} : ‖moebius z ζ‖ = ‖ζ - z‖ / ‖1 - conj ζ * z‖ := by
  rw [moebius, norm_div, Complex.norm_one_sub_conj_mul_comm]

theorem norm_deriv_moebius_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    ‖(rho z : ℂ) / (1 - conj z * ζ) ^ 2‖ ≤ 4 * (rho z)⁻¹ := by
  have hρ := rho_pos hz
  have h1 := norm_one_sub_pos hz hζ
  have h2 : rho z ≤ 2 * ‖1 - conj z * ζ‖ := rho_le_two_mul hz hζ
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ (by positivity)]
  rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hρ]
  nlinarith

/-- `∂∂̄(S ∘ φ) = |φ'|² (∂∂̄S) ∘ φ` for `φ` holomorphic. -/
theorem ddbar_comp {S φ : ℂ → ℂ} (hS : ContDiff ℝ ∞ S) {U : Set ℂ} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) {ζ : ℂ} (hζ : ζ ∈ U) :
    ddbar (S ∘ φ) ζ = deriv φ ζ * conj (deriv φ ζ) * ddbar S (φ ζ) := by
  have hφ' : ∀ w ∈ U, HasDerivAt φ (deriv φ w) w := fun w hw ↦
    (hφ.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  let T : ℂ → ℂ := fun w ↦ conjWirtingerDeriv S w 1
  have hT : ContDiff ℝ ∞ T := contDiff_conjWirtingerDeriv hS
  have h1 : (fun w ↦ conjWirtingerDeriv (S ∘ φ) w 1) =ᶠ[𝓝 ζ]
      fun w ↦ conj (deriv φ w) • (T ∘ φ) w := by
    filter_upwards [hU.mem_nhds hζ] with w hw
    rw [TauCeti.conjWirtingerDeriv_comp_eq_conj_smul
      (hS.contDiffAt.differentiableAt (by simp)) (hφ' w hw)]
    rfl
  have hd : DifferentiableAt ℂ (deriv φ) ζ :=
    ((hφ.deriv hU).differentiableAt (hU.mem_nhds hζ))
  have hd' : DifferentiableAt ℝ (fun w ↦ conj (deriv φ w)) ζ :=
    Complex.conjCLE.differentiableAt.comp ζ (hd.restrictScalars ℝ)
  have hTd : DifferentiableAt ℝ T (φ ζ) := hT.contDiffAt.differentiableAt (by simp)
  have hTφ : DifferentiableAt ℝ (T ∘ φ) ζ :=
    hTd.comp ζ ((hφ' ζ hζ).differentiableAt.restrictScalars ℝ)
  -- the chain rule for `∂`
  have h2 : wirtingerDeriv (T ∘ φ) ζ 1 = deriv φ ζ * wirtingerDeriv T (φ ζ) 1 := by
    have h3 := TauCeti.conjWirtingerDeriv_comp_eq_conj_smul (φ := fun w ↦ conj (T w))
      (Complex.conjCLE.differentiableAt.comp (φ ζ) hTd) (hφ' ζ hζ)
    have h4 := TauCeti.conjWirtingerDeriv_conj_comp_apply (T ∘ φ) ζ 1
    have h5 := TauCeti.conjWirtingerDeriv_conj_comp_apply T (φ ζ) 1
    have h6 := congrArg conj (h4.symm.trans (DFunLike.congr_fun h3 1))
    rw [smul_apply, h5] at h6
    simpa using h6
  rw [ddbar, h1.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_smul_apply hd' hTφ,
    hd.wirtingerDeriv_conj_comp_eq_zero, h2]
  simp only [zero_apply, smul_eq_mul, ddbar, T]
  ring

/-- Möbius invariant cutoffs. -/
theorem exists_moebiusCutoff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ disc, ∃ χ : 𝓓(discOpens, ℝ),
      (∀ ζ, 0 ≤ χ ζ) ∧ (∀ ζ ∈ pdisc ε z, χ ζ = 1) ∧
      (∀ ζ ∈ disc, ζ ∉ pdisc r z → ddbar (ofRealTest χ) ζ = 0) ∧
      ∀ ζ ∈ disc, ‖ddbar (ofRealTest χ) ζ‖ ≤ C * (rho z ^ 2)⁻¹ := by
  let r₀ := (1 + ε) / 2
  let r := (1 + r₀) / 2
  have hr₀ : ε < r₀ ∧ r₀ < 1 := by constructor <;> simp only [r₀] <;> linarith
  have hr : r₀ < r ∧ r < 1 := by constructor <;> simp only [r] <;> linarith [hr₀.2]
  obtain ⟨S, hS0, -, hS1, hSr⟩ := exists_testFunction_eq_one_eq_zero (Ω := (⊤ : Opens ℂ))
    (isCompact_closedBall (0 : ℂ) ε) (isOpen_ball (x := (0 : ℂ)) (ε := r₀))
    (closedBall_subset_ball hr₀.1) (subset_univ _)
  let S' : ℂ → ℂ := ofRealTest S
  have hS' : ContDiff ℝ ∞ S' := (ofRealTest S).contDiff
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_ddbar hS').continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨r, by linarith [hr.1, hr₀.1], hr.2, 16 * M, by positivity, fun z hz ↦ ?_⟩
  have hdiff : DifferentiableOn ℂ (moebius z) disc := fun ζ hζ ↦
    (hasDerivAt_moebius hz hζ).differentiableAt.differentiableWithinAt
  have hSm : ∀ ζ, r₀ ≤ ‖moebius z ζ‖ → S (moebius z ζ) = 0 := fun ζ h ↦
    hSr _ (by simpa using h)
  have hlt : ∀ ζ ∈ disc, ζ ∉ pdisc r z → r ≤ ‖moebius z ζ‖ := fun ζ hζ h ↦ by
    rw [norm_moebius]
    exact not_lt.1 fun h' ↦ h ⟨hζ, h'⟩
  obtain ⟨K, hKd, hKc, hK⟩ := pdisc_subset_isCompact (by linarith [hr.1, hr₀.1]) hr.2 hz
  have hsm : ContDiffOn ℝ ∞ (S ∘ moebius z) disc :=
    S.contDiff.comp_contDiffOn ((hdiff.contDiffOn isOpen_ball).restrict_scalars ℝ)
  obtain ⟨χ, hχ⟩ := exists_testFunction_coe_eq (Ω := discOpens)
    (f := disc.indicator (S ∘ moebius z))
    (hsm.congr fun ζ hζ ↦ indicator_of_mem hζ _) hKc hKd fun ζ hζ ↦ by
      by_cases h : ζ ∈ disc
      · rw [indicator_of_mem h]
        exact hSm ζ (hr.1.le.trans (hlt ζ h fun h' ↦ hζ (hK h')))
      · exact indicator_of_notMem h _
  have heq : ∀ ζ ∈ disc, ofRealTest χ =ᶠ[𝓝 ζ] S' ∘ moebius z := fun ζ hζ ↦ by
    filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
    simp only [S', ofRealTest_apply, Function.comp_apply, hχ]
    rw [indicator_of_mem (s := disc) hw, Function.comp_apply]
  refine ⟨χ, fun ζ ↦ ?_, fun ζ hζ ↦ ?_, fun ζ hζ hζr ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [hχ]
    exact indicator_nonneg (fun ζ _ ↦ hS0 _) ζ
  · rw [hχ, indicator_of_mem hζ.1, Function.comp_apply]
    refine hS1 _ ?_
    rw [mem_closedBall_zero_iff, norm_moebius]
    exact hζ.2.le
  · have h0 : ofRealTest χ =ᶠ[𝓝 ζ] fun _ ↦ 0 := by
      have hc : ContinuousAt (fun w ↦ ‖moebius z w‖) ζ :=
        (hasDerivAt_moebius hz hζ).continuousAt.norm
      filter_upwards [heq ζ hζ, hc.eventually (lt_mem_nhds (hr.1.trans_le (hlt ζ hζ hζr)))]
        with w hw hw'
      rw [hw, Function.comp_apply]
      simp only [S', ofRealTest_apply]
      rw [hSm w hw'.le, Complex.ofReal_zero]
    rw [ddbar_congr h0]
    simp [ddbar]
  · have hd := norm_deriv_moebius_le hz hζ
    have hm : ‖moebius z ζ‖ ≤ 1 := by
      rw [norm_moebius]
      exact div_le_one_of_le₀ (norm_sub_lt_norm_one_sub hζ hz).le (norm_nonneg _)
    rw [ddbar_congr (heq ζ hζ), ddbar_comp hS' isOpen_ball hdiff hζ, norm_mul, norm_mul,
      RCLike.norm_conj, (hasDerivAt_moebius hz hζ).deriv]
    have hρ := rho_pos hz
    calc _ ≤ (4 * (rho z)⁻¹) * (4 * (rho z)⁻¹) * M := by
          gcongr
          exact hM _ (mem_closedBall_zero_iff.2 hm)
      _ = _ := by rw [← inv_pow]; ring

end ZB
