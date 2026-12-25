/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Defs
public import ZeroSetsBidisk.Kernels
public import TauCeti.Analysis.Complex.CauchyKernel
public import TauCeti.Analysis.Complex.Pompeiu.Basic

/-!
# The one-variable identities behind Andersson's formula

For `v` regular on a neighbourhood of the closed unit disc:

* `S ∂̄v = v - B v` (Cauchy–Pompeiu);
* `T ∂v = B v - E v`;
* `M ∂∂̄v = v - B v - B̄ v + E v`.

The boundary terms are treated with the cut-off `χ_n = σ((n + 1) ρ - 1)`, where `σ` is a smooth
step function and `ρ = 1 - |ζ|²`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter Metric
open scoped ComplexConjugate ContDiff Topology

namespace Tesi.Andersson

open ZB

/-! ## The cut-off -/

/-- The cut-off `χ_n = σ((n + 1) ρ - 1)`: `1` where `ρ ≥ 2 / (n + 1)`, `0` where
`ρ ≤ 1 / (n + 1)`. -/
def cutoff (n : ℕ) (ζ : ℂ) : ℝ := Real.smoothTransition ((n + 1) * rho ζ - 1)

lemma contDiff_rho_one : ContDiff ℝ 1 rho := by
  unfold rho
  exact contDiff_const.sub (contDiff_norm_sq ℝ)

lemma contDiff_cutoff (n : ℕ) : ContDiff ℝ 1 (cutoff n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_rho_one).sub contDiff_const)

lemma exists_deriv_smoothTransition_le : ∃ M : ℝ, ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have h0 : ∀ x ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition x = 0 := by
    intro x hx
    rcases lt_or_ge x 0 with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
    · have h1 : 1 < x := by
        by_contra h'
        exact hx ⟨h, not_lt.1 h'⟩
      have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds h1] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
  refine ⟨max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hM x hx).trans (le_max_left _ _)
  · simp [h0 x hx]

lemma eventually_cutoff_eq_one {ζ : ℂ} (hζ : ζ ∈ disc) : ∀ᶠ n in atTop, cutoff n =ᶠ[𝓝 ζ] 1 := by
  have h := rho_pos hζ
  have hev : ∀ᶠ n : ℕ in atTop, 4 / rho ζ ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev] with n hn
  have h' : ∀ᶠ y in 𝓝 ζ, rho ζ / 2 < rho y :=
    continuous_rho.continuousAt.eventually_const_lt (by linarith)
  filter_upwards [h'] with y hy
  refine Real.smoothTransition.one_of_one_le ?_
  rw [div_le_iff₀ h] at hn
  nlinarith [n.cast_nonneg (α := ℝ)]

lemma norm_fderiv_rho_le {ζ : ℂ} (hζ : ζ ∈ disc) : ‖fderiv ℝ rho ζ‖ ≤ 2 := by
  have h : HasFDerivAt rho (-((2 : ℕ) • (innerSL ℝ ζ))) ζ := by
    unfold rho
    simpa using ((hasStrictFDerivAt_norm_sq ζ).hasFDerivAt).const_sub 1
  rw [h.fderiv, norm_neg]
  refine (norm_nsmul_le ..).trans ?_
  rw [innerSL_apply_norm]
  rw [mem_disc] at hζ
  push_cast
  linarith

/-- The derivative of the cut-off, times a function that is `O(ρ)`, is bounded. -/
lemma norm_mul_fderiv_cutoff_le {M : ℝ} (hM : ∀ x, |deriv Real.smoothTransition x| ≤ M)
    (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ disc) (e : ℂ) :
    rho ζ * |fderiv ℝ (cutoff n) ζ e| ≤ 4 * M * ‖e‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set x := (n + 1) * rho ζ - 1 with hx
  have hf : HasFDerivAt (cutoff n)
      (deriv Real.smoothTransition x • (((n : ℝ) + 1) • fderiv ℝ rho ζ)) ζ := by
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
    have h2 : HasFDerivAt (fun y ↦ ((n : ℝ) + 1) * rho y - 1)
        (((n : ℝ) + 1) • fderiv ℝ rho ζ) ζ :=
      ((contDiff_rho_one.differentiable one_ne_zero ζ).hasFDerivAt.const_mul _).sub_const 1
    exact h1.comp_hasFDerivAt ζ h2
  rw [hf.fderiv]
  by_cases h : 2 < (n + 1) * rho ζ
  · have h0 : deriv Real.smoothTransition x = 0 := by
      have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < x by rw [hx]; linarith)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
    rw [h0, zero_smul, _root_.zero_apply, abs_zero, mul_zero]
    positivity
  · have hb : |fderiv ℝ rho ζ e| ≤ 2 * ‖e‖ := by
      rw [← Real.norm_eq_abs]
      exact ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_rho_le hζ) e
    simp only [_root_.smul_apply, smul_eq_mul, abs_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
    calc rho ζ * (|deriv Real.smoothTransition x| * ((n + 1) * |fderiv ℝ rho ζ e|))
        = ((n + 1) * rho ζ) * (|deriv Real.smoothTransition x| * |fderiv ℝ rho ζ e|) := by ring
      _ ≤ 2 * (M * (2 * ‖e‖)) := by
          gcongr
          · linarith
          · exact hM x
      _ = 4 * M * ‖e‖ := by ring

/-! ## Functions that vanish on the circle -/

lemma closedBall_subset_ball_of_one_lt {R : ℝ} (hR : 1 < R) :
    closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR

lemma disc_subset_closedBall : disc ⊆ closedBall (0 : ℂ) 1 := ball_subset_closedBall

lemma disc_subset_ball {R : ℝ} (hR : 1 < R) : disc ⊆ ball (0 : ℂ) R := ball_subset_ball hR.le

/-- A function continuous near the closed disc is integrable on the disc. -/
lemma integrableOn_disc_of_continuousOn {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f disc :=
  (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set disc_subset_closedBall

/-- An integrable kernel times a function continuous near the closed disc is integrable. -/
lemma integrableOn_disc_mul {k f : ℂ → ℂ} (hk : IntegrableOn k disc)
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn (fun ζ ↦ k ζ * f ζ) disc := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  refine hk.mul_bdd (c := C)
    ((hf.mono disc_subset_closedBall).aestronglyMeasurable measurableSet_disc) ?_
  filter_upwards [ae_restrict_mem measurableSet_disc] with ζ hζ
  exact hC ζ (disc_subset_closedBall hζ)

lemma continuousOn_fderiv_apply_closedBall {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hF : ContDiffOn ℝ 1 F (ball 0 R)) (e : ℂ) :
    ContinuousOn (fun ζ ↦ fderiv ℝ F ζ e) (closedBall 0 1) :=
  ((hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
    (closedBall_subset_ball_of_one_lt hR)).clm_apply continuousOn_const

lemma hasCompactSupport_cutoff_mul (n : ℕ) (F : ℂ → ℂ) :
    HasCompactSupport (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) ∧
      tsupport (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) ⊆ disc := by
  set r := Real.sqrt (1 - 1 / (n + 1))
  have hn : (0 : ℝ) ≤ 1 - 1 / (n + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have hr : r < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  have hsupp : Function.support (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) ⊆ closedBall 0 r := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff]
    by_contra h
    refine hζ ?_
    have h2 : 1 - 1 / ((n : ℝ) + 1) < ‖ζ‖ ^ 2 := (Real.sqrt_lt hn (norm_nonneg _)).1 (not_le.1 h)
    have h3 : (n + 1) * rho ζ - 1 ≤ 0 := by
      have h4 : rho ζ ≤ 1 / (n + 1) := by unfold rho; linarith
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
    simp only [cutoff, Real.smoothTransition.zero_of_nonpos h3, ofReal_zero, zero_mul]
  have ht : tsupport (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) ⊆ closedBall 0 r :=
    closure_minimal hsupp isClosed_closedBall
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans (closedBall_subset_ball hr)⟩

lemma contDiff_cutoff_mul {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hF : ContDiffOn ℝ 1 F (ball 0 R))
    (n : ℕ) : ContDiff ℝ 1 (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) := by
  refine contDiff_iff_contDiffAt.2 fun ζ ↦ ?_
  by_cases hζ : ζ ∈ tsupport (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ)
  swap
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 hζ)
  have h1 : ζ ∈ ball (0 : ℂ) R := disc_subset_ball hR ((hasCompactSupport_cutoff_mul n F).2 hζ)
  exact (ofRealCLM.contDiff.comp (contDiff_cutoff n)).contDiffAt.mul
    (hF.contDiffAt (isOpen_ball.mem_nhds h1))

lemma fderiv_cutoff_mul_apply {F : ℂ → ℂ} {ζ : ℂ} (hF : DifferentiableAt ℝ F ζ) (n : ℕ) (e : ℂ) :
    fderiv ℝ (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) ζ e =
      cutoff n ζ * fderiv ℝ F ζ e + (fderiv ℝ (cutoff n) ζ e : ℂ) * F ζ := by
  have hc : HasFDerivAt (fun ζ ↦ (cutoff n ζ : ℂ)) (ofRealCLM.comp (fderiv ℝ (cutoff n) ζ)) ζ :=
    ofRealCLM.hasFDerivAt.comp ζ
      ((contDiff_cutoff n).differentiable one_ne_zero ζ).hasFDerivAt
  have h : HasFDerivAt (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ)
      ((cutoff n ζ : ℂ) • fderiv ℝ F ζ +
        F ζ • ofRealCLM.comp (fderiv ℝ (cutoff n) ζ)) ζ := hc.mul hF.hasFDerivAt
  rw [h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, smul_eq_mul]
  ring

/-- The derivatives of `χ_n F` tend to those of `F`, against any integrable kernel. -/
lemma tendsto_integral_mul_fderiv_cutoff {F k : ℂ → ℂ} {R C : ℝ} (hR : 1 < R)
    (hF : ContDiffOn ℝ 1 F (ball 0 R)) (hC : ∀ ζ ∈ disc, ‖F ζ‖ ≤ C * rho ζ)
    (hk : IntegrableOn k disc) (e : ℂ) :
    Tendsto (fun n ↦ ∫ ζ in disc, k ζ * fderiv ℝ (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) ζ e) atTop
      (𝓝 (∫ ζ in disc, k ζ * fderiv ℝ F ζ e)) := by
  obtain ⟨M, hM⟩ := exists_deriv_smoothTransition_le
  have hC0 : 0 ≤ C := by
    have h0 : (0 : ℂ) ∈ disc := by simp [mem_disc]
    have := (norm_nonneg _).trans (hC 0 h0)
    simpa [rho] using this
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuousOn_fderiv_apply_closedBall hR hF e)
  refine tendsto_integral_of_dominated_convergence (fun ζ ↦ ‖k ζ‖ * (D + C * (4 * M * ‖e‖)))
    (fun n ↦ ?_) (hk.norm.mul_const _) (fun n ↦ ?_) ?_
  · exact hk.aestronglyMeasurable.mul (((contDiff_cutoff_mul hR hF n).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_disc] with ζ hζ
    have hFd : DifferentiableAt ℝ F ζ :=
      (hF.contDiffAt (isOpen_ball.mem_nhds (disc_subset_ball hR hζ))).differentiableAt one_ne_zero
    rw [norm_mul, fderiv_cutoff_mul_apply hFd]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (show 0 ≤ cutoff n ζ from
        Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        (hD ζ (disc_subset_closedBall hζ))
    · rw [norm_mul, norm_real, Real.norm_eq_abs]
      calc |fderiv ℝ (cutoff n) ζ e| * ‖F ζ‖
          ≤ |fderiv ℝ (cutoff n) ζ e| * (C * rho ζ) := by gcongr; exact hC ζ hζ
        _ = C * (rho ζ * |fderiv ℝ (cutoff n) ζ e|) := by ring
        _ ≤ C * (4 * M * ‖e‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_fderiv_cutoff_le hM n hζ e) hC0
  · filter_upwards [ae_restrict_mem measurableSet_disc] with ζ hζ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoff_eq_one hζ] with n hn
    have he : (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) =ᶠ[𝓝 ζ] F := by
      filter_upwards [hn] with y hy
      simp [hy]
    rw [he.fderiv_eq]

lemma setIntegral_disc_eq_integral {f : ℂ → ℂ} (h : ∀ ζ ∉ disc, f ζ = 0) :
    ∫ ζ in disc, f ζ = ∫ ζ, f ζ := setIntegral_eq_integral_of_forall_compl_eq_zero h

lemma fderiv_cutoff_mul_eq_zero (F : ℂ → ℂ) (n : ℕ) (e : ℂ) {ζ : ℂ} (hζ : ζ ∉ disc) :
    fderiv ℝ (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) ζ e = 0 := by
  rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hζ ((hasCompactSupport_cutoff_mul n F).2 h),
    _root_.zero_apply]

/-- Stokes: the integral of a derivative of a function that vanishes on the circle is zero. -/
theorem integral_fderiv_disc_eq_zero {F : ℂ → ℂ} {R C : ℝ} (hR : 1 < R)
    (hF : ContDiffOn ℝ 1 F (ball 0 R)) (hC : ∀ ζ ∈ disc, ‖F ζ‖ ≤ C * rho ζ) (e : ℂ) :
    ∫ ζ in disc, fderiv ℝ F ζ e = 0 := by
  have h := tendsto_integral_mul_fderiv_cutoff hR hF hC (k := fun _ ↦ 1)
    (integrableOn_disc_of_continuousOn continuousOn_const) e
  simp only [one_mul] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n ↦ ?_)
  set G := fun ζ ↦ (cutoff n ζ : ℂ) * F ζ
  have hG1 : ContDiff ℝ 1 G := contDiff_cutoff_mul hR hF n
  have hGc : HasCompactSupport G := (hasCompactSupport_cutoff_mul n F).1
  have hint : Integrable fun ζ ↦ fderiv ℝ G ζ e :=
    ((hG1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hGc.fderiv_apply ℝ e)
  rw [setIntegral_disc_eq_integral fun ζ hζ ↦ fderiv_cutoff_mul_eq_zero F n e hζ]
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e)
    (f := fun _ : ℂ ↦ (1 : ℂ)) (g := G) (by simp) (by simpa using hint)
    (by simpa using hG1.continuous.integrable_of_hasCompactSupport (μ := volume) hGc)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hG1.differentiable one_ne_zero x)
  simp at h1
  exact h1.symm

lemma integrableOn_inv_sub_disc (z : ℂ) : IntegrableOn (fun ζ ↦ (z - ζ)⁻¹) disc :=
  ((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact
    (isCompact_closedBall 0 1)).mono_set disc_subset_closedBall

/-- Cauchy–Pompeiu for functions that vanish on the circle. -/
theorem pompeiu_disc {F : ℂ → ℂ} {R C : ℝ} (hR : 1 < R)
    (hF : ContDiffOn ℝ 1 F (ball 0 R)) (hC : ∀ ζ ∈ disc, ‖F ζ‖ ≤ C * rho ζ) {z : ℂ}
    (hz : z ∈ disc) : ∫ ζ in disc, (z - ζ)⁻¹ * dzbar₁ F ζ = Real.pi * F z := by
  have h1 := tendsto_integral_mul_fderiv_cutoff hR hF hC (integrableOn_inv_sub_disc z) 1
  have h2 := tendsto_integral_mul_fderiv_cutoff hR hF hC (integrableOn_inv_sub_disc z) I
  have hsplit : ∀ G : ℂ → ℂ, (∀ e, IntegrableOn (fun ζ ↦ (z - ζ)⁻¹ * fderiv ℝ G ζ e) disc) →
      ∫ ζ in disc, (z - ζ)⁻¹ * dzbar₁ G ζ =
        ((∫ ζ in disc, (z - ζ)⁻¹ * fderiv ℝ G ζ 1) +
          I * ∫ ζ in disc, (z - ζ)⁻¹ * fderiv ℝ G ζ I) / 2 := by
    intro G hG
    rw [← integral_const_mul, ← integral_add (hG 1) ((hG I).const_mul I), ← integral_div]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [dzbar₁]
    ring
  have hFint : ∀ e, IntegrableOn (fun ζ ↦ (z - ζ)⁻¹ * fderiv ℝ F ζ e) disc := fun e ↦
    integrableOn_disc_mul (integrableOn_inv_sub_disc z)
      (continuousOn_fderiv_apply_closedBall hR hF e)
  have hGint : ∀ n e, IntegrableOn
      (fun ζ ↦ (z - ζ)⁻¹ * fderiv ℝ (fun ζ ↦ (cutoff n ζ : ℂ) * F ζ) ζ e) disc := fun n e ↦
    integrableOn_disc_mul (integrableOn_inv_sub_disc z)
      (((contDiff_cutoff_mul hR hF n).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).continuousOn
  have h3 := (h1.add (h2.const_mul I)).div_const 2
  rw [← hsplit F hFint] at h3
  have h4 : Tendsto (fun n ↦ (Real.pi : ℂ) * ((cutoff n z : ℂ) * F z)) atTop
      (𝓝 (Real.pi * F z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoff_eq_one hz] with n hn
    simp [hn.self_of_nhds]
  refine tendsto_nhds_unique h3 (h4.congr fun n ↦ ?_)
  rw [← hsplit _ (hGint n)]
  set G := fun ζ ↦ (cutoff n ζ : ℂ) * F ζ
  have hG1 : ContDiff ℝ 1 G := contDiff_cutoff_mul hR hF n
  have hGc : HasCompactSupport G := (hasCompactSupport_cutoff_mul n F).1
  have h := hGc.two_pi_inv_smul_integral_sub_inv_smul_fderiv_apply_one_add_I_smul_apply_I hG1 z
  have h' : ∫ ζ, (z - ζ)⁻¹ * dzbar₁ G ζ = Real.pi * G z := by
    have he : ∫ ζ, (z - ζ)⁻¹ • (fderiv ℝ G ζ 1 + I • fderiv ℝ G ζ I) =
        2 * ∫ ζ, (z - ζ)⁻¹ * dzbar₁ G ζ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      simp only [dzbar₁, smul_eq_mul]
      ring
    rw [he, smul_eq_mul] at h
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [← h]
    field_simp
  rw [setIntegral_disc_eq_integral fun ζ hζ ↦ ?_]
  · exact h'.symm
  · simp [dzbar₁, G, fderiv_cutoff_mul_eq_zero F n _ hζ]

end Tesi.Andersson
