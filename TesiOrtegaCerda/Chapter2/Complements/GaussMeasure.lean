/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Complements.GaussBasic
public import BrunaOrtegaCerda.Defs
public import AnalysisToolkit.Weights.Mollifier
public import ZeroSetsBidisk.Currents.PositiveFunctional
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The Riesz measure of a subharmonic function (Theorem 2.8, first part)

`Δu ≥ 0` in the sense of distributions, so that `Δu` is a positive measure.

## Implementation notes

The positivity is obtained from the sub-mean value inequality for a radial kernel `k_s` and the
potential `P_s` of `k_s - δ₀` (`AnalysisToolkit`): `∫ P_s(z - ζ) Δφ(z) dz = (k_s ∗ φ)(ζ) - φ(ζ)`.
The measure is then given by `ZB.exists_measure_of_nonneg` (Riesz-Markov).
-/

public noncomputable section

open MeasureTheory Metric Set Filter Laplacian TopologicalSpace AnalysisToolkit
open scoped ENNReal Topology ContDiff Distributions ComplexOrder

namespace Tesi.Chapter2

namespace Gauss

variable {u : ℂ → EReal}

/-- `u` as a real function, `0` outside the disc. -/
def realExt (u : ℂ → EReal) : ℂ → ℝ := (ball (0 : ℂ) 1).indicator fun z ↦ (u z).toReal

/-- `realExt u` is integrable on the compact subsets of the disc. -/
lemma integrableOn_realExt (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) {K : Set ℂ} (hK : IsCompact K) (hKb : K ⊆ ball 0 1) :
    IntegrableOn (realExt u) K := by
  refine ((locallyIntegrableOn_toReal hu hne).integrableOn_compact_subset hKb hK).congr_fun
    (fun z hz ↦ ?_) hK.measurableSet
  simp [realExt, indicator_of_mem (hKb hz)]

/-- `realExt u` is measurable. -/
lemma measurable_realExt (hu : IsSubharmonicOn (ball 0 1) u) : Measurable (realExt u) := by
  have h := measurable_extension hu
  have e : realExt u = (ball (0 : ℂ) 1).indicator fun z ↦ (extend u z).toReal := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [realExt, indicator_of_mem hz, extend_of_mem hz]
    · simp only [realExt, indicator_of_notMem hz]
  rw [e]
  exact (measurable_ereal_toReal.comp h).indicator measurableSet_ball

/-- The mollifying kernel is radial. -/
lemma mollifierKernel_eq_norm (s : ℝ) (x : ℂ) :
    mollifierKernel s x = mollifierKernel s (‖x‖ : ℂ) := by
  simp [mollifierKernel, averagingKernel, radialKernel]

/-- The mollifying kernel is even. -/
lemma mollifierKernel_sub_comm (s : ℝ) (x y : ℂ) :
    mollifierKernel s (x - y) = mollifierKernel s (y - x) := by
  rw [mollifierKernel_eq_norm, norm_sub_rev, ← mollifierKernel_eq_norm]

/-- The sub-mean value inequality for the mollifying kernel. -/
lemma le_integral_kernel_mul (hu : IsSubharmonicOn (ball 0 1) u) {s R : ℝ} (hs : 0 < s)
    (hR : R < 1) {z : ℂ} (hz : closedBall z s ⊆ closedBall 0 R) (hbot : u z ≠ ⊥) :
    realExt u z ≤ ∫ w, mollifierKernel s (w - z) * realExt u w := by
  obtain ⟨M, -, hM⟩ := exists_bound hu hR
  have hsub : closedBall z s ⊆ ball (0 : ℂ) 1 := hz.trans (closedBall_subset_ball hR)
  have hzb : z ∈ ball (0 : ℂ) 1 := hsub (mem_closedBall_self hs.le)
  have hfz : defect u M z ≠ ⊤ := by
    rw [defect_of_mem hzb, Ne, EReal.toENNReal_eq_top_iff]
    induction hx : u z using EReal.rec with
    | bot => exact absurd hx hbot
    | top => exact absurd hx (hu.lt_top z hzb).ne
    | coe x => exact EReal.coe_ne_top (M - x)
  set k : ℂ → ℝ := fun w ↦ mollifierKernel s (w - z)
  have hk0 : ∀ w, 0 ≤ k w := fun w ↦ mollifierKernel_nonneg hs _
  have hkc : Continuous k :=
    (contDiff_mollifierKernel s).continuous.comp (continuous_id.sub continuous_const)
  have hksupp : ∀ w ∉ ball z s, k w = 0 := fun w hw ↦
    mollifierKernel_eq_zero hs (by simpa [dist_eq_norm] using hw)
  have hkint : Integrable k :=
    ((contDiff_mollifierKernel s).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierKernel hs)).comp_sub_right z
  have hk1 : ∫ w, k w = 1 := integral_mollifierKernel_sub hs z
  set f : ℂ → ℝ≥0∞ := defect u M
  have hfm : Measurable f := measurable_defect hu M
  have hle : ∫⁻ w, ENNReal.ofReal (k w) * f w ≤ f z := by
    have h := lintegral_radial_defect_le hu hR hM hz
      (k := fun r ↦ ENNReal.ofReal (mollifierKernel s (r : ℂ)))
      (ENNReal.measurable_ofReal.comp ((contDiff_mollifierKernel s).continuous.comp
        Complex.continuous_ofReal).measurable)
    have e : ∀ w, ENNReal.ofReal (mollifierKernel s (‖w - z‖ : ℂ)) = ENNReal.ofReal (k w) :=
      fun w ↦ by rw [← mollifierKernel_eq_norm]
    simp only [e] at h
    have e1 : ∫⁻ w in ball z s, ENNReal.ofReal (k w) = 1 := by
      rw [setLIntegral_eq_of_support_subset, ← ofReal_integral_eq_lintegral_ofReal hkint
        (.of_forall hk0), hk1, ENNReal.ofReal_one]
      intro w hw
      by_contra h'
      exact hw (by simp [hksupp w h'])
    rw [e1, one_mul, setLIntegral_eq_of_support_subset] at h
    · exact h
    · intro w hw
      by_contra h'
      exact hw (by simp [hksupp w h'])
  have hfin : ∫⁻ w, ENNReal.ofReal (k w) * f w ≠ ⊤ := ne_top_of_le_ne_top hfz hle
  have hkm : Measurable fun w ↦ ENNReal.ofReal (k w) * f w :=
    (ENNReal.measurable_ofReal.comp hkc.measurable).mul hfm
  have htr : ∀ w, (ENNReal.ofReal (k w) * f w).toReal = k w * (f w).toReal := fun w ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hk0 w)]
  have hkf : Integrable fun w ↦ k w * (f w).toReal :=
    (integrable_toReal_of_lintegral_ne_top hkm.aemeasurable hfin).congr (.of_forall htr)
  have hkfle : ∫ w, k w * (f w).toReal ≤ (f z).toReal := by
    have h := integral_toReal hkm.aemeasurable (ae_lt_top hkm hfin)
    simp only [htr] at h
    rw [h]
    exact ENNReal.toReal_mono hfz hle
  have hae : ∀ᵐ w, k w * realExt u w = M * k w - k w * (f w).toReal := by
    have hfi : ∀ᵐ w, w ∈ closedBall z s → f w ≠ ⊤ := by
      refine (ae_restrict_iff' measurableSet_closedBall).1 ?_
      refine (ae_lt_top hfm (ne_top_of_le_ne_top ?_ (lintegral_mono fun w ↦
        defect_le_negPart_add M w))).mono fun w hw ↦ hw.ne
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        measure_closedBall_lt_top.ne⟩
      have hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥ := ⟨z, hzb, hbot⟩
      exact (lintegral_negPart_lt_top hu hne (isCompact_closedBall z s) hsub).ne
    filter_upwards [hfi] with w hw
    by_cases hws : w ∈ ball z s
    · have hwc := ball_subset_closedBall hws
      rw [realExt, indicator_of_mem (hsub hwc), toReal_eq_of_defect_ne_top (hsub hwc)
        (hM w (hz hwc)) (hw hwc)]
      ring
    · rw [hksupp w hws]
      ring
  have hzu : realExt u z = M - (f z).toReal := by
    rw [realExt, indicator_of_mem hzb]
    exact toReal_eq_of_defect_ne_top hzb (hM z (hz (mem_closedBall_self hs.le))) hfz
  change _ ≤ ∫ w, k w * realExt u w
  rw [integral_congr_ae hae, integral_sub (hkint.const_mul M) hkf, integral_const_mul, hk1,
    mul_one, hzu]
  linarith

/-- The integral of the potential `P₁` of `k₁ - δ₀` is positive. -/
lemma integral_mollifierPotential_pos : 0 < ∫ y, mollifierPotential 1 y := by
  obtain ⟨χ, hχ0, -, hχ1⟩ := ZB.exists_testFunction_eq_one (Ω := (⊤ : Opens ℂ))
    (isCompact_closedBall (0 : ℂ) 2) (subset_univ _)
  set ψ : ℂ → ℝ := fun z ↦ χ z * ‖z‖ ^ 2 with hψ
  have hψs : ContDiff ℝ 2 ψ :=
    (contDiff_infty.1 χ.contDiff 2).mul (contDiff_norm_sq ℝ)
  have hψc : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
  have h := integral_mollifierPotential_mul_laplacian one_pos hψs hψc 0
  simp only [sub_zero] at h
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  rw [hψ0, sub_zero] at h
  have hΔ : ∀ z, mollifierPotential 1 z * Δ ψ z = mollifierPotential 1 z * 4 := fun z ↦ by
    rcases lt_or_ge ‖z‖ 1 with hz | hz
    · have e : ψ =ᶠ[𝓝 z] fun w ↦ ‖w‖ ^ 2 := by
        have : ball (0 : ℂ) 2 ∈ 𝓝 z :=
          isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hz.trans one_lt_two))
        filter_upwards [this] with w hw
        rw [hψ]
        simp only [hχ1 w (ball_subset_closedBall hw), one_mul]
      have h4 : Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
        have e2 : (fun w : ℂ ↦ ‖w‖ ^ 2) = (fun w ↦ w.re ^ 2 + w.im ^ 2) := by
          funext w
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, e2]
        have hd : ∀ v : ℂ, iteratedFDeriv ℝ 2 (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2) z ![v, v] =
            2 * (v.re ^ 2 + v.im ^ 2) := by
          intro v
          have h1 : fderiv ℝ (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2) = fun w ↦
              (2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM := by
            funext w
            refine HasFDerivAt.fderiv ?_
            have := (Complex.reCLM.hasFDerivAt (x := w)).pow 2 |>.add
              ((Complex.imCLM.hasFDerivAt (x := w)).pow 2)
            simpa [Pi.add_def, Pi.pow_def] using this
          have h2 : HasFDerivAt (fun w : ℂ ↦ (2 * w.re) • Complex.reCLM +
              (2 * w.im) • Complex.imCLM)
              (((2 : ℝ) • Complex.reCLM).smulRight Complex.reCLM +
                ((2 : ℝ) • Complex.imCLM).smulRight Complex.imCLM) z := by
            exact (((Complex.reCLM.hasFDerivAt.const_mul 2).smul_const Complex.reCLM).add
              ((Complex.imCLM.hasFDerivAt.const_mul 2).smul_const Complex.imCLM))
          rw [iteratedFDeriv_two_apply, h1, h2.fderiv]
          simp
          ring
        simp only [hd, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
        norm_num
      rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds, h4]
    · rw [mollifierPotential_eq_zero one_pos hz, zero_mul, zero_mul]
  simp only [hΔ] at h
  rw [integral_mul_const] at h
  have hpos : 0 < ∫ z, mollifierKernel 1 z * ψ z := by
    have hc : Continuous fun z ↦ mollifierKernel 1 z * ψ z :=
      (contDiff_mollifierKernel 1).continuous.mul hψs.continuous
    refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψc.mul_left
      (fun z ↦ mul_nonneg (mollifierKernel_nonneg one_pos z)
        (mul_nonneg (hχ0 z) (sq_nonneg _))) (x := ((1 / 4 : ℝ) : ℂ)) ?_
    have hn : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h1 := indicator_le_mollifierKernel one_pos ((1 / 4 : ℝ) : ℂ)
    rw [indicator_of_mem (mem_ball_zero_iff.2 (by rw [hn]; norm_num))] at h1
    have h2 : 0 < mollifierKernel 1 ((1 / 4 : ℝ) : ℂ) :=
      lt_of_lt_of_le (by simp [Real.pi_pos]) h1
    have h3 : ψ ((1 / 4 : ℝ) : ℂ) = (1 / 4) ^ 2 := by
      simp only [hψ, hn]
      rw [hχ1 _ (mem_closedBall_zero_iff.2 (by rw [hn]; norm_num)), one_mul]
    rw [h3]
    positivity
  linarith

/-- The average of `Δφ` around `ζ` at scale `s`, against the potential of the mollifier. -/
private def lapAverage (φ : ℂ → ℝ) (s : ℝ) (ζ : ℂ) : ℝ :=
  ∫ y, mollifierPotential 1 y * Δ φ (ζ + (s : ℂ) * y)

/-- `s²` times the average of `Δφ` is the mollification of `φ` minus `φ`. -/
private theorem sq_mul_lapAverage {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {s : ℝ} (hs : 0 < s) (ζ : ℂ) :
    s ^ 2 * lapAverage φ s ζ = (∫ z, mollifierKernel s (z - ζ) * φ z) - φ ζ := by
  rw [← integral_mollifierPotential_mul_laplacian hs (contDiff_infty.1 hφ 2) hc ζ]
  have h1 : ∫ z, mollifierPotential s (z - ζ) * Δ φ z =
      ∫ x, mollifierPotential s x * Δ φ (ζ + x) := by
    rw [← integral_add_left_eq_self (fun z ↦ mollifierPotential s (z - ζ) * Δ φ z) ζ]
    simp only [add_sub_cancel_left]
  have h2 := Measure.integral_comp_smul_of_nonneg volume
    (fun x ↦ mollifierPotential s x * Δ φ (ζ + x)) s (hR := hs.le)
  rw [Complex.finrank_real_complex, smul_eq_mul] at h2
  have h3 : ∫ x, mollifierPotential s (s • x) * Δ φ (ζ + s • x) = lapAverage φ s ζ := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with x hx
    rw [mollifierPotential_eq_inv_smul hs (smul_ne_zero hs.ne' hx), inv_smul_smul₀ hs.ne',
      Complex.real_smul]
  rw [h1, ← h3, h2, mul_inv_cancel_left₀ (pow_ne_zero 2 hs.ne')]

/-- The average of `Δφ` vanishes far from the support of `φ`. -/
private theorem lapAverage_eq_zero {φ : ℂ → ℝ} {s d : ℝ} (hs : 0 < s) (hsd : s < d) {ζ : ℂ}
    (hζ : ζ ∉ cthickening d (tsupport φ)) : lapAverage φ s ζ = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h ↦ hζ ?_)
    refine mem_cthickening_of_dist_le ζ _ d _ (TauCeti.tsupport_laplacian_subset φ h) ?_
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_right hs.le hy.le).trans hsd.le
  · exact mul_eq_zero_of_left (mollifierPotential_eq_zero one_pos hy) _

/-- The integrability of `u(ζ) k_s(z - ζ) φ(z)` on the product. -/
private theorem integrable_mul_mollifierKernel_mul {u φ : ℂ → ℝ} (hm : Measurable u)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {s d : ℝ} (hs : 0 < s) (hsd : s < d)
    (huK : IntegrableOn u (cthickening d (tsupport φ))) :
    Integrable (Function.uncurry fun ζ z ↦ u ζ * (mollifierKernel s (z - ζ) * φ z))
      (volume.prod volume) := by
  set K := cthickening d (tsupport φ)
  have hKc : IsCompact K := hc.isCompact.cthickening
  obtain ⟨Cφ, hCφ⟩ := hφ.bounded_above_of_compact_support hc
  have hker : ∀ ζ z : ℂ, φ z ≠ 0 → ζ ∉ K → mollifierKernel s (z - ζ) = 0 := by
    intro ζ z hz hζ
    refine mollifierKernel_eq_zero hs (le_of_lt ?_)
    refine hsd.trans (lt_of_not_ge fun h ↦ hζ ?_)
    refine mem_cthickening_of_dist_le ζ z d _ (subset_tsupport φ hz) ?_
    rwa [dist_comm, dist_eq_norm]
  have hb : Integrable (fun p : ℂ × ℂ ↦
      K.indicator (fun ζ ↦ 4 / (Real.pi * s ^ 2) * |u ζ|) p.1 *
        (tsupport φ).indicator (fun _ ↦ Cφ) p.2) (volume.prod volume) := by
    refine Integrable.mul_prod ?_ ?_
    · exact (integrable_indicator_iff hKc.measurableSet).2 (huK.abs.const_mul _)
    · exact (integrable_indicator_iff hc.isCompact.measurableSet).2
        (integrableOn_const hc.isCompact.measure_lt_top.ne)
  refine hb.mono' ?_ (.of_forall fun p ↦ ?_)
  · exact ((hm.comp measurable_fst).mul
      ((((contDiff_mollifierKernel s).continuous.comp (continuous_snd.sub continuous_fst)).mul
        (hφ.comp continuous_snd)).measurable)).aestronglyMeasurable
  obtain ⟨ζ, z⟩ := p
  simp only [Function.uncurry]
  by_cases hz : φ z = 0
  · rw [hz, mul_zero, mul_zero, norm_zero]
    refine mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)
      (indicator_nonneg (fun _ _ ↦ (norm_nonneg _).trans (hCφ 0)) _)
  by_cases hζ : ζ ∈ K
  swap
  · rw [hker ζ z hz hζ, zero_mul, mul_zero, norm_zero, indicator_of_notMem hζ, zero_mul]
  rw [indicator_of_mem hζ, indicator_of_mem (subset_tsupport φ hz), norm_mul, norm_mul,
    Real.norm_eq_abs (u ζ),
    Real.norm_of_nonneg (mollifierKernel_nonneg hs _)]
  have hk4 : mollifierKernel s (z - ζ) ≤ 4 / (Real.pi * s ^ 2) :=
    (mollifierKernel_le_indicator hs _).trans (mul_le_of_le_one_right (by positivity)
      (indicator_le_self' (fun _ _ ↦ zero_le_one) _))
  calc |u ζ| * (mollifierKernel s (z - ζ) * ‖φ z‖)
      ≤ |u ζ| * (4 / (Real.pi * s ^ 2) * Cφ) := by
        gcongr
        exact hCφ z
    _ = 4 / (Real.pi * s ^ 2) * |u ζ| * Cφ := by ring

/-- The integrals of `u` against the averages of `Δφ` are nonnegative. -/
private theorem integral_mul_lapAverage_nonneg (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ ball 0 1) (hφ0 : ∀ z, 0 ≤ φ z)
    {d R s : ℝ} (hs : 0 < s) (hsd : s < d) (hR : R < 1)
    (hKR : cthickening d (tsupport φ) ⊆ closedBall (0 : ℂ) R)
    (huK : IntegrableOn (realExt u) (cthickening d (tsupport φ))) :
    0 ≤ ∫ ζ, realExt u ζ * lapAverage φ s ζ := by
  set K := cthickening d (tsupport φ)
  have hm := measurable_realExt hu
  set F : ℂ → ℂ → ℝ := fun ζ z ↦ realExt u ζ * (mollifierKernel s (z - ζ) * φ z) with hF
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) :=
    integrable_mul_mollifierKernel_mul hm hφ.continuous hc hs hsd huK
  -- the two orders of integration
  have h1 : ∫ ζ, ∫ z, F ζ z = ∫ z, φ z * ∫ ζ, mollifierKernel s (ζ - z) * realExt u ζ := by
    rw [integral_integral_swap hFi]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hF]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [mollifierKernel_sub_comm s z ζ]
    ring
  have hφu : Integrable fun z ↦ φ z * realExt u z := by
    have h := (huK.mono_set (self_subset_cthickening _)).mul_continuousOn
      hφ.continuous.continuousOn hc.isCompact
    exact (h.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).congr
      (.of_forall fun x ↦ mul_comm _ _)
  have hFz : Integrable fun z ↦ φ z * ∫ ζ, mollifierKernel s (ζ - z) * realExt u ζ := by
    refine hFi.integral_prod_right.congr (.of_forall fun z ↦ ?_)
    simp only [Function.uncurry, hF]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [mollifierKernel_sub_comm s z ζ]
    ring
  have hle : ∫ z, φ z * realExt u z ≤ ∫ ζ, ∫ z, F ζ z := by
    rw [h1]
    refine integral_mono_ae hφu hFz ?_
    have hbot := (ae_restrict_iff' measurableSet_ball).1 (ae_ne_bot hu hne)
    filter_upwards [hbot] with z hz
    by_cases hz0 : φ z = 0
    · simp [hz0]
    have hzt := subset_tsupport φ hz0
    have hball : closedBall z s ⊆ K := fun w hw ↦
      mem_cthickening_of_dist_le w z d _ hzt ((mem_closedBall.1 hw).trans hsd.le)
    exact mul_le_mul_of_nonneg_left (le_integral_kernel_mul hu hs hR (hball.trans hKR)
      (hz (hsupp hzt))) (hφ0 z)
  have h2 : ∫ ζ, realExt u ζ * (s ^ 2 * lapAverage φ s ζ) =
      (∫ ζ, ∫ z, F ζ z) - ∫ z, φ z * realExt u z := by
    have hu' : Integrable fun ζ ↦ φ ζ * realExt u ζ := hφu
    have hF1 : Integrable fun ζ ↦ ∫ z, F ζ z := hFi.integral_prod_left
    rw [← integral_sub hF1 hu']
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [sq_mul_lapAverage hφ hc hs ζ, hF]
    rw [integral_const_mul]
    ring
  have h3 : ∫ ζ, realExt u ζ * (s ^ 2 * lapAverage φ s ζ)
      = s ^ 2 * ∫ ζ, realExt u ζ * lapAverage φ s ζ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ζ ↦ by ring)
  have h4 : 0 ≤ s ^ 2 * ∫ ζ, realExt u ζ * lapAverage φ s ζ := by
    rw [← h3, h2]
    linarith
  exact nonneg_of_mul_nonneg_right h4 (pow_pos hs 2)

/-- The integrals of `u` against the averages of `Δφ` tend to the integral against `Δφ`, up to the
mass of the potential. -/
private theorem tendsto_integral_mul_lapAverage {u φ : ℂ → ℝ} (hm : Measurable u)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {d : ℝ} (hd : 0 < d)
    (huK : IntegrableOn u (cthickening d (tsupport φ))) :
    Tendsto (fun s ↦ ∫ ζ, u ζ * lapAverage φ s ζ) (𝓝[>] 0)
      (𝓝 (∫ ζ, u ζ * ((∫ y, mollifierPotential 1 y) * Δ φ ζ))) := by
  set K := cthickening d (tsupport φ)
  have hKc : IsCompact K := hc.isCompact.cthickening
  have hΔc : Continuous (Δ φ) :=
    (contDiff_infty.1 hφ 2 : ContDiff ℝ 2 φ).continuous_laplacian
  have hΔs : HasCompactSupport (Δ φ) :=
    HasCompactSupport.intro hc.isCompact fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hz (TauCeti.tsupport_laplacian_subset φ h)
  obtain ⟨CΔ, hCΔ⟩ := hΔc.bounded_above_of_compact_support hΔs
  set P := mollifierPotential 1
  have hPi : Integrable P := by
    obtain ⟨C, -, h⟩ := exists_integral_abs_mollifierPotential_le
    exact (h 1 one_pos).1
  have hPm : Measurable P :=
    measurable_mollifierPotential.comp (measurable_const.prodMk measurable_id)
  -- the limit `s → 0`
  have hlimI : ∀ ζ, Tendsto (fun s ↦ lapAverage φ s ζ) (𝓝[>] 0) (𝓝 ((∫ y, P y) * Δ φ ζ)) := by
    intro ζ
    rw [← integral_mul_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ |P y| * CΔ)
      (.of_forall fun s ↦ ?_) (.of_forall fun s ↦ .of_forall fun y ↦ ?_)
      (hPi.abs.mul_const _) (.of_forall fun y ↦ ?_)
    · exact (hPm.mul (hΔc.comp (by fun_prop :
        Continuous fun y : ℂ ↦ ζ + (s : ℂ) * y)).measurable).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCΔ _) (abs_nonneg _)
    · have : Continuous fun s : ℝ ↦ P y * Δ φ (ζ + (s : ℂ) * y) :=
        continuous_const.mul (hΔc.comp (by fun_prop))
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < d :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hd) fun s hs ↦ hs
  refine tendsto_integral_filter_of_dominated_convergence
    (K.indicator fun ζ ↦ |u ζ| * ((∫ y, |P y|) * CΔ))
    (.of_forall fun s ↦ ?_) ?_ ?_ (.of_forall fun ζ ↦ (hlimI ζ).const_mul _)
  · refine hm.aestronglyMeasurable.mul ?_
    refine (StronglyMeasurable.integral_prod_right'
      (f := fun p : ℂ × ℂ ↦ P p.2 * Δ φ (p.1 + (s : ℂ) * p.2)) ?_).aestronglyMeasurable
    exact ((hPm.comp measurable_snd).mul (hΔc.comp (by fun_prop :
      Continuous fun p : ℂ × ℂ ↦ p.1 + (s : ℂ) * p.2)).measurable).stronglyMeasurable
  · filter_upwards [hsmall] with s hs
    refine .of_forall fun ζ ↦ ?_
    by_cases hζ : ζ ∈ K
    swap
    · rw [lapAverage_eq_zero hs.1 hs.2 hζ, mul_zero, norm_zero, indicator_of_notMem hζ]
    rw [indicator_of_mem hζ, norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hPi.abs.mul_const _) (.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hCΔ _) (abs_nonneg _)
  · exact (integrable_indicator_iff hKc.measurableSet).2 (huK.abs.mul_const _)

/-- **`Δu ≥ 0`** in the sense of distributions. -/
lemma integral_mul_laplacian_nonneg (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ ball 0 1) (hφ0 : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z, realExt u z * Δ φ z := by
  obtain ⟨d, hd, hdsub⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_ball hsupp
  set K := cthickening d (tsupport φ)
  have hKc : IsCompact K := hc.isCompact.cthickening
  obtain ⟨R, hR, hKR⟩ : ∃ R < 1, K ⊆ closedBall (0 : ℂ) R :=
    (exists_lt_subset_ball hKc.isClosed hdsub).imp fun R h ↦
      ⟨h.1, h.2.trans ball_subset_closedBall⟩
  have huK : IntegrableOn (realExt u) K := integrableOn_realExt hu hne hKc hdsub
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < d :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hd) fun s hs ↦ hs
  have hlim := tendsto_integral_mul_lapAverage (measurable_realExt hu) hφ hc hd huK
  have h0 := ge_of_tendsto hlim (hsmall.mono fun s hs ↦
    integral_mul_lapAverage_nonneg hu hne hφ hc hsupp hφ0 hs.1 hs.2 hR hKR huK)
  have e : ∫ ζ, realExt u ζ * ((∫ y, mollifierPotential 1 y) * Δ φ ζ) =
      (∫ y, mollifierPotential 1 y) * ∫ ζ, realExt u ζ * Δ φ ζ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ζ ↦ by ring)
  rw [e] at h0
  exact nonneg_of_mul_nonneg_right h0 integral_mollifierPotential_pos

end Gauss

open Gauss in
/-- **Theorem 2.8** (Gauss), first part: the Laplacian, in the sense of distributions, of a
subharmonic function `u ≢ -∞` of the disc is a positive measure. -/
theorem theorem2_8_measure {u : ℂ → EReal} (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) :
    ∃ μ : Measure ℂ, (∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → μ K < ⊤) ∧
      BrOC.IsWeakLaplacian (ball 0 1) (fun z ↦ (u z).toReal) μ := by
  set Ω : Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  have hsm : ∀ φ : 𝓓(Ω, ℂ), ContDiff ℝ 2 (φ : ℂ → ℂ) := fun φ ↦ contDiff_infty.1 φ.contDiff 2
  have hint : ∀ φ : 𝓓(Ω, ℂ), Integrable fun z ↦ (realExt u z : ℂ) * Δ (φ : ℂ → ℂ) z := by
    intro φ
    have hsub : tsupport (Δ (φ : ℂ → ℂ)) ⊆ tsupport φ := TauCeti.tsupport_laplacian_subset _
    have hc : Continuous (Δ (φ : ℂ → ℂ)) := (hsm φ).continuous_laplacian
    have hK := (integrableOn_realExt hu hne φ.hasCompactSupport φ.tsupport_subset).ofReal (𝕜 := ℂ)
    exact (hK.mul_continuousOn hc.continuousOn
      φ.hasCompactSupport).integrable_of_forall_notMem_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h), mul_zero]
  let L : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ z, (realExt u z : ℂ) * Δ (φ : ℂ → ℂ) z
      map_add' := fun φ ψ ↦ by
        rw [← integral_add (hint φ) (hint ψ)]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        have : Δ (⇑(φ + ψ)) z = Δ (⇑φ) z + Δ (⇑ψ) z :=
          ContDiffAt.laplacian_add (hsm φ).contDiffAt (hsm ψ).contDiffAt
        simp only [this, mul_add]
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        have : Δ (⇑(c • φ)) z = c * Δ (⇑φ) z :=
          ContDiffAt.laplacian_CLM_comp_left (l := ContinuousLinearMap.mul ℝ ℂ c)
            (hsm φ).contDiffAt
        simp only [this]
        ring }
  have hreal : ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ →
      ∫ z, (realExt u z : ℂ) * Δ (fun w ↦ (φ w : ℂ)) z = ((∫ z, realExt u z * Δ φ z : ℝ) : ℂ) := by
    intro φ hφ
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have : Δ (fun w ↦ (φ w : ℂ)) z = (Δ φ z : ℂ) :=
      ContDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM) hφ.contDiffAt
    simp only [this, Complex.ofReal_mul]
  have hL : ∀ φ : 𝓓(Ω, ℂ), (∀ z, 0 ≤ φ z) → 0 ≤ L φ := by
    intro φ hφ
    set ρ : ℂ → ℝ := fun z ↦ (φ z).re
    have hρs : ContDiff ℝ ∞ ρ := Complex.reCLM.contDiff.comp φ.contDiff
    have e : (φ : ℂ → ℂ) = fun w ↦ (ρ w : ℂ) := by
      funext w
      exact Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hφ w)
    have h0 : 0 ≤ ∫ z, realExt u z * Δ ρ z := by
      refine integral_mul_laplacian_nonneg hu hne hρs
        (φ.hasCompactSupport.comp_left Complex.zero_re) ?_ fun z ↦ (Complex.le_def.1 (hφ z)).1
      have hsub : Function.support ρ ⊆ Function.support (φ : ℂ → ℂ) :=
        Function.support_subset_iff'.2 fun z hz ↦ by
          change (φ z).re = 0
          rw [Function.notMem_support.1 hz, Complex.zero_re]
      exact (closure_mono hsub).trans φ.tsupport_subset
    change 0 ≤ ∫ z, (realExt u z : ℂ) * Δ (φ : ℂ → ℂ) z
    rw [e, hreal ρ (contDiff_infty.1 hρs 2)]
    exact Complex.zero_le_real.2 h0
  obtain ⟨μ, -, hμ, hLμ⟩ := ZB.exists_measure_of_nonneg L hL
  refine ⟨μ, fun K hK hKb ↦ hμ K hKb hK, locallyIntegrableOn_toReal hu hne, fun Φ hΦ ↦ ?_⟩
  obtain ⟨hΦs, hΦc, hΦt⟩ := hΦ
  set φ : 𝓓(Ω, ℝ) := ⟨Φ, hΦs, hΦc, hΦt⟩
  have h := hLμ (ZB.ofRealTest φ)
  have e : (ZB.ofRealTest φ : ℂ → ℂ) = fun w ↦ (Φ w : ℂ) := by
    funext w
    rw [ZB.ofRealTest_apply]
    rfl
  change ∫ z, (realExt u z : ℂ) * Δ (ZB.ofRealTest φ : ℂ → ℂ) z = ∫ z, ZB.ofRealTest φ z ∂μ at h
  rw [e, hreal Φ (contDiff_infty.1 hΦs 2), integral_complex_ofReal] at h
  have h' := Complex.ofReal_injective h
  rw [← h']
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · simp only [realExt, indicator_of_mem hz]
  · have : Δ Φ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hz (hΦt (TauCeti.tsupport_laplacian_subset Φ h))
    simp only [this, mul_zero]

end Tesi.Chapter2
