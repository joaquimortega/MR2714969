/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import BrunaOrtegaCerda.Defs
public import AnalysisToolkit.Complex.Polar
import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# Radial test functions and the two Fubini computations of Theorem 2.8

For `h ∈ C_c^∞(0, 1)` the function `φ(z) = ∫_{|z|}^1 h(s) / s ds` is a test function of the disc
with `Δφ(z) = -h'(|z|) / |z|`.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Laplacian
open scoped ENNReal Topology ContDiff

namespace Tesi.Chapter2.Gauss

/-- For `h ∈ C_c^∞(0, 1)` there is a test function `φ` of the disc with `Δφ(z) = -h'(|z|) / |z|`
and `φ z = ∫_{|z|}^1 h(s) / s ds`. -/
theorem exists_radialTest {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < 1) (hsupp : ∀ s, s ∉ Icc α β → h s = 0) :
    ∃ φ : ℂ → ℝ, BrOC.IsTestFunction (ball (0 : ℂ) 1) φ ∧
      (∀ z : ℂ, Δ φ z = -(deriv h ‖z‖ / ‖z‖)) ∧
      (∀ z : ℂ, β < ‖z‖ → φ z = 0) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → φ z = ∫ s in Ioc 0 1, (Ioi ‖z‖).indicator (fun s ↦ h s / s) s := by
  set g : ℝ → ℝ := fun q ↦ h (√q) / (2 * q) with hg
  have hβ0 : 0 < β := hα.trans_le hαβ
  have hg0 : ∀ q, q < α ^ 2 → g q = 0 := fun q hq ↦ by
    have : √q < α := (Real.sqrt_lt' hα).2 hq
    simp [hg, hsupp (√q) fun h ↦ (not_lt.2 h.1) this]
  have hg1 : ∀ q, β ^ 2 < q → g q = 0 := fun q hq ↦ by
    have : β < √q := (Real.lt_sqrt hβ0.le).2 hq
    simp [hg, hsupp (√q) fun h ↦ (not_lt.2 h.2) this]
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun q ↦ ?_
    rcases lt_or_ge q (α ^ 2) with hq | hq
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hq] with x hx using hg0 x hx
    · have hq0 : 0 < q := (pow_pos hα 2).trans_le hq
      refine ContDiffAt.div ?_ (contDiffAt_const.mul contDiffAt_id) (by positivity)
      exact hh.contDiffAt.comp q (Real.contDiffAt_sqrt hq0.ne')
  set Φ : ℝ → ℝ := fun q ↦ ∫ τ in q..1, g τ
  have hΦd : ∀ q, HasDerivAt Φ (-g q) q := fun q ↦
    intervalIntegral.integral_hasDerivAt_left (hgs.continuous.intervalIntegrable _ _)
      (hgs.continuous.stronglyMeasurableAtFilter _ _) hgs.continuous.continuousAt
  have hΦ' : deriv Φ = fun q ↦ -g q := funext fun q ↦ (hΦd q).deriv
  have hΦs : ContDiff ℝ ∞ Φ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun q ↦ (hΦd q).differentiableAt, ?_⟩
    rw [hΦ']
    exact hgs.neg
  have hzero : ∀ z : ℂ, β < ‖z‖ → Φ (‖z‖ ^ 2) = 0 := fun z hz ↦ by
    have h2 : β ^ 2 < ‖z‖ ^ 2 := pow_lt_pow_left₀ hz hβ0.le two_ne_zero
    have h1 : β ^ 2 < 1 := pow_lt_one₀ hβ0.le hβ two_ne_zero
    refine intervalIntegral.integral_zero_ae (.of_forall fun τ hτ ↦ hg1 τ ?_)
    exact (lt_min h2 h1).trans hτ.1
  have hsub : tsupport (fun z : ℂ ↦ Φ (‖z‖ ^ 2)) ⊆ closedBall 0 β := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    exact not_lt.1 fun h ↦ hz (hzero z h)
  refine ⟨fun z ↦ Φ (‖z‖ ^ 2), ⟨hΦs.comp (contDiff_norm_sq ℝ), ?_, ?_⟩, ?_, hzero, ?_⟩
  · exact (isCompact_closedBall 0 β).of_isClosed_subset (isClosed_tsupport _) hsub
  · exact hsub.trans (closedBall_subset_ball hβ)
  · intro z
    have h4 : Δ (fun w : ℂ ↦ Φ (‖w‖ ^ 2)) z = 4 * AnalysisToolkit.ddbar
        (fun w : ℂ ↦ Φ (‖w‖ ^ 2)) z := by
      rw [AnalysisToolkit.ddbar]; ring
    rw [h4, AnalysisToolkit.ddbar_comp_norm_sq (hΦs.of_le (by norm_cast)).contDiffAt, hΦ']
    have hgd : HasDerivAt g (deriv g (‖z‖ ^ 2)) (‖z‖ ^ 2) :=
      ((hgs.differentiable (by simp)) _).hasDerivAt
    rw [show deriv (fun q ↦ -g q) (‖z‖ ^ 2) = -deriv g (‖z‖ ^ 2) from hgd.neg.deriv]
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hg0 0 (pow_pos hα 2)]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hq : 0 < ‖z‖ ^ 2 := pow_pos hz0 2
    have hsq : √(‖z‖ ^ 2) = ‖z‖ := Real.sqrt_sq hz0.le
    have h1 : HasDerivAt (fun q ↦ q * g q) (g (‖z‖ ^ 2) + ‖z‖ ^ 2 * deriv g (‖z‖ ^ 2))
        (‖z‖ ^ 2) := by
      exact ((hasDerivAt_id' (‖z‖ ^ 2)).fun_mul hgd).congr_deriv (by ring)
    have h2 : HasDerivAt (fun q ↦ h (√q) / 2) (deriv h ‖z‖ * (1 / (2 * ‖z‖)) / 2) (‖z‖ ^ 2) := by
      have hhd : HasDerivAt h (deriv h ‖z‖) (√(‖z‖ ^ 2)) := by
        rw [hsq]
        exact ((hh.differentiable (by simp)) _).hasDerivAt
      have := (hhd.comp _ (Real.hasDerivAt_sqrt hq.ne')).div_const 2
      rwa [hsq] at this
    have h3 : (fun q ↦ q * g q) =ᶠ[𝓝 (‖z‖ ^ 2)] fun q ↦ h (√q) / 2 := by
      filter_upwards [Ioi_mem_nhds hq] with q (hq' : 0 < q)
      simp only [hg]
      field_simp
    have h5 := h1.unique (h2.congr_of_eventuallyEq h3)
    have h6 : deriv h ‖z‖ * (1 / (2 * ‖z‖)) / 2 = deriv h ‖z‖ / ‖z‖ / 4 := by
      field_simp
      ring
    rw [h6] at h5
    linear_combination (-4 : ℝ) * h5
  · intro z hz
    have hx : 0 ≤ ‖z‖ := norm_nonneg z
    have h1 : ∫ s in Ioc 0 1, (Ioi ‖z‖).indicator (fun s ↦ h s / s) s =
        ∫ s in ‖z‖..1, h s / s := by
      rw [intervalIntegral.integral_of_le hz, setIntegral_indicator measurableSet_Ioi,
        Ioc_inter_Ioi, max_eq_right hx]
    have h2 : ∫ s in ‖z‖..1, g (s ^ 2) * (2 * s) = ∫ τ in ‖z‖ ^ 2..1 ^ 2, g τ :=
      intervalIntegral.integral_comp_mul_deriv (g := g) (f := fun s : ℝ ↦ s ^ 2)
        (f' := fun s ↦ 2 * s) (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
        (by fun_prop) hgs.continuous
    rw [one_pow] at h2
    change ∫ τ in ‖z‖ ^ 2..1, g τ = _
    rw [h1, ← h2]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hz] at hs
    have hs0 : 0 ≤ s := hx.trans hs.1
    simp only [hg, Real.sqrt_sq hs0]
    rcases hs0.eq_or_lt with rfl | hs'
    · simp
    · field_simp

/-- The integral of the radial test function against `μ`. -/
theorem integral_radialTest {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → μ K < ⊤) {h : ℝ → ℝ} (hh : Continuous h)
    {α β : ℝ} (hα : 0 < α) (hβ : β < 1) (hsupp : ∀ s, s ∉ Icc α β → h s = 0) {φ : ℂ → ℝ}
    (h0 : ∀ z : ℂ, β < ‖z‖ → φ z = 0)
    (h1 : ∀ z : ℂ, ‖z‖ ≤ 1 → φ z = ∫ s in Ioc 0 1, (Ioi ‖z‖).indicator (fun s ↦ h s / s) s) :
    ∫ z, φ z ∂μ = ∫ s in Ioc 0 1, h s * (μ.real (ball 0 s) / s) := by
  set ν := μ.restrict (closedBall (0 : ℂ) β) with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ]
    exact hμ _ (isCompact_closedBall _ _) (closedBall_subset_ball hβ)⟩
  have hk : Continuous fun s ↦ h s / s := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    rcases lt_or_ge x α with hx | hx
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [hsupp y fun h ↦ (not_lt.2 h.1) hy, zero_div]
    · exact hh.continuousAt.div continuousAt_id (hα.trans_le hx).ne'
  have hkc : HasCompactSupport fun s ↦ h s / s :=
    HasCompactSupport.intro (isCompact_Icc (a := α) (b := β)) fun s hs ↦ by
      rw [hsupp s hs, zero_div]
  obtain ⟨C, hC⟩ := hk.bounded_above_of_compact_support hkc
  set F : ℂ → ℝ → ℝ := fun z s ↦ (Ioi ‖z‖).indicator (fun s ↦ h s / s) s with hF
  have hFm : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = {p : ℂ × ℝ | ‖p.1‖ < p.2}.indicator fun p ↦ h p.2 / p.2 := by
      funext p
      simp only [Function.uncurry, hF, indicator_apply, mem_Ioi, mem_ofPred_eq]
    rw [this]
    exact (hk.comp continuous_snd).measurable.indicator
      (measurableSet_lt (by fun_prop) (by fun_prop))
  have hFi : Integrable (Function.uncurry F) (ν.prod (volume.restrict (Ioc 0 1))) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable C (.of_forall fun p ↦ ?_)
    exact (norm_indicator_le_norm_self _ _).trans (hC _)
  have e1 : ∫ z, φ z ∂μ = ∫ z, φ z ∂ν := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ h0 z ?_).symm
    simpa using hz
  have e2 : ∫ z, φ z ∂ν = ∫ z, (∫ s in Ioc 0 1, F z s) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact h1 z ((mem_closedBall_zero_iff.1 hz).trans hβ.le)
  rw [e1, e2, integral_integral_swap hFi]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have e3 : (fun z : ℂ ↦ F z s) = (ball (0 : ℂ) s).indicator fun _ ↦ h s / s := by
    funext z
    by_cases hz : ‖z‖ < s <;> simp [hF, hz]
  simp only [e3]
  rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
  by_cases hs : s ∈ Icc α β
  · have hsb : ball (0 : ℂ) s ⊆ closedBall 0 β :=
      (ball_subset_ball hs.2).trans ball_subset_closedBall
    rw [show ν.real (ball 0 s) = μ.real (ball 0 s) by
      rw [measureReal_def, measureReal_def, hν, Measure.restrict_eq_self _ hsb]]
    ring
  · rw [hsupp s hs]
    simp

/-- **Fubini** for the second equality of Theorem 2.8. -/
theorem integral_measure_ball_div {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → μ K < ⊤) {r₀ r : ℝ} (h0 : 0 < r₀)
    (hr : r₀ < r) (hr1 : r < 1) :
    ∫ t in r₀..r, μ.real (ball 0 t) / t = Real.log (r / r₀) * μ.real (ball 0 r₀) +
      ∫ ζ in ball (0 : ℂ) r \ ball 0 r₀, Real.log (r / ‖ζ‖) ∂μ := by
  have hr0 : 0 < r := h0.trans hr
  set ν := μ.restrict (ball (0 : ℂ) r) with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt
      (hμ _ (isCompact_closedBall _ _) (closedBall_subset_ball hr1))⟩
  set F : ℂ → ℝ → ℝ := fun z t ↦ (Ioi ‖z‖).indicator (fun t ↦ t⁻¹) t with hF
  have hFm : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = {p : ℂ × ℝ | ‖p.1‖ < p.2}.indicator fun p ↦ p.2⁻¹ := by
      funext p
      simp only [Function.uncurry, hF, indicator_apply, mem_Ioi, mem_ofPred_eq]
    rw [this]
    exact measurable_snd.inv.indicator (measurableSet_lt (by fun_prop) (by fun_prop))
  have hFi : Integrable (Function.uncurry F) (ν.prod (volume.restrict (Ioc r₀ r))) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable r₀⁻¹ ?_
    have : ∀ᵐ p ∂ν.prod (volume.restrict (Ioc r₀ r)), p.2 ∈ Ioc r₀ r :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [this] with p hp
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_inv, Real.norm_of_nonneg (h0.trans hp.1).le]
    exact inv_anti₀ h0 hp.1.le
  have e1 : ∫ t in r₀..r, μ.real (ball 0 t) / t = ∫ t in Ioc r₀ r, ∫ z, F z t ∂ν := by
    rw [intervalIntegral.integral_of_le hr.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have e : (fun z : ℂ ↦ F z t) = (ball (0 : ℂ) t).indicator fun _ ↦ t⁻¹ := by
      funext z
      by_cases hz : ‖z‖ < t <;> simp [hF, hz]
    simp only [e]
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, measureReal_def,
      measureReal_def, hν, Measure.restrict_eq_self _ (ball_subset_ball ht.2), div_eq_mul_inv]
  have e2 : ∀ z ∈ ball (0 : ℂ) r, ∫ t in Ioc r₀ r, F z t = Real.log (r / max r₀ ‖z‖) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hm : max r₀ ‖z‖ ≤ r := max_le hr.le hz.le
    have hm0 : 0 < max r₀ ‖z‖ := h0.trans_le (le_max_left _ _)
    simp only [hF]
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi,
      ← intervalIntegral.integral_of_le hm, integral_inv_of_pos hm0 hr0]
  have hGi : Integrable (fun z ↦ Real.log (r / max r₀ ‖z‖)) ν := by
    refine (hFi.integral_prod_left).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using e2 z hz
  rw [e1, ← integral_integral_swap hFi]
  have e3 : ∫ z, (∫ t in Ioc r₀ r, F z t) ∂ν = ∫ z, Real.log (r / max r₀ ‖z‖) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using e2 z hz
  have hsub : ball (0 : ℂ) r₀ ⊆ ball 0 r := ball_subset_ball hr.le
  rw [e3, ← integral_add_compl (s := ball (0 : ℂ) r₀) measurableSet_ball hGi, hν,
    Measure.restrict_restrict_of_subset hsub,
    Measure.restrict_restrict measurableSet_ball.compl]
  have e4 : (ball (0 : ℂ) r₀)ᶜ ∩ ball 0 r = ball 0 r \ ball 0 r₀ := by
    rw [inter_comm, sdiff_eq_compl_inter, inter_comm]
  rw [e4]
  congr 1
  · rw [setIntegral_congr_fun (g := fun _ ↦ Real.log (r / r₀)) measurableSet_ball fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz
      simp only [max_eq_left hz.le], setIntegral_const, smul_eq_mul, mul_comm]
  · refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun z hz ↦ ?_
    have : r₀ ≤ ‖z‖ := by simpa using hz.2
    simp only [max_eq_right this]

end Tesi.Chapter2.Gauss
