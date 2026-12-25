/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Defs

/-!
# M12 (auxiliary) — Polar coordinates and the local `L²` estimate in one variable

Used for the Bergman estimate of Amar's example (blueprint `M12_Examples.md`).

**Copy.** The declarations below are copied verbatim from the companion project `../MR1682065`
(commit `e308844`, same author, Apache-2.0): `OrtegaCerdaSeip/Foundations/Polar.lean`
(`lintegral_Ioc_periodic`, `polarCoord_symm_add_eq_circleMap`, `continuous_circleMap_prod`,
`lintegral_eq_lintegral_circle`, `norm_circleMap_sub_center`, `lintegral_ball_eq_lintegral_circle`,
`lintegral_Ioo_ofReal_id`) and `OrtegaCerdaSeip/Foundations/LocalEstimates.lean`
(`ofReal_two_pi_mul_norm_sq_le_lintegral_circle`, `norm_sq_le_lintegral_ball`).  Changes: namespace
`OCS` → `COC.LocalL2`, imports (only Mathlib, through `Defs`, is needed).  Those files were
copied in turn from `../MR1949832` and `../MR1340337`.
-/

@[expose] public section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace COC.LocalL2

/-! ### Polar coordinates (copied from MR1682065, `Foundations/Polar.lean`) -/

theorem lintegral_Ioc_periodic {h : ℝ → ℝ≥0∞} {T : ℝ} (hT : 0 < T)
    (hh : Function.Periodic h T) (t s : ℝ) :
    ∫⁻ x in Ioc t (t + T), h x = ∫⁻ x in Ioc s (s + T), h x := by
  have ht := isAddFundamentalDomain_Ioc hT t
  have hs := isAddFundamentalDomain_Ioc hT s
  exact ht.setLIntegral_eq hs h hh.map_vadd_zmultiples

theorem polarCoord_symm_add_eq_circleMap (c : ℂ) (p : ℝ × ℝ) :
    Complex.polarCoord.symm p + c = circleMap c p.1 p.2 := by
  simp [circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, add_comm]

theorem continuous_circleMap_prod (c : ℂ) :
    Continuous fun p : ℝ × ℝ ↦ circleMap c p.1 p.2 := by
  unfold circleMap; fun_prop

/-- Polar coordinates, lintegral version: integrate over circles centred at `c`. -/
theorem lintegral_eq_lintegral_circle (c : ℂ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * Real.pi), f (circleMap c s θ) := by
  rw [← lintegral_add_right_eq_self (fun z ↦ f z) c]
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  simp_rw [polarCoord_symm_add_eq_circleMap]
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • f (circleMap c p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul
      (hf.comp (continuous_circleMap_prod c).measurable)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ ?_)
  simp only [smul_eq_mul]
  have hm' : Measurable fun θ ↦ f (circleMap c s θ) :=
    hf.comp (continuous_circleMap c s).measurable
  rw [lintegral_const_mul _ hm']
  congr 1
  have := lintegral_Ioc_periodic (h := fun θ ↦ f (circleMap c s θ)) Real.two_pi_pos
    (fun θ ↦ by simp [periodic_circleMap c s θ]) (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, this]

theorem norm_circleMap_sub_center (c : ℂ) (s θ : ℝ) : ‖circleMap c s θ - c‖ = |s| := by
  simp

/-- Polar coordinates on a ball, lintegral version. -/
theorem lintegral_ball_eq_lintegral_circle (c : ℂ) (r : ℝ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in ball c r, f z = ∫⁻ s in Ioo (0 : ℝ) r,
      ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * Real.pi), f (circleMap c s θ) := by
  rw [← lintegral_indicator measurableSet_ball,
    lintegral_eq_lintegral_circle c (hf.indicator measurableSet_ball),
    show Ioo (0 : ℝ) r = Iio r ∩ Ioi 0 by ext; simp [and_comm],
    ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun s (hs : 0 < s) ↦ ?_)
  by_cases hsr : s < r
  · rw [indicator_of_mem (show s ∈ Iio r from hsr)]
    congr 2
    funext θ
    rw [indicator_of_mem]
    rw [mem_ball, dist_eq_norm, norm_circleMap_sub_center, abs_of_pos hs]
    exact hsr
  · rw [indicator_of_notMem (show s ∉ Iio r from hsr)]
    have : ∀ θ, (ball c r).indicator f (circleMap c s θ) = 0 := fun θ ↦ by
      rw [indicator_of_notMem]
      rw [mem_ball, dist_eq_norm, norm_circleMap_sub_center, abs_of_pos hs]
      exact hsr
    simp [this]

/-- `∫₀ʳ s ds = r²/2`, as a lower integral. -/
theorem lintegral_Ioo_ofReal_id {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal s = ENNReal.ofReal (r ^ 2 / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, integral_id]
    ring_nf
  · exact (continuous_id.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hs.1.le

/-! ### Local `L²` estimate (copied from MR1682065, `Foundations/LocalEstimates.lean`) -/

/-- Sub-mean-value inequality for `|g|²` on a circle, in `lintegral` form. -/
theorem ofReal_two_pi_mul_norm_sq_le_lintegral_circle {g : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {s : ℝ}
    (hg : DifferentiableOn ℂ g U) (hs : closedBall a |s| ⊆ U) :
    ENNReal.ofReal (2 * Real.pi * ‖g a‖ ^ 2) ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖g (circleMap a s θ)‖ ^ 2) := by
  have hmem : ∀ θ, circleMap a s θ ∈ U := fun θ ↦
    hs (sphere_subset_closedBall (circleMap_mem_sphere' a s θ))
  have hcont : Continuous fun θ ↦ ‖g (circleMap a s θ)‖ ^ 2 :=
    ((hg.continuousOn.comp_continuous (continuous_circleMap a s) hmem).norm).pow 2
  have hint : IntegrableOn (fun θ ↦ ‖g (circleMap a s θ)‖ ^ 2) (Ioc 0 (2 * Real.pi)) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun θ ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  -- mean value property for `g ^ 2`
  have hd : DiffContOnCl ℂ (fun z ↦ g z ^ 2) (ball a |s|) :=
    (hg.pow 2).diffContOnCl_ball hs
  have hmv := hd.circleAverage
  have hle := Real.norm_circleAverage_le_circleAverage_norm (f := fun z ↦ g z ^ 2) (c := a) (R := s)
  rw [hmv, Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    at hle
  simp only [norm_pow] at hle
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have := mul_le_mul_of_nonneg_left hle h2pi.le
  rwa [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul] at this

/-- Area sub-mean-value inequality: `π r² |g(a)|² ≤ ∫_{D(a, r)} |g|²` for `g` holomorphic on
`D(a, r)`. -/
theorem norm_sq_le_lintegral_ball {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball a r)) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖ ^ 2) ≤
      ∫⁻ z in Metric.ball a r, ENNReal.ofReal (‖g z‖ ^ 2) := by
  classical
  set f : ℂ → ℝ≥0∞ := (ball a r).indicator (fun z ↦ ENNReal.ofReal (‖g z‖ ^ 2)) with hf_def
  have hf : Measurable f := by
    refine ContinuousOn.measurable_piecewise ?_ continuous_const.continuousOn measurableSet_ball
    exact ENNReal.continuous_ofReal.comp_continuousOn (hg.continuousOn.norm.pow 2)
  have heq : ∫⁻ z in ball a r, ENNReal.ofReal (‖g z‖ ^ 2) = ∫⁻ z in ball a r, f z :=
    setLIntegral_congr_fun measurableSet_ball (fun z hz ↦ by rw [hf_def, indicator_of_mem hz])
  rw [heq, lintegral_ball_eq_lintegral_circle a r hf]
  calc ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖ ^ 2)
      = ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal s * ENNReal.ofReal (2 * Real.pi * ‖g a‖ ^ 2) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_ofReal_id hr.le,
          ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioo (fun s hs ↦ ?_)
        gcongr
        have hsub : closedBall a |s| ⊆ ball a r := by
          rw [abs_of_pos hs.1]; exact closedBall_subset_ball hs.2
        refine (ofReal_two_pi_mul_norm_sq_le_lintegral_circle hg hsub).trans_eq ?_
        refine setLIntegral_congr_fun measurableSet_Ioc (fun θ _ ↦ ?_)
        rw [hf_def,
          indicator_of_mem (hsub (sphere_subset_closedBall (circleMap_mem_sphere' a s θ)))]

end COC.LocalL2
