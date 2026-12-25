/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Lemma2
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma24Slices
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma24Jensen

/-!
# Lemma 2.4, second part: the Blaschke condition

## Implementation notes

* SIMPLIFICATION: the thesis applies Lemma 2.7 (for `C²` functions) to `log |h|`. Here only
  Jensen's formula in one variable is used, on the slices. The result is stronger:
  `∫ (1 - |ζ_j|) θ_jj < ∞`.
-/

open MeasureTheory Metric Set Filter ProbabilityTheory Real
open scoped ENNReal Topology

public noncomputable section

namespace Tesi.Bounded

/-- `log |g|` is integrable on the circles of radius `ρ < 1`. -/
theorem circleIntegrable_log_norm_disc {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) : CircleIntegrable (fun w ↦ log ‖g w‖) 0 ρ := by
  refine MeromorphicOn.circleIntegrable_log_norm
    ((hg.analyticOnNhd isOpen_ball).mono fun z hz ↦ ?_).meromorphicOn
  rw [mem_sphere_zero_iff_norm, abs_of_nonneg hρ] at hz
  simpa using hz.trans_lt hρ1

/-- The integral on the circle of radius `ρ` of `S - log |g|`. -/
theorem lintegral_circle_sub_log {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ S : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hS : ∀ z ∈ sphere (0 : ℂ) ρ, log ‖g z‖ ≤ S) :
    ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (S - log ‖g (circleMap 0 ρ θ)‖) =
      ENNReal.ofReal (2 * π * (S - circleAverage (fun w ↦ log ‖g w‖) 0 ρ)) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hint := circleIntegrable_log_norm_disc hg hρ hρ1
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le h2π] at hint
  have hc : IntegrableOn (fun _ : ℝ ↦ S) (Ioc 0 (2 * π)) := integrableOn_const measure_Ioc_lt_top.ne
  have hsub : IntegrableOn (fun θ ↦ S - log ‖g (circleMap 0 ρ θ)‖) (Ioc 0 (2 * π)) := hc.sub hint
  rw [← ofReal_integral_eq_lintegral_ofReal hsub (Eventually.of_forall fun θ ↦ ?_)]
  · congr 1
    rw [integral_sub hc hint, circleAverage_def, intervalIntegral.integral_of_le h2π,
      setIntegral_const, Real.volume_real_Ioc_of_le h2π, sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp
  · have hm : circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere _ hρ θ
    exact sub_nonneg.2 (hS _ hm)

/-- Polar coordinates for the Lebesgue integral over a disc. -/
theorem lintegral_ball_polar {f : ℂ → ℝ≥0∞} (hf : Measurable f) (R : ℝ) :
    ∫⁻ w in ball (0 : ℂ) R, f w =
      ∫⁻ t in Ioo 0 R, ENNReal.ofReal t * ∫⁻ θ in Ioc 0 (2 * π), f (circleMap 0 t θ) := by
  have hper : ∀ t, ∫⁻ θ in Ioo (-π) π, f (circleMap 0 t θ) =
      ∫⁻ θ in Ioc 0 (2 * π), f (circleMap 0 t θ) := by
    intro t
    have hp : Function.Periodic (fun θ ↦ f (circleMap 0 t θ)) (2 * π) :=
      (periodic_circleMap 0 t).comp f
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    have h1 := (isAddFundamentalDomain_Ioc two_pi_pos (-π)).setLIntegral_eq
      (isAddFundamentalDomain_Ioc two_pi_pos 0) (fun θ ↦ f (circleMap 0 t θ))
      hp.map_vadd_zmultiples
    rwa [zero_add, show -π + 2 * π = π by ring] at h1
  have hsymm : ∀ t θ : ℝ, Complex.polarCoord.symm (t, θ) = circleMap 0 t θ := by
    intro t θ
    rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
    push_cast
    ring
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
      (ball (0 : ℂ) R).indicator f (circleMap 0 p.1 p.2) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((hf.indicator measurableSet_ball).comp ?_)
    have : Continuous fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2 := by
      unfold circleMap; fun_prop
    exact this.measurable
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target]
  simp only [smul_eq_mul, hsymm]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : 0 < t
  · have hmem : ∀ θ, circleMap 0 t θ ∈ ball (0 : ℂ) R ↔ t < R := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos ht]
    rw [indicator_of_mem (mem_Ioi.2 ht)]
    by_cases htR : t < R
    · have hf' : Measurable fun θ ↦ f (circleMap 0 t θ) :=
        hf.comp (continuous_circleMap 0 t).measurable
      rw [indicator_of_mem (show t ∈ Ioo 0 R from ⟨ht, htR⟩), ← hper,
        ← lintegral_const_mul _ hf']
      refine lintegral_congr fun θ ↦ ?_
      rw [indicator_of_mem ((hmem θ).2 htR)]
    · rw [indicator_of_notMem (show t ∉ Ioo 0 R from fun h ↦ htR h.2)]
      have h0 : ∀ θ, (ball (0 : ℂ) R).indicator f (circleMap 0 t θ) = 0 := fun θ ↦
        indicator_of_notMem (fun h ↦ htR ((hmem θ).1 h)) _
      simp [h0]
  · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht),
      indicator_of_notMem (show t ∉ Ioo 0 R from fun h ↦ ht h.1)]

/-- The slice `h(w, ·)`, for `w` in the disc. -/
theorem differentiableOn_slice {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {w : ℂ}
    (hw : ‖w‖ < 1) : DifferentiableOn ℂ (fun s ↦ h (w, s)) (ball 0 1) :=
  hh.comp ((differentiableOn_const w).prodMk differentiableOn_id) fun s hs ↦ by
    simp only [mem_ball_zero_iff, Prod.norm_mk] at hs ⊢; exact max_lt hw hs

/-- The slice `h(·, s)`, for `s` in the disc. -/
theorem differentiableOn_slice' {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {s : ℂ}
    (hs : ‖s‖ < 1) : DifferentiableOn ℂ (fun w ↦ h (w, s)) (ball 0 1) :=
  hh.comp (differentiableOn_id.prodMk (differentiableOn_const s)) fun w hw ↦ by
    simp only [mem_ball_zero_iff, Prod.norm_mk] at hw ⊢; exact max_lt hw hs

/-- The integral over the torus `T_t × T_ρ` of `S - log |h|`, without normalization. -/
def torusDeficit (h : ℂ × ℂ → ℂ) (S t ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ φ in Ioc 0 (2 * π),
    ENNReal.ofReal (S - log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖)

section

variable {h : ℂ × ℂ → ℂ} {S t ρ : ℝ}

private theorem mem_ball_torus (ht : 0 ≤ t) (ht1 : t < 1) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (θ φ : ℝ) :
    (circleMap 0 t θ, circleMap 0 ρ φ) ∈ ball (0 : ℂ × ℂ) 1 := by
  rw [mem_ball_zero_iff, Prod.norm_mk, norm_circleMap_zero, norm_circleMap_zero, abs_of_nonneg ht,
    abs_of_nonneg hρ]
  exact max_lt ht1 hρ1

/-- The order of integration in `torusDeficit`. -/
theorem torusDeficit_swap (hh : DifferentiableOn ℂ h (ball 0 1)) (ht : 0 ≤ t) (ht1 : t < 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) : torusDeficit h S t ρ =
      ∫⁻ φ in Ioc 0 (2 * π), ∫⁻ θ in Ioc 0 (2 * π),
        ENNReal.ofReal (S - log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖) := by
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  have hc : Continuous fun p : ℝ × ℝ ↦ h (circleMap 0 t p.1, circleMap 0 ρ p.2) :=
    hh.continuousOn.comp_continuous
      (((continuous_circleMap 0 t).comp continuous_fst).prodMk
        ((continuous_circleMap 0 ρ).comp continuous_snd))
      fun p ↦ mem_ball_torus ht ht1 hρ hρ1 _ _
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.sub (Real.measurable_log.comp hc.norm.measurable))

/-- On a torus without zeros, `torusDeficit` is given by the torus mean of `log |h|`. -/
theorem torusDeficit_eq (hh : DifferentiableOn ℂ h (ball 0 1)) (ht : 0 ≤ t) (ht1 : t < 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hne : ∀ z ∈ COC.torus t ρ, h z ≠ 0)
    (hS : ∀ z ∈ COC.torus t ρ, log ‖h z‖ ≤ S) :
    torusDeficit h S t ρ = ENNReal.ofReal
      (4 * π ^ 2 * (S - COC.torusAverage (fun z ↦ log ‖h z‖) t ρ)) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hmem : ∀ θ φ, (circleMap 0 t θ, circleMap 0 ρ φ) ∈ COC.torus t ρ := fun θ φ ↦
    ⟨by simp [abs_of_nonneg ht], by simp [abs_of_nonneg hρ]⟩
  have hc : Continuous fun p : ℝ × ℝ ↦ log ‖h (circleMap 0 t p.1, circleMap 0 ρ p.2)‖ := by
    refine (hh.continuousOn.comp_continuous
      (((continuous_circleMap 0 t).comp continuous_fst).prodMk
        ((continuous_circleMap 0 ρ).comp continuous_snd))
      fun p ↦ mem_ball_torus ht ht1 hρ hρ1 _ _).norm.log fun p ↦ ?_
    exact norm_ne_zero_iff.2 (hne _ (hmem _ _))
  set A : ℝ → ℝ := fun θ ↦
    circleAverage (fun s ↦ log ‖h (circleMap 0 t θ, s)‖) 0 ρ
  have hin : ∀ θ, ∫⁻ φ in Ioc 0 (2 * π),
      ENNReal.ofReal (S - log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖) =
        ENNReal.ofReal (2 * π * (S - A θ)) := by
    intro θ
    have hw : ‖circleMap 0 t θ‖ < 1 := by simpa [abs_of_nonneg ht] using ht1
    refine lintegral_circle_sub_log (differentiableOn_slice hh hw) hρ hρ1 fun s hs ↦ hS _ ?_
    exact ⟨by simp [abs_of_nonneg ht], by simpa using hs⟩
  have hAc : Continuous A := by
    have h1 : Continuous fun θ ↦
        ∫ φ in (0 : ℝ)..2 * π, log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun θ φ ↦ log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖) hc 0 (2 * π)
    exact h1.const_smul (2 * π)⁻¹
  have hAS : ∀ θ, A θ ≤ S := by
    intro θ
    have hw : ‖circleMap 0 t θ‖ < 1 := by simpa [abs_of_nonneg ht] using ht1
    have hci : CircleIntegrable (fun s ↦ log ‖h (circleMap 0 t θ, s)‖) 0 ρ :=
      COC.circleIntegrable_log_norm_slice hh hw hρ hρ1
    refine circleAverage_mono_on_of_le_circle hci fun s hs ↦ hS _ ?_
    exact ⟨by simp [abs_of_nonneg ht], by simpa [abs_of_nonneg hρ] using hs⟩
  unfold torusDeficit
  simp_rw [hin]
  have hint : IntegrableOn (fun θ ↦ 2 * π * (S - A θ)) (Ioc 0 (2 * π)) :=
    (continuous_const.mul (continuous_const.sub hAc)).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun θ ↦ mul_nonneg h2π (sub_nonneg.2 (hAS θ)))]
  congr 1
  have hAi : IntegrableOn A (Ioc 0 (2 * π)) := hAc.integrableOn_Ioc
  have hav : COC.torusAverage (fun z ↦ log ‖h z‖) t ρ =
      (2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π), A θ := by
    rw [← intervalIntegral.integral_of_le h2π]
    rfl
  have hcS : IntegrableOn (fun _ : ℝ ↦ S) (Ioc 0 (2 * π)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  rw [hav, integral_const_mul, integral_sub hcS hAi, setIntegral_const,
    Real.volume_real_Ioc_of_le h2π, sub_zero, smul_eq_mul]
  field_simp
  ring

end

/-- `∫_0^R t dt = R² / 2`, as a Lebesgue integral. -/
theorem lintegral_Ioo_id {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ t in Ioo 0 R, ENNReal.ofReal t = ENNReal.ofReal (R ^ 2 / 2) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t) (Ioc 0 R) :=
    (continuous_id' : Continuous fun t : ℝ ↦ t).integrableOn_Ioc
  have h2 := ofReal_integral_eq_lintegral_ofReal h1
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ht.1.le)
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← h2, ← intervalIntegral.integral_of_le hR]
  simp

/-- The lower bound of `torusDeficit` on the circle of radius `r` in the second variable. -/
theorem le_torusDeficit {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {R r S C : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hneR : ∀ z ∈ COC.torus R r, h z ≠ 0)
    (hC : COC.torusAverage (fun z ↦ log ‖h z‖) R r ≤ C)
    (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ R → ‖z.2‖ ≤ r → log ‖h z‖ ≤ S) {t : ℝ} (ht0 : 0 < t)
    (htR : t ≤ R) : ENNReal.ofReal (4 * π ^ 2 * (S - C)) ≤ torusDeficit h S t r := by
  have ht1 : t < 1 := htR.trans_lt hR1
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h4 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  have h2 : torusDeficit h S R r ≤ torusDeficit h S t r := by
    rw [torusDeficit_swap hh hR hR1 hr0 hr1, torusDeficit_swap hh ht0.le ht1 hr0 hr1]
    refine lintegral_mono fun φ ↦ ?_
    have hs : ‖circleMap 0 r φ‖ < 1 := by simpa [abs_of_nonneg hr0] using hr1
    have hg := differentiableOn_slice' hh hs
    have hb' : ∀ x : ℝ, 0 ≤ x → x ≤ R → ∀ z ∈ sphere (0 : ℂ) x,
        log ‖h (z, circleMap 0 r φ)‖ ≤ S := fun x _ hx z hz ↦
      hS (z, circleMap 0 r φ) (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le.trans hx)
        (by simp [abs_of_nonneg hr0])
    rw [lintegral_circle_sub_log hg hR hR1 (hb' R hR le_rfl),
      lintegral_circle_sub_log hg ht0.le ht1 (hb' t ht0.le htR)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _)
      h2π.le)
    exact COC.circleAverage_log_norm_mono isOpen_ball hg ht0 htR
      (closedBall_subset_ball hR1)
  refine le_trans ?_ h2
  rw [torusDeficit_eq hh hR hR1 hr0 hr1 hneR fun z hz ↦ hS z hz.1.le hz.2.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_sub_left hC _) h4)

/-- The upper bound of `torusDeficit` on the circle of radius `b` in the second variable. -/
theorem mul_torusDeficit_le {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a b S : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) {M : ℕ}
    (hne : ∀ z ∈ COC.torus a b, h z ≠ 0)
    (hM : ∀ z ∈ COC.torus a b, COC.zeroCount (fun w ↦ h (w, z.2)) a = M)
    (hFS : COC.torusAverage (fun z ↦ log ‖h z‖) a b ≤ S) {t : ℝ}
    (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ max t a → ‖z.2‖ ≤ b → log ‖h z‖ ≤ S) (ht0 : 0 < t)
    (ht1 : t < 1) : ENNReal.ofReal t * torusDeficit h S t b ≤
      ENNReal.ofReal (4 * π ^ 2) * (ENNReal.ofReal
          (S - COC.torusAverage (fun z ↦ log ‖h z‖) a b) * ENNReal.ofReal t +
        ENNReal.ofReal M) := by
  set Fab := COC.torusAverage (fun z ↦ log ‖h z‖) a b
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h4 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  set L := max (log (a / t)) 0 with hLdef
  have hL : 0 ≤ L := le_max_right _ _
  have htL : t * L ≤ 1 := by
    rcases le_or_gt (log (a / t)) 0 with h0 | h0
    · rw [hLdef, max_eq_right h0, mul_zero]; exact zero_le_one
    rw [hLdef, max_eq_left h0.le]
    have h2 := log_le_sub_one_of_pos (div_pos ha ht0)
    have h3 := mul_le_mul_of_nonneg_left h2 ht0.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ ht0.ne'] at h3
    linarith [ht0]
  have h2 : torusDeficit h S t b ≤
      torusDeficit h S a b + ENNReal.ofReal (4 * π ^ 2 * (M * L)) := by
    have hconst : ENNReal.ofReal (4 * π ^ 2 * (M * L)) =
        ∫⁻ _ in Ioc 0 (2 * π), ENNReal.ofReal (2 * π * (M * L)) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [torusDeficit_swap hh ht0.le ht1 hb.le hb1, torusDeficit_swap hh ha.le ha1 hb.le hb1,
      hconst, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun φ ↦ ?_
    have hs : ‖circleMap 0 b φ‖ < 1 := by simpa [abs_of_nonneg hb.le] using hb1
    have hg := differentiableOn_slice' hh hs
    have hb' : ∀ x : ℝ, 0 ≤ x → x ≤ max t a → ∀ z ∈ sphere (0 : ℂ) x,
        log ‖h (z, circleMap 0 b φ)‖ ≤ S := fun x _ hx z hz ↦
      hS (z, circleMap 0 b φ) (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le.trans hx)
        (by simp [abs_of_nonneg hb.le])
    rw [lintegral_circle_sub_log hg ht0.le ht1 (hb' t ht0.le (le_max_left t a)),
      lintegral_circle_sub_log hg ha.le ha1 (hb' a ha.le (le_max_right t a)),
      ← ENNReal.ofReal_add _ (by positivity)]
    swap
    · refine mul_nonneg h2π.le (sub_nonneg.2 (circleAverage_mono_on_of_le_circle
        (circleIntegrable_log_norm_disc hg ha.le ha1) fun z hz ↦
          hb' a ha.le (le_max_right t a) z ?_))
      rwa [abs_of_pos ha] at hz
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h2π.le
    have htor : ((a : ℂ), circleMap 0 b φ) ∈ COC.torus a b :=
      ⟨by simp [abs_of_pos ha], by simp [abs_of_pos hb]⟩
    have hmean : circleAverage (fun z ↦ log ‖h (z, circleMap 0 b φ)‖) 0 a - M * L ≤
        circleAverage (fun z ↦ log ‖h (z, circleMap 0 b φ)‖) 0 t := by
      rcases le_or_gt t a with hta | hta
      · have hga := hg.analyticOnNhd isOpen_ball
        have hfin : ∀ x ∈ ZB.disc, analyticOrderAt (fun z ↦ h (z, circleMap 0 b φ)) x ≠ ⊤ :=
          ZB.order_ne_top hga (a := (a : ℂ)) (by simpa [ZB.disc, abs_of_pos ha] using ha1)
            (hne _ htor)
        have h3 := circleAverage_log_norm_ge hga hfin ht0 hta ha1
        rw [hM _ htor] at h3
        have h4 : (M : ℝ) * log (a / t) ≤ M * L :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
        linarith
      · have h3 := COC.circleAverage_log_norm_mono isOpen_ball hg ha hta.le
          (closedBall_subset_ball ht1)
        have h4 : (0 : ℝ) ≤ M * L := mul_nonneg (Nat.cast_nonneg _) hL
        linarith
    linarith
  rw [torusDeficit_eq hh ha.le ha1 hb.le hb1 hne
      (fun z hz ↦ hS z (hz.1.le.trans (le_max_right _ _)) hz.2.le),
    ← ENNReal.ofReal_add (mul_nonneg h4 (sub_nonneg.2 hFS)) (by positivity)] at h2
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (sub_nonneg.2 hFS),
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hFS) ht0.le) (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul h4]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : (M : ℝ) * (t * L) ≤ M := by
    simpa using mul_le_mul_of_nonneg_left htL (Nat.cast_nonneg (α := ℝ) M)
  have h6 := mul_le_mul_of_nonneg_left h5 h4
  linear_combination h6

/-- The mean over the circle of radius `ρ` of `S - log |H (w, ·)|`, as a function of `w`. -/
private def sliceDefect (H : ℂ × ℂ → ℂ) (S ρ : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * π)⁻¹ *
    ∫⁻ φ in Ioc 0 (2 * π), ENNReal.ofReal (S - log ‖H (w, circleMap 0 ρ φ)‖)

/-- The mean defect of the slices is measurable. -/
private theorem measurable_sliceDefect {H : ℂ × ℂ → ℂ} (hHm : Measurable H) (S ρ : ℝ) :
    Measurable (sliceDefect H S ρ) := by
  refine Measurable.const_mul (Measurable.lintegral_prod_right ?_) _
  have h1 : Measurable fun p : ℂ × ℝ ↦ H (p.1, circleMap 0 ρ p.2) :=
    hHm.comp (measurable_fst.prodMk ((continuous_circleMap 0 ρ).measurable.comp measurable_snd))
  exact ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.comp h1.norm))

/-- The integral over a disc of the mean defect of the slices, in polar coordinates. -/
private theorem lintegral_sliceDefect_eq_torusDeficit {h H : ℂ × ℂ → ℂ} (hHm : Measurable H)
    (hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s)) {S R ρ : ℝ} (hR1 : R < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S ρ w = ENNReal.ofReal (2 * π)⁻¹ *
      ∫⁻ t in Ioo 0 R, ENNReal.ofReal t * torusDeficit h S t ρ := by
  rw [lintegral_ball_polar (measurable_sliceDefect hHm S ρ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht1 : t < 1 := ht.2.trans hR1
  have h1 : ∫⁻ θ in Ioc 0 (2 * π), sliceDefect H S ρ (circleMap 0 t θ) =
      ENNReal.ofReal (2 * π)⁻¹ * torusDeficit h S t ρ := by
    unfold torusDeficit
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ ↦ ?_
    have hw : ‖circleMap 0 t θ‖ < 1 := by simpa [abs_of_nonneg ht.1.le] using ht1
    simp only [sliceDefect]
    congr 1
    refine lintegral_congr fun φ ↦ ?_
    rw [hH _ _ hw (by simpa [abs_of_nonneg hρ0] using hρ1)]
  rw [h1, mul_left_comm]

/-- The lower bound of the integral of the mean defect on the circle of radius `r`. -/
private theorem le_lintegral_sliceDefect {h H : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hHm : Measurable H)
    (hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s)) {R r S C : ℝ} (hR : 0 ≤ R)
    (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hneR : ∀ z ∈ COC.torus R r, h z ≠ 0)
    (hC : COC.torusAverage (fun z ↦ log ‖h z‖) R r ≤ C)
    (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ R → ‖z.2‖ ≤ r → log ‖h z‖ ≤ S) :
    ENNReal.ofReal (π * R ^ 2 * (S - C)) ≤ ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S r w := by
  have h1 : ∀ t ∈ Ioo 0 R, ENNReal.ofReal (4 * π ^ 2 * (S - C)) ≤ torusDeficit h S t r :=
    fun t ht ↦ le_torusDeficit hh hR hR1 hr0 hr1 hneR hC hS ht.1 ht.2.le
  have h3 : ∫⁻ t in Ioo 0 R, ENNReal.ofReal t * ENNReal.ofReal (4 * π ^ 2 * (S - C)) ≤
      ∫⁻ t in Ioo 0 R, ENNReal.ofReal t * torusDeficit h S t r :=
    setLIntegral_mono' measurableSet_Ioo fun t ht ↦ mul_le_mul_right (h1 t ht) _
  rw [lintegral_sliceDefect_eq_torusDeficit hHm hH hR1 hr0 hr1]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h3 _)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_id hR,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- The upper bound of the integral of the mean defect on the circle of radius `b`. -/
private theorem lintegral_sliceDefect_le {h H : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hHm : Measurable H)
    (hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s)) {a b S C R : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) {M : ℕ}
    (hne : ∀ z ∈ COC.torus a b, h z ≠ 0)
    (hM : ∀ z ∈ COC.torus a b, COC.zeroCount (fun w ↦ h (w, z.2)) a = M)
    (hCab : COC.torusAverage (fun z ↦ log ‖h z‖) a b ≤ C) (hCS : C ≤ S) (hR : 0 ≤ R)
    (hR1 : R < 1) (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ max R a → ‖z.2‖ ≤ b → log ‖h z‖ ≤ S) :
    ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S b w ≤
      ENNReal.ofReal (π * R ^ 2 * (S - C)) + ENNReal.ofReal
        (π * (C - COC.torusAverage (fun z ↦ log ‖h z‖) a b) + 2 * π * M) := by
  set Fab := COC.torusAverage (fun z ↦ log ‖h z‖) a b
  have h4 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  have hFS : Fab ≤ S := hCab.trans hCS
  have h1 : ∀ t ∈ Ioo 0 R, ENNReal.ofReal t * torusDeficit h S t b ≤
      ENNReal.ofReal (4 * π ^ 2) * (ENNReal.ofReal (S - Fab) * ENNReal.ofReal t +
        ENNReal.ofReal M) := fun t ht ↦
    mul_torusDeficit_le hh ha ha1 hb hb1 hne hM hFS
      (fun z h1 h2 ↦ hS z (h1.trans (max_le_max ht.2.le le_rfl)) h2)
      ht.1 (ht.2.trans hR1)
  have h2 : ∫⁻ t in Ioo 0 R, ENNReal.ofReal t * torusDeficit h S t b ≤
      ENNReal.ofReal (4 * π ^ 2) * ENNReal.ofReal ((S - Fab) * (R ^ 2 / 2) + M * R) := by
    refine (setLIntegral_mono' measurableSet_Ioo h1).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_right _ measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_id hR, setLIntegral_const,
      Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (sub_nonneg.2 hFS),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add
        (mul_nonneg (sub_nonneg.2 hFS) (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) hR)]
  rw [lintegral_sliceDefect_eq_torusDeficit hHm hH hR1 hb.le hb1]
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have h3 : (2 * π)⁻¹ * (4 * π ^ 2 * ((S - Fab) * (R ^ 2 / 2) + M * R)) =
      π * R ^ 2 * (S - C) + (π * (C - Fab) * R ^ 2 + 2 * π * M * R) := by
    field_simp
    ring
  rw [h3]
  have h5 : π * (C - Fab) * R ^ 2 ≤ π * (C - Fab) :=
    mul_le_of_le_one_right (mul_nonneg pi_pos.le (sub_nonneg.2 hCab))
      (pow_le_one₀ hR hR1.le)
  have h6 : 2 * π * M * R ≤ 2 * π * M := mul_le_of_le_one_right (by positivity) hR1.le
  linarith

/-- Jensen's formula on the slices, integrated over a disc: the mass of the slices between the
radii `b` and `r` is `π / 2` times the difference of the mean defects. -/
private theorem lintegral_log_add_sliceDefect {h H : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hHm : Measurable H)
    (hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s)) {κ : Kernel ℂ ℂ}
    (hκ : ∀ᵐ w ∂volume.restrict ZB.disc, κ w = ZB.zeroMeasure fun s ↦ h (w, s))
    {a b r R S : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hne : ∀ z ∈ COC.torus a b, h z ≠ 0) (hbr : b ≤ r) (hr1 : r < 1) (hR1 : R < 1)
    (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ R → ‖z.2‖ ≤ r → log ‖h z‖ ≤ S) :
    (∫⁻ w in ball (0 : ℂ) R, ∫⁻ ζ, ENNReal.ofReal (log (r / max ‖ζ‖ b)) ∂κ w) +
      ENNReal.ofReal (π / 2) * (∫⁻ w in ball (0 : ℂ) R, sliceDefect H S r w) =
        ENNReal.ofReal (π / 2) * ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S b w := by
  have hr : 0 < r := hb.trans_le hbr
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hr0 := hr.le
  have hfeq : ∀ ρ, 0 ≤ ρ → ρ ≤ r → ∀ w : ℂ, ‖w‖ ≤ R → sliceDefect H S ρ w =
      ENNReal.ofReal (S - circleAverage (fun s ↦ log ‖h (w, s)‖) 0 ρ) := by
    intro ρ hρ0 hρ w hw
    have hρ1 := hρ.trans_lt hr1
    have hw1 := hw.trans_lt hR1
    have h1 : ∀ φ, H (w, circleMap 0 ρ φ) = h (w, circleMap 0 ρ φ) := fun φ ↦
      hH _ _ hw1 (by simpa [abs_of_nonneg hρ0] using hρ1)
    have h2 := lintegral_circle_sub_log (differentiableOn_slice hh hw1) hρ0 hρ1 (S := S)
      fun s hs ↦ hS (w, s) hw (by rw [mem_sphere_zero_iff_norm] at hs; exact hs.le.trans hρ)
    simp only [sliceDefect, h1]
    rw [h2, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ h2π.ne']
  have hbn : ∀ᵐ w ∂volume.restrict ZB.disc, h (w, b) ≠ 0 := by
    have hg := differentiableOn_slice' hh (s := (b : ℂ)) (by simpa [abs_of_pos hb] using hb1)
    exact ZB.ae_disc_ne_zero (hg.analyticOnNhd isOpen_ball) (a := (a : ℂ))
      (by simpa [ZB.disc, abs_of_pos ha] using ha1)
      (hne _ ⟨by simp [abs_of_pos ha], by simp [abs_of_pos hb]⟩)
  have hsubR : ball (0 : ℂ) R ⊆ ZB.disc := ball_subset_ball hR1.le
  have hjensen : ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) R),
      (∫⁻ ζ, ENNReal.ofReal (log (r / max ‖ζ‖ b)) ∂κ w) +
          ENNReal.ofReal (π / 2) * sliceDefect H S r w
        = ENNReal.ofReal (π / 2) * sliceDefect H S b w := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubR hκ,
      ae_restrict_of_ae_restrict_of_subset hsubR hbn, ae_restrict_mem measurableSet_ball]
      with w hw hwb hwR
    have hwm : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hwR).le
    have hw1 := hwm.trans_lt hR1
    have hg := differentiableOn_slice hh hw1
    have hga := hg.analyticOnNhd isOpen_ball
    have hfin : ∀ x ∈ ZB.disc, analyticOrderAt (fun s ↦ h (w, s)) x ≠ ⊤ :=
      ZB.order_ne_top hga (a := (b : ℂ)) (by simpa [ZB.disc, abs_of_pos hb] using hb1) hwb
    have hmono := COC.circleAverage_log_norm_mono isOpen_ball hg hb hbr
      (closedBall_subset_ball hr1)
    have hle : circleAverage (fun s ↦ log ‖h (w, s)‖) 0 r ≤ S := by
      refine circleAverage_mono_on_of_le_circle
        (COC.circleIntegrable_log_norm_slice hh hw1 hr0 hr1) fun s hs ↦ hS (w, s) hwm ?_
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hs
      exact hs.le
    rw [hw, lintegral_zeroMeasure_log hga hfin hb hbr hr1, hfeq r hr0 le_rfl w hwm,
      hfeq b hb.le hbr w hwm, ← mul_add,
      ← ENNReal.ofReal_add (sub_nonneg.2 hmono) (sub_nonneg.2 hle)]
    congr 2
    ring
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ ((measurable_sliceDefect hHm S r).const_mul _)]
  exact lintegral_congr_ae hjensen

/-- The estimate of Lemma 2.4 on a torus `T_R × T_r` without zeros, uniform in `R` and `r`. -/
theorem lintegral_slices_le {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {κ : Kernel ℂ ℂ}
    (hκ : ∀ᵐ w ∂volume.restrict ZB.disc, κ w = ZB.zeroMeasure fun s ↦ h (w, s))
    {a b C : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) {M : ℕ}
    (hne : ∀ z ∈ COC.torus a b, h z ≠ 0)
    (hM : ∀ z ∈ COC.torus a b, COC.zeroCount (fun w ↦ h (w, z.2)) a = M)
    (hCab : COC.torusAverage (fun z ↦ log ‖h z‖) a b ≤ C)
    {R r : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (hbr : b ≤ r) (hr1 : r < 1)
    (hneR : ∀ z ∈ COC.torus R r, h z ≠ 0)
    (hC : COC.torusAverage (fun z ↦ log ‖h z‖) R r ≤ C) :
    ∫⁻ w in ball (0 : ℂ) R, ∫⁻ ζ, ENNReal.ofReal (log (r / max ‖ζ‖ b)) ∂κ w ≤
      ENNReal.ofReal (π / 2) * ENNReal.ofReal
        (π * (C - COC.torusAverage (fun z ↦ log ‖h z‖) a b) + 2 * π * M) := by
  classical
  set Fab := COC.torusAverage (fun z ↦ log ‖h z‖) a b
  have hr : 0 < r := hb.trans_le hbr
  -- an upper bound of `log |h|`
  set ρm := max (max R r) (max a b)
  have hρm : ρm < 1 := max_lt (max_lt hR1 hr1) (max_lt ha1 hb1)
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ × ℂ) ρm).exists_bound_of_continuousOn
    (hh.continuousOn.mono (closedBall_subset_ball hρm))
  set S := max (max K₀ C) 0
  have hCS : C ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρm → ‖z.2‖ ≤ ρm → log ‖h z‖ ≤ S := by
    intro z h1 h2
    have hz : z ∈ closedBall (0 : ℂ × ℂ) ρm := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le h1 h2
    exact (log_le_self (norm_nonneg _)).trans ((hK₀ z hz).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  have haρ : a ≤ ρm := (le_max_left _ _).trans (le_max_right _ _)
  have hbρ : b ≤ ρm := (le_max_right _ _).trans (le_max_right _ _)
  have hRρ : R ≤ ρm := (le_max_left _ _).trans (le_max_left _ _)
  have hrρ : r ≤ ρm := (le_max_right _ _).trans (le_max_left _ _)
  -- the means of `S - log |h|` over the circles in the second variable
  set H : ℂ × ℂ → ℂ := (ball (0 : ℂ × ℂ) 1).piecewise h 0
  have hHm : Measurable H :=
    hh.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s) := by
    intro w s hw hs
    refine piecewise_eq_of_mem _ _ _ ?_
    rw [mem_ball_zero_iff, Prod.norm_mk]; exact max_lt hw hs
  -- the circles of radii `r` and `b` in the second variable
  have hlow := le_lintegral_sliceDefect hh hHm hH hR hR1 hr.le hr1 hneR hC
    fun z h1 h2 ↦ hS z (h1.trans hRρ) (h2.trans hrρ)
  have hupp := lintegral_sliceDefect_le hh hHm hH ha ha1 hb hb1 hne hM hCab hCS hR hR1
    fun z h1 h2 ↦ hS z (h1.trans (max_le hRρ haρ)) (h2.trans hbρ)
  -- Jensen's formula on each slice
  have hsum := lintegral_log_add_sliceDefect hh hHm hH hκ ha ha1 hb hb1 hne hbr hr1 hR1
    fun z h1 h2 ↦ hS z (h1.trans hRρ) (h2.trans hrρ)
  refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (π / 2) *
    ENNReal.ofReal (π * R ^ 2 * (S - C)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).1 ?_
  calc _ ≤ (∫⁻ w in ball (0 : ℂ) R, ∫⁻ ζ, ENNReal.ofReal (log (r / max ‖ζ‖ b)) ∂κ w) +
        ENNReal.ofReal (π / 2) * (∫⁻ w in ball (0 : ℂ) R, sliceDefect H S r w) := by gcongr
    _ = ENNReal.ofReal (π / 2) * ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S b w := hsum
    _ ≤ _ := by
      rw [add_comm (ENNReal.ofReal (π / 2) * _), ← mul_add]
      gcongr

/-- `log (1 / max x b)` dominates a multiple of `1 - x` on `[0, 1)`. -/
theorem min_mul_one_sub_le_log {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hb1 : b < 1) (hx1 : x < 1) :
    min 1 (log b⁻¹) * (1 - x) ≤ log (1 / max x b) := by
  rw [one_div]
  rcases le_total x b with h | h
  · rw [max_eq_right h]
    exact (mul_le_of_le_one_right (le_min zero_le_one
      (log_nonneg ((one_le_inv₀ hb).2 hb1.le))) (by linarith)).trans (min_le_right _ _)
  · rw [max_eq_left h]
    have hx0 : 0 < x := hb.trans_le h
    have h2 := log_le_sub_one_of_pos hx0
    calc min 1 (log b⁻¹) * (1 - x) ≤ 1 * (1 - x) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      _ ≤ log x⁻¹ := by rw [log_inv]; linarith

/-- The Blaschke condition in the first variable of the slices `θ(w, ·)`, for a kernel whose
measures are those of the zeros of the slices `h(w, ·)`. -/
theorem lintegral_slices_lt_top {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : COC.IsRadiusCurve η₁ η₂) (hE : COC.AvoidsTori h η₁ η₂)
    (κ : Kernel ℂ ℂ)
    (hκ : ∀ᵐ w ∂volume.restrict ZB.disc, κ w = ZB.zeroMeasure fun s ↦ h (w, s)) :
    ∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ w < ⊤ := by
  obtain ⟨C, hC, -⟩ := COC.lemma2 hh hη hE
  obtain ⟨M, N, hM, -⟩ := COC.exists_counts_on_tori hh hη hE
  obtain ⟨τ₀, hτ₀, ha, hb⟩ := COC.exists_le_eta hη (r := 1 / 2) (by norm_num)
  set a := η₁ τ₀
  set b := η₂ τ₀
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have ha1 : a < 1 := (hη.mapsTo_fst hτ₀).2
  have hb1 : b < 1 := (hη.mapsTo_snd hτ₀).2
  set K := ENNReal.ofReal (π / 2) * ENNReal.ofReal
    (π * (C - COC.torusAverage (fun z ↦ log ‖h z‖) a b) + 2 * π * M)
  -- radii tending to `1`
  have hrad : ∀ n : ℕ, max (1 - 1 / ((n : ℝ) + 2)) b < 1 := fun n ↦ by
    refine max_lt ?_ hb1
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  choose τ hτ hτ1 hτ2 using fun n ↦ COC.exists_le_eta hη (hrad n)
  set R : ℕ → ℝ := fun n ↦ η₁ (τ n)
  set r : ℕ → ℝ := fun n ↦ η₂ (τ n)
  have hlim : ∀ u : ℕ → ℝ, (∀ n : ℕ, max (1 - 1 / ((n : ℝ) + 2)) b ≤ u n) → (∀ n, u n < 1) →
      Tendsto u atTop (𝓝 1) := by
    intro u h1 h2
    have h3 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h5 := h4.const_sub 1
      rw [sub_zero] at h5
      refine h5.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds
      (fun n ↦ (le_max_left _ _).trans (h1 n)) fun n ↦ (h2 n).le
  have hR1 : ∀ n, R n < 1 := fun n ↦ (hη.mapsTo_fst (hτ n)).2
  have hr1 : ∀ n, r n < 1 := fun n ↦ (hη.mapsTo_snd (hτ n)).2
  have hRlim := hlim R hτ1 hR1
  have hrlim := hlim r hτ2 hr1
  have hbound : ∀ n, ∫⁻ w in ball (0 : ℂ) (R n),
      ∫⁻ ζ, ENNReal.ofReal (log (r n / max ‖ζ‖ b)) ∂κ w ≤ K := fun n ↦
    lintegral_slices_le hh hκ ha0 ha1 hb0 hb1 (hE τ₀ hτ₀) (fun z hz ↦ hM τ₀ hτ₀ z hz)
      (hC τ₀ hτ₀) (hη.mapsTo_fst (hτ n)).1 (hR1 n) ((le_max_right _ _).trans (hτ2 n)) (hr1 n)
      (hE (τ n) (hτ n)) (hC (τ n) (hτ n))
  -- the limit
  set G : ℕ → ℂ → ℝ≥0∞ := fun n ↦ (ball (0 : ℂ) (R n)).indicator fun w ↦
    ∫⁻ ζ, ENNReal.ofReal (log (r n / max ‖ζ‖ b)) ∂κ w
  have hm : ∀ n, Measurable fun ζ : ℂ ↦ ENNReal.ofReal (log (r n / max ‖ζ‖ b)) := fun n ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (measurable_const.div (measurable_norm.max measurable_const)))
  have hGm : ∀ n, Measurable (G n) := fun n ↦
    ((hm n).lintegral_kernel).indicator measurableSet_ball
  have hpt : ∀ w ∈ ZB.disc,
      ∫⁻ ζ, ENNReal.ofReal (log (1 / max ‖ζ‖ b)) ∂κ w ≤ liminf (fun n ↦ G n w) atTop := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [ZB.disc] using hw
    have h1 : ∀ᶠ n in atTop, G n w = ∫⁻ ζ, ENNReal.ofReal (log (r n / max ‖ζ‖ b)) ∂κ w := by
      filter_upwards [hRlim.eventually (lt_mem_nhds hw1)] with n hn
      exact indicator_of_mem (mem_ball_zero_iff.2 hn) _
    rw [liminf_congr h1]
    refine le_trans (lintegral_mono fun ζ ↦ ?_) (lintegral_liminf_le hm)
    have hmax : 0 < max ‖ζ‖ b := lt_max_of_lt_right hb0
    have h2 : Tendsto (fun n ↦ ENNReal.ofReal (log (r n / max ‖ζ‖ b))) atTop
        (𝓝 (ENNReal.ofReal (log (1 / max ‖ζ‖ b)))) :=
      ENNReal.tendsto_ofReal ((hrlim.div_const _).log (div_ne_zero one_ne_zero hmax.ne'))
    exact h2.liminf_eq.ge
  have hfin : ∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (log (1 / max ‖ζ‖ b)) ∂κ w ≤ K := by
    refine (setLIntegral_mono' measurableSet_ball hpt).trans
      ((lintegral_liminf_le hGm).trans (liminf_le_of_frequently_le' ?_))
    refine Eventually.frequently (Eventually.of_forall fun n ↦ ?_)
    refine le_trans (setLIntegral_le_lintegral _ _) ?_
    simp only [G]
    rw [lintegral_indicator measurableSet_ball]
    exact hbound n
  set c := min 1 (log b⁻¹)
  have hc : 0 < c := lt_min one_pos (log_pos ((one_lt_inv₀ hb0).2 hb1))
  have hle : ENNReal.ofReal c * ∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ w ≤ K := by
    refine le_trans ?_ hfin
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hκ] with w hw
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hw, ZB.lintegral_zeroMeasure,
      ZB.lintegral_zeroMeasure]
    refine mul_le_mul_right (tsum_le_tsum fun x ↦ mul_le_mul_right ?_ _) _
    have hx1 : ‖(x : ℂ)‖ < 1 := by simpa [ZB.disc] using x.property
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (min_mul_one_sub_le_log (norm_nonneg _) hb0 hb1 hx1)
  have hK : K < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  by_contra htop
  rw [not_lt_top_iff] at htop
  rw [htop, ENNReal.mul_top (by simpa using hc)] at hle
  exact absurd (hle.trans_lt hK) (lt_irrefl _)

variable {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}

/-- **Lemma 2.4**, second part: the Blaschke condition, in a stronger form. -/
theorem lemma2_4_blaschke {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : COC.IsRadiusCurve η₁ η₂) (hE : COC.AvoidsTori h η₁ η₂)
    (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖h z‖) (hκ : ZB.IsSlicing Θ κ₁ κ₂) :
    (∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ₁ w) < ⊤ ∧
      (∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ₂ w) < ⊤ ∧
        blaschkeMass κ₁ κ₂ < ⊤ := by
  have h0 := exists_ne_zero_of_avoidsTori hη hE
  have hh' : DifferentiableOn ℂ h ZB.bidisc := coe_bidisc_eq_ball ▸ hh
  obtain ⟨s1, s2⟩ := ZB.ae_slice_eq hh' h0 hΘ hκ
  have h2 := lintegral_slices_lt_top hh hη hE κ₂ s2
  have h1 := lintegral_slices_lt_top (COC.differentiableOn_comp_swap_ball hh) hη.swap hE.swap
    κ₁ s1
  refine ⟨h1, h2, ENNReal.add_lt_top.2 ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_lt (lintegral_mono fun w ↦ lintegral_mono fun ζ ↦ ?_) h1
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · refine lt_of_le_of_lt (lintegral_mono fun w ↦ lintegral_mono fun ζ ↦ ?_) h2
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

end Tesi.Bounded
