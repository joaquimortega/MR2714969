/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma26Smooth
public import ZeroSetsBidisk.Disc

/-!
# Lemma 2.6: the slices of the regularised current

The coefficients of the regularised current are averages of the slices; bounds for the integrals of
these averages, and the convergence of the regularisations of a potential.
-/

public section

open MeasureTheory Metric Set Filter AnalysisToolkit ProbabilityTheory
open scoped Topology Real ENNReal NNReal ComplexConjugate ContDiff Distributions

namespace Tesi.Bounded

/-- Lebesgue measure of `ℂ²` is a Haar measure. -/
local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ### Changes of variables -/

theorem leviCoeff_comp_smul {f : ℂ × ℂ → ℝ} (hf : ContDiff ℝ 2 f) (l : ℝ) (j k : Fin 2)
    (x : ℂ × ℂ) :
    leviCoeff (fun y ↦ f (l • y)) j k x = (l : ℂ) ^ 2 * leviCoeff f j k (l • x) := by
  have hg : ContDiff ℝ 2 fun y ↦ f (l • y) := hf.comp (contDiff_id.const_smul l)
  have h1 : fderiv ℝ (fun y ↦ f (l • y)) = fun y ↦ l • fderiv ℝ f (l • y) := by
    funext y
    rw [fderiv_comp_smul]
  have h2 : ∀ a b, fderiv ℝ (fderiv ℝ fun y ↦ f (l • y)) x a b
      = l ^ 2 * fderiv ℝ (fderiv ℝ f) (l • x) a b := by
    intro a b
    have hd : DifferentiableAt ℝ (fderiv ℝ f) (l • x) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
    have hc : HasFDerivAt (fun y ↦ fderiv ℝ f (l • y))
        ((fderiv ℝ (fderiv ℝ f) (l • x)).comp (l • ContinuousLinearMap.id ℝ (ℂ × ℂ))) x :=
      hd.hasFDerivAt.comp x (l • ContinuousLinearMap.id ℝ (ℂ × ℂ)).hasFDerivAt
    have h3 : HasFDerivAt (fun y ↦ l • fderiv ℝ f (l • y))
        (l • (fderiv ℝ (fderiv ℝ f) (l • x)).comp (l • ContinuousLinearMap.id ℝ (ℂ × ℂ))) x :=
      hc.const_smul l
    rw [h1, h3.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    ring
  rw [leviCoeff_eq_fderiv hg, leviCoeff_eq_fderiv hf]
  simp only [h2, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem lintegral_mollifier_sub_smul {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) (a : ℂ) :
    ∫⁻ ζ, ENNReal.ofReal (mollifierKernel ε (a - l • ζ)) = ENNReal.ofReal (l ^ 2)⁻¹ := by
  have hsym : ∀ x : ℂ, mollifierKernel ε (a - x) = mollifierKernel ε (x - a) := fun x ↦ by
    simp only [mollifierKernel, averagingKernel, radialKernel, norm_sub_rev]
  have hi : Integrable fun x : ℂ ↦ mollifierKernel ε (x - a) :=
    ((contDiff_mollifierKernel ε).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierKernel hε)).comp_sub_right a
  have h1 : ∫ ζ : ℂ, mollifierKernel ε (a - l • ζ) = (l ^ 2)⁻¹ := by
    simp only [hsym]
    rw [Measure.integral_comp_smul volume (fun x ↦ mollifierKernel ε (x - a)) l,
      Complex.finrank_real_complex, integral_mollifierKernel_sub hε, smul_eq_mul, mul_one,
      abs_of_pos (by positivity)]
  have h2 : Integrable fun ζ : ℂ ↦ mollifierKernel ε (a - l • ζ) := by
    simp only [hsym]
    exact hi.comp_smul hl.ne'
  rw [← h1, ofReal_integral_eq_lintegral_ofReal h2
    (ae_of_all _ fun _ ↦ mollifierKernel_nonneg hε _)]

theorem lintegral_bump_sub_smul {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) (t : ℂ × ℂ) :
    ∫⁻ z : ℂ × ℂ, ENNReal.ofReal (bump ε (t - l • z)) = ENNReal.ofReal (l ^ 4)⁻¹ := by
  have hi : Integrable fun x : ℂ × ℂ ↦ bump ε (x - t) := integrable_bump_sub hε t
  have hsym : ∀ x : ℂ × ℂ, bump ε (t - x) = bump ε (x - t) := fun x ↦ by
    rw [← bump_neg, neg_sub]
  have h1 : ∫ z : ℂ × ℂ, bump ε (t - l • z) = (l ^ 4)⁻¹ := by
    simp only [hsym]
    rw [Measure.integral_comp_smul volume (fun x ↦ bump ε (x - t)) l,
      Module.finrank_prod, Complex.finrank_real_complex, integral_bump_sub hε, smul_eq_mul,
      mul_one, abs_of_pos (by positivity)]
  have h2 : Integrable fun z : ℂ × ℂ ↦ bump ε (t - l • z) := by
    simp only [hsym]
    exact hi.comp_smul hl.ne'
  rw [← h1, ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ ↦ bump_nonneg hε _)]

/-! ### The slices of the regularised current -/

/-- The average of the slices with the mollifiers, at `s` in the parameter and `t` in the
measure. -/
noncomputable def Q (κ : Kernel ℂ ℂ) (ε : ℝ) (s t : ℂ) : ℝ≥0∞ :=
  ∫⁻ w in ZB.disc, ENNReal.ofReal (mollifierKernel ε (w - s)) *
    ∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - t)) ∂κ w

theorem continuous_mollifierKernel (ε : ℝ) : Continuous (mollifierKernel ε) :=
  (contDiff_mollifierKernel ε).continuous

theorem Q_lt_top {κ : Kernel ℂ ℂ} (hκ : ZB.IsSliceKernel κ) {ε : ℝ} (hε : 0 < ε)
    {s t : ℂ} (hs : ‖s‖ + ε < 1) (ht : ‖t‖ + ε < 1) : Q κ ε s t < (⊤ : ℝ≥0∞) := by
  have hsub : ∀ x : ℂ, ‖x‖ + ε < 1 → closedBall x ε ⊆ ZB.disc := by
    intro x hx a ha
    rw [mem_closedBall, dist_eq_norm] at ha
    refine mem_ball_zero_iff.2 ?_
    have := norm_le_norm_add_norm_sub' a x
    linarith
  have hbd : ∀ a : ℂ, mollifierKernel ε a ≤ 4 / (π * ε ^ 2) := fun a ↦ by
    refine (mollifierKernel_le_indicator hε a).trans ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) a
  set B : ℝ≥0∞ := ENNReal.ofReal (4 / (π * ε ^ 2))
  have hle : ∀ x a : ℂ, ENNReal.ofReal (mollifierKernel ε (a - x))
      ≤ (closedBall x ε).indicator (fun _ ↦ B) a := by
    intro x a
    by_cases ha : a ∈ closedBall x ε
    · rw [indicator_of_mem ha]; exact ENNReal.ofReal_le_ofReal (hbd _)
    · rw [mem_closedBall, dist_eq_norm] at ha
      rw [mollifierKernel_eq_zero hε (not_le.1 ha).le, ENNReal.ofReal_zero]
      exact zero_le
  have h1 : Q κ ε s t ≤ ∫⁻ w in ZB.disc, (closedBall s ε).indicator
      (fun w ↦ B * (B * κ w (closedBall t ε))) w := by
    refine lintegral_mono fun w ↦ ?_
    have h2 : ∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - t)) ∂κ w
        ≤ B * κ w (closedBall t ε) := by
      refine (lintegral_mono fun a ↦ hle t a).trans_eq ?_
      rw [lintegral_indicator_const measurableSet_closedBall]
    refine (mul_le_mul' (hle s w) h2).trans ?_
    by_cases hw : w ∈ closedBall s ε
    · rw [indicator_of_mem hw, indicator_of_mem hw]
    · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_mul]
  refine h1.trans_lt ?_
  rw [lintegral_indicator measurableSet_closedBall,
    Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.2 (hsub s hs),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have h3 := hκ.lintegral_lt_top (closedBall s ε ∪ closedBall t ε)
    (union_subset (hsub s hs) (hsub t ht))
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
  refine lt_of_le_of_lt ((lintegral_mono fun w ↦ ?_).trans
    (lintegral_mono_set subset_union_left)) h3
  exact measure_mono subset_union_right

/-- The integral of a nonnegative product of mollifiers against a slice kernel, as a complex
Bochner integral. -/
theorem integral_slice_eq {κ : Kernel ℂ ℂ} (hκ : ZB.IsSliceKernel κ) {ε : ℝ}
    (hε : 0 < ε) {s t : ℂ} (hs : ‖s‖ + ε < 1) (ht : ‖t‖ + ε < 1) :
    ∫ w in ZB.disc, ∫ a, ((mollifierKernel ε (a - t) * mollifierKernel ε (w - s) : ℝ) : ℂ) ∂κ w
      = ((Q κ ε s t).toReal : ℂ) := by
  have := hκ.isSFiniteKernel
  have hm : Measurable fun w ↦ ∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - t)) ∂κ w :=
    Measurable.lintegral_kernel
      (ENNReal.measurable_ofReal.comp ((continuous_mollifierKernel ε).comp
        (continuous_id.sub continuous_const)).measurable)
  have hF : Measurable fun w ↦ ENNReal.ofReal (mollifierKernel ε (w - s)) *
      ∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - t)) ∂κ w :=
    (ENNReal.measurable_ofReal.comp ((continuous_mollifierKernel ε).comp
      (continuous_id.sub continuous_const)).measurable).mul hm
  have hlt := ae_lt_top hF (Q_lt_top hκ hε hs ht).ne
  rw [Q, ← integral_toReal hF.aemeasurable hlt, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change (∫ a, ((mollifierKernel ε (a - t) * mollifierKernel ε (w - s) : ℝ) : ℂ) ∂κ w)
    = ((ENNReal.toReal (ENNReal.ofReal (mollifierKernel ε (w - s)) *
      ∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - t)) ∂κ w) : ℝ) : ℂ)
  have e : ∫ a, mollifierKernel ε (a - t) ∂κ w
      = (∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - t)) ∂κ w).toReal :=
    integral_eq_lintegral_of_nonneg_ae (f := fun a ↦ mollifierKernel ε (a - t))
      (ae_of_all _ fun a ↦ mollifierKernel_nonneg hε _)
      ((continuous_mollifierKernel ε).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [integral_complex_ofReal, integral_mul_const, e, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mollifierKernel_nonneg hε _), mul_comm]

/-! ### The bounds for the slices -/

/-- The integral over the disc of the average of the slices is bounded by the average of their
masses. -/
theorem lintegral_Q_le {κ : Kernel ℂ ℂ} (hκ : ZB.IsSliceKernel κ) {ε l : ℝ}
    (hε : 0 < ε) (hl : 0 < l) (s : ℂ) :
    ENNReal.ofReal (l ^ 2) * ∫⁻ ζ in ZB.disc, Q κ ε s (l • ζ)
      ≤ ∫⁻ w in ZB.disc, ENNReal.ofReal (mollifierKernel ε (w - s)) * κ w ZB.disc := by
  have := hκ.isSFiniteKernel
  have hmk : Measurable fun x ↦ ENNReal.ofReal (mollifierKernel ε x) :=
    ENNReal.measurable_ofReal.comp (continuous_mollifierKernel ε).measurable
  have hjm : Measurable fun p : (ℂ × ℂ) × ℂ ↦
      ENNReal.ofReal (mollifierKernel ε (p.2 - l • p.1.1)) :=
    hmk.comp (measurable_snd.sub (measurable_fst.fst.const_smul l))
  have hinner : Measurable fun p : ℂ × ℂ ↦
      ∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - l • p.1)) ∂κ p.2 :=
    Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd) hjm
  have hsw : ∫⁻ ζ in ZB.disc, Q κ ε s (l • ζ) = ∫⁻ w in ZB.disc,
      ENNReal.ofReal (mollifierKernel ε (w - s)) *
        ∫⁻ ζ in ZB.disc, ∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - l • ζ)) ∂κ w := by
    unfold Q
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun w ↦ ?_
      rw [lintegral_const_mul _ (show Measurable fun ζ ↦
        ∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - l • ζ)) ∂κ w from
          hinner.comp (measurable_id.prodMk measurable_const))]
    · exact ((hmk.comp (measurable_snd.sub measurable_const)).mul hinner).aemeasurable
  rw [hsw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w ↦ ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  have hsw2 : ∫⁻ ζ in ZB.disc, ∫⁻ a, ENNReal.ofReal (mollifierKernel ε (a - l • ζ)) ∂κ w
      = ∫⁻ a, (∫⁻ ζ in ZB.disc, ENNReal.ofReal (mollifierKernel ε (a - l • ζ))) ∂κ w := by
    refine lintegral_lintegral_swap ?_
    exact (hmk.comp (measurable_snd.sub (measurable_fst.const_smul l))).aemeasurable
  rw [hsw2]
  have h1 : ∀ a, ∫⁻ ζ in ZB.disc, ENNReal.ofReal (mollifierKernel ε (a - l • ζ))
      ≤ ENNReal.ofReal (l ^ 2)⁻¹ := fun a ↦
    (setLIntegral_le_lintegral _ _).trans_eq (lintegral_mollifier_sub_smul hε hl a)
  refine (mul_le_mul_right (lintegral_mono h1) _).trans_eq ?_
  rw [lintegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul,
    ← measure_inter_conull (s := univ) (hκ.measure_compl w), univ_inter]

/-- The weighted integral over the bidisc of the average of the slices is bounded by the Blaschke
mass of the slices. -/
theorem lintegral_weight_le {κ : Kernel ℂ ℂ} (hκ : ZB.IsSliceKernel κ) {ε l : ℝ}
    (hε : 0 < ε) (hl : 0 < l) (hl1 : l + 2 * ε = 1) :
    ∫⁻ z in ball (0 : ℂ × ℂ) 1, ENNReal.ofReal (1 - ‖z‖) * (ENNReal.ofReal (l ^ 2)
        * Q κ ε (l • z.2) (l • z.1))
      ≤ ENNReal.ofReal (l ^ 3)⁻¹ *
        ∫⁻ w in ZB.disc, ∫⁻ a, ENNReal.ofReal (min (1 - ‖a‖) (1 - ‖w‖)) ∂κ w := by
  have := hκ.isSFiniteKernel
  have hmk : Measurable fun x ↦ ENNReal.ofReal (mollifierKernel ε x) :=
    ENNReal.measurable_ofReal.comp (continuous_mollifierKernel ε).measurable
  -- the integrand
  set g : ℂ × ℂ → ℂ → ℂ → ℝ≥0∞ := fun z w a ↦ ENNReal.ofReal (1 - ‖z‖)
    * (ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal (mollifierKernel ε (w - l • z.2))
      * ENNReal.ofReal (mollifierKernel ε (a - l • z.1)))) with hg
  have hgm : Measurable fun p : (ℂ × ℂ) × ℂ × ℂ ↦ g p.1 p.2.1 p.2.2 := by
    have h1 : Measurable fun p : (ℂ × ℂ) × ℂ × ℂ ↦
        ENNReal.ofReal (mollifierKernel ε (p.2.1 - l • p.1.2)) :=
      hmk.comp (measurable_snd.fst.sub (measurable_fst.snd.const_smul l))
    have h2 : Measurable fun p : (ℂ × ℂ) × ℂ × ℂ ↦
        ENNReal.ofReal (mollifierKernel ε (p.2.2 - l • p.1.1)) :=
      hmk.comp (measurable_snd.snd.sub (measurable_fst.fst.const_smul l))
    have h0 : Measurable fun p : (ℂ × ℂ) × ℂ × ℂ ↦ ENNReal.ofReal (1 - ‖p.1‖) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_fst.norm)
    exact h0.mul ((h1.mul h2).const_mul _)
  have hH : Measurable fun p : (ℂ × ℂ) × ℂ ↦ ∫⁻ a, g p.1 p.2 a ∂κ p.2 :=
    Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
      (hgm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have e : ∀ z, ENNReal.ofReal (1 - ‖z‖) * (ENNReal.ofReal (l ^ 2)
      * Q κ ε (l • z.2) (l • z.1)) = ∫⁻ w in ZB.disc, ∫⁻ a, g z w a ∂κ w := by
    intro z
    unfold Q
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w ↦ ?_
    simp only [hg]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [e]
  rw [lintegral_lintegral_swap (hH.aemeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : ℂ)) (ε := 1))] with w hw
  have hsw : ∫⁻ z in ball (0 : ℂ × ℂ) 1, ∫⁻ a, g z w a ∂κ w
      = ∫⁻ a, (∫⁻ z in ball (0 : ℂ × ℂ) 1, g z w a) ∂κ w := by
    refine lintegral_lintegral_swap ?_
    exact (hgm.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd))).aemeasurable
  rw [hsw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hae : ∀ᵐ a ∂κ w, a ∈ ZB.disc := mem_ae_iff.2 (hκ.measure_compl w)
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with a ha
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  set m := min (1 - ‖a‖) (1 - ‖w‖) with hm
  have hm0 : 0 ≤ m := le_min (by linarith) (by linarith)
  have hpt : ∀ z : ℂ × ℂ, g z w a ≤ ENNReal.ofReal (m / l) * ENNReal.ofReal (l ^ 2)
      * ENNReal.ofReal (bump ε ((a, w) - l • z)) := by
    intro z
    by_cases h1 : ε ≤ ‖w - l • z.2‖
    · simp only [hg, mollifierKernel_eq_zero hε h1, ENNReal.ofReal_zero, zero_mul, mul_zero,
        zero_le]
    by_cases h2 : ε ≤ ‖a - l • z.1‖
    · simp only [hg, mollifierKernel_eq_zero hε h2, ENNReal.ofReal_zero, mul_zero,
        zero_le]
    have hb : ENNReal.ofReal (mollifierKernel ε (w - l • z.2))
        * ENNReal.ofReal (mollifierKernel ε (a - l • z.1))
        = ENNReal.ofReal (bump ε ((a, w) - l • z)) := by
      rw [← ENNReal.ofReal_mul (mollifierKernel_nonneg hε _)]
      simp [bump, mul_comm]
    have h3 : ∀ x y : ℂ, ‖x - l • y‖ < ε → l * ‖y‖ ≥ ‖x‖ - ε := by
      intro x y h
      have := norm_le_norm_add_norm_sub' x (l • y)
      rw [norm_smul, Real.norm_of_nonneg hl.le] at this
      linarith
    have h4 := h3 _ _ (not_le.1 h1)
    have h5 := h3 _ _ (not_le.1 h2)
    have hwt : 1 - ‖z‖ ≤ m / l := by
      have hz1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le _
      have hz2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le _
      rw [le_div_iff₀ hl, hm]
      refine le_min ?_ ?_
      · have := mul_le_mul_of_nonneg_left hz1 hl.le
        nlinarith
      · have := mul_le_mul_of_nonneg_left hz2 hl.le
        nlinarith
    simp only [hg]
    rw [hb, ← mul_assoc]
    gcongr
  refine (lintegral_mono fun z ↦ hpt z).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    lintegral_bump_sub_smul hε hl, ← ENNReal.ofReal_mul (div_nonneg hm0 hl.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hm0 hl.le) (by positivity)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-! ### Convergence of the regularisations -/

/-- The dilated regularisations of an integrable function converge to it almost everywhere in the
bidisc. -/
theorem ae_tendsto_smth {F : ℂ × ℂ → ℝ} (hF : Integrable F) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ z ∂volume.restrict (ball (0 : ℂ × ℂ) 1),
      Tendsto (fun n ↦ smth (ε n) F ((1 - 2 * ε n) • z)) atTop (𝓝 (F z)) := by
  have h := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (volume : Measure (ℂ × ℂ))
    hF.locallyIntegrable 2
  refine (ae_restrict_iff' measurableSet_ball).2 ?_
  filter_upwards [h] with z hz hzb
  rw [mem_ball_zero_iff] at hzb
  have hmem : ∀ n, z ∈ closedBall ((1 - 2 * ε n) • z) (2 * ε n) := by
    intro n
    rw [mem_closedBall, dist_eq_norm,
      show z - (1 - 2 * ε n) • z = (2 * ε n) • z by module, norm_smul,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (hε n).le)]
    exact mul_le_of_le_one_right (mul_nonneg zero_le_two (hε n).le) hzb.le
  have hav := hz (fun n ↦ (1 - 2 * ε n) • z) ε (l := atTop)
    (tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hε⟩) (Eventually.of_forall hmem)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using hav.const_mul (16 : ℝ))
  set x := (1 - 2 * ε n) • z
  have hε' := hε n
  set B : ℝ := 16 / (π ^ 2 * ε n ^ 4)
  have hbd : ∀ a : ℂ, mollifierKernel (ε n) a ≤ 4 / (π * ε n ^ 2) := fun a ↦ by
    refine (mollifierKernel_le_indicator hε' a).trans ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) a
  have hbump : ∀ y, bump (ε n) y ≤ B := fun y ↦ by
    refine (mul_le_mul (hbd _) (hbd _) (mollifierKernel_nonneg hε' _) (by positivity)).trans_eq ?_
    simp only [B]; ring
  have hFz : IntegrableOn (fun t ↦ ‖F t - F z‖) (closedBall x (ε n)) :=
    (hF.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hsm : smth (ε n) F x - F z = ∫ t, (F t - F z) * bump (ε n) (t - x) := by
    have h1 : Integrable fun t ↦ F t * bump (ε n) (t - x) :=
      hF.mul_bdd (c := B) ((continuous_bump _).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (bump_nonneg hε' _)]; exact hbump _)
    simp only [sub_mul]
    rw [integral_sub h1 ((integrable_bump_sub hε' x).const_mul _), integral_const_mul,
      integral_bump_sub hε', mul_one, smth]
  have hsup : ‖smth (ε n) F x - F z‖ ≤ B * ∫ t in closedBall x (ε n), ‖F t - F z‖ := by
    rw [hsm, ← integral_const_mul, ← integral_indicator measurableSet_closedBall]
    refine norm_integral_le_of_norm_le
      ((integrable_indicator_iff measurableSet_closedBall).2 (hFz.const_mul B))
      (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ closedBall x (ε n)
    · rw [indicator_of_mem ht, norm_mul, Real.norm_of_nonneg (bump_nonneg hε' _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbump _) (norm_nonneg _)
    · have : bump (ε n) (t - x) = 0 := by
        by_contra h0
        exact ht (mem_closedBall.2 (by rw [dist_eq_norm]; exact (bump_ne_zero hε' h0).le))
      rw [indicator_of_notMem ht, this, mul_zero, norm_zero]
  have hvol : volume.real (closedBall x (ε n)) = π ^ 2 * ε n ^ 4 := by
    rw [show x = (x.1, x.2) from rfl, ← closedBall_prod_same, Measure.volume_eq_prod,
      measureReal_prod_prod]
    simp only [measureReal_def, Complex.volume_closedBall]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε'.le,
      ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  refine hsup.trans_eq ?_
  rw [setAverage_eq, hvol, smul_eq_mul]
  simp only [B, Real.norm_eq_abs]
  field_simp

/-- The exchange of the variables does not change integrals over the bidisc. -/
theorem setLIntegral_ball_comp_swap (f : ℂ × ℂ → ℝ≥0∞) :
    ∫⁻ z in ball (0 : ℂ × ℂ) 1, f z = ∫⁻ z in ball (0 : ℂ × ℂ) 1, f z.swap := by
  have hsw : MeasurePreserving (Prod.swap : ℂ × ℂ → ℂ × ℂ) volume volume :=
    Measure.measurePreserving_swap
  have h := hsw.setLIntegral_comp_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f
    (ball (0 : ℂ × ℂ) 1)
  have e : (Prod.swap : ℂ × ℂ → ℂ × ℂ) ⁻¹' ball 0 1 = ball 0 1 := by
    ext z
    simp [Prod.norm_def, max_comm]
  rw [e] at h
  exact h.symm

end Tesi.Bounded
