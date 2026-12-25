/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Basic
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

/-!
# The truncated Green function of the disc (blueprint M13, part A)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- The hyperbolic tangent of a positive number is positive. -/
theorem tanh_pos_of_pos {x : ℝ} (h : 0 < x) : 0 < Real.tanh x := by
  simpa using Real.tanh_strictMono h

/-- `h` is decreasing on the positive numbers. -/
private theorem hh_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : hh b ≤ hh a := by
  exact neg_le_neg (Real.log_le_log (tanh_pos_of_pos (by positivity))
    (Real.tanh_strictMono.monotone (by linarith)))

/-- `h` is nonnegative. -/
private theorem hh_nonneg {d : ℝ} (hd : 0 < d) : 0 ≤ hh d :=
  neg_nonneg.2 (Real.log_nonpos (tanh_pos_of_pos (by positivity)).le (Real.tanh_lt_one _).le)

/-- The sharp form of A1: `h(d) ≤ 1 / sinh d`, from `-log x ≤ (1/x - x)/2`. -/
private theorem hh_le_inv_sinh {d : ℝ} (hd : 0 < d) : hh d ≤ (Real.sinh d)⁻¹ := by
  set x := Real.tanh (d / 2) with hx
  have hx0 : 0 < x := tanh_pos_of_pos (by positivity)
  have hx1 : x < 1 := Real.tanh_lt_one _
  have key : -Real.log x ≤ (x⁻¹ - x) / 2 := by
    have h1 : 0 ≤ -Real.log x := neg_nonneg.2 (Real.log_nonpos hx0.le hx1.le)
    have h2 := Real.self_le_sinh_iff.2 h1
    rw [Real.sinh_neg, Real.sinh_log hx0] at h2
    linarith
  refine key.trans_eq ?_
  have : 0 < Real.sinh (d / 2) := Real.sinh_pos_iff.2 (by positivity)
  have := Real.cosh_pos (d / 2)
  have hsd : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  rw [hx, hsd, Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination Real.cosh_sq_sub_sinh_sq (d / 2)

/-- The derivative of `h` is `-1 / sinh`. -/
private theorem hasDerivAt_hh {d : ℝ} (hd : 0 < d) : HasDerivAt hh (-(Real.sinh d)⁻¹) d := by
  have hs : 0 < Real.sinh (d / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hc := Real.cosh_pos (d / 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) d := (hasDerivAt_id d).div_const 2
  have h3 := ((h2.sinh.div h2.cosh hc.ne').log (div_pos hs hc).ne').neg
  have e : hh = fun x ↦ -Real.log (Real.sinh (x / 2) / Real.cosh (x / 2)) := by
    funext x
    rw [hh, Real.tanh_eq_sinh_div_cosh]
  rw [e]
  refine h3.congr_deriv ?_
  have hsd : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  have h1 := Real.cosh_sq_sub_sinh_sq (d / 2)
  rw [hsd]
  simp only [Pi.div_apply]
  field_simp
  linear_combination -h1

/-- `h` is convex on the positive numbers, with derivative `-1 / sinh`. -/
theorem convexOn_hh : ConvexOn ℝ (Ioi 0) hh ∧ ∀ d > 0, HasDerivAt hh (-(Real.sinh d)⁻¹) d := by
  refine ⟨MonotoneOn.convexOn_of_deriv (convex_Ioi 0) (fun x hx ↦
    (hasDerivAt_hh hx).continuousAt.continuousWithinAt) ?_ ?_, fun d hd ↦ hasDerivAt_hh hd⟩
  · rw [interior_Ioi]
    exact fun x hx ↦ (hasDerivAt_hh hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hasDerivAt_hh hx).deriv, (hasDerivAt_hh hy).deriv]
    refine neg_le_neg (inv_anti₀ (Real.sinh_pos_iff.2 hx) ?_)
    exact Real.sinh_le_sinh.2 hxy

/-- The truncated Green function in terms of `h`. -/
private theorem gR_eq (R d : ℝ) : gR R d = max 0 (hh d - hh R) := by
  rw [gR, hh, hh]; ring_nf

/-- The truncated Green function vanishes beyond the radius. -/
theorem gR_of_le {R d : ℝ} (hR : 0 < R) (h : R ≤ d) : gR R d = 0 := by
  rw [gR_eq]; exact max_eq_left (sub_nonpos.2 (hh_anti hR h))

/-- Inside the radius the truncated Green function is `h(d) - h(R)`. -/
private theorem gR_of_ge {R d : ℝ} (hd : 0 < d) (h : d ≤ R) : gR R d = hh d - hh R := by
  rw [gR_eq]; exact max_eq_right (sub_nonneg.2 (hh_anti hd h))

/-- The truncated Green function is nonnegative. -/
private theorem gR_nonneg (R d : ℝ) : 0 ≤ gR R d := le_max_left _ _

/-- The tangent line inequality for `h`, to the left of the point of tangency. -/
private theorem hh_tangent {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) / Real.sinh b ≤ hh a - hh b := by
  have hb : 0 < b := ha.trans hab
  have h := convexOn_hh.1.slope_le_of_hasDerivAt ha hb hab (hasDerivAt_hh hb)
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hab)] at h
  rw [div_eq_inv_mul]
  linarith

/-- Moving a point towards the centre increases the truncated Green function. -/
theorem le_gR_sub {R d η : ℝ} (hR : 0 < R) (hd : 1 / 2 < d) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    (1 + η / 2) * gR R d ≤ gR R (d - η) := by
  rcases le_or_gt R d with h | h
  · rw [gR_of_le hR h, mul_zero]; exact gR_nonneg _ _
  have hd0 : 0 < d := by linarith
  have hdη : 0 < d - η := by linarith
  rw [gR_of_ge hd0 h.le, gR_of_ge hdη (by linarith)]
  have h1 := hh_tangent hdη (sub_lt_self d hη)
  rw [sub_sub_cancel, div_eq_mul_inv] at h1
  have h2 := mul_le_mul_of_nonneg_left (hh_le_inv_sinh hd0) hη.le
  have h3 := mul_nonneg hη.le (hh_nonneg hR)
  have h4 := hh_nonneg hd0
  have h5 := mul_nonneg hη.le h4
  nlinarith

/-- The growth of `sinh` over a unit step, away from the origin. -/
private theorem sinh_add_le {d η : ℝ} (hd : 1 / 2 < d) (hη : η ≤ 1) :
    Real.sinh (d + η) ≤ 9 / 2 * Real.sinh d := by
  refine (Real.sinh_le_sinh.2 (show d + η ≤ d + 1 by linarith)).trans ?_
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hu : 0 < Real.exp d := Real.exp_pos d
  have hu2 : Real.exp 1 ≤ Real.exp d * Real.exp d := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  rw [Real.sinh_eq, Real.sinh_eq, Real.exp_add, neg_add, Real.exp_add, Real.exp_neg d,
    Real.exp_neg 1]
  have : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ (by positivity)
  have he0 : 0 < (Real.exp 1)⁻¹ := by positivity
  have hv : (Real.exp d)⁻¹ * Real.exp d = 1 := inv_mul_cancel₀ hu.ne'
  have hv0 : 0 < (Real.exp d)⁻¹ := by positivity
  have he1 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos (by linarith)
  have : 1 / 3 ≤ (Real.exp 1)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
  have key : (9 / 2 - (Real.exp 1)⁻¹) * (Real.exp d)⁻¹ ≤ (9 / 2 - Real.exp 1) * Real.exp d := by
    have : (9 / 2 - (Real.exp 1)⁻¹) ≤ (9 / 2 - Real.exp 1) * (Real.exp d * Real.exp d) := by
      have := mul_le_mul_of_nonneg_left hu2 (show (0 : ℝ) ≤ 9 / 2 - Real.exp 1 by linarith)
      nlinarith
    have := mul_le_mul_of_nonneg_right this hv0.le
    refine this.trans_eq ?_
    linear_combination (9 / 2 - Real.exp 1) * Real.exp d * hv
  nlinarith

/-- Moving a point away from the centre decreases the truncated Green function. -/
theorem gR_add_le {R d η : ℝ} (hR : 0 < R) (hd : 1 / 2 < d) (hη : 0 < η) (hη' : η ≤ 1) :
    gR R (d + η) ≤ (1 - η / 9) * gR R d := by
  rcases le_or_gt R (d + η) with h | h
  · rw [gR_of_le hR h]; exact mul_nonneg (by linarith) (gR_nonneg _ _)
  have hd0 : 0 < d := by linarith
  rw [gR_of_ge hd0 (by linarith), gR_of_ge (by linarith) h.le]
  have h1 := hh_tangent hd0 (lt_add_of_pos_right d hη)
  rw [add_sub_cancel_left] at h1
  have hs : 0 < Real.sinh d := Real.sinh_pos_iff.2 hd0
  have h2 : η * (2 / 9) * (Real.sinh d)⁻¹ ≤ η / Real.sinh (d + η) := by
    rw [div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    have := inv_anti₀ (Real.sinh_pos_iff.2 (add_pos hd0 hη)) (sinh_add_le hd hη')
    rwa [mul_inv, inv_div] at this
  have h3 := mul_le_mul_of_nonneg_left (hh_le_inv_sinh hd0) hη.le
  have h4 := mul_nonneg hη.le (hh_nonneg hR)
  have h5 := mul_nonneg hη.le (hh_nonneg hd0)
  have : 0 ≤ η * (Real.sinh d)⁻¹ := mul_nonneg hη.le (inv_nonneg.2 hs.le)
  nlinarith

/-- The disc distance from the origin. -/
theorem dd_zero_left (w : ℂ) : dd 0 w = 2 * Real.artanh ‖w‖ := by
  rw [dd, TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_zero_left]

/-- The pseudohyperbolic distance from the origin is the modulus. -/
theorem tanh_dd_zero_div_two {w : ℂ} (hw : ‖w‖ < 1) : Real.tanh (dd 0 w / 2) = ‖w‖ := by
  rw [dd_zero_left, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    Real.tanh_artanh ⟨by linarith [norm_nonneg w], hw⟩]

/-- The truncated Green function with pole at the origin. -/
theorem gR_dd_zero_of_norm_lt (R : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    gR R (dd 0 w) = max 0 (Real.log (tR R) - Real.log ‖w‖) := by
  rw [gR, tanh_dd_zero_div_two hw, tR]

/-- The truncated Green function with pole at the origin, in the variable `x = ‖w‖ ^ 2`. -/
private theorem gR_dd_zero {R : ℝ} {w : ℂ} (hw : ‖w‖ < 1) :
    gR R (dd 0 w) = max 0 (Real.log (tR R) - Real.log (‖w‖ ^ 2) / 2) := by
  rw [gR_dd_zero_of_norm_lt R hw, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

/-- The one variable integral behind the area of the truncated Green function. -/
private theorem integral_log_div_sq {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IntegrableOn (fun x ↦ (Real.log a - Real.log x) / (1 - x) ^ 2) (Ioc 0 a) ∧
      ∫ x in Ioc 0 a, (Real.log a - Real.log x) / (1 - x) ^ 2 = -Real.log (1 - a) := by
  set F : ℝ → ℝ := fun x ↦ (x * Real.log a - x * Real.log x) / (1 - x) - Real.log (1 - x)
    with hF
  have hne : ∀ x ∈ Icc 0 a, 1 - x ≠ 0 := fun x hx ↦ (sub_pos.2 (hx.2.trans_lt ha1)).ne'
  have hc : ContinuousOn F (Icc 0 a) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ 1 - x) (Icc 0 a) := by fun_prop
    exact (((continuousOn_id.mul continuousOn_const).sub
      Real.continuous_mul_log.continuousOn).div h1 hne).sub (h1.log hne)
  have hd : ∀ x ∈ Ioo 0 a, HasDerivAt F ((Real.log a - Real.log x) / (1 - x) ^ 2) x := by
    intro x hx
    have h1 : 1 - x ≠ 0 := hne x (Ioo_subset_Icc_self hx)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
    have h3 := (((hasDerivAt_id x).mul_const (Real.log a)).sub
      (Real.hasDerivAt_mul_log hx.1.ne')).div h2 h1
    refine (h3.sub (h2.log h1)).congr_deriv ?_
    simp only [Pi.sub_apply, id]
    field_simp
    ring
  have hpos : ∀ x ∈ Ioo 0 a, 0 ≤ (Real.log a - Real.log x) / (1 - x) ^ 2 := fun x hx ↦
    div_nonneg (sub_nonneg.2 (Real.log_le_log hx.1 hx.2.le)) (sq_nonneg _)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hpos
  refine ⟨hi, ?_⟩
  rw [← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2 hi)]
  have : 1 - a ≠ 0 := hne a (right_mem_Icc.2 ha.le)
  simp [hF]

/-- The area of the truncated Green function with pole at the origin. -/
private theorem integral_gR_zero {R : ℝ} (hR : 0 < R) :
    ∫ w, gR R (dd 0 w) ∂hyperbolicArea = Real.pi * Real.log (Real.cosh (R / 2)) := by
  have ht0 : 0 < tR R := tanh_pos_of_pos (by positivity)
  have ht1 : tR R < 1 := Real.tanh_lt_one _
  set a := tR R ^ 2 with ha
  have ha0 : 0 < a := pow_pos ht0 2
  have ha1 : a < 1 := pow_lt_one₀ ht0.le ht1 two_ne_zero
  set F : ℝ → ℝ := (Iio 1).indicator fun x ↦
    (1 - x)⁻¹ ^ 2 * max 0 (Real.log (tR R) - Real.log x / 2) with hF
  have e1 : ∫ w, gR R (dd 0 w) ∂hyperbolicArea = ∫ w : ℂ, F (‖w - 0‖ ^ 2) := by
    rw [integral_hyperbolicArea, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hiff : ‖w‖ ^ 2 ∈ Iio (1 : ℝ) ↔ w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_Iio, sq_lt_one_iff₀ (norm_nonneg _)]
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · simp only [sub_zero, hF, indicator_of_mem hw, indicator_of_mem (hiff.2 hw), smul_eq_mul,
        gR_dd_zero (mem_ball_zero_iff.1 hw)]
    · simp only [sub_zero, hF, indicator_of_notMem hw, indicator_of_notMem (mt hiff.1 hw)]
  have hlog : Real.log a = 2 * Real.log (tR R) := by rw [ha, Real.log_pow]; push_cast; ring
  have e2 : EqOn F ((Ioc 0 a).indicator fun x ↦
      (Real.log a - Real.log x) / (1 - x) ^ 2 / 2) (Ioi 0) := by
    intro x (hx : 0 < x)
    by_cases h : x ≤ a
    · have hle := Real.log_le_log hx h
      rw [indicator_of_mem (show x ∈ Ioc 0 a from ⟨hx, h⟩), hF,
        indicator_of_mem (show x ∈ Iio (1 : ℝ) from h.trans_lt ha1),
        max_eq_right (by linarith), hlog, inv_pow]
      ring
    · rw [indicator_of_notMem (show x ∉ Ioc 0 a from fun h' ↦ h h'.2), hF]
      refine indicator_apply_eq_zero.2 fun _ ↦ ?_
      have := Real.log_le_log ha0 (not_le.1 h).le
      rw [max_eq_left (by linarith), mul_zero]
  have hc : 1 - a = (Real.cosh (R / 2) ^ 2)⁻¹ := by
    have h1 := Real.cosh_sq_sub_sinh_sq (R / 2)
    have h2 := (Real.cosh_pos (R / 2)).ne'
    rw [ha, tR, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination h1
  rw [e1, integral_comp_norm_sub_sq, setIntegral_congr_fun measurableSet_Ioi e2,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
    integral_div, (integral_log_div_sq ha0 ha1).2, hc, Real.log_inv, Real.log_pow, smul_eq_mul]
  push_cast
  ring

/-- Invariance: the distance from `z` of the image under the involution of `z`. -/
private theorem dd_discInvolution {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    dd z (discInvolution z w) = dd 0 w := by
  have h := pseudoHyperbolicExpr_discInvolution (a := z) (z := z) (w := discInvolution z w) hz hz
    (mem_ball_zero_iff.1 (mapsTo_discInvolution hz (mem_ball_zero_iff.2 hw)))
  rw [discInvolution_self, discInvolution_discInvolution hz hw.le] at h
  rw [dd, dd, TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def, h]

/-- The integral for `areaDisc` is four times the integral for the hyperbolic area. -/
private theorem integral_areaDisc (f : ℂ → ℝ) :
    ∫ w, f w ∂areaDisc = 4 * ∫ w, f w ∂hyperbolicArea := by
  rw [areaDisc, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  norm_num

/-- The integral of the truncated Green function for the area of curvature `-1`. -/
theorem integral_gR {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ 𝔻) :
    ∫ w, gR R (dd z w) ∂areaDisc = 4 * Real.pi * Real.log (Real.cosh (R / 2)) := by
  have hz1 := mem_ball_zero_iff.1 hz
  rw [integral_areaDisc, ← integral_hyperbolicArea_comp_discInvolution hz1, mul_assoc,
    ← integral_gR_zero hR]
  congr 1
  refine integral_congr_ae (ae_mem_ball_hyperbolicArea.mono fun w hw ↦ ?_)
  simp only [dd_discInvolution hz1 (mem_ball_zero_iff.1 hw)]

/-- The disc distance from a point is a measurable function. -/
theorem measurable_dd (z : ℂ) : Measurable fun w ↦ dd z w := by
  have h : Measurable Real.artanh := by
    unfold Real.artanh
    fun_prop
  unfold dd
  simp only [TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
  exact (h.comp (by fun_prop)).const_mul 2

/-- The truncated Green function with a given pole is measurable. -/
theorem measurable_gR (R : ℝ) (z : ℂ) : Measurable fun w ↦ gR R (dd z w) := by
  have h : Measurable fun d ↦ gR R d := by
    unfold gR
    simp only [Real.tanh_eq_sinh_div_cosh]
    fun_prop
  exact h.comp (measurable_dd z)

/-- The cut kernel is measurable. -/
private theorem measurable_kap (R : ℝ) (z : ℂ) : Measurable fun w ↦ kap R z w :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_dd z)) (measurable_gR R z)
    measurable_const

/-- The cut kernel is nonnegative. -/
theorem kap_nonneg (R : ℝ) (z w : ℂ) : 0 ≤ kap R z w := by
  unfold kap; split_ifs
  exacts [gR_nonneg _ _, le_rfl]

/-- The cut kernel is at most the truncated Green function. -/
theorem kap_le_gR (R : ℝ) (z w : ℂ) : kap R z w ≤ gR R (dd z w) := by
  unfold kap; split_ifs
  exacts [le_rfl, gR_nonneg _ _]

/-- The truncated Green function is integrable. -/
theorem integrable_gR {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ 𝔻) :
    Integrable (fun w ↦ gR R (dd z w)) areaDisc := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gR hR hz]
  have : 0 < Real.log (Real.cosh (R / 2)) :=
    Real.log_pos (Real.one_lt_cosh.2 (by positivity))
  positivity

/-- The cut kernel is integrable. -/
private theorem integrable_kap {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ 𝔻) :
    Integrable (fun w ↦ kap R z w) areaDisc :=
  (integrable_gR hR hz).mono' (measurable_kap R z).aestronglyMeasurable
    (.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (kap_nonneg _ _ _)]; exact kap_le_gR _ _ _)

/-- The area for `areaDisc` of a disc of radius `r` around a point of the disc. -/
private theorem areaDisc_setOf_dd_lt {z : ℂ} (hz : z ∈ 𝔻) {r : ℝ} (hr : 0 ≤ r) :
    areaDisc {w ∈ 𝔻 | dd z w < r} =
      ENNReal.ofReal (4 * Real.pi * Real.sinh (r / 2) ^ 2) := by
  have h : {w ∈ 𝔻 | dd z w < r} =
      {w ∈ ball (0 : ℂ) 1 | TauCeti.hyperbolicDist w z < r / 2} := by
    ext w
    refine and_congr_right fun _ ↦ ?_
    rw [dd, TauCeti.hyperbolicDist_comm]
    constructor <;> intro h <;> linarith
  rw [h, areaDisc, smul_apply, ENNReal.smul_def, smul_eq_mul,
    hyperbolicArea_setOf_hyperbolicDist_lt (mem_ball_zero_iff.1 hz) (by positivity), mul_assoc,
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num)]
  norm_num

/-- `areaDisc` is carried by the disc. -/
theorem ae_mem_areaDisc : ∀ᵐ w ∂areaDisc, w ∈ 𝔻 :=
  Measure.ae_smul_measure ae_mem_ball_hyperbolicArea _

/-- The part of the truncated Green function which is cut off in `kap` has integral at most 2. -/
private theorem lintegral_gR_sub_kap_le {R : ℝ} {z : ℂ} (hz : z ∈ 𝔻) (hR : 0 < R) :
    ∫⁻ w, ENNReal.ofReal (gR R (dd z w) - kap R z w) ∂areaDisc ≤ 2 := by
  set s : ℝ := 101 / 200 with hs
  have hs0 : 0 < s := by norm_num [hs]
  set D := {w ∈ 𝔻 | dd z w < s}
  have hDm : MeasurableSet D :=
    measurableSet_ball.inter (measurableSet_lt (measurable_dd z) measurable_const)
  have hpt : ∀ w, gR R (dd z w) - kap R z w ≤
      gR s (dd z w) + D.indicator (fun _ ↦ hh s) w ∨ w ∉ 𝔻 := by
    intro w
    by_cases hw : w ∈ 𝔻
    swap
    · exact Or.inr hw
    left
    have hnn : 0 ≤ D.indicator (fun _ ↦ hh s) w :=
      indicator_nonneg (fun _ _ ↦ hh_nonneg hs0) w
    unfold kap
    split_ifs with h
    · rw [sub_self]; exact add_nonneg (gR_nonneg _ _) hnn
    have h' : dd z w < s := (not_lt.1 h).trans_lt (by norm_num [hs])
    rw [sub_zero, indicator_of_mem (show w ∈ D from ⟨hw, h'⟩)]
    have hd0 : 0 ≤ dd z w := mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _)
    rcases hd0.eq_or_lt with h0 | h0
    · have : gR R 0 = 0 := by
        rw [gR, zero_div, Real.tanh_zero, Real.log_zero, sub_zero]
        exact max_eq_left (Real.log_nonpos (tanh_pos_of_pos (by positivity)).le
          (Real.tanh_lt_one _).le)
      rw [← h0, this]
      exact add_nonneg (gR_nonneg _ _) (hh_nonneg hs0)
    rw [gR_of_ge h0 h'.le, sub_add_cancel, gR_eq]
    exact max_le (hh_nonneg h0) (sub_le_self _ (hh_nonneg hR))
  have hint : Integrable (D.indicator fun _ : ℂ ↦ hh s) areaDisc := by
    refine (integrable_indicator_iff hDm).2 (integrableOn_const ?_)
    rw [areaDisc_setOf_dd_lt hz hs0.le]
    exact ENNReal.ofReal_ne_top
  have hsum : Integrable (fun w ↦ gR s (dd z w) + D.indicator (fun _ ↦ hh s) w) areaDisc :=
    (integrable_gR hs0 hz).add hint
  refine (lintegral_mono_ae (ae_mem_areaDisc.mono fun w hw ↦
    ENNReal.ofReal_le_ofReal ((hpt w).resolve_right (not_not.2 hw)))).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hsum (.of_forall fun w ↦
      add_nonneg (gR_nonneg _ _) (indicator_nonneg (fun _ _ ↦ hh_nonneg hs0) w)),
    ← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 < Real.sinh (s / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hsD : areaDisc.real D = 4 * Real.pi * Real.sinh (s / 2) ^ 2 := by
    rw [Measure.real, areaDisc_setOf_dd_lt hz hs0.le, ENNReal.toReal_ofReal (by positivity)]
  rw [integral_add (integrable_gR hs0 hz) hint, integral_gR hs0 hz, integral_indicator_const _ hDm,
    smul_eq_mul, hsD]
  have h1 : Real.log (Real.cosh (s / 2)) ≤ (s / 2) ^ 2 / 2 := by
    refine (Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq _)).trans_eq ?_
    rw [Real.log_exp]
  have h2 : 4 * Real.pi * Real.sinh (s / 2) ^ 2 * hh s ≤ 2 * Real.pi * (s / 2) := by
    refine (mul_le_mul_of_nonneg_left (hh_le_inv_sinh hs0) (by positivity)).trans ?_
    have hsd : Real.sinh s = 2 * Real.sinh (s / 2) * Real.cosh (s / 2) := by
      rw [← Real.sinh_two_mul]; ring_nf
    have e : 4 * Real.pi * Real.sinh (s / 2) ^ 2 * (Real.sinh s)⁻¹ =
        2 * Real.pi * Real.tanh (s / 2) := by
      have := Real.cosh_pos (s / 2)
      rw [hsd, Real.tanh_eq_sinh_div_cosh]
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.tanh_le_self (by positivity)) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * Real.pi by positivity)
  have h4 := Real.pi_lt_d4
  have h5 := Real.pi_pos
  rw [hs] at h2 h3 ⊢
  nlinarith

/-- Cutting off the disc of radius `1/2` changes the integral by at most `2`. -/
theorem integral_kap_bounds {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ 𝔻) :
    4 * Real.pi * Real.log (Real.cosh (R / 2)) - 2 ≤ ∫ w, kap R z w ∂areaDisc ∧
      ∫ w, kap R z w ∂areaDisc ≤ 4 * Real.pi * Real.log (Real.cosh (R / 2)) := by
  rw [← integral_gR hR hz]
  refine ⟨?_, integral_mono (integrable_kap hR hz) (integrable_gR hR hz) (kap_le_gR R z)⟩
  have hi : Integrable (fun w ↦ gR R (dd z w) - kap R z w) areaDisc :=
    (integrable_gR hR hz).sub (integrable_kap hR hz)
  have h : ∫ w, (gR R (dd z w) - kap R z w) ∂areaDisc ≤ 2 := by
    have h0 : 0 ≤ᵐ[areaDisc] fun w ↦ gR R (dd z w) - kap R z w :=
      .of_forall fun w ↦ sub_nonneg.2 (kap_le_gR R z w)
    have := lintegral_gR_sub_kap_le hz hR
    rwa [← ofReal_integral_eq_lintegral_ofReal hi h0, ← ENNReal.ofReal_ofNat 2,
      ENNReal.ofReal_le_ofReal_iff two_pos.le] at this
  rw [integral_sub (integrable_gR hR hz) (integrable_kap hR hz)] at h
  linarith

/-- `log cosh` increases at most as fast as its argument. -/
theorem log_cosh_add_le (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Real.log (Real.cosh (x + y)) ≤ Real.log (Real.cosh x) + y := by
  have h : Real.cosh (x + y) ≤ Real.cosh x * Real.exp y := by
    rw [Real.cosh_add, ← Real.cosh_add_sinh y, mul_add]
    have h1 : Real.sinh x ≤ Real.cosh x := (Real.sinh_lt_cosh x).le
    have h2 := Real.sinh_nonneg_iff.2 hy
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 h2)
  refine (Real.log_le_log (Real.cosh_pos _) h).trans_eq ?_
  rw [Real.log_mul (Real.cosh_pos _).ne' (Real.exp_ne_zero _), Real.log_exp]

/-- Comparison of integrals over the disc for a measure with density at most `C`. -/
private theorem setLIntegral_le_smul {C : ℝ≥0} {μ : Measure ℂ} (h : μ ≤ C • areaDisc)
    (f : ℂ → ℝ≥0∞) : ∫⁻ w in 𝔻, f w ∂μ ≤ C * ∫⁻ w, f w ∂areaDisc := by
  refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono' h le_rfl).trans_eq ?_)
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

/-- Upper bounds for the mass of the kernel, for any measure bounded by the area. -/
theorem discMass_upper_bounds {C : ℝ≥0} {μ : Measure ℂ} (h : μ ≤ C • areaDisc) {R : ℝ} (hR : 1 ≤ R)
    {z : ℂ} (hz : z ∈ 𝔻) :
    discMass R μ z ≤ ENNReal.ofReal (C * R) ∧
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd z w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) ≤
        discMass R μ z + ENNReal.ofReal (C / Real.pi) ∧
      discMass (R + 1) μ z ≤ discMass R μ z + ENNReal.ofReal (2 * C) := by
  have hR0 : 0 < R := by linarith
  have := Real.pi_pos
  have h2π : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_coe_nnreal).symm
  have hkm : Measurable fun w ↦ ENNReal.ofReal (kap R z w) :=
    (measurable_kap R z).ennreal_ofReal
  refine ⟨?_, ?_, ?_⟩
  · refine ENNReal.div_le_of_le_mul ((setLIntegral_le_smul h _).trans ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kap hR0 hz)
      (.of_forall (kap_nonneg R z)), hC, ← ENNReal.ofReal_mul C.coe_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg C.coe_nonneg hR0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.log (Real.cosh (R / 2)) ≤ R / 2 := by
      have := log_cosh_add_le 0 (show 0 ≤ R / 2 by positivity)
      simpa using this
    have h2 := (integral_kap_bounds hR0 hz).2
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * Real.pi by positivity)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) C.coe_nonneg).trans_eq (by ring)
  · have hsplit : ∀ w, ENNReal.ofReal (gR R (dd z w)) =
        ENNReal.ofReal (kap R z w) + ENNReal.ofReal (gR R (dd z w) - kap R z w) := fun w ↦ by
      rw [← ENNReal.ofReal_add (kap_nonneg _ _ _) (sub_nonneg.2 (kap_le_gR _ _ _)),
        add_sub_cancel]
    have he : ENNReal.ofReal (C / Real.pi) =
        C * 2 / ENNReal.ofReal (2 * Real.pi) := by
      rw [hC, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul C.coe_nonneg,
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp
    rw [he, discMass, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    simp_rw [hsplit]
    rw [lintegral_add_left hkm]
    refine add_le_add le_rfl ((setLIntegral_le_smul h _).trans ?_)
    exact mul_le_mul_right (lintegral_gR_sub_kap_le hz hR0) _
  · have hR1 : 0 < R + 1 := by linarith
    have hmono : ∀ w, kap R z w ≤ kap (R + 1) z w := by
      intro w
      unfold kap
      split_ifs with hd
      swap
      · rfl
      rw [gR_eq, gR_eq]
      exact max_le_max le_rfl (sub_le_sub le_rfl (hh_anti hR0 (by linarith)))
    have hdiff : ∀ w, kap (R + 1) z w - kap R z w ≤
        gR (R + 1) (dd z w) - gR R (dd z w) := by
      intro w
      have hle : gR R (dd z w) ≤ gR (R + 1) (dd z w) := by
        rw [gR_eq, gR_eq]
        exact max_le_max le_rfl (sub_le_sub le_rfl (hh_anti hR0 (by linarith)))
      unfold kap
      split_ifs
      · rfl
      · simpa using hle
    have hsplit : ∀ w, ENNReal.ofReal (kap (R + 1) z w) =
        ENNReal.ofReal (kap R z w) + ENNReal.ofReal (kap (R + 1) z w - kap R z w) := fun w ↦ by
      rw [← ENNReal.ofReal_add (kap_nonneg _ _ _) (sub_nonneg.2 (hmono w)), add_sub_cancel]
    have hA : ∫⁻ w, ENNReal.ofReal (kap (R + 1) z w - kap R z w) ∂areaDisc ≤
        ENNReal.ofReal (2 * Real.pi) := by
      have hi : Integrable (fun w ↦ gR (R + 1) (dd z w) - gR R (dd z w)) areaDisc :=
        (integrable_gR hR1 hz).sub (integrable_gR hR0 hz)
      refine (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hdiff w)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun w ↦
        (sub_nonneg.2 (hmono w)).trans (hdiff w)),
        integral_sub (integrable_gR hR1 hz) (integrable_gR hR0 hz), integral_gR hR1 hz, integral_gR
          hR0 hz]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := log_cosh_add_le (R / 2) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← add_div] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * Real.pi by positivity)
      linarith
    have he : (C : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) / ENNReal.ofReal (2 * Real.pi) = C :=
      ENNReal.mul_div_cancel_right h2π ENNReal.ofReal_ne_top
    have h2C : (C : ℝ≥0∞) ≤ ENNReal.ofReal (2 * C) := by
      rw [hC]; exact ENNReal.ofReal_le_ofReal (by linarith [C.coe_nonneg])
    refine le_trans ?_ (add_le_add le_rfl h2C)
    conv_rhs => rw [← he]
    rw [discMass, discMass, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    simp_rw [hsplit]
    rw [lintegral_add_left hkm]
    exact add_le_add le_rfl ((setLIntegral_le_smul h _).trans (mul_le_mul_right hA _))

/-- Lower bound for the mass of the kernel; `μ` is bounded below only on the disc `D(z, R)`. -/
theorem le_discMass {c : ℝ≥0} {μ : Measure ℂ} {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : z ∈ 𝔻)
    (h : c • areaDisc.restrict {w | dd z w < R} ≤ μ) :
    ENNReal.ofReal (c * (R - 2)) ≤ discMass R μ z := by
  have hR0 : 0 < R := by linarith
  have := Real.pi_pos
  have h2π : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (ENNReal.le_div_iff_mul_le (Or.inl h2π) (Or.inl ENNReal.ofReal_ne_top)).2 ?_
  set s := {w | dd z w < R}
  have hsm : MeasurableSet s := measurableSet_lt (measurable_dd z) measurable_const
  have h0 : ∀ w, w ∉ s → ENNReal.ofReal (kap R z w) = 0 := by
    intro w hw
    refine ENNReal.ofReal_of_nonpos ((kap_le_gR R z w).trans_eq ?_)
    exact gR_of_le hR0 (not_lt.1 hw)
  have h1 : (c : ℝ≥0∞) * ∫⁻ w, ENNReal.ofReal (kap R z w) ∂areaDisc ≤
      ∫⁻ w in 𝔻, ENNReal.ofReal (kap R z w) ∂μ := by
    refine le_trans (le_of_eq ?_) (lintegral_mono' (Measure.restrict_mono subset_rfl h) le_rfl)
    rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      Measure.restrict_restrict measurableSet_ball, inter_comm,
      ← Measure.restrict_restrict hsm, Measure.restrict_eq_self_of_ae_mem ae_mem_areaDisc,
      setLIntegral_eq_of_support_subset]
    exact Function.support_subset_iff'.2 h0
  refine le_trans ?_ h1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kap hR0 hz)
    (.of_forall (kap_nonneg R z)), ← ENNReal.ofReal_coe_nnreal (p := c),
    ← ENNReal.ofReal_mul c.coe_nonneg, ← ENNReal.ofReal_mul' (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := (integral_kap_bounds hR0 hz).1
  have h3 : R / 2 - Real.log 2 ≤ Real.log (Real.cosh (R / 2)) := by
    have : Real.exp (R / 2) / 2 ≤ Real.cosh (R / 2) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(R / 2))]
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_div (Real.exp_ne_zero _) two_ne_zero, Real.log_exp] at this
  have h4 : (R - 2) * (2 * Real.pi) ≤ ∫ w, kap R z w ∂areaDisc := by
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * Real.pi by positivity)
    have h6 := Real.log_two_lt_d9
    have h7 := Real.pi_gt_three
    have h8 := mul_le_mul_of_nonneg_left h6.le (show 0 ≤ 4 * Real.pi by positivity)
    nlinarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 c.coe_nonneg

/-- The bounds for the mass of the kernel for a weight with `c ≤ Δφ ≤ C`. -/
theorem discMass_bounds {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {R : ℝ}
    (hR : 1 ≤ R) {z : ℂ} (hz : z ∈ 𝔻) :
    ENNReal.ofReal (c * (R - 2)) ≤ discMass R μ z ∧ discMass R μ z ≤ ENNReal.ofReal (C * R) ∧
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd z w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) ≤
        discMass R μ z + ENNReal.ofReal (C / Real.pi) ∧
      discMass (R + 1) μ z ≤ discMass R μ z + ENNReal.ofReal (2 * C) := by
  refine ⟨le_discMass hR hz (le_trans (Measure.le_iff'.2 fun s ↦ ?_) h.lower),
    discMass_upper_bounds h.upper hR hz⟩
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self

/-- A separated sequence has at most `pack δ R` points in a disc of radius `R`. -/
theorem ncard_le_pack {δ R : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (hR : 0 < R) (hΛ : Sep δ Λ) {z : ℂ}
    (hz : z ∈ 𝔻) :
    (Λ ∩ {w | dd z w < R}).Finite ∧ ((Λ ∩ {w | dd z w < R}).ncard : ℝ) ≤ pack δ R := by
  set Γ := Λ ∩ {w | dd z w < R}
  have hΓ𝔻 : Γ ⊆ 𝔻 := inter_subset_left.trans hΛ.1
  set B : ℂ → Set ℂ := fun a ↦ dBall TauCeti.hyperbolicDist a (δ / 2 / 2) ∩ 𝔻 with hB
  set T : Set ℂ := {w ∈ ball (0 : ℂ) 1 | TauCeti.hyperbolicDist w z < (R + δ / 2) / 2} with hT
  have hdisj : Γ.PairwiseDisjoint B := by
    refine pairwiseDisjoint_dBall (fun a _ b _ ↦ TauCeti.hyperbolicDist_comm a b)
      (fun a ha b hb c hc ↦ TauCeti.hyperbolicDist_triangle ha hc hb) hΓ𝔻 fun a ha b hb hab ↦ ?_
    have := hΛ.2 a ha.1 b hb.1 hab
    rw [dd] at this
    linarith
  have hBm : ∀ a, MeasurableSet (B a) := fun a ↦ by
    refine MeasurableSet.inter ?_ measurableSet_ball
    have h : Measurable fun w ↦ TauCeti.hyperbolicDist a w := by
      have := (measurable_dd a).div_const 2
      simpa [dd] using this
    exact measurableSet_lt h measurable_const
  have hBT : ∀ a ∈ Γ, B a ⊆ T := by
    rintro a ha w ⟨hw, hw1⟩
    refine ⟨hw1, ?_⟩
    have h1 := TauCeti.hyperbolicDist_triangle hw1 hz (hΓ𝔻 ha)
    rw [mem_dBall, TauCeti.hyperbolicDist_comm] at hw
    have h2 : dd z a < R := ha.2
    rw [dd, TauCeti.hyperbolicDist_comm] at h2
    linarith
  have hBa : ∀ a ∈ Γ, ENNReal.ofReal (Real.pi * Real.sinh (δ / 4) ^ 2) ≤
      hyperbolicArea (B a) := by
    intro a ha
    have e : δ / 2 / 2 = δ / 4 := by ring
    rw [hB]
    simp only [e]
    rw [dBall_hyperbolicDist_inter_ball, hyperbolicArea_setOf_hyperbolicDist_lt
      (mem_ball_zero_iff.1 (hΓ𝔻 ha)) (by positivity)]
  have h := encard_mul_le_measure hyperbolicArea hdisj (fun a _ ↦ hBm a) hBT hBa
  rw [hT, hyperbolicArea_setOf_hyperbolicDist_lt (mem_ball_zero_iff.1 hz)
    (by positivity)] at h
  have hsinh : 0 < Real.sinh (δ / 4) := Real.sinh_pos_iff.2 (by positivity)
  have hfin : Γ.Finite := by
    refine encard_ne_top_iff.1 fun htop ↦ ?_
    rw [htop, ENat.toENNReal_top, ENNReal.top_mul
      (ENNReal.ofReal_pos.2 (by positivity)).ne'] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [pack, le_div_iff₀ (by positivity)]
  have hπ := Real.pi_pos
  refine le_of_mul_le_mul_left ?_ hπ
  linarith

/-- A separated set is finite in the compact subsets of the disc. -/
theorem Sep.locFin {δ : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (hΛ : Sep δ Λ) : LocFin Λ := by
  refine ⟨hΛ.1, fun K hK hKc ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
  have hx1 := mem_ball_zero_iff.1 (hK hx)
  set R := 2 * Real.artanh ‖x‖ + 1 with hR
  have hR0 : 0 < R := by
    have := Real.artanh_nonneg (norm_nonneg x)
    linarith
  refine (ncard_le_pack hδ hR0 hΛ (z := 0) (by simp)).1.subset
    (inter_subset_inter_right _ fun w hw ↦ ?_)
  have h : Real.artanh ‖w‖ ≤ Real.artanh ‖x‖ :=
    Real.artanh_le_artanh (by linarith [norm_nonneg w]) hx1 (hmax hw)
  change dd 0 w < R
  rw [dd_zero_left]
  linarith [hR]

end FRS.Disc
