/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic

/-!
# Area of the lens `D ∩ D(2a, 1)`

Helpers for the optional area bounds of the finite-area example (blueprint `M12_Examples.md`,
§3.8): rectangles in `ℂ`, reduction to `a ≥ 0` by a rotation, and two-sided bounds for real `a`.
-/

@[expose] public section

open Metric Set MeasureTheory

namespace COC

/-- Volume of a coordinate rectangle in `ℂ`. -/
theorem volume_re_im_rect (p q r s : ℝ) :
    volume {z : ℂ | z.re ∈ Ioo p q ∧ z.im ∈ Ioo r s} =
      ENNReal.ofReal (q - p) * ENNReal.ofReal (s - r) := by
  have h : {z : ℂ | z.re ∈ Ioo p q ∧ z.im ∈ Ioo r s} =
      Complex.measurableEquivRealProd ⁻¹' (Ioo p q ×ˢ Ioo r s) := by
    ext z; simp
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

/-- Rotations preserve the Lebesgue measure on `ℂ`. -/
theorem measurePreserving_mul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ c * z) volume volume := by
  have h := (rotation (⟨c, mem_sphere_zero_iff_norm.2 hc⟩ : Circle)).measurePreserving
  have e : ⇑(rotation (⟨c, mem_sphere_zero_iff_norm.2 hc⟩ : Circle)) = fun z : ℂ ↦ c * z := by
    ext z; exact rotation_apply _ _
  rw [e] at h
  exact h

/-- The lens `D ∩ D(2a, 1)` has the same area as the lens `D ∩ D(2|a|, 1)`. -/
theorem volume_lens_eq (a : ℂ) :
    volume (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) =
      volume (ball (0 : ℂ) 1 ∩ ball (2 * (‖a‖ : ℂ)) 1) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  set c : ℂ := (starRingEnd ℂ a) / (‖a‖ : ℂ) with hc
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_conj]; simp [hn]
  have hca : c * a = ‖a‖ := by
    have hn' : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
    rw [hc, div_mul_eq_mul_div, Complex.conj_mul']
    field_simp
  have hpre : ball (0 : ℂ) 1 ∩ ball (2 * a) 1 =
      (fun z : ℂ ↦ c * z) ⁻¹' (ball (0 : ℂ) 1 ∩ ball (2 * (‖a‖ : ℂ)) 1) := by
    ext z
    simp only [mem_inter_iff, mem_ball, dist_eq_norm, sub_zero, mem_preimage]
    have : c * z - 2 * (‖a‖ : ℂ) = c * (z - 2 * a) := by rw [← hca]; ring
    rw [this, norm_mul, norm_mul, hc1, one_mul, one_mul]
  rw [hpre, (measurePreserving_mul_of_norm_eq_one hc1).measure_preimage
    (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet]

theorem sq_re_add_sq_im_lt {z : ℂ} (h : ‖z‖ < 1) : z.re ^ 2 + z.im ^ 2 < 1 := by
  have h0 := norm_nonneg z
  have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith

theorem norm_lt_one_of_sq {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 < 1) : ‖z‖ < 1 := by
  have h0 := norm_nonneg z
  have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  by_contra hc
  push Not at hc
  nlinarith

/-- The real lens is contained in a rectangle of area `8 ε^{3/2}`. -/
theorem lens_real_subset {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ball (0 : ℂ) 1 ∩ ball (2 * (t : ℂ)) 1 ⊆ {z : ℂ | z.re ∈ Ioo (2 * t - 1) 1 ∧
      z.im ∈ Ioo (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))} := by
  rintro z ⟨h1, h2⟩
  rw [mem_ball_zero_iff] at h1
  rw [mem_ball_iff_norm] at h2
  have e1 := sq_re_add_sq_im_lt h1
  have e2 := sq_re_add_sq_im_lt h2
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im] at e2
  have hre1 : z.re < 1 := by nlinarith [sq_nonneg z.im]
  have hre2 : 2 * t - 1 < z.re := by nlinarith [sq_nonneg z.im]
  have hsq : z.im ^ 2 < (2 * Real.sqrt (1 - t)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have := abs_lt_of_sq_lt_sq hsq (by positivity)
  exact ⟨⟨hre2, hre1⟩, abs_lt.1 this⟩

/-- The real lens contains a rectangle of area `√3 ε^{3/2}`. -/
theorem rect_subset_lens_real {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    {z : ℂ | z.re ∈ Ioo (1 - 3 * (1 - t) / 2) (1 - (1 - t) / 2) ∧
      z.im ∈ Ioo (-(Real.sqrt (3 * (1 - t)) / 2)) (Real.sqrt (3 * (1 - t)) / 2)} ⊆
      ball (0 : ℂ) 1 ∩ ball (2 * (t : ℂ)) 1 := by
  rintro z ⟨⟨hr1, hr2⟩, hi1, hi2⟩
  have hsq : z.im ^ 2 < 3 * (1 - t) / 4 := by
    have h := abs_lt.2 ⟨hi1, hi2⟩
    have := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
    rw [div_pow, Real.sq_sqrt (by linarith)] at this
    linarith
  refine ⟨mem_ball_zero_iff.2 (norm_lt_one_of_sq ?_), ?_⟩
  · nlinarith
  · rw [mem_ball_iff_norm]
    refine norm_lt_one_of_sq ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]
  norm_num

/-- Upper bound for the area of the lens. -/
theorem volume_real_lens_le {a : ℂ} (ha : ‖a‖ < 1) :
    volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) ≤ 8 * (1 - ‖a‖) ^ (3 / 2 : ℝ) := by
  have hε : 0 ≤ 1 - ‖a‖ := by linarith
  rw [Measure.real, volume_lens_eq]
  have hmono := measure_mono (μ := volume) (lens_real_subset (norm_nonneg a) ha)
  rw [volume_re_im_rect] at hmono
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    hmono
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (1 - ‖a‖)])] at h
  refine h.trans (le_of_eq ?_)
  rw [rpow_three_halves hε]
  ring

/-- Lower bound for the area of the lens. -/
theorem le_volume_real_lens {a : ℂ} (ha : ‖a‖ < 1) :
    Real.sqrt 3 * (1 - ‖a‖) ^ (3 / 2 : ℝ) ≤ volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) := by
  have hε : 0 ≤ 1 - ‖a‖ := by linarith
  rw [Measure.real, volume_lens_eq]
  have hmono := measure_mono (μ := volume) (rect_subset_lens_real (norm_nonneg a) ha)
  rw [volume_re_im_rect] at hmono
  have hfin : volume (ball (0 : ℂ) 1 ∩ ball (2 * (‖a‖ : ℂ)) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : ℂ)) (r := 1)).ne
      (measure_mono inter_subset_left)
  have h := ENNReal.toReal_mono hfin hmono
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (3 * (1 - ‖a‖))])] at h
  refine le_trans (le_of_eq ?_) h
  rw [rpow_three_halves hε, Real.sqrt_mul (by norm_num)]
  ring

end COC
