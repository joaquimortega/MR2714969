/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Defs

/-!
# Chapter 1 of the thesis, §7: the class `AB_p` is strictly larger than `B_p`

For `1 < p` the function `f = exp ((1 - z) ^ (-2 / p))` belongs to `AB_p = BrOC.MemW` but not to
`B_p = BrOC.MemB`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace Tesi.Chapter1

open BrOC

private theorem one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ disc) : 1 - z ∈ slitPlane := by
  have hz1 : ‖z‖ < 1 := by simpa [disc] using hz
  refine Or.inl ?_
  rw [sub_re, one_re]
  linarith [re_le_norm z]

/-- The function `exp ((1 - z) ^ (-a))`. -/
private def strictExample (a : ℝ) (z : ℂ) : ℂ := Complex.exp ((1 - z) ^ ((-a : ℝ) : ℂ))

private theorem differentiableOn_strictExample (a : ℝ) :
    DifferentiableOn ℂ (strictExample a) disc := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have h : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) ^ ((-a : ℝ) : ℂ)) z :=
    DifferentiableAt.cpow (by fun_prop) (by fun_prop) (one_sub_mem_slitPlane hz)
  exact h.cexp

private theorem posLog_norm_strictExample (a : ℝ) (z : ℂ) :
    Real.posLog ‖strictExample a z‖ = max 0 ((1 - z) ^ ((-a : ℝ) : ℂ)).re := by
  rw [strictExample, Real.posLog_apply, Complex.norm_exp, Real.log_exp]

/-- On the circle of radius `r`, the distance to `1` is at least `sin (t / 2)`. -/
private theorem sin_half_le_norm {r t : ℝ} (hr : 0 ≤ r) :
    Real.sin (t / 2) ≤ ‖1 - (r : ℂ) * exp (t * I)‖ := by
  refine (le_abs_self _).trans ?_
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, Complex.sq_norm, normSq_apply]
  have h1 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul', Real.cos_sq']
    ring_nf
  have h2 : Real.sin (t / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h3 := Real.sin_sq_add_cos_sq t
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  have e : (1 - (r * Real.cos t - 0 * Real.sin t)) * (1 - (r * Real.cos t - 0 * Real.sin t)) +
      (0 - (r * Real.sin t + 0 * Real.cos t)) * (0 - (r * Real.sin t + 0 * Real.cos t)) =
      (1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2 := by
    linear_combination (r ^ 2) * h3 - 2 * r * h1
  rw [e]
  nlinarith [mul_nonneg (sq_nonneg (1 - r)) (sub_nonneg.2 h2),
    mul_nonneg (sq_nonneg (Real.sin (t / 2)))
      (add_nonneg (sq_nonneg r) (mul_nonneg zero_le_two hr))]

/-- The integrable majorant in the angle. -/
private def angleBound (s t : ℝ) : ℝ := Real.pi ^ s * (t ^ (-s) + (2 * Real.pi - t) ^ (-s))

private theorem rpow_neg_sin_le {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    Real.sin (t / 2) ^ (-s) ≤ angleBound s t := by
  obtain ⟨ht0, ht1⟩ := ht
  have hpi := Real.pi_pos
  have key : ∀ u : ℝ, 0 < u → u ≤ Real.pi → Real.sin (u / 2) ^ (-s) ≤
      Real.pi ^ s * u ^ (-s) := by
    intro u hu0 hu1
    have h := Real.mul_le_sin (x := u / 2) (by linarith) (by linarith)
    have e : 2 / Real.pi * (u / 2) = u / Real.pi := by ring
    rw [e] at h
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.2 hs)).trans_eq ?_
    rw [Real.div_rpow hu0.le hpi.le, Real.rpow_neg hpi.le, div_inv_eq_mul, mul_comm]
  have h0 : 0 ≤ Real.pi ^ s * t ^ (-s) :=
    mul_nonneg (Real.rpow_nonneg hpi.le _) (Real.rpow_nonneg ht0.le _)
  have h1 : 0 ≤ Real.pi ^ s * (2 * Real.pi - t) ^ (-s) :=
    mul_nonneg (Real.rpow_nonneg hpi.le _) (Real.rpow_nonneg (by linarith) _)
  rw [angleBound, mul_add]
  rcases le_total t Real.pi with h | h
  · exact (key t ht0 h).trans (le_add_of_nonneg_right h1)
  · have e : Real.sin (t / 2) = Real.sin ((2 * Real.pi - t) / 2) := by
      rw [← Real.sin_pi_sub]
      ring_nf
    rw [e]
    exact (key _ (by linarith) (by linarith)).trans (le_add_of_nonneg_left h0)

private theorem intervalIntegrable_angleBound {s : ℝ} (hs : s < 1) :
    IntervalIntegrable (angleBound s) volume 0 (2 * Real.pi) := by
  have h : IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume 0 (2 * Real.pi) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h' := h.comp_sub_left (2 * Real.pi)
  rw [sub_zero, sub_self] at h'
  exact (h.add h'.symm).const_mul _

private theorem memW_strictExample {p : ℝ} (hp : 1 < p) : MemW p (strictExample (2 / p)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨differentiableOn_strictExample _, ⟨0, by simp [disc], Complex.exp_ne_zero _⟩, ?_⟩
  set s : ℝ := 2 / (p + 1) with hs
  set b : ℝ := s / p with hb
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
  have hb0 : 0 ≤ b := by positivity
  have hab : -(2 / p) = -b + -s := by
    rw [hb, hs]
    field_simp
    ring
  set C : ℝ := ∫ t in (0 : ℝ)..2 * Real.pi, angleBound s t with hC
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hC0 : 0 ≤ C := by
    refine intervalIntegral.integral_nonneg h2pi fun t ht ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
      (add_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.2 ht.2) _))
  have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖strictExample (2 / p) (r * exp (t * I))‖ ≤
        (1 - r) ^ (-b) * C := by
    intro r hr
    have hr1 : 0 < 1 - r := by linarith [hr.2]
    rw [hC, ← intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le h2pi, integral_Ioc_eq_integral_Ioo]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.posLog_nonneg) ?_ ?_
    · exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le h2pi).1
        (intervalIntegrable_angleBound hs1)).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    set w : ℂ := 1 - (r : ℂ) * exp (t * I) with hw
    have hsin : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    have h1 : 1 - r ≤ ‖w‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * exp (t * I))
      rwa [norm_one, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le] at this
    have h2 : Real.sin (t / 2) ≤ ‖w‖ := sin_half_le_norm hr.1.le
    have hw0 : 0 < ‖w‖ := hr1.trans_le h1
    rw [posLog_norm_strictExample, ← hw]
    refine max_le (mul_nonneg (Real.rpow_nonneg hr1.le _) ?_) ?_
    · exact (Real.rpow_nonneg hsin.le _).trans (rpow_neg_sin_le hs0 ht)
    refine (re_le_norm _).trans ?_
    rw [norm_cpow_real, hab, Real.rpow_add hw0]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr1 h1 (neg_nonpos.2 hb0))
      ((Real.rpow_le_rpow_of_nonpos hsin h2 (neg_nonpos.2 hs0)).trans (rpow_neg_sin_le hs0 ht))
      (Real.rpow_nonneg hw0.le _) (Real.rpow_nonneg hr1.le _)
  have hint : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (-s) * C ^ p) (Ioo 0 1) := by
    have h : IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h' := h.comp_sub_left 1
    rw [sub_zero, sub_self] at h'
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h'.symm).mul_const _
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_)
    hint.lintegral_lt_top
  have hr1 : 0 ≤ 1 - r := by linarith [hr.2]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hinner r hr)) hp0.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hr1 _) hC0) hp0.le,
    Real.mul_rpow (Real.rpow_nonneg hr1 _) hC0, ← Real.rpow_mul hr1,
    show -b * p = -s by rw [hb]; field_simp]

/-- Near `1` the real part of `v ^ b` is at least `1 / 2`. -/
private lemma exists_ball_half_le_re_cpow (b : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
    ∀ v ∈ ball (1 : ℂ) δ, 1 / 2 ≤ (v ^ (b : ℂ)).re := by
  have hc : ContinuousAt (fun v : ℂ ↦ (v ^ (b : ℂ)).re) 1 :=
    continuous_re.continuousAt.comp (continuousAt_cpow_const (by simp [mem_slitPlane_iff]))
  have h : ∀ᶠ v in 𝓝 (1 : ℂ), 1 / 2 < (v ^ (b : ℂ)).re :=
    hc.eventually_const_lt (by simp only [one_cpow, one_re]; norm_num)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_right _ _,
    fun v hv ↦ (h v (ball_subset_ball (min_le_left _ _) hv)).le⟩

/-- Lower bound for `Re (1 - z) ^ (-a)` on the disc of centre `1 - d` and radius `δ d`. -/
private lemma mem_disc_and_le_re_cpow {a δ d : ℝ} (hδ1 : δ ≤ 1 / 2)
    (hδ : ∀ v ∈ ball (1 : ℂ) δ, 1 / 2 ≤ (v ^ ((-a : ℝ) : ℂ)).re) (h0 : 0 < d) (h1 : d ≤ 1)
    {z : ℂ} (hz : z ∈ ball ((1 - d : ℝ) : ℂ) (δ * d)) :
    z ∈ disc ∧ d ^ (-a) * (1 / 2) ≤ ((1 - z) ^ ((-a : ℝ) : ℂ)).re := by
  rw [mem_ball, dist_eq_norm] at hz
  have hc : ‖((1 - d : ℝ) : ℂ)‖ = 1 - d := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hzd : z ∈ disc := by
    have := norm_le_norm_add_norm_sub' z ((1 - d : ℝ) : ℂ)
    have h2 : δ * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right hδ1 h0.le
    have : ‖z‖ < 1 := by linarith
    simpa [disc] using this
  refine ⟨hzd, ?_⟩
  set v : ℂ := (1 - z) / (d : ℂ) with hv
  have hdne : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  have hvb : v ∈ ball (1 : ℂ) δ := by
    have e : v - 1 = -(z - ((1 - d : ℝ) : ℂ)) / (d : ℂ) := by
      rw [hv]
      push_cast
      field_simp
      ring
    rw [mem_ball, dist_eq_norm, e, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg h0.le, div_lt_iff₀ h0]
    exact hz
  have e : (1 - z) ^ ((-a : ℝ) : ℂ) = ((d ^ (-a) : ℝ) : ℂ) * v ^ ((-a : ℝ) : ℂ) := by
    have hv0 : v ≠ 0 := div_ne_zero (slitPlane_ne_zero (one_sub_mem_slitPlane hzd)) hdne
    have e1 : 1 - z = (d : ℂ) * v := by rw [hv]; field_simp
    rw [e1, ofReal_cpow h0.le, cpow_def_of_ne_zero (mul_ne_zero hdne hv0),
      cpow_def_of_ne_zero hdne, cpow_def_of_ne_zero hv0, log_ofReal_mul h0 hv0,
      ofReal_log h0.le, add_mul, Complex.exp_add]
  rw [e, re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (hδ v hvb) (Real.rpow_nonneg h0.le _)

private theorem not_memB_strictExample {p : ℝ} (hp : 1 < p) :
    ¬ MemB p (strictExample (2 / p)) := by
  have hp0 : 0 < p := by linarith
  rintro ⟨-, -, hL⟩
  set a : ℝ := 2 / p with ha
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_ball_half_le_re_cpow (-a)
  set F : ℂ → ℝ≥0∞ := fun z ↦ ‖Real.posLog ‖strictExample a z‖‖ₑ ^ p with hF
  have hfin : ∫⁻ z in disc, F z ≠ ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hL.eLpNorm_lt_top
    simpa [hF, ENNReal.toReal_ofReal hp0.le] using this.ne
  set d : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ with hd
  have hd0 : ∀ n, 0 < d n := fun n ↦ by positivity
  have hd1 : ∀ n, d n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left n.cast_nonneg)
  set S : ℕ → Set ℂ := fun n ↦ ball ((1 - d n : ℝ) : ℂ) (δ * d n)
  have hmem : ∀ n, ∀ z ∈ S n, z ∈ disc ∧
      d n ^ (-a) * (1 / 2) ≤ ((1 - z) ^ ((-a : ℝ) : ℂ)).re := fun n z hz ↦
    mem_disc_and_le_re_cpow hδ1 hδ (hd0 n) (hd1 n) hz
  have hsub : ∀ n, S n ⊆ disc := fun n z hz ↦ (hmem n z hz).1
  have hvol : ∀ n, volume (S n) = ENNReal.ofReal (Real.pi * (δ * d n) ^ 2) := by
    intro n
    have h : 0 ≤ δ * d n := mul_nonneg hδ0.le (hd0 n).le
    rw [Complex.volume_ball, mul_comm Real.pi, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow h, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  set c : ℝ := Real.pi * δ ^ 2 * (1 / 2) ^ p with hc
  have hc0 : 0 < c := by
    have := Real.pi_pos
    positivity
  have hlow : ∀ n, ENNReal.ofReal c ≤ ∫⁻ z in S n, F z ∂(volume.restrict disc) := by
    intro n
    have h0 := hd0 n
    rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 (hsub n)]
    have hq : 0 ≤ d n ^ (-a) * (1 / 2) := mul_nonneg (Real.rpow_nonneg h0.le _) (by norm_num)
    have hpt : ∀ z ∈ S n, ENNReal.ofReal ((d n ^ (-a) * (1 / 2)) ^ p) ≤ F z := by
      intro z hz
      have h : d n ^ (-a) * (1 / 2) ≤ Real.posLog ‖strictExample a z‖ := by
        rw [posLog_norm_strictExample]
        exact (hmem n z hz).2.trans (le_max_right _ _)
      rw [hF]
      dsimp only
      rw [Real.eNorm_of_nonneg Real.posLog_nonneg, ← ENNReal.ofReal_rpow_of_nonneg hq hp0.le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hp0.le
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_ball hpt)
    rw [setLIntegral_const, hvol,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hq _)]
    congr 1
    have e : (d n ^ (-a)) ^ p = (d n ^ 2)⁻¹ := by
      rw [← Real.rpow_mul h0.le, show -a * p = -2 by rw [ha]; field_simp,
        Real.rpow_neg h0.le, Real.rpow_two]
    rw [Real.mul_rpow (Real.rpow_nonneg h0.le _) (by norm_num), e, hc]
    have := h0.ne'
    field_simp
  have hlim : Tendsto (fun n ↦ (volume.restrict disc) (S n)) atTop (𝓝 0) := by
    have h1 : Tendsto d atTop (𝓝 0) := by
      rw [hd]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := ENNReal.tendsto_ofReal (((h1.const_mul δ).pow 2).const_mul Real.pi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2.trans_eq ?_)
      (fun _ ↦ zero_le) (fun n ↦ (Measure.restrict_apply_le _ _).trans_eq (hvol n))
    simp
  have h0 := tendsto_setLIntegral_zero hfin hlim
  have := ge_of_tendsto' h0 hlow
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith

/-- §7: the class AB_p is strictly larger than B_p, for p > 1. -/
theorem beller_strict {p : ℝ} (hp : 1 < p) : ∃ f : ℂ → ℂ, BrOC.MemW p f ∧ ¬ BrOC.MemB p f :=
  ⟨strictExample (2 / p), memW_strictExample hp, not_memB_strictExample hp⟩

end Tesi.Chapter1
