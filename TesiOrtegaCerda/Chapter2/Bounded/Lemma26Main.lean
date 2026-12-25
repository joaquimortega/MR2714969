/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma26Integral

/-!
# Lemma 2.6 for smooth potentials

The solution of Lemma 2.5 of a smooth potential `w`, whose current has `θ₁₂ = 0` on the torus and
bounded slice masses there, is bounded above by `C₀ M`, and the integral of `C₀ M - v` is bounded
by the slice masses and by the Blaschke mass.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open scoped Topology Real ENNReal NNReal ComplexConjugate ContDiff

namespace Tesi.Bounded

/-- Lebesgue measure of `ℂ²` is a Haar measure. -/
local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The upper bound on the torus. -/
private theorem le_on_torus_of_eq_slicePotential {w v : ℂ × ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {M : ℝ}
    (h11 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ lap₁ w z / 4)
    (h22 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ lap₂ w z / 4)
    (hM : ∀ z ∈ COC.torus 1 1, (∫ ζ in ZB.disc, lap₁ w (ζ, z.2) / 4)
      + ∫ ζ in ZB.disc, lap₂ w (z.1, ζ) / 4 ≤ M)
    (e11 : ∀ z, (leviCoeff w 0 0 z).re = lap₁ w z / 4)
    (e22 : ∀ z, (leviCoeff w 1 1 z).re = lap₂ w z / 4)
    (hvs : ∀ z ∈ COC.torus 1 1, v z = slicePotential w z) :
    ∀ z ∈ COC.torus 1 1, v z ≤ 2 * Real.log 2 / π * M := by
  obtain ⟨hc1, hc2⟩ := continuous_lap₁_lap₂ hw
  have hmemc : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (a, b) ∈ closedBall (0 : ℂ × ℂ) 1 :=
    fun a b ha hb ↦ by rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le ha hb
  have hlog : ∀ (ζ a : ℂ), ‖ζ‖ < 1 → ‖a‖ = 1 → Real.log ‖1 - conj ζ * a‖ ≤ Real.log 2 := by
    intro ζ a hζ ha
    have hn : ‖conj ζ * a‖ = ‖ζ‖ := by rw [norm_mul, Complex.norm_conj, ha, mul_one]
    refine Real.log_le_log ?_ ?_
    · have := norm_sub_norm_le (1 : ℂ) (conj ζ * a)
      rw [norm_one, hn] at this
      linarith
    · have := norm_sub_le (1 : ℂ) (conj ζ * a)
      rw [norm_one, hn] at this
      linarith
  have hb : ∀ (a : ℂ), ‖a‖ = 1 → ∀ f : ℂ → ℝ, Continuous f →
      (∀ ζ ∈ ball (0 : ℂ) 1, 0 ≤ f ζ) →
      ∫ ζ in ZB.disc, Real.log ‖1 - conj ζ * a‖ * f ζ
        ≤ Real.log 2 * ∫ ζ in ZB.disc, f ζ := by
    intro a ha f hf hf0
    have hfi : IntegrableOn f (ball (0 : ℂ) 1) :=
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    rw [← integral_const_mul]
    change ∫ ζ in ball (0 : ℂ) 1, Real.log ‖1 - conj ζ * a‖ * f ζ
      ≤ ∫ ζ in ball (0 : ℂ) 1, Real.log 2 * f ζ
    by_cases hi : IntegrableOn (fun ζ ↦ Real.log ‖1 - conj ζ * a‖ * f ζ) (ball (0 : ℂ) 1)
    · refine setIntegral_mono_on hi (hfi.const_mul _) measurableSet_ball fun ζ hζ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hlog ζ a (mem_ball_zero_iff.1 hζ) ha) (hf0 ζ hζ)
    · rw [integral_undef hi]
      exact setIntegral_nonneg measurableSet_ball fun ζ hζ ↦
        mul_nonneg (Real.log_nonneg one_le_two) (hf0 ζ hζ)
  intro z hz
  rw [hvs z hz, slicePotential]
  simp only [e11, e22]
  have h1 := hb z.1 hz.1 (fun ζ ↦ lap₁ w (ζ, z.2) / 4)
    ((hc1.comp (continuous_id.prodMk continuous_const)).div_const 4)
    fun ζ hζ ↦ h11 _ (hmemc _ _ (mem_ball_zero_iff.1 hζ).le hz.2.le)
  have h2 := hb z.2 hz.2 (fun ζ ↦ lap₂ w (z.1, ζ) / 4)
    ((hc2.comp (continuous_const.prodMk continuous_id)).div_const 4)
    fun ζ hζ ↦ h22 _ (hmemc _ _ hz.1.le (mem_ball_zero_iff.1 hζ).le)
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans ?_
  rw [← mul_add, show 2 * Real.log 2 / π * M = 2 / π * (Real.log 2 * M) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM z hz)
    (Real.log_nonneg one_le_two)) (by positivity)

/-- The bound for the integrals over `(D_t × T_t) ∪ (T_t × D_t)` given by Lemma 2.7. -/
private theorem mul_crossIntegral_le {w U : ℂ × ℂ → ℝ} {G : ℂ × ℂ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hG : DifferentiableOn ℂ G (ball 0 1)) {c : ℝ} (hU2 : ContDiffOn ℝ 2 U (closedBall 0 1))
    (hU0 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ U z)
    (hUG : ∀ y ∈ ball (0 : ℂ × ℂ) 1, U y = (c - w y) + (-(G y)).re)
    (h11 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ lap₁ w z / 4)
    (h22 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ lap₂ w z / 4) :
    ∀ t ∈ Ioc (0 : ℝ) 1, t * crossIntegral U t ≤ t * crossIntegral U 1
      + 4 * ∫ s in (0 : ℝ)..1, ∫ z in ball (0 : ℂ × ℂ) s, (lap₁ w z / 4 + lap₂ w z / 4) := by
  obtain ⟨hc1, hc2⟩ := continuous_lap₁_lap₂ hw
  have hmemc : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (a, b) ∈ closedBall (0 : ℂ × ℂ) 1 :=
    fun a b ha hb ↦ by rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le ha hb
  set f : ℂ × ℂ → ℝ := fun z ↦ lap₁ w z / 4 + lap₂ w z / 4 with hf
  have hfc : Continuous f := (hc1.div_const 4).add (hc2.div_const 4)
  have hf0 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ f z := fun z hz ↦
    add_nonneg (h11 z hz) (h22 z hz)
  set m : ℝ → ℝ := fun s ↦ ∫ z in ball (0 : ℂ × ℂ) s, f z with hm
  have hfi : IntegrableOn f (closedBall 0 1) :=
    hfc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hmmono : MonotoneOn m (Icc 0 1) := by
    intro a _ b hb hab
    refine setIntegral_mono_set (hfi.mono_set (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hb.2))) ?_
      (Eventually.of_forall fun z hz ↦ ball_subset_ball hab hz)
    refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz ↦ hf0 z ?_)
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall hb.2) hz
  have hm0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ m s := fun s hs ↦
    setIntegral_nonneg measurableSet_ball fun z hz ↦
      hf0 z (ball_subset_closedBall.trans (closedBall_subset_closedBall hs.2) hz)
  have hmi : IntervalIntegrable m volume 0 1 :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have hTI0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ torusIntegral U s := by
    intro s hs
    refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun a _ ↦
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun b _ ↦ hU0 _ (hmemc _ _ ?_ ?_)
    · rw [norm_circleMap_zero, abs_of_nonneg hs.1]; exact hs.2
    · rw [norm_circleMap_zero, abs_of_nonneg hs.1]; exact hs.2
  have hlem : ∀ t ∈ Ioc (0 : ℝ) 1, crossIntegral U t ≤ crossIntegral U 1
      + 4 * ∫ s in t..1, m s / s := by
    intro t ht
    have h := lemma2_7 (u := U) (r₀ := t) (r := 1) hU2 ht.1.le ht.2
    have h1 : 0 ≤ ∫ s in t..1, s * torusIntegral U s :=
      intervalIntegral.integral_nonneg ht.2 fun s hs ↦
        mul_nonneg (ht.1.le.trans hs.1) (hTI0 s ⟨ht.1.le.trans hs.1, hs.2⟩)
    have h2 : (∫ s in t..1, (∫ z in ball (0 : ℂ × ℂ) s,
        ((leviCoeff U 0 0 z).re + (leviCoeff U 1 1 z).re)) / s) = -∫ s in t..1, m s / s := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.2] at hs
      have : ∫ z in ball (0 : ℂ × ℂ) s, ((leviCoeff U 0 0 z).re + (leviCoeff U 1 1 z).re)
          = -m s := by
        rw [hm]
        dsimp only
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
        have hz1 : z ∈ ball (0 : ℂ × ℂ) 1 := ball_subset_ball hs.2 hz
        have hUat : ContDiffAt ℝ 2 U z :=
          (hU2.mono ball_subset_closedBall).contDiffAt (isOpen_ball.mem_nhds hz1)
        have hcw : ContDiff ℝ ∞ fun y ↦ c - w y := contDiff_const.sub hw
        have h3 := lap_eq_of_eq_add_re hcw (hU2.mono ball_subset_closedBall) hG.neg hUG hz1
        have h4 : lap₁ (fun y ↦ c - w y) z = -lap₁ w z ∧ lap₂ (fun y ↦ c - w y) z = -lap₂ w z := by
          have h5 : fderiv ℝ (fderiv ℝ fun y ↦ c - w y) z = -fderiv ℝ (fderiv ℝ w) z := by
            have h6 : fderiv ℝ (fun y ↦ c - w y) = -fderiv ℝ w := by
              funext y; rw [Pi.neg_apply, fderiv_const_sub]
            rw [h6, fderiv_neg]
          constructor <;> simp only [lap₁, lap₂, h5, neg_apply] <;> ring
        simp only [hf, leviCoeff_re_fst hUat, leviCoeff_re_snd hUat, h3.1, h3.2, h4.1, h4.2]
        ring
      simp only [this, neg_div]
    rw [h2] at h
    linarith
  intro t ht
  have h1 := mul_le_mul_of_nonneg_left (hlem t ht) ht.1.le
  have hsub : uIcc t 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left ht.1.le
  have hmi' := hmi.mono_set hsub
  have hdiv : IntervalIntegrable (fun s ↦ m s / s) volume t 1 := by
    simp only [div_eq_mul_inv]
    refine hmi'.mul_continuousOn (continuousOn_inv₀.mono fun s hs ↦ ?_)
    rw [uIcc_of_le ht.2] at hs
    exact (ht.1.trans_le hs.1).ne'
  have h2 : t * ∫ s in t..1, m s / s ≤ ∫ s in t..1, m s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.2 (hdiv.const_mul t) hmi' fun s hs ↦ ?_
    have hs0 : 0 < s := ht.1.trans_le hs.1
    rw [mul_div_assoc', div_le_iff₀ hs0, mul_comm (m s)]
    exact mul_le_mul_of_nonneg_right hs.1 (hm0 s ⟨hs0.le, hs.2⟩)
  have h3 : ∫ s in t..1, m s ≤ ∫ s in (0 : ℝ)..1, m s := by
    refine intervalIntegral.integral_mono_interval ht.1.le ht.2 le_rfl ?_ hmi
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
    exact hm0 s ⟨hs.1.le, hs.2⟩
  linarith

/-- The slice potential on the torus, as a sum of two logarithmic potentials. -/
private theorem slicePotential_cis {w : ℂ × ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (x y : ℝ) :
    slicePotential w (cis x, cis y)
      = π⁻¹ * (logPot (fun q ↦ lap₁ w (q.1, cis q.2) / 4) x y
        + logPot (fun q ↦ lap₂ w (cis q.2, q.1) / 4) y x) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (WithTop.coe_le_coe.2 le_top)
  have e11 : ∀ z, (leviCoeff w 0 0 z).re = lap₁ w z / 4 := fun z ↦
    leviCoeff_re_fst hw2.contDiffAt
  have e22 : ∀ z, (leviCoeff w 1 1 z).re = lap₂ w z / 4 := fun z ↦
    leviCoeff_re_snd hw2.contDiffAt
  set g₁ : ℂ × ℝ → ℝ := fun q ↦ lap₁ w (q.1, cis q.2) / 4 with hg₁
  set g₂ : ℂ × ℝ → ℝ := fun q ↦ lap₂ w (cis q.2, q.1) / 4 with hg₂
  have e1 : ∫ ζ in ZB.disc, Real.log ‖1 - conj ζ * cis x‖ * (leviCoeff w 0 0 (ζ, cis y)).re
      = logPot g₁ x y / 2 := by
    rw [logPot, ← integral_div]
    refine setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ ?_
    simp only [e11, hg₁]
    ring
  have e2 : ∫ ζ in ZB.disc, Real.log ‖1 - conj ζ * cis y‖ * (leviCoeff w 1 1 (cis x, ζ)).re
      = logPot g₂ y x / 2 := by
    rw [logPot, ← integral_div]
    refine setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ ?_
    simp only [e22, hg₂]
    ring
  rw [slicePotential, e1, e2]
  field_simp

/-- The maximum principle: a solution of the equation of `w` which is at most `c` on the torus is at
most `c` in the bidisc. -/
private theorem le_of_le_torus_of_eq_add_re {w v : ℂ × ℂ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hvc : ContinuousOn v (closedBall 0 1)) (hv2 : ContDiffOn ℝ 2 v (ball 0 1))
    {G : ℂ × ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hvG : ∀ z ∈ ball (0 : ℂ × ℂ) 1, v z = w z + (G z).re)
    (h11 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ lap₁ w z / 4)
    (h22 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ lap₂ w z / 4) {c : ℝ}
    (htorus : ∀ q ∈ COC.torus 1 1, v q ≤ c) : ∀ z ∈ ball (0 : ℂ × ℂ) 1, v z ≤ c := by
  intro z hz
  have hlap : ∀ z ∈ ball (0 : ℂ × ℂ) 1, lap₁ v z = lap₁ w z ∧ lap₂ v z = lap₂ w z := fun z hz ↦
    lap_eq_of_eq_add_re hw hv2 hG hvG hz
  have hmemc : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (a, b) ∈ closedBall (0 : ℂ × ℂ) 1 :=
    fun a b ha hb ↦ by rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le ha hb
  rw [mem_ball_zero_iff] at hz
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ × ℂ) 1).uniformContinuousOn_of_continuous hvc) η hη
  set ρ : ℝ := max ((‖z‖ + 1) / 2) (1 - δ / 2)
  have hρ1 : ρ < 1 := max_lt (by linarith) (by linarith)
  have hρz : ‖z‖ ≤ ρ := le_trans (by linarith) (le_max_left _ _)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hρd : 1 - ρ < δ := by
    have := le_max_right ((‖z‖ + 1) / 2) (1 - δ / 2)
    linarith
  refine le_of_le_on_torus hρ1 hv2 (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp1 hp2 ↦ ?_) hρz
  · rw [(hlap p hp).1]
    linarith [h11 p (ball_subset_closedBall hp)]
  · rw [(hlap p hp).2]
    linarith [h22 p (ball_subset_closedBall hp)]
  · set q : ℂ × ℂ := (p.1 / ρ, p.2 / ρ) with hq
    have hq1 : ‖q.1‖ = 1 := by
      simp [hq, hp1, abs_of_pos hρ0, hρ0.ne']
    have hq2 : ‖q.2‖ = 1 := by
      simp [hq, hp2, abs_of_pos hρ0, hρ0.ne']
    have hd : ∀ a : ℂ, ‖a‖ = ρ → ‖a - a / ρ‖ = 1 - ρ := by
      intro a ha
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
      have : a - a / ρ = ((ρ - 1 : ℝ) : ℂ) * (a / ρ) := by
        push_cast; field_simp
      rw [this, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, ha,
        Real.norm_of_nonneg hρ0.le, div_self hρ0.ne', mul_one, Real.norm_of_nonpos (by linarith)]
      ring
    have hdist : dist p q < δ := by
      rw [dist_eq_norm, Prod.norm_def]
      refine max_lt ?_ ?_
      · change ‖p.1 - p.1 / ρ‖ < δ
        rw [hd _ hp1]; exact hρd
      · change ‖p.2 - p.2 / ρ‖ < δ
        rw [hd _ hp2]; exact hρd
    have h := hu p (hmemc _ _ (hp1.le.trans hρ1.le) (hp2.le.trans hρ1.le)) q
      (hmemc _ _ hq1.le hq2.le) hdist
    rw [Real.dist_eq, abs_lt] at h
    have := htorus q ⟨hq1, hq2⟩
    linarith [h.2]

/-- The integral of `c - v` over the torus, when that of `v` vanishes. -/
private theorem torusIntegral_const_sub {v : ℂ × ℂ → ℝ} (hvc : ContinuousOn v (closedBall 0 1))
    (h0 : torusIntegral v 1 = 0) (c : ℝ) :
    torusIntegral (fun z ↦ c - v z) 1 = 4 * π ^ 2 * c := by
  have hmemc : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (a, b) ∈ closedBall (0 : ℂ × ℂ) 1 :=
    fun a b ha hb ↦ by rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le ha hb
  have hcont : ∀ x, Continuous fun y ↦ v (circleMap 0 1 x, circleMap 0 1 y) := fun x ↦
    hvc.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 1)) fun y ↦
      hmemc _ _ (by simp) (by simp)
  have hcont2 : Continuous fun x ↦ ∫ y in (0)..(2 * π), v (circleMap 0 1 x, circleMap 0 1 y) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ v (circleMap 0 1 x, circleMap 0 1 y)) ?_ 0 (2 * π)
    exact hvc.comp_continuous (((continuous_circleMap 0 1).comp continuous_fst).prodMk
      ((continuous_circleMap 0 1).comp continuous_snd)) fun p ↦ hmemc _ _ (by simp) (by simp)
  have e3 : ∀ x, ∫ y in (0)..(2 * π), (c - v (circleMap 0 1 x, circleMap 0 1 y))
      = 2 * π * c - ∫ y in (0)..(2 * π), v (circleMap 0 1 x, circleMap 0 1 y) := by
    intro x
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hcont x).intervalIntegrable _ _)]
    simp
  unfold torusIntegral at h0 ⊢
  simp only [e3]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont2.intervalIntegrable _ _), h0]
  simp
  ring

/-- The partial Laplacians of `c - v` are those of `v` with the opposite sign. -/
private theorem lap_const_sub (c : ℝ) (v : ℂ × ℂ → ℝ) (z : ℂ × ℂ) :
    lap₁ (fun z ↦ c - v z) z = -lap₁ v z ∧ lap₂ (fun z ↦ c - v z) z = -lap₂ v z := by
  have h6 : ∀ y, fderiv ℝ (fun z ↦ c - v z) y = -fderiv ℝ v y := fun y ↦ by
    rw [fderiv_const_sub]
  have h5 : fderiv ℝ (fderiv ℝ (fun z ↦ c - v z)) z = -fderiv ℝ (fderiv ℝ v) z := by
    have : fderiv ℝ (fun z ↦ c - v z) =ᶠ[𝓝 z] -fderiv ℝ v := Eventually.of_forall h6
    rw [this.fderiv_eq, fderiv_neg]
  constructor <;> simp only [lap₁, lap₂, h5, neg_apply] <;> ring

/-- Integration in the radius of an estimate of the cross integrals. -/
private theorem integral_le_of_mul_crossIntegral_le {U : ℂ × ℂ → ℝ}
    (hUc : ContinuousOn U (closedBall 0 1)) {I : ℝ}
    (hkey : ∀ t ∈ Ioc (0 : ℝ) 1, t * crossIntegral U t ≤ t * crossIntegral U 1 + 4 * I) :
    ∫ z in ball (0 : ℂ × ℂ) 1, U z ≤ crossIntegral U 1 / 2 + 4 * I := by
  have hsum := integral_eq_integral_mul_crossIntegral hUc
  have hbound : ∫ t in (0 : ℝ)..1, t * crossIntegral U t
      ≤ ∫ t in (0 : ℝ)..1, (t * crossIntegral U 1 + 4 * I) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hsum.2
      ((by fun_prop : Continuous fun t : ℝ ↦
        t * crossIntegral U 1 + 4 * I).intervalIntegrable _ _) ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hkey)
  have hbound2 : ∫ t in (0 : ℝ)..1, (t * crossIntegral U 1 + 4 * I)
      = crossIntegral U 1 / 2 + 4 * I := by
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t : ℝ ↦
      t * crossIntegral U 1).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_mul_const]
    simp
    ring
  rw [hsum.1]
  exact hbound.trans_eq hbound2

/-- **Lemma 2.6 for a smooth potential.** The current `i∂∂̄w` is assumed positive on the diagonal,
with `θ₁₂ = 0` on the torus, slice masses on the torus bounded by `M` and Blaschke mass bounded by
`A`. Then the solution of Lemma 2.5 is bounded above by `C₀ M`, `C₀ = 2 log 2 / π`. -/
theorem exists_solution_le {w : ℂ × ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {M A : ℝ}
    (h11 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ (leviCoeff w 0 0 z).re)
    (h22 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ (leviCoeff w 1 1 z).re)
    (h12 : ∀ z ∈ COC.torus 1 1, leviCoeff w 0 1 z = 0)
    (hM : ∀ z ∈ COC.torus 1 1, (∫ ζ in ZB.disc, (leviCoeff w 0 0 (ζ, z.2)).re)
      + ∫ ζ in ZB.disc, (leviCoeff w 1 1 (z.1, ζ)).re ≤ M)
    (hA : ∫ z in ball (0 : ℂ × ℂ) 1,
      (1 - ‖z‖) * ((leviCoeff w 0 0 z).re + (leviCoeff w 1 1 z).re) ≤ A) :
    ∃ v : ℂ × ℂ → ℝ, ∃ G : ℂ × ℂ → ℂ, ContinuousOn v (closedBall 0 1) ∧
      DifferentiableOn ℂ G (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, v z = w z + (G z).re) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, v z ≤ 2 * Real.log 2 / π * M) ∧
      ∫ z in ball (0 : ℂ × ℂ) 1, (2 * Real.log 2 / π * M - v z) ≤ (4 * π * Real.log 2 + π) * M
        + 4 * A := by
  have hπ := Real.pi_ne_zero
  have hw2 : ContDiff ℝ 2 w := hw.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨v, hv, ⟨G, hG, hvG⟩, htor⟩ := lemma2_5 hw
  obtain ⟨hc1, hc2⟩ := continuous_lap₁_lap₂ hw
  have e11 : ∀ z, (leviCoeff w 0 0 z).re = lap₁ w z / 4 := fun z ↦
    leviCoeff_re_fst hw2.contDiffAt
  have e22 : ∀ z, (leviCoeff w 1 1 z).re = lap₂ w z / 4 := fun z ↦
    leviCoeff_re_snd hw2.contDiffAt
  simp only [e11] at h11 hM hA
  simp only [e22] at h22 hM hA
  have hvc : ContinuousOn v (closedBall 0 1) := hv.continuousOn
  have hv2 : ContDiffOn ℝ 2 v (ball 0 1) :=
    (hv.mono ball_subset_closedBall).of_le (WithTop.coe_le_coe.2 le_top)
  have hlap : ∀ z ∈ ball (0 : ℂ × ℂ) 1, lap₁ v z = lap₁ w z ∧ lap₂ v z = lap₂ w z := fun z hz ↦
    lap_eq_of_eq_add_re hw hv2 hG hvG hz
  set g₁ : ℂ × ℝ → ℝ := fun q ↦ lap₁ w (q.1, cis q.2) / 4 with hg₁
  set g₂ : ℂ × ℝ → ℝ := fun q ↦ lap₂ w (cis q.2, q.1) / 4 with hg₂
  have hg₁c : Continuous g₁ :=
    (hc1.comp (continuous_fst.prodMk (continuous_cis.comp continuous_snd))).div_const 4
  have hg₂c : Continuous g₂ :=
    (hc2.comp ((continuous_cis.comp continuous_snd).prodMk continuous_fst)).div_const 4
  -- the upper bound on the torus
  have hvs : ∀ z ∈ COC.torus 1 1, v z = slicePotential w z := by
    intro z hz
    have h0 : torusTerm w z = 0 := by
      have : ∀ s₁ s₂ : ℝ, leviCoeff w 0 1 (circleMap 0 1 s₁, circleMap 0 1 s₂) = 0 :=
        fun s₁ s₂ ↦ h12 _ ⟨by simp, by simp⟩
      simp [torusTerm, this]
    rw [htor _ hz, h0, add_zero]
  have htorus := le_on_torus_of_eq_slicePotential hw h11 h22 hM e11 e22 hvs
  have hval : ∀ x y : ℝ, v (cis x, cis y) = π⁻¹ * (logPot g₁ x y + logPot g₂ y x) := fun x y ↦
    (hvs _ ⟨norm_cis x, norm_cis y⟩).trans (slicePotential_cis hw x y)
  have hmemc : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (a, b) ∈ closedBall (0 : ℂ × ℂ) 1 :=
    fun a b ha hb ↦ by rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le ha hb
  set c : ℝ := 2 * Real.log 2 / π * M with hc
  have hmax : ∀ z ∈ ball (0 : ℂ × ℂ) 1, v z ≤ c :=
    le_of_le_torus_of_eq_add_re hw hvc hv2 hG hvG h11 h22 htorus
  have hmaxc : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, v z ≤ c := by
    intro z hz
    rw [← closure_ball (0 : ℂ × ℂ) one_ne_zero] at hz hvc
    exact le_on_closure hmax hvc continuousOn_const hz
  -- the integral
  set U : ℂ × ℂ → ℝ := fun z ↦ c - v z with hU
  have hUc : ContinuousOn U (closedBall 0 1) := continuousOn_const.sub hvc
  have hU0 : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, 0 ≤ U z := fun z hz ↦ sub_nonneg.2 (hmaxc z hz)
  have hU2 : ContDiffOn ℝ 2 U (closedBall 0 1) :=
    contDiffOn_const.sub (hv.of_le (WithTop.coe_le_coe.2 le_top))
  have hUG : ∀ y ∈ ball (0 : ℂ × ℂ) 1, U y = (c - w y) + (-(G y)).re := by
    intro y hy
    simp only [hU, hvG y hy, Complex.neg_re]
    ring
  set m : ℝ → ℝ := fun s ↦ ∫ z in ball (0 : ℂ × ℂ) s, (lap₁ w z / 4 + lap₂ w z / 4) with hm
  have hfc : Continuous fun z ↦ lap₁ w z / 4 + lap₂ w z / 4 :=
    (hc1.div_const 4).add (hc2.div_const 4)
  have hm0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ m s := fun s hs ↦
    setIntegral_nonneg measurableSet_ball fun z hz ↦ by
      have h := ball_subset_closedBall.trans (closedBall_subset_closedBall hs.2) hz
      exact add_nonneg (h11 z h) (h22 z h)
  have hmA : ∫ s in (0 : ℝ)..1, m s ≤ A := by
    rw [hm]
    rw [integral_mass_eq hfc.continuousOn]
    exact hA
  have : 0 ≤ ∫ s in (0 : ℝ)..1, m s := intervalIntegral.integral_nonneg zero_le_one hm0
  have hkey : ∀ t ∈ Ioc (0 : ℝ) 1, t * crossIntegral U t
      ≤ t * crossIntegral U 1 + 4 * ∫ s in (0 : ℝ)..1, m s :=
    mul_crossIntegral_le hw hG hU2 hU0 hUG h11 h22
  -- the cross integral on the boundary
  have hUat : ∀ z ∈ ball (0 : ℂ × ℂ) 1, lap₁ U z = -lap₁ w z ∧ lap₂ U z = -lap₂ w z := by
    intro z hz
    rw [← (hlap z hz).1, ← (hlap z hz).2]
    exact lap_const_sub c v z
  have hCI1 : crossIntegral U 1 ≤ torusIntegral U 1 + 2 * π * M :=
    crossIntegral_one_le hw hU2 hU0 hUat h11 h22 hM
  -- the integral on the torus
  have hTI1 : torusIntegral U 1 = 4 * π ^ 2 * c :=
    torusIntegral_const_sub hvc (torusIntegral_eq_zero_of_logPot hg₁c hg₂c hval) c
  -- conclusion
  refine ⟨v, G, hvc, hG, hvG, hmax, ?_⟩
  change ∫ z in ball (0 : ℂ × ℂ) 1, U z ≤ _
  have hbound := integral_le_of_mul_crossIntegral_le hUc hkey
  have hfin : 4 * π ^ 2 * c / 2 + π * M = (4 * π * Real.log 2 + π) * M := by
    rw [hc]; field_simp
  linarith

end Tesi.Bounded

