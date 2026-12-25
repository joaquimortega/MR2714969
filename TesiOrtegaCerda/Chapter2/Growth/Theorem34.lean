/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Prop32
public import ZeroSetsBidisk.Operators.ForelliRudin
public import OrtegaCerdaMultipliers.Foundations.Polar

/-!
# Theorem 3.4

The cylinder condition implies the kernel conditions of Proposition 3.2 with `α = 1`.

## Implementation notes, Part D

* SIMPLIFICATION. The condition on `θ₁₂` holds at every point with the bound given by the sum of the
  two marginals: `ρ(ζ_j) ≤ 2 |1 - ζ̄_j z_j|` suffices, and `|z₁| = |z₂|` only enters to replace
  `log (e / ρ(z₂))` by `log (e / ρ(z₁))`.
* CORRECTION. To pass from the masses of the discs `D_z` to the integral of `|1 - ζ̄ z|⁻²` one
  averages over `B(ζ, (1 - |ζ|) / 4)`: `w ∈ D_ζ` does not imply `ζ ∈ D_w`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate Real

namespace Tesi.Growth

variable {Θ : ZB.ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

/-- The integral of `|1 - w̄ r|⁻²` over the disc, bounded in polar coordinates. -/
private lemma lintegral_disc_inv_sq_le_polar {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ w in ZB.disc, ENNReal.ofReal ((‖1 - conj w * (r : ℂ)‖ ^ 2)⁻¹) ≤
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ENNReal.ofReal ((8 * π) ^ 2) *
          ENNReal.ofReal ((1 - r + (1 - p.1) + |p.2|) ^ (-2 : ℝ)) := by
  set d : ℝ := 1 - r
  have : 0 < d := by linarith
  set A : ℝ := (8 * π) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set G : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal A * ENNReal.ofReal ((d + (1 - p.1) + |p.2|) ^ (-2 : ℝ))
  have hD : MeasurableSet ZB.disc := measurableSet_ball
  calc _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
        ZB.disc.indicator (fun w ↦ ENNReal.ofReal ((‖1 - conj w * (r : ℂ)‖ ^ 2)⁻¹))
          (Complex.polarCoord.symm p) := by
        rw [Complex.lintegral_comp_polarCoord_symm, lintegral_indicator hD]
    _ ≤ ∫⁻ p in polarCoord.target, (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator G p := by
        refine setLIntegral_mono' polarCoord.open_target.measurableSet fun p hp ↦ ?_
        rw [polarCoord_target] at hp
        have hp0 : 0 < p.1 := hp.1
        have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp0]
        by_cases hp1 : p.1 < 1
        · have hm : Complex.polarCoord.symm p ∈ ZB.disc := by
            rw [ZB.disc, mem_ball_zero_iff, hnorm]; exact hp1
          have hθ : |p.2| ≤ π := abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩
          have hi : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨⟨hp0, hp1⟩, mem_univ _⟩
          have key := ZB.add_abs_le_norm_one_sub hp0.le hp1.le hr0 hr1.le hθ
          rw [indicator_of_mem hm, indicator_of_mem hi, smul_eq_mul,
            ← ENNReal.ofReal_mul hp0.le]
          simp only [G]
          rw [← ENNReal.ofReal_mul hA0, Complex.polarCoord_symm_apply]
          refine ENNReal.ofReal_le_ofReal ?_
          set N := ‖1 - conj ((p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)) * (r : ℂ)‖
          set S := d + (1 - p.1) + |p.2|
          have hS0 : 0 < S := by
            have := abs_nonneg p.2
            linarith
          have key' : S ≤ 8 * π * N := key
          have hN : 0 < N := pos_of_mul_pos_right (hS0.trans_le key') (by positivity)
          rw [Real.rpow_neg hS0.le, Real.rpow_two]
          refine (mul_le_of_le_one_left (by positivity) hp1.le).trans ?_
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
            one_mul, hA, ← mul_pow]
          exact pow_le_pow_left₀ hS0.le key' 2
        · have hm : Complex.polarCoord.symm p ∉ ZB.disc := by
            rw [ZB.disc, mem_ball_zero_iff, hnorm]; exact hp1
          rw [indicator_of_notMem hm, smul_zero]
          exact zero_le
    _ ≤ ∫⁻ p, (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator G p := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ) _

/-- The critical case of the Forelli–Rudin estimate: `∫_D |1 - w̄ z|⁻² dm(w) ≤ C log (e / ρ)`. -/
theorem lintegral_disc_inv_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ZB.disc,
    ∫⁻ w in ZB.disc, ENNReal.ofReal ((‖1 - conj w * z‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (C * Real.log (Real.exp 1 / ZB.rho z)) := by
  refine ⟨8 * (8 * π) ^ 2, by positivity, fun z hz ↦ ?_⟩
  have hρ := rho_pos_of_mem hz
  rw [ZB.lintegral_disc_rotate (fun _ n ↦ ENNReal.ofReal ((n ^ 2)⁻¹))]
  set r : ℝ := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := mem_ball_zero_iff.1 hz
  set d : ℝ := 1 - r with hd
  have hd0 : 0 < d := by linarith
  set A : ℝ := (8 * π) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set G : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal A * ENNReal.ofReal ((d + (1 - p.1) + |p.2|) ^ (-2 : ℝ))
  have hG : Measurable G := by fun_prop
  -- polar coordinates
  have h1 : ∫⁻ w in ZB.disc, ENNReal.ofReal ((‖1 - conj w * (r : ℂ)‖ ^ 2)⁻¹) ≤
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), G p := lintegral_disc_inv_sq_le_polar hr0 hr1
  -- the integral in the angle
  have h2 : ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), G p ≤
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * A * (d + (1 - s))⁻¹) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hG.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have hds : 0 < d + (1 - s) := by linarith [hs.2]
    simp only [G]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (ZB.lintegral_abs_rpow_le one_lt_two hds) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hA0, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    congr 1
    ring
  -- the integral in the radius
  have h3 : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * A * (d + (1 - s))⁻¹) =
      ENNReal.ofReal (4 * A * Real.log ((d + 1) / d)) := by
    have hc : ContinuousOn (fun s : ℝ ↦ 4 * A * (d + (1 - s))⁻¹) (Icc 0 1) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ ?_)
      have := hs.2
      exact ne_of_gt (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul]
      have e : (fun s : ℝ ↦ (d + (1 - s))⁻¹) = fun s ↦ (fun t ↦ t⁻¹) ((d + 1) - s) := by
        funext s
        dsimp only
        ring_nf
      rw [e, intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t⁻¹), sub_zero,
        add_sub_cancel_right, integral_inv_of_pos hd0 (by linarith)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have : 0 < d + (1 - s) := by linarith [hs.2]
      positivity
  refine h1.trans (h2.trans (h3.le.trans (ENNReal.ofReal_le_ofReal ?_)))
  have hlog : Real.log ((d + 1) / d) ≤ 2 * Real.log (Real.exp 1 / ZB.rho z) := by
    have hρd : ZB.rho z ≤ 2 * d := by
      rw [ZB.rho, ← hr, hd]; nlinarith
    have h4 : (d + 1) / d ≤ 4 / ZB.rho z := by
      rw [div_le_div_iff₀ hd0 hρ]
      nlinarith [mul_le_mul_of_nonneg_left (show d + 1 ≤ 2 by linarith) hρ.le]
    have h5 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have h6 := Real.log_nonpos hρ.le (rho_le_one z)
    refine (Real.log_le_log (by positivity) h4).trans ?_
    rw [Real.log_div four_ne_zero hρ.ne', Real.log_div (Real.exp_pos _).ne' hρ.ne', Real.log_exp]
    linarith
  calc 4 * A * Real.log ((d + 1) / d) ≤ 4 * A * (2 * Real.log (Real.exp 1 / ZB.rho z)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 8 * (8 * π) ^ 2 * Real.log (Real.exp 1 / ZB.rho z) := by rw [hA]; ring

/-- A measure carried by the disc and finite on the discs `D_z` is σ-finite. -/
private lemma sigmaFinite_of_halfDisc {ν : Measure ℂ} (hν0 : ν ZB.discᶜ = 0)
    (hν : ∀ z ∈ ZB.disc, ν (halfDisc z) < ∞) : SigmaFinite ν := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℂ
  refine Measure.sigmaFinite_of_countable (S := insert ZB.discᶜ (halfDisc '' (S ∩ ZB.disc)))
    (((hSc.mono inter_subset_left).image _).insert _) ?_ ?_
  · rintro s (rfl | ⟨q, hq, rfl⟩)
    · rw [hν0]; exact ENNReal.zero_lt_top
    · exact hν q hq.2
  · refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ ZB.disc
    · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
      have hne : (ball x ((1 - ‖x‖) / 4)).Nonempty := nonempty_ball.2 (by linarith)
      obtain ⟨q, hqb, hqS⟩ := hSd.inter_open_nonempty _ isOpen_ball hne
      rw [mem_ball, dist_eq_norm] at hqb
      have h1 := norm_le_norm_add_norm_sub' q x
      have hq : q ∈ ZB.disc := mem_ball_zero_iff.2 (by linarith)
      refine ⟨halfDisc q, Or.inr ⟨q, ⟨hqS, hq⟩, rfl⟩, ?_⟩
      rw [halfDisc, mem_ball, dist_eq_norm, norm_sub_rev]
      linarith
    · exact ⟨ZB.discᶜ, mem_insert _ _, hx⟩

/-- `|1 - ζ̄ z|⁻²` is bounded by its mean over the disc of centre `ζ` and radius
`(1 - |ζ|) / 4`. -/
private lemma inv_sq_le_setLIntegral_ball {z ζ : ℂ} (hz1 : ‖z‖ ≤ 1) (hζ : ζ ∈ ZB.disc) :
    ENNReal.ofReal ((‖1 - conj ζ * z‖ ^ 2)⁻¹) ≤
      ∫⁻ w in ball ζ ((1 - ‖ζ‖) / 4), ENNReal.ofReal (25 / 16) *
        ENNReal.ofReal ((‖1 - conj w * z‖ ^ 2)⁻¹) *
          ENNReal.ofReal ((π * ((1 - ‖ζ‖) / 4) ^ 2)⁻¹) := by
  set f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((‖1 - conj w * z‖ ^ 2)⁻¹) with hf
  change f ζ ≤ _
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
  set r : ℝ := (1 - ‖ζ‖) / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set c : ℝ≥0∞ := ENNReal.ofReal ((π * r ^ 2)⁻¹) with hc
  have hb : ∀ w ∈ ball ζ r, f ζ * c ≤ ENNReal.ofReal (25 / 16) * f w * c := by
    intro w hw
    refine mul_le_mul_left ?_ _
    simp only [hf]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mem_ball, dist_eq_norm] at hw
    have hA := norm_one_sub_pos hζ hz1
    have h1 : 1 - ‖ζ‖ ≤ ‖1 - conj ζ * z‖ := by
      have := norm_sub_norm_le 1 (conj ζ * z)
      rw [norm_one, norm_mul, RCLike.norm_conj] at this
      nlinarith [norm_nonneg ζ, norm_nonneg z]
    have h2 : ‖1 - conj w * z‖ ≤ 5 / 4 * ‖1 - conj ζ * z‖ := by
      have h3 : 1 - conj w * z = (1 - conj ζ * z) + conj (ζ - w) * z := by
        rw [map_sub]; ring
      have h4 : ‖conj (ζ - w) * z‖ ≤ r := by
        rw [norm_mul, RCLike.norm_conj, norm_sub_rev]
        exact (mul_le_of_le_one_right (norm_nonneg _) hz1).trans hw.le
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      linarith
    have hw1 : ‖w‖ < 1 := by
      have := norm_le_norm_add_norm_sub' w ζ
      linarith
    have hB := norm_one_sub_pos (mem_ball_zero_iff.2 hw1) hz1
    have h5 := pow_le_pow_left₀ hB.le h2 2
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
      (by positivity), one_mul]
    linarith
  calc f ζ = f ζ * c * volume (ball ζ r) := by
        rw [OC.volume_ball_complex ζ hr0.le, mul_assoc, hc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
    _ = ∫⁻ _ in ball ζ r, f ζ * c := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ w in ball ζ r, ENNReal.ofReal (25 / 16) * f w * c :=
        setLIntegral_mono' measurableSet_ball hb

/-- The integral in `ζ` of the mean values of `f`, for a measure whose masses on the discs `D_w`
are bounded by their areas. -/
private lemma lintegral_indicator_mean_le {ν : Measure ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hae : ∀ᵐ ζ ∂ν, ζ ∈ ZB.disc)
    (hν : ∀ z ∈ ZB.disc, ν (halfDisc z) ≤ ENNReal.ofReal C * volume (halfDisc z))
    (f : ℂ → ℝ≥0∞) (w : ℂ) :
    ∫⁻ ζ, {p : ℂ × ℂ | dist p.2 p.1 < (1 - ‖p.1‖) / 4}.indicator
        (fun p ↦ ENNReal.ofReal (25 / 16) * f p.2 *
          ENNReal.ofReal ((π * ((1 - ‖p.1‖) / 4) ^ 2)⁻¹)) (ζ, w) ∂ν ≤
      ZB.disc.indicator (fun w ↦ ENNReal.ofReal (625 / 64 * C) * f w) w := by
  set T : Set (ℂ × ℂ) := {p | dist p.2 p.1 < (1 - ‖p.1‖) / 4}
  set F : ℂ × ℂ → ℝ≥0∞ := T.indicator fun p ↦
    ENNReal.ofReal (25 / 16) * f p.2 * ENNReal.ofReal ((π * ((1 - ‖p.1‖) / 4) ^ 2)⁻¹) with hF
  by_cases hw : w ∈ ZB.disc
  swap
  · rw [indicator_of_notMem hw]
    refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [hae] with ζ hζ
    refine indicator_of_notMem (fun h ↦ hw ?_) _
    have h : dist w ζ < (1 - ‖ζ‖) / 4 := h
    rw [dist_eq_norm] at h
    have h1 := norm_le_norm_add_norm_sub' w ζ
    have := mem_ball_zero_iff.1 hζ
    exact mem_ball_zero_iff.2 (by linarith)
  rw [indicator_of_mem hw]
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  set c : ℝ≥0∞ := ENNReal.ofReal (25 / (π * (1 - ‖w‖) ^ 2)) with hc
  have hpos : 0 < 1 - ‖w‖ := by linarith
  have hb : ∀ᵐ ζ ∂ν, F (ζ, w) ≤
      (halfDisc w).indicator (fun _ ↦ ENNReal.ofReal (25 / 16) * f w * c) ζ := by
    filter_upwards [hae] with ζ hζ
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    by_cases h : (ζ, w) ∈ T
    swap
    · rw [hF, indicator_of_notMem h]; exact zero_le
    have h' : ‖w - ζ‖ < (1 - ‖ζ‖) / 4 := by rw [← dist_eq_norm]; exact h
    have h1 := norm_le_norm_add_norm_sub' w ζ
    have h2 := norm_le_norm_add_norm_sub' ζ w
    rw [norm_sub_rev] at h2
    have hm : ζ ∈ halfDisc w := by
      rw [halfDisc, mem_ball, dist_eq_norm, norm_sub_rev]
      linarith
    rw [hF, indicator_of_mem h, indicator_of_mem hm]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have h3 : 1 - ‖w‖ ≤ 5 / 4 * (1 - ‖ζ‖) := by linarith
    have h4 := pow_le_pow_left₀ hpos.le h3 2
    have : 0 < 1 - ‖ζ‖ := by linarith
    have := Real.pi_pos
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le]
  refine (lintegral_mono_ae hb).trans ?_
  have hmh : MeasurableSet (halfDisc w) := measurableSet_ball
  rw [lintegral_indicator_const hmh]
  refine (mul_le_mul_right (hν w hw) _).trans_eq ?_
  rw [halfDisc, OC.volume_ball_complex w (by positivity), hc]
  rw [mul_comm (ENNReal.ofReal (25 / 16)) (f w), mul_comm (ENNReal.ofReal (625 / 64 * C)) (f w),
    mul_assoc, mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (p := C) hC, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have := Real.pi_ne_zero
  have := hpos.ne'
  field_simp
  ring

/-- A measure of the disc whose masses on the discs `D_z` are bounded by their areas integrates
`|1 - ζ̄ z|⁻²` up to a logarithm. -/
theorem lintegral_inv_sq_le_of_halfDisc : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν : Measure ℂ) (C : ℝ), 0 ≤ C →
    ν ZB.discᶜ = 0 →
    (∀ z ∈ ZB.disc, ν (halfDisc z) ≤ ENNReal.ofReal C * volume (halfDisc z)) →
    ∀ z ∈ ZB.disc, ∫⁻ ζ, ENNReal.ofReal ((‖1 - conj ζ * z‖ ^ 2)⁻¹) ∂ν ≤
      ENNReal.ofReal (K * C * Real.log (Real.exp 1 / ZB.rho z)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := lintegral_disc_inv_sq_le
  refine ⟨625 / 64 * C₀, by positivity, fun ν C hC hν0 hν z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hsf : SigmaFinite ν := sigmaFinite_of_halfDisc hν0 fun q hq ↦
    (hν q hq).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  set f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((‖1 - conj w * z‖ ^ 2)⁻¹)
  have hfm : Measurable f := by fun_prop
  set T : Set (ℂ × ℂ) := {p | dist p.2 p.1 < (1 - ‖p.1‖) / 4}
  have hTm : MeasurableSet T := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  set F : ℂ × ℂ → ℝ≥0∞ := T.indicator fun p ↦
    ENNReal.ofReal (25 / 16) * f p.2 * ENNReal.ofReal ((π * ((1 - ‖p.1‖) / 4) ^ 2)⁻¹)
  have hFm : Measurable F := Measurable.indicator (by fun_prop) hTm
  have hae : ∀ᵐ ζ ∂ν, ζ ∈ ZB.disc := ae_iff.2 hν0
  -- the value at `ζ` is bounded by a mean
  have mean : ∀ ζ ∈ ZB.disc, f ζ ≤ ∫⁻ w, F (ζ, w) := by
    intro ζ hζ
    have e : (fun w ↦ F (ζ, w)) = (ball ζ ((1 - ‖ζ‖) / 4)).indicator fun w ↦
        ENNReal.ofReal (25 / 16) * f w * ENNReal.ofReal ((π * ((1 - ‖ζ‖) / 4) ^ 2)⁻¹) := rfl
    rw [e, lintegral_indicator measurableSet_ball]
    exact inv_sq_le_setLIntegral_ball hz1.le hζ
  -- the integral in `ζ`
  have inner : ∀ w, ∫⁻ ζ, F (ζ, w) ∂ν ≤
      ZB.disc.indicator (fun w ↦ ENNReal.ofReal (625 / 64 * C) * f w) w :=
    lintegral_indicator_mean_le hC hae hν f
  have le1 : ∫⁻ ζ, f ζ ∂ν ≤ ∫⁻ ζ, (∫⁻ w, F (ζ, w)) ∂ν :=
    lintegral_mono_ae (hae.mono fun ζ hζ ↦ mean ζ hζ)
  have eq1 : ∫⁻ ζ, (∫⁻ w, F (ζ, w)) ∂ν = ∫⁻ w, ∫⁻ ζ, F (ζ, w) ∂ν :=
    lintegral_lintegral_swap (f := fun ζ w ↦ F (ζ, w)) hFm.aemeasurable
  refine le1.trans (eq1.le.trans ?_)
  calc ∫⁻ w, ∫⁻ ζ, F (ζ, w) ∂ν
    _ ≤ ∫⁻ w, ZB.disc.indicator (fun w ↦ ENNReal.ofReal (625 / 64 * C) * f w) w :=
        lintegral_mono inner
    _ = ENNReal.ofReal (625 / 64 * C) * ∫⁻ w in ZB.disc, f w := by
        have hD : MeasurableSet ZB.disc := measurableSet_ball
        rw [lintegral_indicator hD, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (625 / 64 * C) *
          ENNReal.ofReal (C₀ * Real.log (Real.exp 1 / ZB.rho z)) := mul_le_mul_right (h₀ z hz) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

private theorem real_left {x y a : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (ha : 0 < a) (hxa : x ≤ 2 * a) :
    x ^ 3 / a ^ 3 * y ≤ 2 * (a ^ 2)⁻¹ * (min x y / max x y) := by
  have key : x ^ 3 * y * max x y ≤ 2 * a * min x y := by
    rcases le_total y x with h | h
    · rw [max_eq_left h, min_eq_right h]
      have h1 : x ^ 3 * x ≤ x := by
        rw [← pow_succ]
        exact pow_le_of_le_one hx.le hx1 (by norm_num)
      calc x ^ 3 * y * x = y * (x ^ 3 * x) := by ring
        _ ≤ y * (2 * a) := mul_le_mul_of_nonneg_left (h1.trans hxa) hy.le
        _ = _ := by ring
    · rw [max_eq_right h, min_eq_left h]
      have h1 : x ^ 2 * y ^ 2 ≤ x :=
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy.le hy1)).trans
          (pow_le_of_le_one hx.le hx1 two_ne_zero)
      calc x ^ 3 * y * y = (x ^ 2 * y ^ 2) * x := by ring
        _ ≤ 2 * a * x := mul_le_mul_of_nonneg_right (h1.trans hxa) hx.le
  have : 0 < max x y := lt_max_of_lt_left hx
  rw [div_mul_eq_mul_div, show 2 * (a ^ 2)⁻¹ * (min x y / max x y) =
    2 * min x y / (a ^ 2 * max x y) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key (sq_nonneg a)
  linear_combination this

private theorem real_mixed {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hxa : x ≤ 2 * a) (hyb : y ≤ 2 * b) :
    x ^ 2 / a ^ 3 * (y ^ 2 / b ^ 3) ≤
      16 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹) * (min x y / max x y) := by
  wlog h : x ≤ y generalizing x y a b
  · have := this hy hx hb ha hyb hxa (le_of_not_ge h)
    rwa [mul_comm, add_comm, min_comm, max_comm] at this
  rw [min_eq_left h, max_eq_right h]
  have key : x * y ^ 3 ≤ 16 * (a * b ^ 3) := by
    calc x * y ^ 3 ≤ (2 * a) * (2 * b) ^ 3 :=
          mul_le_mul hxa (pow_le_pow_left₀ hy.le hyb 3) (by positivity) (by positivity)
      _ = _ := by ring
  have key' : x * y ^ 3 ≤ 16 * (a * b ^ 3 + a ^ 3 * b) :=
    key.trans (by have : 0 ≤ a ^ 3 * b := by positivity
                  linarith)
  rw [div_mul_div_comm, show 16 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹) * (x / y) =
    16 * (a ^ 2 + b ^ 2) * x / (a ^ 2 * b ^ 2 * y) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key' (show 0 ≤ x * a ^ 2 * b ^ 2 by positivity)
  linear_combination this

/-- The integral of `|1 - ζ̄_j z|⁻²` against a measure satisfying the cylinder condition. -/
private lemma lintegral_inv_sq_marginal_le {K D : ℝ}
    (hKν : ∀ (ν : Measure ℂ) (C : ℝ), 0 ≤ C → ν ZB.discᶜ = 0 →
      (∀ z ∈ ZB.disc, ν (halfDisc z) ≤ ENNReal.ofReal C * volume (halfDisc z)) →
      ∀ z ∈ ZB.disc, ∫⁻ ζ, ENNReal.ofReal ((‖1 - conj ζ * z‖ ^ 2)⁻¹) ∂ν ≤
        ENNReal.ofReal (K * C * Real.log (Real.exp 1 / ZB.rho z)))
    (hD0 : 0 ≤ D) {μ : Measure (ℂ × ℂ)} (hμσ : ∀ᵐ ζ ∂μ, ζ ∈ (ZB.bidisc : Set (ℂ × ℂ)))
    (hcyl : ∀ z ∈ ZB.disc, μ ((ZB.disc ×ˢ halfDisc z) ∪ (halfDisc z ×ˢ ZB.disc)) ≤
      ENNReal.ofReal D * volume (halfDisc z))
    {π' : ℂ × ℂ → ℂ} (hπ : Measurable π') (hπD : ∀ ζ ∈ ZB.bidisc, π' ζ ∈ ZB.disc)
    (hπS : ∀ z ∈ ZB.disc, ∀ ζ ∈ ZB.bidisc, π' ζ ∈ halfDisc z →
      ζ ∈ (ZB.disc ×ˢ halfDisc z) ∪ (halfDisc z ×ˢ ZB.disc))
    {z : ℂ} (hz : z ∈ ZB.disc) :
    ∫⁻ ζ, ENNReal.ofReal ((‖1 - conj (π' ζ) * z‖ ^ 2)⁻¹) ∂μ ≤
      ENNReal.ofReal (K * D * Real.log (Real.exp 1 / ZB.rho z)) := by
  have h0 : (μ.map π') ZB.discᶜ = 0 := by
    rw [Measure.map_apply hπ (show MeasurableSet ZB.disc from measurableSet_ball).compl]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hμσ] with ζ hζ h using h (hπD ζ hζ)
  have h1 : ∀ z ∈ ZB.disc, (μ.map π') (halfDisc z) ≤
      ENNReal.ofReal D * volume (halfDisc z) := by
    intro z hz
    rw [Measure.map_apply hπ (show MeasurableSet (halfDisc z) from measurableSet_ball)]
    refine le_trans (measure_mono_ae ?_) (hcyl z hz)
    filter_upwards [hμσ] with ζ hζ h using hπS z hz ζ hζ h
  have := hKν (μ.map π') D hD0 h0 h1 z hz
  rwa [lintegral_map (by fun_prop) hπ] at this

/-- The pointwise bound of the kernel of the condition on `θ₁₂` by the two marginals. -/
private lemma mixed_kernel_le (hH : ZB.IsDensity Θ σ H) {z ζ : ℂ × ℂ} (hζ : ζ ∈ ZB.bidisc)
    (hz1 : ‖z.1‖ ≤ 1) (hz2 : ‖z.2‖ ≤ 1) :
    ENNReal.ofReal (ZB.rho ζ.1 ^ 2 / ‖1 - conj ζ.1 * z.1‖ ^ 3 *
        (ZB.rho ζ.2 ^ 2 / ‖1 - conj ζ.2 * z.2‖ ^ 3)) * ‖H 0 1 ζ‖ₑ ≤
      ENNReal.ofReal 16 * (ENNReal.ofReal (deltaTop ζ / deltaDist ζ) *
        (‖H 0 0 ζ‖ₑ + ‖H 1 1 ζ‖ₑ) *
        (ENNReal.ofReal ((‖1 - conj ζ.1 * z.1‖ ^ 2)⁻¹) +
          ENNReal.ofReal ((‖1 - conj ζ.2 * z.2‖ ^ 2)⁻¹))) := by
  have r1 := rho_pos_of_mem hζ.1
  have r2 := rho_pos_of_mem hζ.2
  have a1 := norm_one_sub_pos hζ.1 hz1
  have a2 := norm_one_sub_pos hζ.2 hz2
  have : 0 ≤ deltaTop ζ / deltaDist ζ :=
    div_nonneg (le_min r1.le r2.le) (le_max_of_le_left r1.le)
  have hH01 : ‖H 0 1 ζ‖ₑ ≤ ‖H 0 0 ζ‖ₑ + ‖H 1 1 ζ‖ₑ := by
    have : ‖H 0 1 ζ‖ ≤ ‖H 0 0 ζ‖ + ‖H 1 1 ζ‖ := by
      have := hH.norm_sq_le ζ
      nlinarith [norm_nonneg (H 0 1 ζ), norm_nonneg (H 0 0 ζ), norm_nonneg (H 1 1 ζ)]
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal this
  have key := ENNReal.ofReal_le_ofReal
    (real_mixed r1 r2 a1 a2 (rho_le_two_mul hζ.1 hz1) (rho_le_two_mul hζ.2 hz2))
  refine (mul_le_mul' key hH01).trans_eq ?_
  rw [ENNReal.ofReal_mul (p := 16 * _) (by positivity),
    ENNReal.ofReal_mul (p := 16) (by norm_num),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [deltaTop, deltaDist]
  ring

/-- The pointwise bound of the kernel of the condition on `θ₁₁`. -/
private lemma left_kernel_le {z : ℂ} {ζ : ℂ × ℂ} (hζ : ζ ∈ ZB.bidisc) (hz1 : ‖z‖ ≤ 1) :
    ENNReal.ofReal (ZB.rho ζ.1 ^ 3 / ‖1 - conj ζ.1 * z‖ ^ 3 * ZB.rho ζ.2) * ‖H 0 0 ζ‖ₑ ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal (deltaTop ζ / deltaDist ζ) *
        (‖H 0 0 ζ‖ₑ + ‖H 1 1 ζ‖ₑ) * ENNReal.ofReal ((‖1 - conj ζ.1 * z‖ ^ 2)⁻¹)) := by
  have r1 := rho_pos_of_mem hζ.1
  have r2 := rho_pos_of_mem hζ.2
  have a := norm_one_sub_pos hζ.1 hz1
  have : 0 ≤ deltaTop ζ / deltaDist ζ :=
    div_nonneg (le_min r1.le r2.le) (le_max_of_le_left r1.le)
  have key := ENNReal.ofReal_le_ofReal (real_left r1 (rho_le_one _) r2 (rho_le_one _) a
    (rho_le_two_mul hζ.1 hz1))
  refine (mul_le_mul' key (le_self_add : ‖H 0 0 ζ‖ₑ ≤ _ + ‖H 1 1 ζ‖ₑ)).trans_eq ?_
  rw [ENNReal.ofReal_mul (p := 2 * _) (by positivity),
    ENNReal.ofReal_mul (p := 2) (by norm_num)]
  simp only [deltaTop, deltaDist]
  ring

/-- The pointwise bound of the kernel of the condition on `θ₂₂`. -/
private lemma right_kernel_le {z : ℂ} {ζ : ℂ × ℂ} (hζ : ζ ∈ ZB.bidisc) (hz1 : ‖z‖ ≤ 1) :
    ENNReal.ofReal (ZB.rho ζ.2 ^ 3 / ‖1 - conj ζ.2 * z‖ ^ 3 * ZB.rho ζ.1) * ‖H 1 1 ζ‖ₑ ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal (deltaTop ζ / deltaDist ζ) *
        (‖H 0 0 ζ‖ₑ + ‖H 1 1 ζ‖ₑ) * ENNReal.ofReal ((‖1 - conj ζ.2 * z‖ ^ 2)⁻¹)) := by
  have r1 := rho_pos_of_mem hζ.1
  have r2 := rho_pos_of_mem hζ.2
  have a := norm_one_sub_pos hζ.2 hz1
  have : 0 ≤ deltaTop ζ / deltaDist ζ :=
    div_nonneg (le_min r1.le r2.le) (le_max_of_le_left r1.le)
  have key := ENNReal.ofReal_le_ofReal (real_left r2 (rho_le_one _) r1 (rho_le_one _) a
    (rho_le_two_mul hζ.2 hz1))
  rw [min_comm, max_comm] at key
  refine (mul_le_mul' key (le_add_self : ‖H 1 1 ζ‖ₑ ≤ ‖H 0 0 ζ‖ₑ + _)).trans_eq ?_
  rw [ENNReal.ofReal_mul (p := 2 * _) (by positivity),
    ENNReal.ofReal_mul (p := 2) (by norm_num)]
  simp only [deltaTop, deltaDist]
  ring

/-- The cylinder condition implies the kernel conditions with `α = 1`. -/
theorem kernelCondition_of_cylinderCondition (hH : ZB.IsDensity Θ σ H) {C : ℝ}
    (h : CylinderCondition σ H C) : ∃ C', KernelCondition 1 σ H C' := by
  obtain ⟨K, hK, hKν⟩ := lintegral_inv_sq_le_of_halfDisc
  have hσ : ∀ᵐ ζ ∂σ, ζ ∈ (ZB.bidisc : Set (ℂ × ℂ)) := ae_iff.2 hH.measure_compl
  have hm : ∀ j k, Measurable fun ζ ↦ ‖H j k ζ‖ₑ := fun j k ↦ (hH.measurable j k).eNorm
  set D : ℝ := max C 0
  have : 0 ≤ D := le_max_right _ _
  set W : ℂ × ℂ → ℝ≥0∞ := fun ζ ↦
    ENNReal.ofReal (deltaTop ζ / deltaDist ζ) * (‖H 0 0 ζ‖ₑ + ‖H 1 1 ζ‖ₑ)
  have hrho : Continuous ZB.rho := by unfold ZB.rho; fun_prop
  have hWm : Measurable W := by
    have h1 : Measurable deltaTop :=
      ((hrho.comp continuous_fst).min (hrho.comp continuous_snd)).measurable
    have h2 : Measurable deltaDist :=
      ((hrho.comp continuous_fst).max (hrho.comp continuous_snd)).measurable
    exact ((h1.div h2).ennreal_ofReal).mul ((hm 0 0).add (hm 1 1))
  set μ : Measure (ℂ × ℂ) := σ.withDensity W with hμ
  have hμσ : ∀ᵐ ζ ∂μ, ζ ∈ (ZB.bidisc : Set (ℂ × ℂ)) :=
    (withDensity_absolutelyContinuous σ W).ae_le hσ
  have hD : MeasurableSet ZB.disc := measurableSet_ball
  -- the two marginals
  have hcyl : ∀ z ∈ ZB.disc, μ ((ZB.disc ×ˢ halfDisc z) ∪ (halfDisc z ×ˢ ZB.disc)) ≤
      ENNReal.ofReal D * volume (halfDisc z) := by
    intro z hz
    have hh : MeasurableSet (halfDisc z) := measurableSet_ball
    rw [hμ, withDensity_apply _ ((hD.prod hh).union (hh.prod hD))]
    exact (h z hz).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  have marg : ∀ π' : ℂ × ℂ → ℂ, Measurable π' → (∀ ζ ∈ ZB.bidisc, π' ζ ∈ ZB.disc) →
      (∀ z ∈ ZB.disc, ∀ ζ ∈ ZB.bidisc, π' ζ ∈ halfDisc z →
        ζ ∈ (ZB.disc ×ˢ halfDisc z) ∪ (halfDisc z ×ˢ ZB.disc)) →
      ∀ z ∈ ZB.disc, ∫⁻ ζ, ENNReal.ofReal ((‖1 - conj (π' ζ) * z‖ ^ 2)⁻¹) ∂μ ≤
        ENNReal.ofReal (K * D * Real.log (Real.exp 1 / ZB.rho z)) :=
    fun _ hπ hπD hπS _ hz ↦
      lintegral_inv_sq_marginal_le hKν (le_max_right _ _) hμσ hcyl hπ hπD hπS hz
  have m1 := marg Prod.fst measurable_fst (fun _ h ↦ h.1) (fun _ _ ζ hζ h ↦ Or.inr ⟨h, hζ.2⟩)
  have m2 := marg Prod.snd measurable_snd (fun _ h ↦ h.2) (fun _ _ ζ hζ h ↦ Or.inl ⟨hζ.1, h⟩)
  have toμ : ∀ G : ℂ × ℂ → ℝ≥0∞, Measurable G →
      ∫⁻ ζ, G ζ ∂μ = ∫⁻ ζ, W ζ * G ζ ∂σ := fun G hG ↦
    lintegral_withDensity_eq_lintegral_mul σ hWm hG
  set f : ℂ → ℂ → ℝ≥0∞ := fun z ζ ↦ ENNReal.ofReal ((‖1 - conj ζ * z‖ ^ 2)⁻¹)
  have hfm : ∀ z, Measurable (f z) := fun z ↦ by fun_prop
  -- common estimate
  have fin : ∀ (F : ℂ × ℂ → ℝ≥0∞) (c : ℝ) (G : ℂ × ℂ → ℝ≥0∞), 0 ≤ c → Measurable G →
      (∀ ζ ∈ ZB.bidisc, F ζ ≤ ENNReal.ofReal c * (W ζ * G ζ)) →
      ∫⁻ ζ, F ζ ∂σ ≤ ENNReal.ofReal c * ∫⁻ ζ, G ζ ∂μ := by
    intro F c G _ hG hFG
    rw [toμ G hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (hσ.mono hFG)
  have e3 : ∀ x : ℝ, x ^ ((1 : ℝ) + 2) = x ^ 3 := fun x ↦ by
    rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : ∀ x : ℝ, x ^ ((1 : ℝ) + 1) = x ^ 2 := fun x ↦ by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have final : ∀ (I : ℝ≥0∞) (c L : ℝ), 0 ≤ c → c ≤ 32 → 0 ≤ L →
      I ≤ ENNReal.ofReal c * ENNReal.ofReal (K * D * L) → I ≤ ENNReal.ofReal (32 * K * D * L) := by
    intro I c L hc hc32 hL hI
    refine hI.trans ?_
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ K * D * L := by positivity
    nlinarith
  have hlog : ∀ z ∈ ZB.disc, 0 ≤ Real.log (Real.exp 1 / ZB.rho z) := by
    intro z hz
    have r := rho_pos_of_mem hz
    rw [Real.log_div (Real.exp_pos _).ne' r.ne', Real.log_exp]
    linarith [Real.log_nonpos r.le (rho_le_one z)]
  refine ⟨32 * K * D, fun z hz he ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz1 := (mem_ball_zero_iff.1 hz.1).le
    have hz2 := (mem_ball_zero_iff.1 hz.2).le
    have h1 : mixedIntegral 1 σ H z ≤ ENNReal.ofReal 16 *
        ∫⁻ ζ, (f z.1 ζ.1 + f z.2 ζ.2) ∂μ := by
      refine fin _ 16 (fun ζ ↦ f z.1 ζ.1 + f z.2 ζ.2) (by norm_num) (by fun_prop) fun ζ hζ ↦ ?_
      rw [e2, e2, e3, e3]
      exact mixed_kernel_le hH hζ hz1 hz2
    have hsum : ∫⁻ ζ, (f z.1 ζ.1 + f z.2 ζ.2) ∂μ ≤
        ENNReal.ofReal (2 * (K * D * Real.log (Real.exp 1 / ZB.rho z.1))) := by
      have hρ : ZB.rho z.2 = ZB.rho z.1 := by rw [ZB.rho, ZB.rho, he]
      have hL := hlog _ hz.1
      rw [lintegral_add_left (by fun_prop), two_mul,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add (m1 _ hz.1) ?_
      rw [← hρ]
      exact m2 _ hz.2
    have h2 := h1.trans (mul_le_mul_right hsum _)
    rw [← ENNReal.ofReal_mul (by norm_num)] at h2
    refine h2.trans_eq ?_
    congr 1
    ring
  · have hz1 := (mem_ball_zero_iff.1 hz).le
    refine final _ 2 _ (by norm_num) (by norm_num) (hlog z hz) ?_
    refine (fin _ 2 (fun ζ ↦ f z ζ.1) (by norm_num) (by fun_prop) fun ζ hζ ↦ ?_).trans
      (mul_le_mul_right (m1 z hz) _)
    rw [e3, e3, Real.rpow_one]
    exact left_kernel_le hζ hz1
  · have hz1 := (mem_ball_zero_iff.1 hz).le
    refine final _ 2 _ (by norm_num) (by norm_num) (hlog z hz) ?_
    refine (fin _ 2 (fun ζ ↦ f z ζ.2) (by norm_num) (by fun_prop) fun ζ hζ ↦ ?_).trans
      (mul_le_mul_right (m2 z hz) _)
    rw [e3, e3, Real.rpow_one]
    exact right_kernel_le hζ hz1

/-- **Theorem 3.4.** -/
theorem theorem3_4 (hH : ZB.IsDensity Θ σ H) {C : ℝ} (h : CylinderCondition σ H C) :
    ∃ u, ZB.IsSolution Θ u ∧ GrowthBound u := by
  obtain ⟨C', hC'⟩ := kernelCondition_of_cylinderCondition hH h
  exact proposition3_2 hH hC'

end Tesi.Growth
