/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates

/-!
# Gaussian integrals and Gaussian sums over separated sets

The Gaussian integral over `ℂ` and the bound for `∑_{γ ∈ Γ} exp(-α |z - γ|²)` over an
`η`-separated set `Γ`, used for Proposition 4 (`NonstrictDensity.lean`), Lemma 5
(`InterpStability.lean`) and the sufficiency proofs (`Sufficiency`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- The Gaussian integral `∫_ℂ exp(-a|z-γ|²) = π/a`. -/
lemma lintegral_exp_neg_mul_normSq (a : ℝ) (ha : 0 < a) (γ : ℂ) :
    ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-a * ‖z - γ‖ ^ 2)) = ENNReal.ofReal (Real.pi / a) := by
  have hpolar := BOC.lintegral_comp_normSq_sub γ (F := fun t ↦ ENNReal.ofReal (Real.exp (-a * t)))
    (by fun_prop)
  rw [hpolar]
  have hsup : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t)) =
      ⨆ n : ℕ, ∫⁻ t in Ioo (0 : ℝ) n, ENNReal.ofReal (Real.exp (-a * t)) := by
    let gI : ℕ → ℝ → ℝ≥0∞ := fun n ↦
      (Ioo (0 : ℝ) n).indicator fun t ↦ ENNReal.ofReal (Real.exp (-a * t))
    rw [← lintegral_indicator measurableSet_Ioi]
    have hpt : ∀ t, (Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-a * s))) t =
        ⨆ n : ℕ, gI n t := fun t ↦ by
      by_cases ht : 0 < t
      · obtain ⟨n, hn⟩ := exists_nat_gt t
        exact le_antisymm (le_iSup_of_le n (by simp [gI, ht, hn]))
          (iSup_le fun k ↦ by by_cases hk : t ∈ Ioo (0 : ℝ) k <;> simp [gI, ht, hk])
      · simp [gI, ht]
    rw [lintegral_congr hpt, lintegral_iSup']
    · exact iSup_congr fun n ↦
        lintegral_indicator measurableSet_Ioo (fun t ↦ ENNReal.ofReal (Real.exp (-a * t)))
    · exact fun n ↦ (ENNReal.continuous_ofReal.measurable.comp
        (by fun_prop)).indicator measurableSet_Ioo |>.aemeasurable
    · exact ae_of_all _ fun t n m hnm ↦ by
        by_cases hn : t ∈ Ioo (0 : ℝ) n
        · have hm : t ∈ Ioo (0 : ℝ) m := ⟨hn.1, hn.2.trans_le (Nat.cast_le.mpr hnm)⟩
          simp [gI, hn, hm]
        · simp [gI, hn]
  have hint_eq : ∀ n : ℕ, ∫⁻ t in Ioo (0 : ℝ) n, ENNReal.ofReal (Real.exp (-a * t)) =
      ENNReal.ofReal ((1 - Real.exp (-a * n)) / a) := fun n ↦ by
    have hc : Continuous (fun t : ℝ ↦ Real.exp (-a * t)) :=
      (continuous_const.mul continuous_id).rexp
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(1 / a) * Real.exp (-a * s))
        (Real.exp (-a * t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
        simpa using (hasDerivAt_id t).const_mul (-a)
      convert (h1.exp).const_mul (-(1 / a)) using 1
      field_simp [ha.ne']
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hc.intervalIntegrable _ _)]
    congr 1; simp only [mul_zero, Real.exp_zero]; field_simp [ha.ne']; ring
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-a * n)) / a))
      atTop (𝓝 (ENNReal.ofReal (1 / a))) := by
    have ht1 : Tendsto (fun n : ℕ ↦ Real.exp (-a * n)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ a * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop ha
      have hfun : (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) =
          (fun x : ℝ ↦ Real.exp (-x)) ∘ (fun n : ℕ ↦ a * (n : ℝ)) := by
        ext n; simp [neg_mul]
      rw [hfun]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    have ht2 : Tendsto (fun n : ℕ ↦ (1 - Real.exp (-a * n)) / a) atTop (𝓝 (1 / a)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht1).div_const a
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht2
  have hmono : Monotone fun n : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-a * n)) / a) := fun m n hmn ↦
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hmn])) 1)
      ha.le)
  have hsup_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t)) =
      ENNReal.ofReal (1 / a) := by
    rw [hsup]; simp_rw [hint_eq]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim
  rw [hsup_eq, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1; ring

/-- Gaussian sum bound over an `η`-separated set. -/
lemma gaussian_tsum_le {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (z : ℂ) :
    ∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal (8 * Real.exp (η ^ 2 / 4) / (η ^ 2 * α)) := by
  set c_vol : ℝ := Real.pi * (η / 2) ^ 2
  have hc_vol : 0 < c_vol := by positivity
  have hc_ne0 : ENNReal.ofReal c_vol ≠ 0 := (ENNReal.ofReal_pos.mpr hc_vol).ne'
  have hc_top : ENNReal.ofReal c_vol ≠ ∞ := ENNReal.ofReal_ne_top
  have hF_meas : Measurable (fun w : ℂ ↦ ENNReal.ofReal (Real.exp (-(α / 2) * ‖w - z‖ ^ 2))) := by
    fun_prop
  have hmul : ENNReal.ofReal c_vol *
      ∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (η ^ 2 / 4)) * ENNReal.ofReal (Real.pi / (α / 2)) := by
    rw [← ENNReal.tsum_mul_left]
    calc ∑' γ : Γ, ENNReal.ofReal c_vol * ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2))
        = ∑' γ : Γ, ∫⁻ _w in ball (γ : ℂ) (η / 2),
            ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2)) := by
          refine tsum_congr fun γ ↦ ?_
          rw [setLIntegral_const, BOC.volume_ball_complex _ (half_pos hη).le, mul_comm]
      _ ≤ ∑' γ : Γ, ∫⁻ w in ball (γ : ℂ) (η / 2),
            ENNReal.ofReal (Real.exp (η ^ 2 / 4)) *
              ENNReal.ofReal (Real.exp (-(α / 2) * ‖w - z‖ ^ 2)) := by
          refine tsum_le_tsum fun γ ↦ setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hdw : ‖w - (γ : ℂ)‖ ≤ η / 2 := (mem_ball_iff_norm.mp hw).le
          have htri : ‖w - z‖ ≤ ‖z - (γ : ℂ)‖ + ‖w - (γ : ℂ)‖ := by
            have := dist_triangle z (γ : ℂ) w
            simpa only [dist_eq_norm, norm_sub_rev z w, norm_sub_rev (γ : ℂ) w] using this
          have hsq : ‖w - z‖ ^ 2 ≤ 2 * ‖z - (γ : ℂ)‖ ^ 2 + 2 * (η / 2) ^ 2 := by
            have h1 : (‖z - (γ : ℂ)‖ + ‖w - (γ : ℂ)‖) ^ 2 ≤
                2 * ‖z - (γ : ℂ)‖ ^ 2 + 2 * ‖w - (γ : ℂ)‖ ^ 2 := by
              nlinarith [sq_nonneg (‖z - (γ : ℂ)‖ - ‖w - (γ : ℂ)‖)]
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
              pow_le_pow_left₀ (norm_nonneg _) hdw 2]
          nlinarith [sq_nonneg η]
      _ = ENNReal.ofReal (Real.exp (η ^ 2 / 4)) *
            ∑' γ : Γ, ∫⁻ w in ball (γ : ℂ) (η / 2),
              ENNReal.ofReal (Real.exp (-(α / 2) * ‖w - z‖ ^ 2)) := by
          simp_rw [lintegral_const_mul _ hF_meas]
          rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (Real.exp (η ^ 2 / 4)) *
            ∫⁻ w, ENNReal.ofReal (Real.exp (-(α / 2) * ‖w - z‖ ^ 2)) := by
          gcongr
          exact BOC.tsum_lintegral_ball_le_of_sep hη hsep _ hF_meas
      _ = ENNReal.ofReal (Real.exp (η ^ 2 / 4)) * ENNReal.ofReal (Real.pi / (α / 2)) := by
          rw [lintegral_exp_neg_mul_normSq (α / 2) (by positivity) z]
  calc ∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2))
      = (ENNReal.ofReal c_vol)⁻¹ *
          (ENNReal.ofReal c_vol * ∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_top, one_mul]
    _ ≤ (ENNReal.ofReal c_vol)⁻¹ *
          (ENNReal.ofReal (Real.exp (η ^ 2 / 4)) * ENNReal.ofReal (Real.pi / (α / 2))) := by
        gcongr
    _ = ENNReal.ofReal (8 * Real.exp (η ^ 2 / 4) / (η ^ 2 * α)) := by
        rw [← ENNReal.ofReal_inv_of_pos hc_vol, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [c_vol]
        field_simp [Real.pi_pos.ne', hη.ne', hα.ne']
        ring

/-- Summability of the Gaussian sum over an `η`-separated set. -/
lemma gaussian_summable {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (z : ℂ) :
    Summable (fun γ : Γ ↦ Real.exp (-α * ‖z - γ‖ ^ 2)) := by
  have hne : (∑' γ : Γ, ENNReal.ofReal (Real.exp (-α * ‖z - γ‖ ^ 2))) ≠ ∞ :=
    ((gaussian_tsum_le hη hsep hα hα1 z).trans_lt ENNReal.ofReal_lt_top).ne
  exact (ENNReal.summable_toReal hne).congr fun γ ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- The constant `max (8 e^{η²/4} / η², π)` bounding both the Gaussian sum over an `η`-separated
set and the Gaussian integral, up to the factor `1/ε`. -/
def gaussConst (η : ℝ) : ℝ := max (8 * Real.exp (η ^ 2 / 4) / η ^ 2) Real.pi

/-- `π ≤ gaussConst η`. -/
lemma pi_le_gaussConst (η : ℝ) : Real.pi ≤ gaussConst η := le_max_right _ _

/-- Gaussian sum bound `∑_{γ ∈ Γ} e^{-ε|z-γ|²} ≤ gaussConst η / ε` for `0 < ε ≤ 1`. -/
lemma gaussian_tsum_le_div {Γ : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → η ≤ dist a b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (z : ℂ) :
    ∑' γ : Γ, ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal (gaussConst η / ε) := by
  have h : ∑' γ : Γ, ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal (8 * Real.exp (η ^ 2 / 4) / η ^ 2 / ε) := by
    simpa [mul_comm, mul_assoc, div_eq_mul_inv] using gaussian_tsum_le hη hsep hε hε1 z
  exact h.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (le_max_left _ _) hε.le))

end BD
