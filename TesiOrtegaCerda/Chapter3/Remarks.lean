/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Disc.Potential

/-!
# Chapter 3 of the thesis: claims stated without a number

The asymptotics of the normalising constant `c_r = BOC.xiConst r` of the kernel `ξ_r` of §3.

## Implementation notes

* CORRECTION (§3, constant `c_r`): the invariant measure is `dm / (π (1 - |z|²)²)`, so the radial
  density is `(1 - ρ²)⁻²` and not `(1 - ρ²)²`; the closed formula printed for `c_r` is wrong.
  The limit `c_r / log (1 / (1 - r)) → 1` is right.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Tesi.Chapter3

/-- `c_r` differs from `log (1 / (1 - r))` by a bounded quantity. -/
private theorem xiConst_bounds {r : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) :
    Real.log (1 / (1 - r)) + Real.log (3 / 8) ≤ BOC.xiConst r ∧
      BOC.xiConst r ≤ Real.log (1 / (1 - r)) + Real.log 3 := by
  have hr2 : (1 / 4 : ℝ) < r ^ 2 := by nlinarith
  have hr21 : r ^ 2 < 1 := by nlinarith
  have hmem : ∀ t ∈ Icc (1 / 4 : ℝ) (r ^ 2), 0 < t ∧ 0 < 1 - t := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hξ : IntervalIntegrable BOC.xiDensity volume (1 / 4) (r ^ 2) :=
    (BOC.continuousOn_xiDensity (by norm_num) hr21).intervalIntegrable_of_Icc hr2.le
  have hc1 : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (Icc (1 / 4) (r ^ 2)) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ (hmem t ht).2.ne'
  have hc0 : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc (1 / 4) (r ^ 2)) :=
    continuousOn_id.inv₀ fun t ht ↦ (hmem t ht).1.ne'
  have hFTC1 : ∫ t in (1 / 4 : ℝ)..r ^ 2, (1 - t)⁻¹ =
      Real.log (3 / 4) - Real.log (1 - r ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ -Real.log (1 - t)) (fun t ht ↦ ?_) (hc1.intervalIntegrable_of_Icc hr2.le)]
    · norm_num
      ring
    rw [uIcc_of_le hr2.le] at ht
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    refine (h1.log (hmem t ht).2.ne').fun_neg.congr_deriv ?_
    ring
  have hFTC0 : ∫ t in (1 / 4 : ℝ)..r ^ 2, t⁻¹ = Real.log (r ^ 2) - Real.log (1 / 4) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.log) (fun t ht ↦ ?_) (hc0.intervalIntegrable_of_Icc hr2.le)
    rw [uIcc_of_le hr2.le] at ht
    exact Real.hasDerivAt_log (hmem t ht).1.ne'
  have hlow : ∫ t in (1 / 4 : ℝ)..r ^ 2, (1 - t)⁻¹ ≤ BOC.xiConst r := by
    rw [BOC.xiConst_eq hr hr1]
    refine intervalIntegral.integral_mono_on hr2.le (hc1.intervalIntegrable_of_Icc hr2.le) hξ
      fun t ht ↦ ?_
    obtain ⟨h0, h1⟩ := hmem t ht
    have h2 := Real.one_sub_inv_le_log_of_pos (one_div_pos.2 h0)
    rw [one_div, inv_inv, ← one_div] at h2
    rw [BOC.xiDensity, le_div_iff₀ (pow_pos h1 2)]
    refine le_of_eq_of_le ?_ h2
    have := h1.ne'
    field_simp
  have hup : BOC.xiConst r ≤ ∫ t in (1 / 4 : ℝ)..r ^ 2, (t⁻¹ + (1 - t)⁻¹) := by
    rw [BOC.xiConst_eq hr hr1]
    refine intervalIntegral.integral_mono_on hr2.le hξ
      ((hc0.add hc1).intervalIntegrable_of_Icc hr2.le) fun t ht ↦ ?_
    obtain ⟨h0, h1⟩ := hmem t ht
    have h2 := Real.log_le_sub_one_of_pos (one_div_pos.2 h0)
    rw [BOC.xiDensity, div_le_iff₀ (pow_pos h1 2)]
    refine h2.trans_eq ?_
    have := h0.ne'
    have := h1.ne'
    field_simp
    ring
  rw [intervalIntegral.integral_add (hc0.intervalIntegrable_of_Icc hr2.le)
    (hc1.intervalIntegrable_of_Icc hr2.le), hFTC0, hFTC1] at hup
  rw [hFTC1] at hlow
  have h3 : 0 < 1 - r := by linarith
  have h4 : 0 < 1 - r ^ 2 := by linarith
  have hL : Real.log (1 / (1 - r)) = -Real.log (1 - r) := by rw [one_div, Real.log_inv]
  constructor
  · have h5 : Real.log (1 - r ^ 2) ≤ Real.log 2 + Real.log (1 - r) := by
      rw [← Real.log_mul two_ne_zero h3.ne']
      exact Real.log_le_log h4 (by nlinarith [sq_nonneg (1 - r)])
    have h6 : Real.log (3 / 8) = Real.log (3 / 4) - Real.log 2 := by
      rw [← Real.log_div (by norm_num) two_ne_zero]
      norm_num
    linarith
  · have h5 : Real.log (r ^ 2) - Real.log (1 - r ^ 2) ≤ -Real.log (1 - r) := by
      rw [← Real.log_div (by positivity) h4.ne', ← Real.log_inv]
      refine Real.log_le_log (div_pos (by positivity) h4) ?_
      rw [inv_eq_one_div, div_le_div_iff₀ h4 h3]
      nlinarith [mul_nonneg h3.le (show 0 ≤ 1 + r - r ^ 2 by nlinarith)]
    have h6 : Real.log 3 = Real.log (3 / 4) - Real.log (1 / 4) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    linarith

/-- **§3, the constant `c_r`**: `c_r / log (1 / (1 - r)) → 1` as `r → 1`. -/
theorem xiConst_div_log_tendsto :
    Tendsto (fun r : ℝ ↦ BOC.xiConst r / Real.log (1 / (1 - r))) (𝓝[<] 1) (𝓝 1) := by
  have hL : Tendsto (fun r : ℝ ↦ Real.log (1 / (1 - r))) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0 (sub_self (1 : ℝ))).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
        exact sub_pos.2 hr
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp h1.inv_tendsto_nhdsGT_zero
  have hlim : ∀ C : ℝ, Tendsto (fun r : ℝ ↦ 1 + C / Real.log (1 / (1 - r))) (𝓝[<] 1) (𝓝 1) :=
    fun C ↦ by simpa using tendsto_const_nhds.add (hL.const_div_atTop C)
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      1 + Real.log (3 / 8) / Real.log (1 / (1 - r)) ≤
          BOC.xiConst r / Real.log (1 / (1 - r)) ∧
        BOC.xiConst r / Real.log (1 / (1 - r)) ≤ 1 + Real.log 3 / Real.log (1 / (1 - r)) := by
    filter_upwards [hL.eventually_gt_atTop 0,
      Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r h0 hr
    obtain ⟨h1, h2⟩ := xiConst_bounds hr.1 hr.2
    rw [one_add_div h0.ne', one_add_div h0.ne']
    exact ⟨div_le_div_of_nonneg_right h1 h0.le, div_le_div_of_nonneg_right h2 h0.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim _) (hlim _)
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

end Tesi.Chapter3
