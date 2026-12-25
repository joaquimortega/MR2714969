/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic
public import CharpentierOrtegaCerda.Examples.LocalL2

/-!
# Bergman's estimate and the bound `|f((a + b)/2) (a - b)²| ≤ 16 L`

Helpers for the finite-area example and Amar's example (blueprint `M12_Examples.md`, §3.4).
-/

@[expose] public section

open Metric Set MeasureTheory

namespace COC

/-- **Bergman's estimate**: `|f(z)| ≤ 4 L (1 - |z|²)⁻¹` when `‖f‖_{L²(D)} ≤ L`. -/
theorem bergman_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ 4 * L / (1 - ‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set δ : ℝ := 1 - ‖z‖ with hδ
  have hδ0 : 0 < δ := sub_pos.2 hz1
  have hsub : ball z δ ⊆ ball (0 : ℂ) 1 := fun y hy ↦ by
    rw [mem_ball_zero_iff]
    have := mem_ball_iff_norm.1 hy
    calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ < 1 := by linarith
  have h1 := LocalL2.norm_sq_le_lintegral_ball hδ0 (hf.mono hsub)
  have h2 : ENNReal.ofReal (Real.pi * δ ^ 2 * ‖f z‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2) :=
    h1.trans ((lintegral_mono_set hsub).trans hL)
  rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)] at h2
  have hpi := Real.pi_gt_three
  have h3 : ‖f z‖ * δ ≤ 2 * L := by
    by_contra hcon
    push Not at hcon
    nlinarith [norm_nonneg (f z), mul_nonneg (norm_nonneg (f z)) hδ0.le, sq_nonneg (‖f z‖ * δ)]
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [le_div_iff₀ hpos]
  have : 1 - ‖z‖ ^ 2 ≤ 2 * δ := by rw [hδ]; nlinarith [norm_nonneg z]
  calc ‖f z‖ * (1 - ‖z‖ ^ 2) ≤ ‖f z‖ * (2 * δ) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = 2 * (‖f z‖ * δ) := by ring
    _ ≤ 2 * (2 * L) := by gcongr
    _ = 4 * L := by ring

/-- Parallelogram law: for `|a|, |b| ≤ 1`, `|a - b|² ≤ 4 (1 - |(a + b)/2|²)`. -/
theorem norm_sub_sq_le_of_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a - b‖ ^ 2 ≤ 4 * (1 - ‖(a + b) / 2‖ ^ 2) := by
  have hp := parallelogram_law_with_norm ℝ a b
  have h2 : ‖(a + b) / 2‖ = ‖a + b‖ / 2 := by simp
  rw [h2]
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- The midpoint of two points of the unit disc lies in the unit disc. -/
theorem norm_midpoint_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖(a + b) / 2‖ < 1 := by
  have h2 : ‖(a + b) / 2‖ = ‖a + b‖ / 2 := by simp
  rw [h2]
  linarith [norm_add_le a b]

/-- Common bound behind the finite-area and Amar examples:
`|f((a + b)/2) (a - b)²| ≤ 16 L` for `a, b ∈ D`, by Bergman's estimate. -/
theorem norm_mul_sq_sub_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2))
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖f ((a + b) / 2) * (a - b) ^ 2‖ ≤ 16 * L := by
  have hw := norm_midpoint_lt_one ha hb
  have hw' : (a + b) / 2 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw
  have hB := bergman_bound hf hL0 hL hw'
  have hpos : 0 < 1 - ‖(a + b) / 2‖ ^ 2 := by nlinarith [norm_nonneg ((a + b) / 2)]
  have hP := norm_sub_sq_le_of_norm_le_one ha.le hb.le
  rw [le_div_iff₀ hpos] at hB
  rw [norm_mul, norm_pow]
  calc ‖f ((a + b) / 2)‖ * ‖a - b‖ ^ 2 ≤ ‖f ((a + b) / 2)‖ * (4 * (1 - ‖(a + b) / 2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    _ = 4 * (‖f ((a + b) / 2)‖ * (1 - ‖(a + b) / 2‖ ^ 2)) := by ring
    _ ≤ 4 * (4 * L) := by gcongr
    _ = 16 * L := by ring

end COC
