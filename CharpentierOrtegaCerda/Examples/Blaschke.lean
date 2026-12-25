/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic

/-!
# Blaschke condition from Jensen's formula

Helper lemmas for `summable_blaschke` (blueprint `M12_Examples.md`, §3.1): for `g` holomorphic
and bounded by `C ≥ 1` on the unit disc, with `g` not locally zero at `0`, every finite set of
zeros satisfies `Σ ord u · (1 - |u|) ≤ log C - log |t| + ord 0`, `t` the trailing coefficient.
-/

@[expose] public section

open Metric Set Filter Topology MeasureTheory MeromorphicOn

namespace COC

/-- Jensen's inequality for a bounded analytic function, in terms of the divisor. -/
theorem jensen_bound {g : ℂ → ℂ} {C R : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) (hC1 : 1 ≤ C) (hR0 : 0 < R) (hR1 : R < 1) :
    ∑ᶠ u, (divisor g (closedBall 0 |R|) u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹)
      + (divisor g (closedBall 0 |R|) 0 : ℝ) * Real.log R
      + Real.log ‖meromorphicTrailingCoeffAt g 0‖ ≤ Real.log C := by
  have hcb : closedBall (0 : ℂ) |R| ⊆ ball 0 1 := by
    rw [abs_of_pos hR0]; exact closedBall_subset_ball hR1
  have hga : AnalyticOnNhd ℂ g (closedBall 0 |R|) := hg.mono hcb
  have hJ := hga.meromorphicOn.circleAverage_log_norm (c := 0) hR0.ne'
  have hav : Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 R ≤ Real.log C := by
    apply Real.circleAverage_mono_on_of_le_circle
    · exact (hga.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    · intro z hz
      have hzb : z ∈ ball (0 : ℂ) 1 := hcb (sphere_subset_closedBall hz)
      rcases eq_or_ne (g z) 0 with h0 | h0
      · simp [h0, Real.log_nonneg hC1]
      · exact Real.log_le_log (norm_pos_iff.2 h0) (hC z hzb)
  rw [hJ] at hav
  exact hav

/-- Every summand of the Jensen sum is nonnegative. -/
theorem jensen_term_nonneg {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 |R|)) (u : ℂ) :
    0 ≤ (divisor g (closedBall 0 |R|) u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
  by_cases hu : u ∈ closedBall (0 : ℂ) |R|
  · rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have hd : (0 : ℝ) ≤ (divisor g (closedBall 0 |R|) u : ℝ) := by
        exact_mod_cast hg.divisor_nonneg u
      refine mul_nonneg hd (Real.log_nonneg ?_)
      have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have : ‖u‖ ≤ R := by
        have := mem_closedBall_zero_iff.1 hu
        rwa [abs_of_pos hR] at this
      rw [zero_sub, norm_neg, ← div_eq_mul_inv, le_div_iff₀ hn]
      linarith
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]

/-- Finite-set form of Jensen's inequality: for distinct nonzero points `u ∈ S` of the disc with
`|u| < R < 1`. -/
theorem sum_le_of_finset {g : ℂ → ℂ} {C R : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) (hC1 : 1 ≤ C) (hR0 : 0 < R) (hR1 : R < 1)
    (S : Finset ℂ) (hS : ∀ u ∈ S, ‖u‖ < R) :
    ∑ u ∈ S, (analyticOrderNatAt g u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) ≤
      Real.log C - (analyticOrderNatAt g 0 : ℝ) * Real.log R
        - Real.log ‖meromorphicTrailingCoeffAt g 0‖ := by
  classical
  have hcb : closedBall (0 : ℂ) |R| ⊆ ball 0 1 := by
    rw [abs_of_pos hR0]; exact closedBall_subset_ball hR1
  have hga : AnalyticOnNhd ℂ g (closedBall 0 |R|) := hg.mono hcb
  have hJ := jensen_bound hg hC hC1 hR0 hR1
  rw [divisor_apply_eq_analyticOrderNatAt hga (by simp), Int.cast_natCast] at hJ
  set h : ℂ → ℝ := fun u ↦ (divisor g (closedBall 0 |R|) u : ℝ) *
    Real.log (R * ‖(0 : ℂ) - u‖⁻¹) with hh
  have hfin : (Function.support h).Finite := by
    have := (divisor g (closedBall 0 |R|)).finiteSupport (isCompact_closedBall (0 : ℂ) |R|)
    refine this.subset fun u hu ↦ ?_
    intro h0
    apply hu
    simp [hh, h0]
  have hnn : ∀ u, 0 ≤ h u := fun u ↦ jensen_term_nonneg hR0 hga u
  have hF : ∑ᶠ u, h u = ∑ u ∈ hfin.toFinset ∪ S, h u :=
    finsum_eq_sum_of_support_subset _ (by
      intro u hu
      exact Finset.mem_union_left _ (hfin.mem_toFinset.2 hu))
  have hle : ∑ u ∈ S, h u ≤ ∑ᶠ u, h u := by
    rw [hF]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun u _ _ ↦ hnn u)
  have heq : ∑ u ∈ S, h u =
      ∑ u ∈ S, (analyticOrderNatAt g u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hum : u ∈ closedBall (0 : ℂ) |R| := by
      rw [mem_closedBall_zero_iff, abs_of_pos hR0]; exact (hS u hu).le
    simp only [hh]
    rw [divisor_apply_eq_analyticOrderNatAt hga hum, Int.cast_natCast]
  linarith

/-- Limit `R → 1` of `sum_le_of_finset`. -/
theorem sum_log_inv_le {g : ℂ → ℂ} {C : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) (hC1 : 1 ≤ C) (S : Finset ℂ)
    (hS : ∀ u ∈ S, u ∈ ball (0 : ℂ) 1 ∧ u ≠ 0) :
    ∑ u ∈ S, (analyticOrderNatAt g u : ℝ) * Real.log ‖u‖⁻¹ ≤
      Real.log C - Real.log ‖meromorphicTrailingCoeffAt g 0‖ := by
  have hev : ∀ᶠ R in 𝓝[<] (1 : ℝ), 0 < R ∧ R < 1 ∧ ∀ u ∈ S, ‖u‖ < R := by
    have h1 : ∀ᶠ R in 𝓝[<] (1 : ℝ), R < 1 := self_mem_nhdsWithin
    have h2 : ∀ᶠ R in 𝓝[<] (1 : ℝ), 0 < R :=
      nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    have h3 : ∀ᶠ R in 𝓝[<] (1 : ℝ), ∀ u ∈ S, ‖u‖ < R :=
      (Finset.eventually_all S).2 fun u hu ↦
        nhdsWithin_le_nhds (lt_mem_nhds (by simpa using (hS u hu).1))
    filter_upwards [h1, h2, h3] with R a b c using ⟨b, a, c⟩
  have hlim1 : Tendsto (fun R : ℝ ↦ ∑ u ∈ S,
      (analyticOrderNatAt g u : ℝ) * Real.log (R * ‖u‖⁻¹)) (𝓝[<] 1)
      (𝓝 (∑ u ∈ S, (analyticOrderNatAt g u : ℝ) * Real.log ‖u‖⁻¹)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    refine tendsto_finsetSum _ fun u hu ↦ ?_
    have hu0 : ‖u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hS u hu).2)
    have hc : ContinuousAt (fun R : ℝ ↦ Real.log (R * ‖u‖⁻¹)) 1 :=
      Real.continuousAt_log (by simpa using hu0) |>.comp (by fun_prop)
    simpa using (hc.tendsto.const_mul (analyticOrderNatAt g u : ℝ))
  have hlim2 : Tendsto (fun R : ℝ ↦ Real.log C - (analyticOrderNatAt g 0 : ℝ) * Real.log R
      - Real.log ‖meromorphicTrailingCoeffAt g 0‖) (𝓝[<] 1)
      (𝓝 (Real.log C - Real.log ‖meromorphicTrailingCoeffAt g 0‖)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have := ((hc.tendsto.const_mul (analyticOrderNatAt g 0 : ℝ)).const_sub (Real.log C)).sub_const
      (Real.log ‖meromorphicTrailingCoeffAt g 0‖)
    simpa using this
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [hev] with R ⟨h0, h1, hS'⟩
  have := sum_le_of_finset hg hC hC1 h0 h1 S hS'
  simpa only [zero_sub, norm_neg] using this

/-- Uniform bound for finite sums of `ord u * (1 - |u|)` over points of the disc. -/
theorem sum_order_mul_le {g : ℂ → ℂ} {C : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) (hC1 : 1 ≤ C) (F : Finset ℂ)
    (hF : ∀ u ∈ F, u ∈ ball (0 : ℂ) 1) :
    ∑ u ∈ F, (analyticOrderNatAt g u : ℝ) * (1 - ‖u‖) ≤
      Real.log C - Real.log ‖meromorphicTrailingCoeffAt g 0‖ + analyticOrderNatAt g 0 := by
  classical
  have h1 : ∑ u ∈ F.erase 0, (analyticOrderNatAt g u : ℝ) * (1 - ‖u‖) ≤
      Real.log C - Real.log ‖meromorphicTrailingCoeffAt g 0‖ := by
    refine le_trans (Finset.sum_le_sum fun u hu ↦ ?_)
      (sum_log_inv_le hg hC hC1 (F.erase 0) fun u hu ↦
        ⟨hF u (Finset.mem_of_mem_erase hu), Finset.ne_of_mem_erase hu⟩)
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have := Real.log_le_sub_one_of_pos hn
    rw [Real.log_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h0 : (0 : ℝ) ≤ analyticOrderNatAt g 0 := Nat.cast_nonneg _
  by_cases h : (0 : ℂ) ∈ F
  · rw [← Finset.sum_erase_add _ _ h]
    simp only [norm_zero, sub_zero, mul_one]
    linarith
  · rw [Finset.erase_eq_of_notMem h] at h1
    linarith

/-- **Blaschke condition**, version with `C ≥ 1`. -/
theorem summable_order_mul {g : ℂ → ℂ} {C : ℝ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) (hC1 : 1 ≤ C) :
    Summable (fun a : ball (0 : ℂ) 1 ↦ (analyticOrderNatAt g a : ℝ) * (1 - ‖(a : ℂ)‖)) := by
  refine summable_of_sum_le (c := Real.log C - Real.log ‖meromorphicTrailingCoeffAt g 0‖ +
    analyticOrderNatAt g 0) (fun a ↦ ?_) fun S ↦ ?_
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (mem_ball_zero_iff.1 a.2).le)
  · have := sum_order_mul_le hg hC hC1 (S.map (Function.Embedding.subtype _))
      (fun u hu ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hu
        exact a.2)
    rwa [Finset.sum_map] at this

end COC
