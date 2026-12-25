/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Basic
public import ZeroSetsBidisk.LogModulus

/-!
# Jensen's formula between two radii, for the measure of zeros

The tools in one variable for Lemma 2.4.
-/

open MeasureTheory MeromorphicOn Metric Set Filter Real
open scoped ENNReal

public noncomputable section

namespace Tesi.Bounded

variable {g : ℂ → ℂ}

/-- The zeros of `g` in the closed disc of radius `r < 1`. -/
theorem finite_zeros_closedBall (hg : AnalyticOnNhd ℂ g ZB.disc)
    (hne : ∀ a ∈ ZB.disc, analyticOrderAt g a ≠ ⊤) {r : ℝ} (hr : r < 1) :
    {a ∈ closedBall (0 : ℂ) r | analyticOrderNatAt g a ≠ 0}.Finite :=
  ZB.finite_support_order_mul ZB.isOpen_disc hg hne (isCompact_closedBall _ _)
    (closedBall_subset_ball hr)

/-- Jensen's formula on the circle of radius `R ≤ r`, as a sum over the zeros of the disc of
radius `r`. -/
theorem circleAverage_log_norm_eq_sum (hg : AnalyticOnNhd ℂ g ZB.disc) {R r : ℝ}
    (hR : 0 < R) (hRr : R ≤ r) (hr : r < 1) (F : Finset ℂ)
    (hF : ∀ a, a ∈ F ↔ a ∈ closedBall (0 : ℂ) r ∧ analyticOrderNatAt g a ≠ 0) :
    circleAverage (fun w ↦ log ‖g w‖) 0 R =
      (∑ u ∈ F, (if ‖u‖ ≤ R then (analyticOrderNatAt g u : ℝ) else 0) * log (R * ‖u‖⁻¹)) +
        (analyticOrderNatAt g 0 : ℝ) * log R +
          log ‖meromorphicTrailingCoeffAt g 0‖ := by
  have habs : |R| = R := abs_of_pos hR
  have hsub : closedBall (0 : ℂ) |R| ⊆ ZB.disc := by
    rw [habs]; exact closedBall_subset_ball (hRr.trans_lt hr)
  have hgR : AnalyticOnNhd ℂ g (closedBall 0 |R|) := hg.mono hsub
  have hD : ∀ u, divisor g (closedBall 0 |R|) u =
      if ‖u‖ ≤ R then (analyticOrderNatAt g u : ℤ) else 0 := by
    intro u
    split_ifs with h
    · exact COC.divisor_apply_eq_analyticOrderNatAt hgR (by simpa [habs] using h)
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ (by simpa [habs] using h)
  rw [MeromorphicOn.circleAverage_log_norm hR.ne' hgR.meromorphicOn]
  congr 2
  · have hsupp : Function.support (fun u ↦ (divisor g (closedBall 0 |R|) u : ℝ) *
        log (R * ‖(0 : ℂ) - u‖⁻¹)) ⊆ F := by
      intro u hu
      have h1 := left_ne_zero_of_mul hu
      rw [hD] at h1
      split_ifs at h1 with h
      · refine (hF u).2 ⟨by simpa using h.trans hRr, fun h0 ↦ h1 (by simp [h0])⟩
      · simp at h1
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hD, zero_sub, norm_neg]
    split_ifs <;> simp
  · rw [hD]
    simp [hR.le]

/-- **Jensen's formula between two radii.** -/
theorem circleAverage_log_norm_sub (hg : AnalyticOnNhd ℂ g ZB.disc)
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1) (F : Finset ℂ)
    (hF : ∀ a, a ∈ F ↔ a ∈ closedBall (0 : ℂ) r ∧ analyticOrderNatAt g a ≠ 0) :
    circleAverage (fun w ↦ log ‖g w‖) 0 r - circleAverage (fun w ↦ log ‖g w‖) 0 s =
      ∑ u ∈ F, (analyticOrderNatAt g u : ℝ) * log (r / max ‖u‖ s) := by
  have hr0 : 0 < r := hs.trans_le hsr
  rw [circleAverage_log_norm_eq_sum hg hr0 le_rfl hr F hF,
    circleAverage_log_norm_eq_sum hg hs hsr hr F hF]
  have h0 : (analyticOrderNatAt g 0 : ℝ) * (log r - log s) =
      ∑ u ∈ F, if u = 0 then (analyticOrderNatAt g u : ℝ) * (log r - log s) else 0 := by
    rw [Finset.sum_ite_eq' F 0]
    split_ifs with h
    · rfl
    · have h1 : analyticOrderNatAt g 0 = 0 := by
        by_contra h1
        exact h ((hF 0).2 ⟨mem_closedBall_self hr0.le, h1⟩)
      simp [h1]
  have key : ∀ u ∈ F, (analyticOrderNatAt g u : ℝ) * log (r / max ‖u‖ s) =
      (if ‖u‖ ≤ r then (analyticOrderNatAt g u : ℝ) else 0) * log (r * ‖u‖⁻¹) -
        (if ‖u‖ ≤ s then (analyticOrderNatAt g u : ℝ) else 0) * log (s * ‖u‖⁻¹) +
          if u = 0 then (analyticOrderNatAt g u : ℝ) * (log r - log s) else 0 := by
    intro u hu
    have hur : ‖u‖ ≤ r := by simpa using ((hF u).1 hu).1
    rw [ite_eq_left hur]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [hs.le, log_div hr0.ne' hs.ne']
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
    rw [ite_eq_right hu0, add_zero]
    split_ifs with h
    · rw [max_eq_right h, log_div hr0.ne' hs.ne', log_mul hr0.ne' (inv_ne_zero hn),
        log_mul hs.ne' (inv_ne_zero hn)]
      ring
    · rw [max_eq_left (not_le.1 h).le, div_eq_mul_inv]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← h0]
  ring

/-- Jensen's formula between two radii, for the measure of zeros. -/
theorem lintegral_zeroMeasure_log (hg : AnalyticOnNhd ℂ g ZB.disc)
    (hne : ∀ a ∈ ZB.disc, analyticOrderAt g a ≠ ⊤) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hr : r < 1) :
    ∫⁻ ζ, ENNReal.ofReal (log (r / max ‖ζ‖ s)) ∂ZB.zeroMeasure g =
      ENNReal.ofReal (π / 2) * ENNReal.ofReal
        (circleAverage (fun w ↦ log ‖g w‖) 0 r - circleAverage (fun w ↦ log ‖g w‖) 0 s) := by
  classical
  set F := (finite_zeros_closedBall hg hne hr).toFinset
  have hF : ∀ a, a ∈ F ↔ a ∈ closedBall (0 : ℂ) r ∧ analyticOrderNatAt g a ≠ 0 := fun a ↦
    (finite_zeros_closedBall hg hne hr).mem_toFinset
  have hr0 : 0 < r := hs.trans_le hsr
  have hsub : closedBall (0 : ℂ) r ⊆ ZB.disc := closedBall_subset_ball hr
  have hnonneg : ∀ u ∈ F, 0 ≤ (analyticOrderNatAt g u : ℝ) * log (r / max ‖u‖ s) := by
    intro u hu
    have hur : ‖u‖ ≤ r := by simpa using ((hF u).1 hu).1
    refine mul_nonneg (Nat.cast_nonneg _) (log_nonneg ?_)
    rw [one_le_div (lt_max_of_lt_right hs)]
    exact max_le hur hsr
  rw [ZB.lintegral_zeroMeasure, circleAverage_log_norm_sub hg hs hsr hr F hF,
    ENNReal.ofReal_sum_of_nonneg hnonneg]
  congr 1
  rw [tsum_subtype ZB.disc (fun a ↦ (analyticOrderAt g a : ℝ≥0∞) *
      ENNReal.ofReal (log (r / max ‖a‖ s))), tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have had : a ∈ ZB.disc := hsub ((hF a).1 ha).1
    rw [indicator_of_mem had, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ← Nat.cast_analyticOrderNatAt (hne a had), ENat.toENNReal_coe]
  · intro a ha
    refine indicator_apply_eq_zero.2 fun had ↦ ?_
    by_cases har : ‖a‖ ≤ r
    · have h0 : analyticOrderNatAt g a = 0 := by
        by_contra h0
        exact ha ((hF a).2 ⟨by simpa using har, h0⟩)
      rw [← Nat.cast_analyticOrderNatAt (hne a had), h0]
      simp
    · have : log (r / max ‖a‖ s) ≤ 0 := by
        have h1 : r ≤ max ‖a‖ s := (not_le.1 har).le.trans (le_max_left _ _)
        have h2 : 0 < max ‖a‖ s := lt_max_of_lt_right hs
        exact log_nonpos (div_nonneg hr0.le h2.le) ((div_le_one h2).2 h1)
      rw [ENNReal.ofReal_of_nonpos this, mul_zero]

/-- A lower bound for the means of `log |g|` on small circles, in terms of the number of zeros. -/
theorem circleAverage_log_norm_ge (hg : AnalyticOnNhd ℂ g ZB.disc)
    (hne : ∀ a ∈ ZB.disc, analyticOrderAt g a ≠ ⊤) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hr : r < 1) :
    circleAverage (fun w ↦ log ‖g w‖) 0 r - COC.zeroCount g r * log (r / s) ≤
      circleAverage (fun w ↦ log ‖g w‖) 0 s := by
  classical
  set F := (finite_zeros_closedBall hg hne hr).toFinset
  have hF : ∀ a, a ∈ F ↔ a ∈ closedBall (0 : ℂ) r ∧ analyticOrderNatAt g a ≠ 0 := fun a ↦
    (finite_zeros_closedBall hg hne hr).mem_toFinset
  have hr0 : 0 < r := hs.trans_le hsr
  set G := F.filter (· ∈ ball (0 : ℂ) r)
  have hcount : COC.zeroCount g r = ∑ a ∈ G, analyticOrderNatAt g a := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩)
    · exact ⟨Finset.mem_filter.2 ⟨(hF a).2 ⟨ball_subset_closedBall ha.1, ha.2⟩, ha.1⟩, ha.2⟩
    · exact ⟨(Finset.mem_filter.1 ha.1).2, ha.2⟩
  have h1 := circleAverage_log_norm_sub hg hs hsr hr F hF
  have h2 : ∑ u ∈ F, (analyticOrderNatAt g u : ℝ) * log (r / max ‖u‖ s) ≤
      COC.zeroCount g r * log (r / s) := by
    rw [hcount, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hur : ‖u‖ ≤ r := by simpa using ((hF u).1 hu).1
    have hm : 0 < max ‖u‖ s := lt_max_of_lt_right hs
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left (log_le_log (div_pos hr0 hm) ?_) (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_left hr0.le hs (le_max_right _ _)
    · have hur' : ‖u‖ = r := le_antisymm hur (not_lt.1 (by simpa using h))
      rw [hur', max_eq_left hsr, div_self hr0.ne', log_one, mul_zero]
  linarith

end Tesi.Bounded
