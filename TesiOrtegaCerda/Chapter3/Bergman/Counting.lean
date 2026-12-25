/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter3.Bergman.Defs
public import AnalysisToolkit.Disc.Area

/-!
# Counting the points of a separated sequence of the disc

Lemma 6.5: a separated sequence has `O(1 / (1 - r))` points in `|a| ≤ r`, and
`∑ (1 - |a|²)^{1+ε} ≤ C (1 + ε) / ε`.

## Implementation notes

### Part A

* SIMPLIFICATION: the count compares hyperbolic areas: the discs
  `|w - a| < (δ / 4) (1 - |a|²)` are disjoint, each has area at least `π δ² / 144`, and those with
  `|a| ≤ r` lie in a disc of area at most `4 π / (1 - r)`.
* CORRECTION: in the sum the thesis replaces `(1 - |z|²)^{1+ε}` by `(1 - |z|)^{1+ε}`, which loses
  a factor `2^{1+ε}`, not bounded in `ε`. The dyadic layers of `1 - |a|²` give the stated bound.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal ComplexConjugate

namespace Tesi.Bergman

open AnalysisToolkit
open TauCeti (pseudoHyperbolicExpr)

/-- The number of points of a finite part of `Γ` in `|a| ≤ r`. -/
private theorem card_le_of_separated {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Γ : Set ℂ}
    (hΓ : Γ ⊆ disc) (hsep : SeparatedBy δ Γ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (F : Finset ℂ)
    (hF : ↑F ⊆ Γ ∩ closedBall 0 r) : (F.card : ℝ) ≤ 576 / δ ^ 2 / (1 - r) := by
  have hr0 := hr.1
  have hr1 : 0 < 1 - r := sub_pos.2 hr.2
  set D : ℂ → Set ℂ := fun a ↦ ball a (δ / 2 * (1 - ‖a‖ ^ 2) / 2)
  have hmem : ∀ a ∈ F, ‖a‖ < 1 ∧ ‖a‖ ≤ r := fun a ha ↦
    ⟨mem_ball_zero_iff.1 (hΓ (hF ha).1), mem_closedBall_zero_iff.1 (hF ha).2⟩
  have hsub : ∀ a ∈ F, D a ⊆ {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w a < δ / 2} :=
    fun a ha ↦ ball_subset_setOf_pseudoHyperbolicExpr_lt (hmem a ha).1 (by linarith)
  have hdisj : (F : Set ℂ).PairwiseDisjoint D := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun w hwa hwb ↦ ?_
    have h1 := hsub a ha hwa
    have h2 := (hsub b hb hwb).2
    have h3 := hsep a (hF ha).1 b (hF hb).1 hab
    have h4 : rho a b = pseudoHyperbolicExpr b a := by
      rw [TauCeti.pseudoHyperbolicExpr_def, rho, norm_div, norm_sub_rev]
    have h5 := TauCeti.pseudoHyperbolicExpr_triangle (hmem b hb).1 (hmem a ha).1
      (mem_ball_zero_iff.1 h1.1)
    rw [TauCeti.pseudoHyperbolicExpr_comm b w] at h5
    linarith [h1.2]
  have harea : ∀ a ∈ F, ENNReal.ofReal (Real.pi * δ ^ 2 / 144) ≤ hyperbolicArea (D a) := by
    intro a ha
    have ha1 := (hmem a ha).1
    have hA : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha1
    have hDd : D a ⊆ ball 0 1 := fun w hw ↦ (hsub a ha hw).1
    rw [hyperbolicArea_apply_of_subset measurableSet_ball hDd]
    have hlow : ∀ w ∈ D a, ENNReal.ofReal ((3 * (1 - ‖a‖ ^ 2))⁻¹ ^ 2) ≤
        ENNReal.ofReal ((1 - ‖w‖ ^ 2)⁻¹ ^ 2) := by
      intro w hw
      have hw1 := mem_ball_zero_iff.1 (hDd hw)
      have hB : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1
      have h := one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le ha1 hw1
        (by linarith : δ / 2 < 1) (hsub a ha hw).2.le
      have h3 : (1 + δ / 2) / (1 - δ / 2) ≤ 3 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have := h.trans (mul_le_mul_of_nonneg_right h3 hA.le)
      gcongr
    refine le_trans ?_ (setLIntegral_mono' measurableSet_ball hlow)
    rw [setLIntegral_const, Complex.volume_ball,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    field_simp
    ring
  set R := Real.sqrt (1 - (1 - r) / 4)
  have hR2 : R ^ 2 = 1 - (1 - r) / 4 := Real.sq_sqrt (by linarith)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : R < 1 := by nlinarith
  have hunion : (⋃ a ∈ F, D a) ⊆ {w | pseudoHyperbolicExpr w 0 < R} ∩ ball 0 1 := by
    refine iUnion₂_subset fun a ha w hw ↦ ?_
    obtain ⟨ha1, har⟩ := hmem a ha
    have hw' := hsub a ha hw
    have hw1 := mem_ball_zero_iff.1 hw'.1
    refine ⟨?_, hw'.1⟩
    have h := mul_one_sub_norm_sq_le_of_pseudoHyperbolicExpr_le ha1 hw1 hw'.2.le
    have h3 : 1 / 3 ≤ (1 - δ / 2) / (1 + δ / 2) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h4 : 1 - r ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have h5 := (mul_le_mul h3 h4 hr1.le (by positivity)).trans h
    have h6 : ‖w‖ < R := by
      refine lt_of_pow_lt_pow_left₀ 2 hR0 ?_
      rw [hR2]
      linarith
    simpa [TauCeti.pseudoHyperbolicExpr_def] using h6
  have htot : (F.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * δ ^ 2 / 144) ≤
      ENNReal.ofReal (4 * Real.pi / (1 - r)) := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * δ ^ 2 / 144)
        = ∑ _a ∈ F, ENNReal.ofReal (Real.pi * δ ^ 2 / 144) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ F, hyperbolicArea (D a) := Finset.sum_le_sum harea
      _ = hyperbolicArea (⋃ a ∈ F, D a) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
      _ ≤ hyperbolicArea ({w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w 0 < R}) :=
          measure_mono fun w hw ↦ ⟨(hunion hw).2, (hunion hw).1⟩
      _ = ENNReal.ofReal (Real.pi * R ^ 2 / (1 - R ^ 2)) := by
          rw [mul_div_assoc]
          exact hyperbolicArea_setOf_pseudoHyperbolicExpr_lt
            (by rw [norm_zero]; exact one_pos) hR0 hR1
      _ ≤ ENNReal.ofReal (4 * Real.pi / (1 - r)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hR2, sub_sub_cancel, div_le_div_iff₀ (by positivity) hr1]
          nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hr1.le) hr1.le]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot
  have hπ := Real.pi_pos
  rw [div_div, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hr1] at htot
  refine le_of_mul_le_mul_left (a := Real.pi / 144) ?_ (by positivity)
  calc Real.pi / 144 * (F.card * (δ ^ 2 * (1 - r)))
      = F.card * (Real.pi * δ ^ 2 / 144) * (1 - r) := by ring
    _ ≤ 4 * Real.pi := htot
    _ = Real.pi / 144 * 576 := by ring

/-- Separation with a smaller constant. -/
theorem SeparatedBy.mono {δ δ' : ℝ} {Γ : Set ℂ} (h : SeparatedBy δ Γ) (hd : δ' ≤ δ) :
    SeparatedBy δ' Γ := fun a ha b hb hab ↦ hd.trans (h a ha b hb hab)

/-- Auxiliary form of `lemma6_5_count`, for `δ ≤ 1`. -/
private theorem lemma6_5_count_aux {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, ∀ Γ ⊆ disc, SeparatedBy δ Γ →
    ∀ r ∈ Ioo (0 : ℝ) 1, (Γ ∩ Metric.closedBall 0 r).Finite ∧
      ((Γ ∩ Metric.closedBall 0 r).ncard : ℝ) ≤ C / (1 - r) := by
  refine ⟨576 / δ ^ 2, fun Γ hΓ hsep r hr ↦ ?_⟩
  have key := card_le_of_separated hδ hδ1 hΓ hsep hr
  have hfin : (Γ ∩ closedBall 0 r).Finite := by
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_gt (576 / δ ^ 2 / (1 - r))
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq h n
    exact absurd (key F hF) (by rw [hcard]; exact not_le.2 hn)
  refine ⟨hfin, ?_⟩
  rw [ncard_eq_toFinset_card _ hfin]
  exact key _ hfin.coe_toFinset.subset

/-- Auxiliary form of `lemma6_5_sum`, for `δ ≤ 1`. -/
private theorem lemma6_5_sum_aux {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, ∀ Γ ⊆ disc, SeparatedBy δ Γ →
    ∀ ε : ℝ, 0 < ε → ∑' a : Γ, ENNReal.ofReal ((1 - ‖(a : ℂ)‖ ^ 2) ^ (1 + ε)) ≤
      ENNReal.ofReal (C * (1 + ε) / ε) := by
  set C₀ : ℝ := 576 / δ ^ 2
  have hC0 : 0 < C₀ := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨4 * C₀ / Real.log 2, fun Γ hΓ hsep ε hε ↦ ?_⟩
  have hA : ∀ a : Γ, 0 < 1 - ‖(a : ℂ)‖ ^ 2 := fun a ↦
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 (hΓ a.property))
  have hlayer : ∀ a : Γ, ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < 1 - ‖(a : ℂ)‖ ^ 2 ∧
      1 - ‖(a : ℂ)‖ ^ 2 ≤ (1 / 2) ^ n := fun a ↦
    exists_nat_pow_near_of_lt_one (hA a) (by nlinarith [norm_nonneg (a : ℂ)])
      (by norm_num) (by norm_num)
  choose k hk1 hk2 using hlayer
  set x : ℝ := (1 / 2) ^ ε with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx1 : x < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  -- one dyadic layer
  have hfiber : ∀ (F : Finset Γ) (n : ℕ),
      ∑ a ∈ F with k a = n, (1 - ‖(a : ℂ)‖ ^ 2) ^ (1 + ε) ≤ 4 * C₀ * x ^ n := by
    intro F n
    set G := F.filter fun a ↦ k a = n
    have hhalf : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have hhalf1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set r : ℝ := 1 - (1 / 2) ^ (n + 2) with hr
    have hpow : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2) ^ n / 4 := by ring
    have hrmem : r ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> rw [hr, hpow] <;> linarith
    have hcard : (G.card : ℝ) ≤ C₀ / (1 - r) := by
      have := card_le_of_separated hδ hδ1 hΓ hsep hrmem (G.map (Function.Embedding.subtype _))
        (by
          intro b hb
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
          refine ⟨a.property, mem_closedBall_zero_iff.2 ?_⟩
          have h1 := hk1 a
          rw [(Finset.mem_filter.1 ha).2] at h1
          have h2 : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2) ^ (n + 2) := by ring
          have h3 := mem_ball_zero_iff.1 (hΓ a.property)
          have := norm_nonneg (a : ℂ)
          change ‖(a : ℂ)‖ ≤ r
          rw [hr]
          nlinarith)
      rwa [Finset.card_map] at this
    have hterm : ∀ a ∈ G, (1 - ‖(a : ℂ)‖ ^ 2) ^ (1 + ε) ≤ (1 / 2) ^ n * x ^ n := by
      intro a ha
      have h2 := hk2 a
      rw [(Finset.mem_filter.1 ha).2] at h2
      refine (Real.rpow_le_rpow (hA a).le h2 (by linarith)).trans_eq ?_
      rw [Real.rpow_add hhalf, Real.rpow_one, hx, Real.rpow_pow_comm (by norm_num)]
    calc ∑ a ∈ G, (1 - ‖(a : ℂ)‖ ^ 2) ^ (1 + ε) ≤ G.card * ((1 / 2) ^ n * x ^ n) := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ hterm
      _ ≤ C₀ / (1 - r) * ((1 / 2) ^ n * x ^ n) := by gcongr
      _ = 4 * C₀ * x ^ n := by
          rw [hr, sub_sub_cancel, hpow]
          field_simp
  have hbound : 4 * C₀ / (1 - x) ≤ 4 * C₀ / Real.log 2 * (1 + ε) / ε := by
    set y := ε * Real.log 2 with hy
    have hy0 : 0 < y := mul_pos hε hlog
    have hxy : x = Real.exp (-y) := by
      rw [hx, Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, hy]
      ring_nf
    have h1 : x * (1 + y) ≤ 1 := by
      have h := Real.add_one_le_exp y
      rw [hxy, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith
    have h2 : y / (1 + y) ≤ 1 - x := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))
      linarith
    calc 4 * C₀ / (1 - x) ≤ 4 * C₀ / (y / (1 + y)) := by gcongr
      _ = 4 * C₀ / Real.log 2 * (1 + y) / ε := by
          rw [hy]
          field_simp
      _ ≤ 4 * C₀ / Real.log 2 * (1 + ε) / ε := by
          gcongr
          rw [hy]
          exact mul_le_of_le_one_right hε.le h3
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ Real.rpow_nonneg (hA a).le _]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hbound)
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) (t := F.image k)
    fun a ha ↦ Finset.mem_image_of_mem k ha]
  refine (Finset.sum_le_sum fun n _ ↦ hfiber F n).trans ?_
  rw [← Finset.mul_sum, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one hx0.le hx1]
  exact (summable_geometric_of_lt_one hx0.le hx1).sum_le_tsum _ fun n _ ↦ pow_nonneg hx0.le n

/-- **Lemma 6.5**, the number of points. -/
theorem lemma6_5_count {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ Γ ⊆ disc, SeparatedBy δ Γ →
    ∀ r ∈ Ioo (0 : ℝ) 1, (Γ ∩ Metric.closedBall 0 r).Finite ∧
      ((Γ ∩ Metric.closedBall 0 r).ncard : ℝ) ≤ C / (1 - r) := by
  obtain ⟨C, hC⟩ := lemma6_5_count_aux (lt_min hδ one_pos) (min_le_right δ 1)
  exact ⟨C, fun Γ hΓ h ↦ hC Γ hΓ (h.mono (min_le_left _ _))⟩

/-- **Lemma 6.5**, the sum. -/
theorem lemma6_5_sum {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ Γ ⊆ disc, SeparatedBy δ Γ →
    ∀ ε : ℝ, 0 < ε → ∑' a : Γ, ENNReal.ofReal ((1 - ‖(a : ℂ)‖ ^ 2) ^ (1 + ε)) ≤
      ENNReal.ofReal (C * (1 + ε) / ε) := by
  obtain ⟨C, hC⟩ := lemma6_5_sum_aux (lt_min hδ one_pos) (min_le_right δ 1)
  exact ⟨C, fun Γ hΓ h ↦ hC Γ hΓ (h.mono (min_le_left _ _))⟩

end Tesi.Bergman
