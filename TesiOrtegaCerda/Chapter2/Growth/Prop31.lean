/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Defs
public import ZeroSetsBidisk.Operators.ForelliRudin
public import AnalysisToolkit.Complex.LocalEstimates

/-!
# `A^{-∞}(D²)` is the union of the Bergman spaces (Proposition 3.1)

## Implementation notes, Part E

* CORRECTION: the thesis uses `(1 - |z₁|²) (1 - |z₂|²) ≃ δ(z)`, which is false. Only
  `(1 - |z_j|²) ≥ δ(z)` is needed here: a function of `B_α` is `O(δ^{-4/α})`. For the converse
  `α = 1 / (2 (n + 1))` and `δ^{-1/2} ≤ ρ(z₁)^{-1/2} + ρ(z₂)^{-1/2}`.
* SIMPLIFICATION: the sub-mean value inequality is applied to `|f|^α`, one variable at a time.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Real

namespace Tesi.Growth

private lemma rho_pos {ζ : ℂ} (h : ζ ∈ ZB.disc) : 0 < ZB.rho ζ := by
  have : ‖ζ‖ < 1 := mem_ball_zero_iff.1 h
  have := norm_nonneg ζ
  rw [ZB.rho]; nlinarith

private lemma rho_le_one (ζ : ℂ) : ZB.rho ζ ≤ 1 := by
  rw [ZB.rho]; nlinarith [sq_nonneg ‖ζ‖]

private lemma lintegral_rho_rpow_neg_half :
    ∫⁻ w in ZB.disc, ENNReal.ofReal (ZB.rho w ^ (-(1 / 2) : ℝ)) < ∞ := by
  obtain ⟨C, -, h⟩ := ZB.lintegral_rho_rpow_div_le (α := -(1 / 2)) (β := 2) (by norm_num)
    (by norm_num)
  have h0 := h 0 (mem_ball_self one_pos)
  simp only [mul_zero, sub_zero, norm_one, Real.one_rpow, div_one] at h0
  exact h0.trans_lt ENNReal.ofReal_lt_top

private lemma lintegral_bergman_of_memAInfty {f : ℂ × ℂ → ℂ} (h : MemAInfty f) :
    ∃ α : ℝ, 0 < α ∧ ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖f z‖ₑ ^ α < ∞ := by
  obtain ⟨-, C, n, hC⟩ := h
  set α : ℝ := 1 / (2 * (n + 1)) with hα
  have hα0 : 0 < α := by positivity
  have hnα : n * α ≤ 1 / 2 := by
    rw [hα, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
  refine ⟨α, hα0, ?_⟩
  set F : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (ZB.rho w ^ (-(1 / 2) : ℝ)) with hF
  have hFm : Measurable F := by
    refine Measurable.ennreal_ofReal (Measurable.pow_const ?_ _)
    unfold ZB.rho
    fun_prop
  set K : ℝ≥0∞ := ENNReal.ofReal (max C 1 ^ α) with hK
  have hle : ∀ z ∈ (ZB.bidisc : Set (ℂ × ℂ)), ‖f z‖ₑ ^ α ≤ K * (F z.1 + F z.2) := by
    intro z hz
    have h1 := rho_pos hz.1
    have h2 := rho_pos hz.2
    have hδ : 0 < deltaTop z := lt_min h1 h2
    have hδ1 : deltaTop z ≤ 1 := (min_le_left _ _).trans (rho_le_one _)
    have hM : (0 : ℝ) ≤ max C 1 := le_max_of_le_right zero_le_one
    have h3 : ‖f z‖ ^ α ≤ max C 1 ^ α * deltaTop z ^ (-(1 / 2) : ℝ) := by
      have h4 : ‖f z‖ ≤ max C 1 / deltaTop z ^ n :=
        (hC z hz).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      refine (Real.rpow_le_rpow (norm_nonneg _) h4 hα0.le).trans ?_
      rw [Real.div_rpow hM (by positivity), ← Real.rpow_natCast_mul hδ.le, div_eq_mul_inv,
        ← Real.rpow_neg hδ.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hnα)) (by positivity)
    have h5 : deltaTop z ^ (-(1 / 2) : ℝ) ≤
        ZB.rho z.1 ^ (-(1 / 2) : ℝ) + ZB.rho z.2 ^ (-(1 / 2) : ℝ) := by
      have a1 := Real.rpow_nonneg h1.le (-(1 / 2) : ℝ)
      have a2 := Real.rpow_nonneg h2.le (-(1 / 2) : ℝ)
      rcases min_choice (ZB.rho z.1) (ZB.rho z.2) with e | e <;> rw [deltaTop, e] <;> linarith
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le, hF, hK]
    dsimp only
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))
  refine (setLIntegral_mono' ZB.bidisc.isOpen.measurableSet hle).trans_lt ?_
  have hvol : volume ZB.disc < ∞ := measure_ball_lt_top
  have hbi : (ZB.bidisc : Set (ℂ × ℂ)) = ZB.disc ×ˢ ZB.disc := rfl
  have hm : Measurable fun z : ℂ × ℂ ↦ F z.1 + F z.2 :=
    (hFm.comp measurable_fst).add (hFm.comp measurable_snd)
  rw [lintegral_const_mul _ hm, hbi, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_add_left (by exact hFm.comp measurable_fst)]
  have e1 : ∫⁻ z, F z.1 ∂(volume.restrict ZB.disc).prod (volume.restrict ZB.disc) =
      (∫⁻ w in ZB.disc, F w) * volume ZB.disc := by
    rw [lintegral_prod _ (by exact (hFm.comp measurable_fst).aemeasurable)]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ hFm]
  have e2 : ∫⁻ z, F z.2 ∂(volume.restrict ZB.disc).prod (volume.restrict ZB.disc) =
      (∫⁻ w in ZB.disc, F w) * volume ZB.disc := by
    rw [lintegral_prod _ (by exact (hFm.comp measurable_snd).aemeasurable)]
    simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [e1, e2]
  have h6 := ENNReal.mul_lt_top lintegral_rho_rpow_neg_half hvol
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h6, h6⟩)

private lemma memAInfty_of_lintegral {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f ZB.bidisc)
    {α : ℝ} (hα : 0 < α) (h : ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖f z‖ₑ ^ α < ∞) :
    MemAInfty f := by
  set M := ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖f z‖ₑ ^ α with hM
  set A : ℝ := M.toReal * 4 ^ 4 / π ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set n : ℕ := ⌈4 / α⌉₊
  refine ⟨hf, A ^ α⁻¹, n, fun z hz ↦ ?_⟩
  have h1 := rho_pos hz.1
  have h2 := rho_pos hz.2
  have hδ : 0 < deltaTop z := lt_min h1 h2
  have hδ1 : deltaTop z ≤ 1 := (min_le_left _ _).trans (rho_le_one _)
  have hz1 : ‖z.1‖ < 1 := mem_ball_zero_iff.1 hz.1
  have hz2 : ‖z.2‖ < 1 := mem_ball_zero_iff.1 hz.2
  set r₁ := (1 - ‖z.1‖) / 2 with hr₁
  set r₂ := (1 - ‖z.2‖) / 2 with hr₂
  have hr10 : 0 < r₁ := by rw [hr₁]; linarith
  have hr20 : 0 < r₂ := by rw [hr₂]; linarith
  have hsub : ∀ w : ℂ, ‖w‖ < 1 → ball w ((1 - ‖w‖) / 2) ⊆ ZB.disc := by
    intro w hw
    refine ball_subset_ball' ?_
    rw [dist_zero_right]; linarith
  have hs1 : ball z.1 r₁ ⊆ ZB.disc := hsub _ hz1
  have hs2 : ball z.2 r₂ ⊆ ZB.disc := hsub _ hz2
  have hsubb : ball z.1 r₁ ×ˢ ball z.2 r₂ ⊆ (ZB.bidisc : Set (ℂ × ℂ)) := prod_mono hs1 hs2
  -- the sub-mean value inequality, one variable at a time
  have hslice1 : DifferentiableOn ℂ (fun w ↦ f (w, z.2)) (ball z.1 r₁) :=
    hf.comp (differentiableOn_id.prodMk (differentiableOn_const _)) fun w hw ↦ ⟨hs1 hw, hz.2⟩
  have hslice2 : ∀ w ∈ ball z.1 r₁, DifferentiableOn ℂ (fun v ↦ f (w, v)) (ball z.2 r₂) :=
    fun w hw ↦ hf.comp ((differentiableOn_const _).prodMk differentiableOn_id)
      fun v hv ↦ ⟨hs1 hw, hs2 hv⟩
  have hG : ∀ x : ℂ × ℂ, ‖f x‖ₑ ^ α = ENNReal.ofReal (‖f x‖ ^ α) := fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le]
  have hmean : ENNReal.ofReal (π * r₁ ^ 2 * (π * r₂ ^ 2 * ‖f z‖ ^ α)) ≤ M := by
    have a1 := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball hr10 hslice1
      hα.le
    have a2 : ∀ w ∈ ball z.1 r₁, ENNReal.ofReal (π * r₂ ^ 2 * ‖f (w, z.2)‖ ^ α) ≤
        ∫⁻ v in ball z.2 r₂, ENNReal.ofReal (‖f (w, v)‖ ^ α) := fun w hw ↦
      AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball hr20 (hslice2 w hw)
        hα.le
    have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (‖f x‖ ^ α))
        (volume.restrict (ball z.1 r₁ ×ˢ ball z.2 r₂)) := by
      refine ContinuousOn.aemeasurable ?_ (measurableSet_ball.prod measurableSet_ball)
      exact ENNReal.continuous_ofReal.comp_continuousOn
        ((hf.continuousOn.mono hsubb).norm.rpow_const fun _ _ ↦ Or.inr hα.le)
    rw [mul_left_comm, ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (π * r₂ ^ 2) * ENNReal.ofReal (π * r₁ ^ 2 * ‖f z‖ ^ α)
        ≤ ENNReal.ofReal (π * r₂ ^ 2) *
            ∫⁻ w in ball z.1 r₁, ENNReal.ofReal (‖f (w, z.2)‖ ^ α) := by
          gcongr
      _ = ∫⁻ w in ball z.1 r₁, ENNReal.ofReal (π * r₂ ^ 2 * ‖f (w, z.2)‖ ^ α) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp only [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ π * r₂ ^ 2 by positivity)]
      _ ≤ ∫⁻ w in ball z.1 r₁, ∫⁻ v in ball z.2 r₂, ENNReal.ofReal (‖f (w, v)‖ ^ α) :=
          setLIntegral_mono' measurableSet_ball a2
      _ = ∫⁻ x in ball z.1 r₁ ×ˢ ball z.2 r₂, ENNReal.ofReal (‖f x‖ ^ α) := by
          rw [Measure.volume_eq_prod, setLIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
      _ ≤ M := by
          simp only [hM, hG]
          exact lintegral_mono_set hsubb
  have hreal : π * r₁ ^ 2 * (π * r₂ ^ 2 * ‖f z‖ ^ α) ≤ M.toReal := by
    have := ENNReal.toReal_mono h.ne hmean
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hr : ∀ w : ℂ, deltaTop z ≤ ZB.rho w → deltaTop z / 4 ≤ (1 - ‖w‖) / 2 := by
    intro w hle
    have : ZB.rho w ≤ 2 * (1 - ‖w‖) := by
      rw [ZB.rho]; nlinarith [sq_nonneg (1 - ‖w‖), norm_nonneg w]
    linarith
  have hd1 : deltaTop z / 4 ≤ r₁ := hr _ (min_le_left _ _)
  have hd2 : deltaTop z / 4 ≤ r₂ := hr _ (min_le_right _ _)
  have hfz : ‖f z‖ ^ α ≤ A / deltaTop z ^ 4 := by
    have h3 : π * (deltaTop z / 4) ^ 2 * (π * (deltaTop z / 4) ^ 2 * ‖f z‖ ^ α) ≤ M.toReal := by
      refine le_trans ?_ hreal
      gcongr
    rw [le_div_iff₀ (by positivity), hA, le_div_iff₀ (by positivity)]
    calc ‖f z‖ ^ α * deltaTop z ^ 4 * π ^ 2
        = π * (deltaTop z / 4) ^ 2 * (π * (deltaTop z / 4) ^ 2 * ‖f z‖ ^ α) * 4 ^ 4 := by ring
      _ ≤ M.toReal * 4 ^ 4 := by gcongr
  have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hfz (inv_nonneg.2 hα.le)
  rw [Real.rpow_rpow_inv (norm_nonneg _) hα.ne', Real.div_rpow hA0 (by positivity),
    ← Real.rpow_natCast_mul hδ.le] at h4
  refine h4.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hA0 _) (by positivity) ?_)
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ?_
  rw [Nat.cast_ofNat, ← div_eq_mul_inv]
  exact Nat.le_ceil _

/-- **Proposition 3.1**: `A^{-∞}(D²)` is the union of the Bergman spaces `B_α(D²)`, `α > 0`. -/
theorem proposition3_1 {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f ZB.bidisc) :
    MemAInfty f ↔
      ∃ α : ℝ, 0 < α ∧ ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖f z‖ₑ ^ α < ∞ :=
  ⟨lintegral_bergman_of_memAInfty, fun ⟨_, hα, h⟩ ↦ memAInfty_of_lintegral hf hα h⟩

end Tesi.Growth
