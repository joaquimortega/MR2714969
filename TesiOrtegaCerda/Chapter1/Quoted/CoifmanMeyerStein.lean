/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Harmonic.Tent
import TesiOrtegaCerda.Chapter1.Quoted.Defs

/-!
# Theorem 9.4 (Coifman, Meyer, Stein)

The proof compares `C[ν]` with the Carleson function of the tents, `BrOC.Harmonic.carlesonFn`.

## Implementation notes

CLARIFICATION: `ν` lives in the upper half space, `ν {y ≤ 0} = 0`.
-/

open MeasureTheory Metric Set Module BrOC.Harmonic
open scoped ENNReal

noncomputable section

namespace Tesi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Doubling the radius of a ball multiplies its volume by `2 ^ n`. -/
private lemma volume_ball_two_mul [Nontrivial E] (c x : E) (r : ℝ) :
    volume (ball x (2 * r)) = 2 ^ finrank ℝ E * volume (ball c r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume x (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Measure.addHaar_ball_center volume c]

/-- The Carleson function of the tents is at most `2 ^ n C[ν]`. -/
private lemma carlesonFn_le_carlesonBox [Nontrivial E] (ν : Measure (E × ℝ)) (x : E) :
    carlesonFn ν x ≤ 2 ^ finrank ℝ E * carlesonBox ν x := by
  refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hx ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hx
  have h2r : 0 < 2 * r := by positivity
  have hsub : tent (ball c r) ⊆ ball x (2 * r) ×ˢ Ioo 0 (2 * r) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := tent_ball_subset c r hq
    refine ⟨?_, h2, by linarith⟩
    rw [mem_ball] at h1 hx ⊢
    have := dist_triangle_right q.1 x c
    linarith
  have hbox : ν (ball x (2 * r) ×ˢ Ioo 0 (2 * r)) ≤
      carlesonBox ν x * volume (ball x (2 * r)) := by
    refine (ENNReal.div_le_iff_le_mul (Or.inl (measure_ball_pos volume x h2r).ne')
      (Or.inl measure_ball_lt_top.ne)).1 ?_
    exact le_iSup₂_of_le (2 * r) h2r le_rfl
  refine ENNReal.div_le_of_le_mul ((measure_mono hsub).trans (hbox.trans_eq ?_))
  rw [volume_ball_two_mul c x r, ← mul_assoc, mul_comm (carlesonBox ν x)]

/-- `C[ν]` is at most `2 ^ n` times the Carleson function of the tents. -/
private lemma carlesonBox_le_carlesonFn [Nontrivial E] (ν : Measure (E × ℝ)) (x : E) :
    carlesonBox ν x ≤ 2 ^ finrank ℝ E * carlesonFn ν x := by
  refine iSup₂_le fun r hr ↦ ?_
  have hsub : ball x r ×ˢ Ioo 0 r ⊆ tent (ball x (2 * r)) := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨h2, ball_subset_ball' ?_⟩
    rw [mem_ball] at h1
    linarith
  have hx : x ∈ ball x (2 * r) := mem_ball_self (by positivity)
  refine ENNReal.div_le_of_le_mul ((measure_mono hsub).trans
    ((measure_tent_ball_le ν hx).trans_eq ?_))
  rw [volume_ball_two_mul x x r]
  ring

/-- The Carleson function is controlled by the maximal function of the cone integral. -/
private lemma carlesonFn_le_hlMaximal [Nontrivial E] (ν : Measure (E × ℝ)) [SFinite ν] (x : E) :
    carlesonFn ν x ≤ (volume (ball (0 : E) 1))⁻¹ * hlMaximal (coneIntegral ν) x := by
  refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hx ↦ ?_
  set ω := volume (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  set g : E → ℝ≥0∞ := (ball c r).indicator fun _ ↦ 1
  have hg : Measurable g := measurable_const.indicator measurableSet_ball
  have hint : ∫⁻ y in ball c r, coneIntegral ν y = ω * ∫⁻ q, ballAverage g q ∂ν := by
    rw [← lintegral_coneIntegral_mul ν hg, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ ball c r <;> simp [g, hy]
  have htent : ν (tent (ball c r)) ≤ ∫⁻ q, ballAverage g q ∂ν := by
    rw [← lintegral_indicator_one (measurableSet_tent _)]
    refine lintegral_mono (indicator_le' (fun q hq ↦ ?_) fun _ _ ↦ zero_le)
    have hq0 : 0 < volume (ball q.1 q.2) := measure_ball_pos volume _ hq.1
    have h1 : ∫⁻ y in ball q.1 q.2, g y = volume (ball q.1 q.2) := by
      rw [← setLIntegral_one]
      exact setLIntegral_congr_fun measurableSet_ball fun y hy ↦ indicator_of_mem (hq.2 hy) _
    rw [ballAverage, h1, ENNReal.div_self hq0.ne' measure_ball_lt_top.ne, Pi.one_apply]
  have hmax := le_ballMaximal (fun c r ↦ ∫⁻ y in ball c r, coneIntegral ν y) hx
  calc ν (tent (ball c r)) / volume (ball c r)
      ≤ (ω⁻¹ * ∫⁻ y in ball c r, coneIntegral ν y) / volume (ball c r) := by
        refine ENNReal.div_le_div_right ?_ _
        rw [hint, ← mul_assoc, ENNReal.inv_mul_cancel hω0 hωt, one_mul]
        exact htent
    _ = ω⁻¹ * ((∫⁻ y in ball c r, coneIntegral ν y) / volume (ball c r)) := by
        rw [mul_div_assoc]
    _ ≤ ω⁻¹ * hlMaximal (coneIntegral ν) x := mul_le_mul_right hmax _

/-- Comparison of `L^p` integrals from a pointwise comparison up to a finite constant. -/
private lemma lintegral_rpow_le_const_mul {p : ℝ} (hp : 0 ≤ p) {a : ℝ≥0∞} (ha : a ≠ ∞)
    {F G : E → ℝ≥0∞} (h : ∀ x, F x ≤ a * G x) :
    ∫⁻ x, F x ^ p ≤ a ^ p * ∫⁻ x, G x ^ p := by
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ha)]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp]
  exact ENNReal.rpow_le_rpow (h x) hp

/-- **Theorem 9.4** (Coifman, Meyer, Stein). The functionals `C[ν]` and
`A[ν](x) = ∫_{|z - x| < y} y^{-n} dν(z, y)` have comparable `L^p` norms, `1 < p < ∞`. -/
theorem theorem9_4 [Nontrivial E] {p : ℝ} (hp : 1 < p) : ∃ K : ℝ,
    ∀ (ν : Measure (E × ℝ)) [SFinite ν], ν {q | q.2 ≤ 0} = 0 →
      ∫⁻ x, carlesonBox ν x ^ p ≤
          ENNReal.ofReal K * ∫⁻ x, BrOC.Harmonic.coneIntegral ν x ^ p ∧
        ∫⁻ x, BrOC.Harmonic.coneIntegral ν x ^ p ≤
          ENNReal.ofReal K * ∫⁻ x, carlesonBox ν x ^ p := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C, -, hC⟩ := lintegral_coneIntegral_rpow_le (E := E) hp
  set ω := volume (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  set a : ℝ≥0∞ := 2 ^ finrank ℝ E
  have hat : a ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have haω : a * ω⁻¹ ≠ ∞ := ENNReal.mul_ne_top hat (ENNReal.inv_ne_top.2 hω0)
  set M : ℝ := 2 ^ p * 5 ^ finrank ℝ E * p / (p - 1)
  set K₁ : ℝ≥0∞ := (a * ω⁻¹) ^ p * ENNReal.ofReal M
  set K₂ : ℝ≥0∞ := ENNReal.ofReal C * a ^ p
  have hK₁ : K₁ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 haω) ENNReal.ofReal_ne_top
  have hK₂ : K₂ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 hat)
  refine ⟨(K₁ + K₂).toReal, fun ν _ hν ↦ ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hK₁, hK₂⟩)]
  constructor
  · have h1 : ∀ x, carlesonBox ν x ≤ a * ω⁻¹ * hlMaximal (coneIntegral ν) x := fun x ↦ by
      rw [mul_assoc]
      exact (carlesonBox_le_carlesonFn ν x).trans
        (mul_le_mul_right (carlesonFn_le_hlMaximal ν x) _)
    refine (lintegral_rpow_le_const_mul hp0 haω h1).trans ?_
    refine (mul_le_mul_right (lintegral_hlMaximal_rpow_le hp (measurable_coneIntegral ν)) _).trans
      ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_self_add _
  · have hU : ν (tent (univ : Set E))ᶜ = 0 := by
      refine measure_mono_null (fun q hq ↦ ?_) hν
      exact le_of_not_gt fun h ↦ hq ⟨h, subset_univ _⟩
    refine (hC ν univ hU).trans ?_
    rw [setLIntegral_univ]
    refine (mul_le_mul_right
      (lintegral_rpow_le_const_mul hp0 hat (carlesonFn_le_carlesonBox ν)) _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_add_self _

end Tesi
