/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Theorem34

/-!
# Proposition 9.6 (Triebel)

## Implementation notes

CORRECTION: the printed statement is false for `f = 1`; the inequality is proved for test functions,
the only case used in Lemma 9.3, and then the integral over a compact part of `Ω` is not needed.

SIMPLIFICATION: the order is the opposite of that of the thesis: it follows from `BrOC.theorem3_4`
(Lemma 9.3), which is not proved from Proposition 9.6.
-/

open MeasureTheory Metric Set Module InnerProductSpace
open scoped ENNReal Laplacian

noncomputable section

namespace Tesi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian is bounded by `n` times the norm of the second derivative. -/
private lemma abs_laplacian_le (f : E → ℝ) (x : E) :
    |Δ f x| ≤ finrank ℝ E * ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← Real.norm_eq_abs, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖iteratedFDeriv ℝ 2 f x‖ fun i _ ↦ ?_).trans_eq
    (by simp)
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  simp [Fin.prod_univ_two]

/-- **Proposition 9.6** (Triebel), corrected: the inequality holds for test functions, and then the
integral over a compact part of `Ω` is not needed. For `f = 1` the printed statement is false. -/
theorem proposition9_6 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : BrOC.IsC2Domain Ω) {p : ℝ}
    (hp : 1 < p) : ∃ K : ℝ, ∀ f : E → ℝ, BrOC.IsTestFunction Ω f →
      ∫⁻ x in Ω, ENNReal.ofReal (|f x| ^ p / BrOC.bdist Ω x ^ (2 * p)) ≤
        ENNReal.ofReal K * ∫⁻ x in Ω, ENNReal.ofReal (‖iteratedFDeriv ℝ 2 f x‖ ^ p) := by
  obtain ⟨M, hM⟩ := BrOC.theorem3_4 hn hΩ hp
  have hp0 : 0 ≤ p := by linarith
  have hn0 : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  refine ⟨max M 0 * (finrank ℝ E : ℝ) ^ p, fun f hf ↦ ?_⟩
  have hL : ∀ x, |f x| ^ p / BrOC.bdist Ω x ^ (2 * p) =
      |f x| ^ p * BrOC.bdist Ω x ^ (-2 * p) := fun x ↦ by
    have h0 : 0 ≤ BrOC.bdist Ω x := infDist_nonneg
    rw [neg_mul, Real.rpow_neg h0, div_eq_mul_inv]
  have hR : ∫⁻ x in Ω, ENNReal.ofReal (|Δ f x| ^ p) ≤ ENNReal.ofReal ((finrank ℝ E : ℝ) ^ p) *
      ∫⁻ x in Ω, ENNReal.ofReal (‖iteratedFDeriv ℝ 2 f x‖ ^ p) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn0 _), ← Real.mul_rpow hn0 (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (abs_nonneg _) (abs_laplacian_le f x) hp0)
  simp only [hL]
  refine (hM f hf).trans ?_
  rw [ENNReal.ofReal_mul (le_max_right _ _), mul_assoc]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hR

end Tesi
