/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Smooth parametric interval integrals

For `F` smooth in `ℝ × E`, the integral `x ↦ ∫ t in a..b, F (t, x)` is smooth, and its iterated
derivatives are bounded by those of the partial functions `F (t, ·)`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff Interval

namespace Tesi.Bounded

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {F : ℝ × E → V}

/-- The derivative of `F (t, ·)`, as a function of `(t, x)`. -/
@[expose] noncomputable def paramFDeriv (F : ℝ × E → V) (p : ℝ × E) : E →L[ℝ] V :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- The partial derivative of a smooth function is smooth. -/
theorem contDiff_paramFDeriv (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (paramFDeriv F) :=
  (hF.fderiv_right (by simp)).clm_comp contDiff_const

/-- The derivative of `F (t, ·)` is `paramFDeriv F`. -/
theorem hasFDerivAt_slice (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : E) :
    HasFDerivAt (fun y ↦ F (t, y)) (paramFDeriv F (t, x)) x :=
  ((hF.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x (hasFDerivAt_prodMk_right t x)

variable [FiniteDimensional ℝ E]

/-- Differentiation under the integral sign. -/
theorem hasFDerivAt_paramIntegral (hF : ContDiff ℝ ∞ F) (a b : ℝ) (x : E) :
    HasFDerivAt (fun y ↦ ∫ t in a..b, F (t, y)) (∫ t in a..b, paramFDeriv F (t, x)) x := by
  have := FiniteDimensional.proper ℝ E
  have hc : ∀ y : E, Continuous fun t : ℝ ↦ F (t, y) := fun y ↦
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hc' : Continuous (paramFDeriv F) := (contDiff_paramFDeriv hF).continuous
  obtain ⟨C, hC⟩ := ((isCompact_uIcc (a := a) (b := b)).prod
    (isCompact_closedBall x 1)).exists_bound_of_continuousOn hc'.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t ↦ F (t, y)) (F' := fun y t ↦ paramFDeriv F (t, y)) (bound := fun _ ↦ C)
    (s := ball x 1) (ball_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun y ↦ (hc y).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _)
    (hc'.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable ?_
    intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall fun t ht y hy ↦
      hC (t, y) ⟨uIoc_subset_uIcc ht, ball_subset_closedBall hy⟩
  · exact Filter.Eventually.of_forall fun t _ y _ ↦ hasFDerivAt_slice hF t y

/-- The derivative of a parametric integral, as a function. -/
theorem fderiv_paramIntegral (hF : ContDiff ℝ ∞ F) (a b : ℝ) :
    fderiv ℝ (fun y ↦ ∫ t in a..b, F (t, y)) = fun x ↦ ∫ t in a..b, paramFDeriv F (t, x) :=
  funext fun x ↦ (hasFDerivAt_paramIntegral hF a b x).fderiv

/-- A parametric interval integral of a smooth function is smooth. -/
theorem contDiff_paramIntegral (hF : ContDiff ℝ ∞ F) (a b : ℝ) :
    ContDiff ℝ ∞ fun y ↦ ∫ t in a..b, F (t, y) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦
      (hasFDerivAt_paramIntegral hF a b x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_paramIntegral hF a b x).differentiableAt, by simp, ?_⟩
    rw [fderiv_paramIntegral hF]
    exact ih (contDiff_paramFDeriv hF)

/-- Bounds of the derivatives of a parametric integral. -/
theorem norm_iteratedFDeriv_paramIntegral_le (hF : ContDiff ℝ ∞ F) (a b : ℝ) (i : ℕ) (x : E)
    {M : ℝ} (hM : ∀ t ∈ uIcc a b, ‖iteratedFDeriv ℝ i (fun y ↦ F (t, y)) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (fun y ↦ ∫ t in a..b, F (t, y)) x‖ ≤ M * |b - a| := by
  induction i generalizing V with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    simpa using hM t (uIoc_subset_uIcc ht)
  | succ i ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_paramIntegral hF]
    refine ih (contDiff_paramFDeriv hF) fun t ht ↦ ?_
    have e : (fun y ↦ paramFDeriv F (t, y)) = fderiv ℝ fun y ↦ F (t, y) :=
      funext fun y ↦ (hasFDerivAt_slice hF t y).fderiv.symm
    rw [e, norm_iteratedFDeriv_fderiv]
    exact hM t ht

end Tesi.Bounded
