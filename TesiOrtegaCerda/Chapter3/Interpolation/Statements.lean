/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter3.Interpolation.Defs

/-! # Chapter 3, sections 2 to 5 (statements) -/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Tesi.Interpolation

variable {φ g : ℂ → ℝ} {Γ : Set ℂ} {α p : ℝ}

/-- **Theorem 2.1** (Seip, Wallstén). -/
theorem theorem2_1 (hα : 0 < α) (Γ : Set ℂ) :
    IsInterpolating 2 (fun z ↦ α * ‖z‖ ^ 2) Γ ↔
      BOC.IsSeparated Γ ∧ upperDensity Γ < ENNReal.ofReal (α / Real.pi) := by
  sorry

/-- **Theorem 2.2** (Seip, Wallstén). -/
theorem theorem2_2 (hα : 0 < α) (Γ : Set ℂ) :
    IsSampling 2 (fun z ↦ α * ‖z‖ ^ 2) Γ ↔ IsFiniteUnionSeparated Γ ∧
      ∃ Γ' ⊆ Γ, BOC.IsSeparated Γ' ∧ ENNReal.ofReal (α / Real.pi) < lowerDensity Γ' := by
  sorry

/-- **Theorem 2.3**, interpolation. -/
theorem theorem2_3a (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsThin g Γ) :
    IsInterpolating 2 φ Γ := by
  sorry

/-- **Theorem 2.3**, sampling. -/
theorem theorem2_3b (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsDenseFor g Γ) :
    IsSampling 2 φ Γ := by
  sorry

/-- **Theorem 2.4 a)**. -/
theorem theorem2_4a (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsThinAvg g Γ) :
    IsInterpolating 2 φ Γ := by
  sorry

/-- **Theorem 2.4 b)**. -/
theorem theorem2_4b (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsDenseAvg g Γ) :
    IsSampling 2 φ Γ := by
  sorry

/-- **Theorem 4.1**: interpolation in `BF_φ`, with the norm `sup |f|² e^{-φ}`. -/
theorem theorem4_1 (hφ : IsBoundedWeight φ g) (hΓ : BOC.IsSeparated Γ) (h : IsThinAvg g Γ) :
    BOC.IsBFInterpolating φ Γ := by
  sorry

/-- **Theorem 4.3**, for every `1 ≤ p < ∞`: a uniformly separated sequence which is thin with
respect to `(2 / p) Δφ` is interpolating for `F^p_φ`. -/
theorem theorem4_3 (hφ : IsBoundedWeight φ g) (hp : 1 ≤ p) (hΓ : BOC.IsSeparated Γ)
    (h : IsThin (fun z ↦ 2 / p * g z) Γ) : IsInterpolating p φ Γ := by
  sorry

/-- **Theorem 4.3** with the averaged condition of Theorem 2.4. -/
theorem theorem4_3_avg (hφ : IsBoundedWeight φ g) (hp : 1 ≤ p) (hΓ : BOC.IsSeparated Γ)
    (h : IsThinAvg (fun z ↦ 2 / p * g z) Γ) : IsInterpolating p φ Γ := by
  sorry

/-- **Theorem 3.1** (Seip). -/
theorem theorem3_1 (hα : 0 < α) (hΓ : Γ ⊆ Bergman.disc) :
    BOC.IsDiskInterpolating (discWeight α) Γ ↔
      BOC.IsDiskSeparated Γ ∧ upperDensityDisc Γ < ENNReal.ofReal α := by
  sorry

/-- The interpolating sequences of the Bergman space `B^p_α`: the converse of Theorem 6.1. -/
theorem bergman_isInterpolating_iff (hp : 1 ≤ p) (hα : -1 < α) (hΓ : Γ ⊆ Bergman.disc) :
    Bergman.IsInterpolating p α Γ ↔ (∃ δ : ℝ, 0 < δ ∧ Bergman.SeparatedBy δ Γ) ∧
      Bergman.upperDensity Γ < ENNReal.ofReal ((α + 1) / p) := by
  sorry

/-- **Theorem 3.2** (Seip). -/
theorem theorem3_2 (hα : 0 < α) (hΓ : Γ ⊆ Bergman.disc) :
    BOC.IsDiskSampling (discWeight α) Γ ↔ IsFiniteUnionDiskSeparated Γ ∧
      ∃ Γ' ⊆ Γ, BOC.IsDiskSeparated Γ' ∧ ENNReal.ofReal α < lowerDensityDisc Γ' := by
  sorry

/-- **Proposition 4.4.** If `Δψ ≥ δ > 0` and `2 ≤ p < ∞`, then `∂̄u = f` has a solution with
`∫ |u|^p e^{-p ψ̃ / 2} ≤ C ∫ |f|^p e^{-p ψ / 2}`, where `ψ̃(z) = sup_{|ζ - z| < 1} ψ(ζ)` and the
constant `C` depends only on `δ` and `p`. -/
theorem proposition4_4 (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ →
    (∀ z, δ ≤ BOC.lap ψ z) → ∀ f : ℂ → ℂ, AEStronglyMeasurable f →
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * ψ z)) < ∞ →
      ∃ u : ℂ → ℂ, BOC.IsWeakDbarSol univ u f ∧
        ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ p * Real.exp (-(p / 2) * BOC.supBall ψ 1 z)) ≤
          ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * ψ z)) := by
  sorry

end Tesi.Interpolation
