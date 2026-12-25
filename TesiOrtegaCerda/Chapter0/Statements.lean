/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Defs
public import ZeroSetsBidisk.ZeroVarieties

/-!
# Chapter 0: statements (scaffold)
-/

open Set Complex MeasureTheory
open scoped ComplexConjugate ComplexOrder Distributions

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Theorem 1.1**: if the second Cousin problem is always solvable, every divisor is
principal. -/
theorem theorem1_1 {Ω : Set E} (h : CousinTwo.{u, v} Ω) {ι : Type v} {U : ι → Set E}
    {f : ι → E → ℂ} (hf : IsCousinDatum Ω U f) : IsPrincipal Ω U f := by
  sorry

/-- **Theorem 1.2**, the argument of the thesis: if `∂̄u = ω` is solvable in `Ω`, the first Cousin
problem is always solvable. -/
theorem theorem1_2 [FiniteDimensional ℂ E] {Ω : Set E} (h : DbarSolvable Ω) :
    CousinOne.{u, v} Ω := by
  sorry

/-- **Theorem 1.2** in the plane: the first Cousin problem is solvable in every open set. -/
theorem theorem1_2_plane {Ω : Set ℂ} (hΩ : IsOpen Ω) : CousinOne.{0, v} Ω := by
  sorry

/-- **Theorem 1.2** in the bidisc. -/
theorem theorem1_2_bidisc : CousinOne.{0, v} (ZB.bidisc : Set (ℂ × ℂ)) := by
  sorry

/-- The second Cousin problem is always solvable in the bidisc. -/
theorem cousinTwo_bidisc : CousinTwo.{0, v} (ZB.bidisc : Set (ℂ × ℂ)) := by
  sorry

/-- **Theorem 1.3** in the bidisc: every divisor is principal. -/
theorem theorem1_3_bidisc {ι : Type v} {U : ι → Set (ℂ × ℂ)} {f : ι → ℂ × ℂ → ℂ}
    (hf : IsCousinDatum (ZB.bidisc : Set (ℂ × ℂ)) U f) :
    IsPrincipal (ZB.bidisc : Set (ℂ × ℂ)) U f := by
  sorry

/-- **Theorem 3.1** in the bidisc: the coefficients of a positive closed current are measures. -/
theorem theorem3_1 (Θ : ZB.ClosedPositiveCurrent) :
    ∃ (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ), ZB.IsDensity Θ σ H := by
  sorry

/-- **Theorem 3.1** in the bidisc, the inequality
`|(θ_jk, ψ)|² ≤ (θ_jj, ψ) (θ_kk, ψ)` for `ψ ≥ 0`. -/
theorem theorem3_1_inequality (Θ : ZB.ClosedPositiveCurrent) {ψ : 𝓓(ZB.bidisc, ℂ)}
    (hψ : ∀ z, 0 ≤ ψ z) (j k : Fin 2) :
    ‖Θ.coeff j k ψ‖ ^ 2 ≤ ‖Θ.coeff j j ψ‖ * ‖Θ.coeff k k ψ‖ := by
  sorry

/-- **Theorem 3.2 (Lelong-Poincaré)** in the bidisc: a divisor has a current `Θ`, the one of any
function that defines it, and each solution `u` of `i∂∂̄u = Θ` is `log|f|` for a function `f` that
defines the divisor. -/
theorem theorem3_2 {ι : Type v} {U : ι → Set (ℂ × ℂ)} {f : ι → ℂ × ℂ → ℂ}
    (hf : IsCousinDatum (ZB.bidisc : Set (ℂ × ℂ)) U f) :
    ∃ Θ : ZB.ClosedPositiveCurrent,
      (∀ F : ℂ × ℂ → ℂ, DifferentiableOn ℂ F ZB.bidisc → (∀ i, SameDivisorOn F (f i) (U i)) →
        ZB.IsSolution Θ fun z ↦ Real.log ‖F z‖) ∧
      ∀ u : ℂ × ℂ → ℝ, ZB.IsSolution Θ u →
        ∃ F : ℂ × ℂ → ℂ, DifferentiableOn ℂ F ZB.bidisc ∧ (∀ i, SameDivisorOn F (f i) (U i)) ∧
          (fun z ↦ Real.log ‖F z‖) =ᵐ[volume.restrict (ZB.bidisc : Set (ℂ × ℂ))] u := by
  sorry

end Tesi.Cousin
