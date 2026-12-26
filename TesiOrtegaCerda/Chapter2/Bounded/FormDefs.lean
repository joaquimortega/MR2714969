/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Defs

/-!
# Closed real `(1,1)`-forms smooth in the closed bidisc

Definitions for Lemma 2.5 of chapter 2 for general forms (blueprint `M50_GeneralData.md`, part B).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate

namespace Tesi.Bounded

/-- `Θ = i ∑ θ_jk dz_j ∧ dz̄_k` is a closed real `(1,1)`-form with coefficients in `C^∞(D̄²)`, the
restrictions to the closed bidisc of the functions of `C^∞(ℂ²)`. -/
structure IsClosedRealForm (θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) : Prop where
  /-- The coefficients are smooth. -/
  contDiff : ∀ j k, ContDiff ℝ ∞ (θ j k)
  /-- The form is real. -/
  conj_symm : ∀ j k, ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, conj (θ j k z) = θ k j z
  /-- The form is closed: `∂_l θ_jk = ∂_j θ_lk`. The condition `∂̄_l θ_jk = ∂̄_k θ_jl` follows. -/
  closed : ∀ j k l, ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ZB.dz l (θ j k) z = ZB.dz j (θ l k) z

/-- `slicePotential` for a form `θ`. -/
def formSlicePotential (θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℝ :=
  2 / Real.pi * ((∫ ζ in ZB.disc, Real.log ‖1 - conj ζ * z.1‖ * (θ 0 0 (ζ, z.2)).re) +
    ∫ ζ in ZB.disc, Real.log ‖1 - conj ζ * z.2‖ * (θ 1 1 (z.1, ζ)).re)

/-- `torusTerm` for a form `θ`. -/
def formTorusTerm (θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℝ :=
  1 / (2 * Real.pi ^ 2) * (∫ s₁ in (0)..(2 * Real.pi), ∫ s₂ in (0)..(2 * Real.pi),
    Complex.log (1 - conj (circleMap 0 1 s₁) * z.1) *
      Complex.log (1 - circleMap 0 1 s₂ * conj z.2) *
      (circleMap 0 1 s₁ * conj (circleMap 0 1 s₂) * θ 0 1 (circleMap 0 1 s₁, circleMap 0 1 s₂) -
        conj (circleMap 0 1 s₁ * conj (circleMap 0 1 s₂) *
          θ 0 1 (circleMap 0 1 s₁, circleMap 0 1 s₂)))).re

end Tesi.Bounded
