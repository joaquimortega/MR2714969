/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import CharpentierOrtegaCerda.Defs
public import ZeroSetsBidisk.Defs

/-!
# Negative solutions for general currents: definitions

Definitions for chapter 2, §2 of the thesis (Lemmas 2.4–2.7 and Theorem 2.1'). Currents, slices and
solutions are those of `ZeroSetsBidisk` (namespace `ZB`); tori and corners are those of
`CharpentierOrtegaCerda` (namespace `COC`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal ComplexConjugate Distributions

namespace Tesi.Bounded

/-- The support of `θ₁₂` does not meet the open set `U`. -/
def VanishesOn (Θ : ZB.ClosedPositiveCurrent) (U : Set (ℂ × ℂ)) : Prop :=
  ∀ φ : 𝓓(ZB.bidisc, ℂ), tsupport φ ⊆ U → Θ.coeff 0 1 φ = 0

/-- The mass `∫ δ (θ₁₁ + θ₂₂)`, where `δ(z) = min (1 - |z₁|) (1 - |z₂|)` is the distance to the
boundary of the bidisc, in terms of the slices of the current. It is comparable to the mass
`∫ δ |Θ|` of the thesis, because `2 |θ₁₂| ≤ θ₁₁ + θ₂₂`. -/
def blaschkeMass (κ₁ κ₂ : Kernel ℂ ℂ) : ℝ≥0∞ :=
  (∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (min (1 - ‖ζ‖) (1 - ‖w‖)) ∂κ₁ w) +
    ∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (min (1 - ‖w‖) (1 - ‖ζ‖)) ∂κ₂ w

/-- The coefficient `θ_jk = ∂_j ∂̄_k u` of `i∂∂̄u`, for a smooth function `u`. -/
def leviCoeff (u : ℂ × ℂ → ℝ) (j k : Fin 2) : ℂ × ℂ → ℂ := ZB.dz j (ZB.dzbar k fun z ↦ (u z : ℂ))

/-- The integral of `u` over the torus `|z₁| = |z₂| = t`, with respect to `dθ₁ dθ₂`. -/
def torusIntegral (u : ℂ × ℂ → ℝ) (t : ℝ) : ℝ :=
  ∫ s₁ in (0)..(2 * Real.pi), ∫ s₂ in (0)..(2 * Real.pi), u (circleMap 0 t s₁, circleMap 0 t s₂)

/-- The integral of `u` over `(D_t × T_t) ∪ (T_t × D_t)`, with respect to `dm × dθ`. -/
def crossIntegral (u : ℂ × ℂ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0)..(2 * Real.pi), ∫ ζ in ball (0 : ℂ) t, u (ζ, circleMap 0 t s)) +
    ∫ s in (0)..(2 * Real.pi), ∫ ζ in ball (0 : ℂ) t, u (circleMap 0 t s, ζ)

/-- The logarithmic potentials of the slices of `θ₁₁` and `θ₂₂` in Lemma 2.5, for
`θ_jk = ∂_j∂̄_k u`:
`(2 / π) (∫ log |1 - ζ̄ z₁| θ₁₁(ζ, z₂) dm(ζ) + ∫ log |1 - ζ̄ z₂| θ₂₂(z₁, ζ) dm(ζ))`. -/
def slicePotential (u : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  2 / Real.pi * ((∫ ζ in ZB.disc, Real.log ‖1 - conj ζ * z.1‖ * (leviCoeff u 0 0 (ζ, z.2)).re) +
    ∫ ζ in ZB.disc, Real.log ‖1 - conj ζ * z.2‖ * (leviCoeff u 1 1 (z.1, ζ)).re)

/-- The term of Lemma 2.5 over `Δ = {|ζ₁| = |ζ₂|}`. As the form integrated there is exact, it is the
integral over the torus `∂Δ = T²`
`(1 / 2π²) Re ∫ log (1 - ζ̄₁ z₁) log (1 - ζ₂ z̄₂) (a - ā)(ζ) dθ₁ dθ₂`, `a = ζ₁ ζ̄₂ θ₁₂`. -/
def torusTerm (u : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  1 / (2 * Real.pi ^ 2) * (∫ s₁ in (0)..(2 * Real.pi), ∫ s₂ in (0)..(2 * Real.pi),
    Complex.log (1 - conj (circleMap 0 1 s₁) * z.1) *
      Complex.log (1 - circleMap 0 1 s₂ * conj z.2) *
      (circleMap 0 1 s₁ * conj (circleMap 0 1 s₂) *
          leviCoeff u 0 1 (circleMap 0 1 s₁, circleMap 0 1 s₂) -
        conj (circleMap 0 1 s₁ * conj (circleMap 0 1 s₂) *
          leviCoeff u 0 1 (circleMap 0 1 s₁, circleMap 0 1 s₂)))).re

end Tesi.Bounded
