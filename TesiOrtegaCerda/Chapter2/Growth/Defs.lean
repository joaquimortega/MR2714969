/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ZeroSetsBidisk.Defs

/-!
# The class `A^{-∞}` of the bidisc: definitions

Definitions for chapter 2, §3 of the thesis. The currents, their densities `θ_jk = H_jk σ` and the
solutions of `i∂∂̄u = Θ` are those of `ZeroSetsBidisk` (namespace `ZB`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

namespace Tesi.Growth

/-- `δ(z) = min (1 - |z₁|²) (1 - |z₂|²)`, comparable to the distance to the topological boundary of
the bidisc. -/
def deltaTop (z : ℂ × ℂ) : ℝ := min (ZB.rho z.1) (ZB.rho z.2)

/-- `Δ(z) = max (1 - |z₁|²) (1 - |z₂|²)`, comparable to the distance to the distinguished boundary
of the bidisc. -/
def deltaDist (z : ℂ × ℂ) : ℝ := max (ZB.rho z.1) (ZB.rho z.2)

/-- The disc `D_z` of centre `z` and radius `(1 - |z|) / 2`. -/
def halfDisc (z : ℂ) : Set ℂ := ball z ((1 - ‖z‖) / 2)

/-- `u ≤ C log (e / δ)` almost everywhere in the bidisc, for some constant `C`. -/
def GrowthBound (u : ℂ × ℂ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)),
    u z ≤ C * Real.log (Real.exp 1 / deltaTop z)

/-- The class `A^{-∞}(D²)`: `f` is holomorphic in the bidisc and `|f| ≤ C δ^{-n}` for some `C`,
`n`. -/
def MemAInfty (f : ℂ × ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f ZB.bidisc ∧ ∃ (C : ℝ) (n : ℕ), ∀ z ∈ ZB.bidisc, ‖f z‖ ≤ C / deltaTop z ^ n

/-- The integral of the condition on `θ₁₂` in Proposition 3.2, `θ_jk = H_jk σ`. -/
def mixedIntegral (α : ℝ) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    ℝ≥0∞ :=
  ∫⁻ ζ, ENNReal.ofReal (ZB.rho ζ.1 ^ (α + 1) / ‖1 - conj ζ.1 * z.1‖ ^ (α + 2) *
    (ZB.rho ζ.2 ^ (α + 1) / ‖1 - conj ζ.2 * z.2‖ ^ (α + 2))) * ‖H 0 1 ζ‖ₑ ∂σ

/-- The integral of the condition on `θ₁₁` in Proposition 3.2. -/
def leftIntegral (α : ℝ) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ENNReal.ofReal (ZB.rho ζ.1 ^ (α + 2) / ‖1 - conj ζ.1 * z‖ ^ (α + 2) *
    ZB.rho ζ.2 ^ α) * ‖H 0 0 ζ‖ₑ ∂σ

/-- The integral of the condition on `θ₂₂` in Proposition 3.2. -/
def rightIntegral (α : ℝ) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ, ENNReal.ofReal (ZB.rho ζ.2 ^ (α + 2) / ‖1 - conj ζ.2 * z‖ ^ (α + 2) *
    ZB.rho ζ.1 ^ α) * ‖H 1 1 ζ‖ₑ ∂σ

/-- The three conditions of Proposition 3.2, with constant `C`. -/
structure KernelCondition (α : ℝ) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ)
    (C : ℝ) : Prop where
  /-- The condition on `θ₁₂`, at the points with `|z₁| = |z₂|`. -/
  mixed : ∀ z ∈ ZB.bidisc, ‖z.1‖ = ‖z.2‖ →
    mixedIntegral α σ H z ≤ ENNReal.ofReal (C * Real.log (Real.exp 1 / ZB.rho z.1))
  /-- The condition on `θ₁₁`. -/
  left : ∀ z ∈ ZB.disc,
    leftIntegral α σ H z ≤ ENNReal.ofReal (C * Real.log (Real.exp 1 / ZB.rho z))
  /-- The condition on `θ₂₂`. -/
  right : ∀ z ∈ ZB.disc,
    rightIntegral α σ H z ≤ ENNReal.ofReal (C * Real.log (Real.exp 1 / ZB.rho z))

/-- The condition of Theorem 3.4: the integral of `(δ / Δ) (θ₁₁ + θ₂₂)` over
`(D × D_z) ∪ (D_z × D)` is at most `C |D_z|`, for every `z ∈ D`. -/
def CylinderCondition (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ z ∈ ZB.disc, ∫⁻ ζ in (ZB.disc ×ˢ halfDisc z) ∪ (halfDisc z ×ˢ ZB.disc),
    ENNReal.ofReal (deltaTop ζ / deltaDist ζ) * (‖H 0 0 ζ‖ₑ + ‖H 1 1 ζ‖ₑ) ∂σ ≤
      ENNReal.ofReal C * volume (halfDisc z)

/-- The components of the normal `(g'(λ), -1)` to the graph of `g`, up to conjugation. -/
def graphNormal (g : ℂ → ℂ) (j : Fin 2) (w : ℂ) : ℂ := if j = 0 then deriv g w else -1

end Tesi.Growth
