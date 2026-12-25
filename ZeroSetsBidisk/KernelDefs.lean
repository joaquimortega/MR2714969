/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Defs

/-!
# The integral kernels

The weighted analogues (weight `1 - |ζ|²`) of the kernels (3) of the paper. The extra power of
`1 - |ζ|²` makes the operators bounded on `Lᵖ` for all `1 ≤ p < ∞`, including `p = 1`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace ZB

/-- The fundamental kernel `m(ζ, z)`: `∂∂̄_ζ m = δ_z - h(·, z)`, `∂∂̄_z m = δ_ζ`. -/
def mKer (ζ z : ℂ) : ℝ :=
  (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
    rho ζ * (2 * ((1 - conj ζ * z)⁻¹).re - 1) +
    rho ζ ^ 2 / 2 * (2 * (((1 - conj ζ * z) ^ 2)⁻¹).re - 1)) / Real.pi

/-- The kernel of the projection onto the holomorphic functions vanishing at `0`. -/
def qKer (ζ z : ℂ) : ℂ := 2 * rho ζ / Real.pi * (((1 - conj ζ * z) ^ 3)⁻¹ - 1)

/-- The kernel of the projection onto the harmonic functions, `h = q + q̄ + 2ρ/π`. -/
def hKer (ζ z : ℂ) : ℝ := 2 * rho ζ / Real.pi * (2 * (((1 - conj ζ * z) ^ 3)⁻¹).re - 1)

/-- The kernel `t(ζ, z)`, with `∂_ζ t = q` and `t = 0` for `|ζ| = 1`. -/
def tKer (ζ z : ℂ) : ℂ :=
  -(rho ζ ^ 2 / Real.pi) * z * (3 - 3 * (conj ζ * z) + (conj ζ * z) ^ 2) /
    (1 - conj ζ * z) ^ 3

/-- The positive kernel `b(ζ, z) = ρ(ζ) / |1 - ζ̄ z|³` that dominates all the others. -/
def bKer (ζ z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (rho ζ / ‖1 - conj ζ * z‖ ^ 3)

/-- The operator `F ↦ ∫ k(ζ₁, w) F(w, ζ₂) dm(w)`, acting on the first variable of a test function
(integration in the *second* variable `z` of the kernel). -/
def opFst (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : ℂ := ∫ w in disc, k ζ.1 w * F (w, ζ.2)

/-- The operator `F ↦ ∫ k(ζ₂, w) F(ζ₁, w) dm(w)`, acting on the second variable. -/
def opSnd (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) : ℂ := ∫ w in disc, k ζ.2 w * F (ζ.1, w)

end ZB
