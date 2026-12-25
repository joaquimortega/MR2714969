/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ZeroSetsBidisk.Defs

/-!
# Andersson's formula: kernels

The one-variable kernels of chapter 2, Theorem 1.4 of the thesis, as functions; they are integrated
in `ζ` with respect to Lebesgue measure. In the thesis the kernel `k = -s` is printed with the wrong
sign.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Tesi.Andersson

/-- The Bergman kernel `1 / (π (1 - ζ̄ z)²)`. -/
def bKer (ζ z : ℂ) : ℂ := 1 / (Real.pi * (1 - conj ζ * z) ^ 2)

/-- `s(ζ, z) = (1 - |ζ|²) / (π (1 - ζ̄ z) (z - ζ))`. -/
def sKer (ζ z : ℂ) : ℂ := ZB.rho ζ / (Real.pi * ((1 - conj ζ * z) * (z - ζ)))

/-- `t(ζ, z) = (1 - |ζ|²) z (1 / (1 - ζ̄ z) + 1 / (1 - ζ̄ z)²) / π`. -/
def tKer (ζ z : ℂ) : ℂ :=
  ZB.rho ζ * z * (1 / (1 - conj ζ * z) + 1 / (1 - conj ζ * z) ^ 2) / Real.pi

/-- `m(ζ, z) = (log |(ζ - z) / (1 - ζ̄ z)|² + (1 - |ζ|²)(1 - |ζ z|²) / |1 - ζ̄ z|²) / π`. -/
def mKer (ζ z : ℂ) : ℝ :=
  (Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) +
    ZB.rho ζ * (1 - ‖ζ * z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) / Real.pi

/-- The operator `Π = B₁B₂ + B̄₁B̄₂ - E₁E₂` of the thesis. -/
def pluriharmonicPart (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∫ ζ in (ZB.bidisc : Set (ℂ × ℂ)), u ζ * (bKer ζ.1 z.1 * bKer ζ.2 z.2 +
    conj (bKer ζ.1 z.1 * bKer ζ.2 z.2) - 1 / Real.pi ^ 2)

/-- The operator `L` of Theorem 1.4, applied to `i∂∂̄u`; `θ_jk = ∂_j ∂̄_k u`. -/
def anderssonSolution (u : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  let θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ := fun j k ↦ ZB.dz j (ZB.dzbar k u)
  (∫ ζ in (ZB.bidisc : Set (ℂ × ℂ)), (1 / Real.pi : ℝ) * mKer ζ.2 z.2 * θ 1 1 ζ) +
    (∫ ζ in (ZB.bidisc : Set (ℂ × ℂ)), (1 / Real.pi : ℝ) * mKer ζ.1 z.1 * θ 0 0 ζ) +
    (∫ ζ in (ZB.bidisc : Set (ℂ × ℂ)), (tKer ζ.1 z.1 * sKer ζ.2 z.2 +
      conj (sKer ζ.1 z.1) * conj (tKer ζ.2 z.2) - tKer ζ.1 z.1 * conj (tKer ζ.2 z.2)) * θ 0 1 ζ) +
    (∫ w in ZB.disc, mKer w z.1 * θ 0 0 (w, z.2)) -
    (∫ ζ in (ZB.bidisc : Set (ℂ × ℂ)), mKer ζ.1 z.1 * conj (bKer ζ.2 z.2) * θ 0 0 ζ) +
    ∫ ζ in (ZB.bidisc : Set (ℂ × ℂ)), conj (tKer ζ.1 z.1) * conj (sKer ζ.2 z.2) * θ 1 0 ζ

end Tesi.Andersson
