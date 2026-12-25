/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Interpolation in weighted Bergman spaces: definitions

Definitions for chapter 3, §6 of the thesis: the space `B^p_α` of the holomorphic functions of the
unit disc with `∫ |f|^p (1 - |z|²)^α dm < ∞`, its interpolating sequences, and the density of
Theorem 6.1. Sequences are subsets `Γ` of the disc, and norms and sums have values in `ℝ≥0∞`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

namespace Tesi.Bergman

/-- The unit disc of `ℂ`. -/
abbrev disc : Set ℂ := ball 0 1

/-- The measure `(1 - |z|²)^α dm` on the disc. -/
def weight (α : ℝ) : Measure ℂ :=
  (volume.restrict disc).withDensity fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)

/-- The norm of `B^p_α`: `(∫ |f|^p (1 - |z|²)^α dm)^{1/p}`. -/
def bergmanNorm (p α : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal p) (weight α)

/-- `f ∈ B^p_α`: `f` is holomorphic in the disc, with finite norm. -/
def MemBergman (p α : ℝ) (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f disc ∧ bergmanNorm p α f < ∞

/-- The norm of `ℓ^p_α(Γ)`: `(∑_{a ∈ Γ} |c(a)|^p (1 - |a|²)^{α+2})^{1/p}`. -/
def seqNorm (p α : ℝ) (Γ : Set ℂ) (c : ℂ → ℂ) : ℝ≥0∞ :=
  (∑' a : Γ, ENNReal.ofReal (‖c a‖ ^ p * (1 - ‖(a : ℂ)‖ ^ 2) ^ (α + 2))) ^ (1 / p)

/-- `Γ` is interpolating for `B^p_α` with constant at most `M`. -/
def InterpolatesWith (p α : ℝ) (Γ : Set ℂ) (M : ℝ≥0) : Prop :=
  ∀ c : ℂ → ℂ, seqNorm p α Γ c < ∞ →
    ∃ f, MemBergman p α f ∧ (∀ a ∈ Γ, f a = c a) ∧ bergmanNorm p α f ≤ M * seqNorm p α Γ c

/-- `Γ` is interpolating for `B^p_α`: all the data of `ℓ^p_α(Γ)` are values on `Γ` of functions of
`B^p_α`. -/
def IsInterpolating (p α : ℝ) (Γ : Set ℂ) : Prop :=
  ∀ c : ℂ → ℂ, seqNorm p α Γ c < ∞ → ∃ f, MemBergman p α f ∧ ∀ a ∈ Γ, f a = c a

/-- The pseudohyperbolic distance `|z - w| / |1 - z̄ w|`. -/
def rho (z w : ℂ) : ℝ := ‖z - w‖ / ‖1 - conj z * w‖

/-- The automorphism `φ_z(w) = (z - w) / (1 - z̄ w)` of the disc, which exchanges `0` and `z`. -/
def mobius (z w : ℂ) : ℂ := (z - w) / (1 - conj z * w)

/-- The normalized values `S f(z) = (1 - |z|²)^{(α+2)/p} f(z)` of Lemma 6.2. -/
def normalized (p α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := ((1 - ‖z‖ ^ 2) ^ ((α + 2) / p) : ℝ) * f z

/-- The points of `Γ` have mutual pseudohyperbolic distances at least `δ`. -/
def SeparatedBy (δ : ℝ) (Γ : Set ℂ) : Prop := ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ rho a b

/-- The sum `∑ log (1 / |a|)` over the points `a` of `φ_z(Γ)` with `1 / 2 < |a| < r`, where `φ_z` is
the automorphism of the disc that exchanges `0` and `z`; note that `|φ_z(a)| = ρ(z, a)`. -/
def logSum (Γ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ∑' a : {a ∈ Γ | 1 / 2 < rho z a ∧ rho z a < r}, ENNReal.ofReal (Real.log (1 / rho z a))

/-- The upper density of `Γ` in Theorem 6.1:
`limsup_{r → 1} sup_{z ∈ 𝔻} (∑_{1/2 < |a| < r, a ∈ φ_z(Γ)} log (1 / |a|)) / log (1 / (1 - r))`. -/
def upperDensity (Γ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ (⨆ z ∈ disc, logSum Γ r z) / ENNReal.ofReal (Real.log (1 / (1 - r)))) (𝓝[<] 1)

end Tesi.Bergman
