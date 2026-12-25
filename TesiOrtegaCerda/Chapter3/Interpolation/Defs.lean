/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import BerndtssonOrtegaCerda.Defs
public import TesiOrtegaCerda.Chapter3.Bergman.Defs

/-!
# Interpolation and sampling: definitions (chapter 3, sections 2 to 5)

The Laplacian is `Δ = ∂²/∂z∂z̄`, as in the thesis: a quarter of the usual one (`BOC.lap`).
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Tesi.Interpolation

/-! ### Weights in the plane -/

/-- `φ` is subharmonic with bounded Laplacian: `φ` is continuous, and `Δφ = g` in the sense of
distributions with `0 ≤ g ≤ M`. -/
structure IsBoundedWeight (φ g : ℂ → ℝ) : Prop where
  continuous : Continuous φ
  measurable : Measurable g
  nonneg : ∀ z, 0 ≤ g z
  bounded : ∃ M : ℝ, ∀ z, g z ≤ M
  laplacian_eq : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    ∫ z, φ z * BOC.lap χ z = ∫ z, g z * χ z

/-- The integral `∫ |f|^p e^{-φ}`. -/
def fockPow (p : ℝ) (φ : ℂ → ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z))

/-- `f ∈ F^p_φ`: `f` is entire and `∫ |f|^p e^{-φ} < ∞`. -/
def MemFock (p : ℝ) (φ : ℂ → ℝ) (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ fockPow p φ f < ∞

/-- The sum `∑_{a ∈ Γ} |c(a)|^p e^{-φ(a)}`. -/
def seqPow (p : ℝ) (φ : ℂ → ℝ) (Γ : Set ℂ) (c : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' a : Γ, ENNReal.ofReal (‖c a‖ ^ p * Real.exp (-φ a))

/-- `Γ` is interpolating for `F^p_φ`. -/
def IsInterpolating (p : ℝ) (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∀ c : ℂ → ℂ, seqPow p φ Γ c < ∞ → ∃ f, MemFock p φ f ∧ ∀ a ∈ Γ, f a = c a

/-- `Γ` is sampling for `F^p_φ`. -/
def IsSampling (p : ℝ) (φ : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ A B : ℝ≥0, 0 < A ∧ ∀ f, MemFock p φ f →
    A * fockPow p φ f ≤ seqPow p φ Γ f ∧ seqPow p φ Γ f ≤ B * fockPow p φ f

/-! ### Density conditions in the plane -/

/-- `n(Γ ∩ D(z, r)) / r²`, possibly infinite. -/
def count (Γ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ((Γ ∩ ball z r).encard : ℝ≥0∞) / ENNReal.ofReal (r ^ 2)

/-- `Γ` is thin with respect to `g`: for some `r` and `δ > 0`, `n(Γ ∩ D(z, r)) / r² < g(z) - δ`
for almost every `z`. -/
def IsThin (g : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᵐ z, count Γ r z < ENNReal.ofReal (g z - δ)

/-- `Γ` is dense with respect to `g`: for some `r` and `δ > 0`, `n(Γ ∩ D(z, r)) / r² > g(z) + δ`
for almost every `z`. -/
def IsDenseFor (g : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᵐ z, ENNReal.ofReal (g z + δ) < count Γ r z

/-- The mean of `g` over the disc `D(z, r)`. -/
def discMean (g : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ := (Real.pi * r ^ 2)⁻¹ * ∫ w in ball z r, g w

/-- The condition of Theorem 2.4 a). -/
def IsThinAvg (g : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z, count Γ r z < ENNReal.ofReal (discMean g r z - δ)

/-- The condition of Theorem 2.4 b). -/
def IsDenseAvg (g : ℂ → ℝ) (Γ : Set ℂ) : Prop :=
  ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z, ENNReal.ofReal (discMean g r z + δ) < count Γ r z

/-- The upper density `D⁺(Γ) = limsup_{r → ∞} sup_z n(Γ ∩ D(z, r)) / (π r²)`. -/
def upperDensity (Γ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z, count Γ r z / ENNReal.ofReal Real.pi) atTop

/-- The lower density `D⁻(Γ) = liminf_{r → ∞} inf_z n(Γ ∩ D(z, r)) / (π r²)`. -/
def lowerDensity (Γ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z, count Γ r z / ENNReal.ofReal Real.pi) atTop

/-- `Γ` is a finite union of uniformly separated sequences. -/
def IsFiniteUnionSeparated (Γ : Set ℂ) : Prop :=
  ∃ (n : ℕ) (Γs : Fin n → Set ℂ), (∀ i, BOC.IsSeparated (Γs i)) ∧ Γ = ⋃ i, Γs i

/-! ### The disc -/

/-- The weight `α log (1 / (1 - |z|²))` of the disc. -/
def discWeight (α : ℝ) (z : ℂ) : ℝ := α * Real.log (1 / (1 - ‖z‖ ^ 2))

/-- The quotient `∑ log (1 / |a|²) / log (1 / (1 - r))`, with the sum over the points `a` of
`φ_z(Γ)` such that `1 / 2 < |a| < r`; note that `|φ_z(a)| = ρ(z, a)`. -/
def discQuotient (Γ : Set ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  (∑' a : {a ∈ Γ | 1 / 2 < Bergman.rho z a ∧ Bergman.rho z a < r},
    ENNReal.ofReal (Real.log (1 / Bergman.rho z a ^ 2))) / ENNReal.ofReal (Real.log (1 / (1 - r)))

/-- The upper density of Seip in the disc, with the normalization of the thesis. -/
def upperDensityDisc (Γ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z ∈ Bergman.disc, discQuotient Γ r z) (𝓝[<] 1)

/-- The lower density of Seip in the disc, with the normalization of the thesis. -/
def lowerDensityDisc (Γ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z ∈ Bergman.disc, discQuotient Γ r z) (𝓝[<] 1)

/-- `Γ` is a finite union of separated sequences of the disc. -/
def IsFiniteUnionDiskSeparated (Γ : Set ℂ) : Prop :=
  ∃ (n : ℕ) (Γs : Fin n → Set ℂ), (∀ i, BOC.IsDiskSeparated (Γs i)) ∧ Γ = ⋃ i, Γs i

end Tesi.Interpolation
