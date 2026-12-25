/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Dbar

/-!
# Densities and weighted spaces in the disc: definitions (blueprint M13)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- The hyperbolic distance of the disc, with curvature `-1`. -/
noncomputable def dd (z w : ℂ) : ℝ := 2 * TauCeti.hyperbolicDist z w

/-- The distance `dd` is symmetric. -/
theorem dd_symm (z w : ℂ) : dd z w = dd w z := by
  rw [dd, dd, TauCeti.hyperbolicDist_comm]

/-- The distance `dd` vanishes on the diagonal. -/
theorem dd_self (z : ℂ) : dd z z = 0 := by
  rw [dd, TauCeti.hyperbolicDist_self, mul_zero]

/-- The Green function of a hyperbolic disc of radius `R`, at distance `d` from the centre. -/
noncomputable def gR (R d : ℝ) : ℝ :=
  max 0 (Real.log (Real.tanh (R / 2)) - Real.log (Real.tanh (d / 2)))

/-- The kernel of the density: `gR` outside the disc of radius `1 / 2`. -/
noncomputable def kap (R : ℝ) (z w : ℂ) : ℝ := if 1 / 2 < dd z w then gR R (dd z w) else 0

/-- The numerator of the density: the sum of the kernel over the points of `Λ`. -/
noncomputable def discSum (R : ℝ) (Λ : Set ℂ) (z : ℂ) : ℝ≥0∞ := ∑' l : Λ, ENNReal.ofReal (kap R z l)

/-- The denominator of the density: the integral of the kernel over `2π`. -/
noncomputable def discMass (R : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  (∫⁻ w in 𝔻, ENNReal.ofReal (kap R z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)

/-- The counting measure of `Λ` with the weight `1 - |z|²`. -/
noncomputable def cnt1 (Λ : Set ℂ) : Measure ℂ :=
  (Measure.count.restrict Λ).withDensity fun z ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2)

/-- The holomorphic functions with finite weighted `L^p` norm. -/
def MemP (p : ℝ≥0∞) (φ : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f 𝔻 ∧ eLpNorm (wt φ f) p dm1 < ∞

/-- Interpolation in weighted `L^p` with constant `K`. -/
def IsInterpWith (p : ℝ≥0∞) (φ : ℂ → ℝ) (Λ : Set ℂ) (K : ℝ≥0) : Prop :=
  ∀ v : ℂ → ℂ, eLpNorm (wt φ v) p (cnt1 Λ) < ∞ → ∃ f, MemP p φ f ∧ (∀ l ∈ Λ, f l = v l) ∧
    eLpNorm (wt φ f) p dm1 ≤ K * eLpNorm (wt φ v) p (cnt1 Λ)

/-- Interpolation with constant `K` in the sup norm of `Defs`; no hypothesis on `Λ`. -/
def IsInterpSup (φ : ℂ → ℝ) (Λ : Set ℂ) (K : ℝ≥0) : Prop :=
  ∀ v : ℂ → ℂ, supNorm Λ φ v < ∞ → ∃ f, DifferentiableOn ℂ f 𝔻 ∧ (∀ l ∈ Λ, f l = v l) ∧
    supNorm 𝔻 φ f ≤ K * supNorm Λ φ v

/-- A subset of the disc whose points have mutual distance at least `δ`. -/
def Sep (δ : ℝ) (Λ : Set ℂ) : Prop := Λ ⊆ 𝔻 ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dd a b

/-- `h(d) = -log tanh (d/2)`, the Green function of the disc at distance `d`. -/
noncomputable def hh (d : ℝ) : ℝ := -Real.log (Real.tanh (d / 2))

/-- The Euclidean radius of the hyperbolic disc of radius `R` with centre `0`. -/
noncomputable def tR (R : ℝ) : ℝ := Real.tanh (R / 2)

/-- Green function of `ball 0 t`. -/
noncomputable def Gt (t : ℝ) (z w : ℂ) : ℝ :=
  Real.log (‖(t : ℂ) ^ 2 - (starRingEnd ℂ) w * z‖ / (t * ‖z - w‖))

/-- A subset of the disc with finitely many points in every compact subset of the disc. -/
def LocFin (Λ : Set ℂ) : Prop := Λ ⊆ 𝔻 ∧ ∀ K ⊆ 𝔻, IsCompact K → (Λ ∩ K).Finite

/-- The bound for the number of points of a `δ`-separated set in a disc of radius `R`. -/
noncomputable def pack (δ R : ℝ) : ℝ := Real.sinh ((R + δ / 2) / 2) ^ 2 / Real.sinh (δ / 4) ^ 2

/-- The supremum over `E` of `‖f‖ e^{-φ}`. -/
noncomputable def nrm (φ : ℂ → ℝ) (E : Set ℂ) (f : ℂ → ℂ) : ℝ≥0∞ := ⨆ z ∈ E, ‖wt φ f z‖ₑ

end FRS.Disc
