/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Theorem44
import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
import TesiOrtegaCerda.Foundations.Schatten

/-!
# Toeplitz operators on the Bergman space of the disc

Definitions for §4 of chapter 1. The Toeplitz operator with symbol `ν` is defined by the formula of
the thesis, with the kernel `(1 - z w̄)⁻²` (without the factor `1/π`), so that `T_ν = π` for the
Lebesgue measure `ν`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Tesi.Toeplitz

/-- The unit disc as an open set. -/
def discOpens : TopologicalSpace.Opens ℂ := ⟨BrOC.disc, isOpen_ball⟩

/-- The Bergman space `A²(𝔻)`: the classes of `L²(𝔻, dm)` with a holomorphic representative. -/
abbrev BergmanDisc : Type := TauCeti.bergmanSpace ℂ discOpens

/-- The value at `z ∈ 𝔻` of the holomorphic representative of `f ∈ A²(𝔻)`. -/
abbrev value (f : BergmanDisc) (z : ℂ) : ℂ :=
  TauCeti.WeightedBergmanSpace.representative f z

/-- `T` is the Toeplitz operator `T_ν f(z) = ∫_𝔻 f(w) (1 - z w̄)⁻² dν(w)` of the measure `ν`: a
bounded operator of `A²(𝔻)` given by this formula, where the functions of `A²(𝔻)` are in `L²(ν)`. -/
def IsToeplitz (ν : Measure ℂ) (T : BergmanDisc →L[ℂ] BergmanDisc) : Prop :=
  ∀ f : BergmanDisc, MemLp (value f) 2 (ν.restrict BrOC.disc) ∧
    ∀ z ∈ BrOC.disc, value (T f) z = ∫ w in BrOC.disc, value f w / (1 - z * conj w) ^ 2 ∂ν

/-- The invariant area `dλ = (1 - |z|²)⁻² dm` of the disc. -/
def invArea : Measure ℂ :=
  (volume.restrict BrOC.disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹

/-- The condition of item 3 of Theorem 4.1: `∫_𝔻 |f| dν ≤ C ‖f‖_q` for every holomorphic `f`. -/
def IsCarlesonFor (ν : Measure ℂ) (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f BrOC.disc →
    ∫⁻ z in BrOC.disc, ‖f z‖ₑ ∂ν ≤
      ENNReal.ofReal C * eLpNorm f q (volume.restrict BrOC.disc)

end Tesi.Toeplitz
