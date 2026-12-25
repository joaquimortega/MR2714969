/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ZeroSetsBidisk.Defs

/-!
# Divisors and the Cousin problems

The definitions of §1 of chapter 0, for an open set `Ω` of a complex normed space: the first and
the second Cousin problem, Cousin data, and principal divisors; domains of holomorphy, pseudoconvex
sets, analytic sets of pure dimension `n - 1`, and the condition `H²(Ω, ℤ) = 0`.
-/

open Set Complex MeasureTheory
open scoped ContDiff Distributions

@[expose] public noncomputable section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `g ∈ H*(U)`: `g` is holomorphic and has no zeros in `U`. -/
def IsUnitOn (g : E → ℂ) (U : Set E) : Prop :=
  DifferentiableOn ℂ g U ∧ ∀ z ∈ U, g z ≠ 0

/-- The **first Cousin problem** is always solvable in `Ω`: if `f_ij ∈ H(U_i ∩ U_j)` satisfy
`f_ij = -f_ji` and `f_ij + f_jk + f_ki = 0`, there are `g_i ∈ H(U_i)` with `f_ij = g_i - g_j`. -/
def CousinOne (Ω : Set E) : Prop :=
  ∀ (ι : Type v) (U : ι → Set E) (f : ι → ι → E → ℂ), (∀ i, IsOpen (U i)) → ⋃ i, U i = Ω →
    (∀ i j, DifferentiableOn ℂ (f i j) (U i ∩ U j)) →
    (∀ i j, ∀ z ∈ U i ∩ U j, f i j z = -f j i z) →
    (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, f i j z + f j k z + f k i z = 0) →
    ∃ g : ι → E → ℂ, (∀ i, DifferentiableOn ℂ (g i) (U i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, f i j z = g i z - g j z

/-- The **second Cousin problem** is always solvable in `Ω`: if `f_ij ∈ H*(U_i ∩ U_j)` satisfy
`f_ij = f_ji⁻¹` and `f_ij f_jk f_ki = 1`, there are `g_i ∈ H*(U_i)` with `f_ij = g_i / g_j`. -/
def CousinTwo (Ω : Set E) : Prop :=
  ∀ (ι : Type v) (U : ι → Set E) (f : ι → ι → E → ℂ), (∀ i, IsOpen (U i)) → ⋃ i, U i = Ω →
    (∀ i j, IsUnitOn (f i j) (U i ∩ U j)) →
    (∀ i j, ∀ z ∈ U i ∩ U j, f i j z = (f j i z)⁻¹) →
    (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, f i j z * f j k z * f k i z = 1) →
    ∃ g : ι → E → ℂ, (∀ i, IsUnitOn (g i) (U i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, f i j z = g i z / g j z

/-- `f` and `h` define the same divisor in `U`: `f = g h` with `g ∈ H*(U)`. -/
def SameDivisorOn (f h : E → ℂ) (U : Set E) : Prop :=
  ∃ g : E → ℂ, IsUnitOn g U ∧ ∀ z ∈ U, f z = g z * h z

/-- A **Cousin datum** `(U_i, f_i)` in `Ω`, which defines a divisor: the `U_i` are an open cover,
`f_i ∈ H(U_i)` does not vanish identically on any nonempty open subset of `U_i`, and
`f_i / f_j ∈ H*(U_i ∩ U_j)`. -/
structure IsCousinDatum {ι : Type v} (Ω : Set E) (U : ι → Set E) (f : ι → E → ℂ) : Prop where
  /-- The sets are open. -/
  isOpen : ∀ i, IsOpen (U i)
  /-- The sets cover `Ω`. -/
  iUnion_eq : ⋃ i, U i = Ω
  /-- The functions are holomorphic. -/
  differentiableOn : ∀ i, DifferentiableOn ℂ (f i) (U i)
  /-- The functions are not locally zero. -/
  exists_ne_zero : ∀ i, ∀ V ⊆ U i, IsOpen V → V.Nonempty → ∃ z ∈ V, f i z ≠ 0
  /-- The functions are compatible. -/
  sameDivisorOn : ∀ i j, SameDivisorOn (f i) (f j) (U i ∩ U j)

/-- The divisor of the Cousin datum `(U_i, f_i)` is **principal**: it is defined by a function `F`
holomorphic in `Ω`. -/
def IsPrincipal {ι : Type v} (Ω : Set E) (U : ι → Set E) (f : ι → E → ℂ) : Prop :=
  ∃ F : E → ℂ, DifferentiableOn ℂ F Ω ∧ ∀ i, SameDivisorOn F (f i) (U i)

/-- The equation `∂̄u = η` has a smooth solution in `Ω` for every smooth `(0,1)`-form `η` with
`∂̄η = 0` in `Ω`. A `(0,1)`-form is a function `η` whose values are antilinear forms, and
`∂̄u(z)` is the form `v ↦ (Du(z)v + i Du(z)(iv)) / 2`. -/
def DbarSolvable (Ω : Set E) : Prop :=
  ∀ η : E → E →L[ℝ] ℂ, ContDiffOn ℝ ∞ η Ω →
    (∀ z ∈ Ω, ∀ v, η z (I • v) = -I * η z v) →
    (∀ z ∈ Ω, ∀ v w, fderiv ℝ η z v w + I * fderiv ℝ η z (I • v) w =
      fderiv ℝ η z w v + I * fderiv ℝ η z (I • w) v) →
    ∃ u : E → ℂ, ContDiffOn ℝ ∞ u Ω ∧
      ∀ z ∈ Ω, ∀ v, (fderiv ℝ u z v + I * fderiv ℝ u z (I • v)) / 2 = η z v

/-- `Ω` is a **domain of holomorphy** (Hörmander's definition): it is open, and there are no open
sets `∅ ≠ U₁ ⊆ Ω ∩ U₂`, with `U₂` connected and not contained in `Ω`, such that every `f ∈ H(Ω)`
agrees on `U₁` with a function holomorphic in `U₂`. -/
def IsDomainOfHolomorphy (Ω : Set E) : Prop :=
  IsOpen Ω ∧ ∀ U₁ U₂ : Set E, IsOpen U₁ → IsOpen U₂ → U₁.Nonempty → U₁ ⊆ Ω ∩ U₂ →
    IsConnected U₂ → ¬ U₂ ⊆ Ω →
    ∃ f : E → ℂ, DifferentiableOn ℂ f Ω ∧ ∀ g : E → ℂ, DifferentiableOn ℂ g U₂ → ¬ EqOn f g U₁

/-- `Ω` is **pseudoconvex**: it is open and has a continuous plurisubharmonic exhaustion `ψ`. That
`ψ` is plurisubharmonic means that `ψ z` is at most the mean of `ψ` on the circle `z + ζ v`,
`|ζ| = 1`, if the closed disc `z + ζ v`, `|ζ| ≤ 1`, is contained in `Ω`. -/
def IsPseudoconvex (Ω : Set E) : Prop :=
  IsOpen Ω ∧ ∃ ψ : E → ℝ, ContinuousOn ψ Ω ∧
    (∀ z ∈ Ω, ∀ v : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → z + ζ • v ∈ Ω) →
      ψ z ≤ Real.circleAverage (fun ζ ↦ ψ (z + ζ • v)) 0 1) ∧
    ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c}

/-- The second Čech cohomology group of `Ω` with integer coefficients is zero, `Ȟ²(Ω, ℤ) = 0`: every
2-cocycle of locally constant integer functions `c_ijk` on an open cover `(U_i)` is a coboundary
on a refinement `(V_a)`, `V_a ⊆ U_τ(a)`. Index sets in the universe of `E` are enough, because every
cover has a refinement indexed by the points of `Ω`. If `Ω` is not open the condition is empty. -/
def CechH2Zero (Ω : Set E) : Prop :=
  ∀ (ι : Type u) (U : ι → Set E) (c : ι → ι → ι → E → ℤ), (∀ i, IsOpen (U i)) → ⋃ i, U i = Ω →
    (∀ i j k, ContinuousOn (c i j k) (U i ∩ U j ∩ U k)) →
    (∀ i j k l, ∀ z ∈ U i ∩ U j ∩ U k ∩ U l,
      c j k l z - c i k l z + c i j l z - c i j k z = 0) →
    ∃ (κ : Type u) (V : κ → Set E) (τ : κ → ι) (b : κ → κ → E → ℤ),
      (∀ a, IsOpen (V a)) ∧ ⋃ a, V a = Ω ∧ (∀ a, V a ⊆ U (τ a)) ∧
      (∀ a a', ContinuousOn (b a a') (V a ∩ V a')) ∧
      ∀ a a' a'', ∀ z ∈ V a ∩ V a' ∩ V a'',
        c (τ a) (τ a') (τ a'') z = b a' a'' z - b a a'' z + b a a' z

/-- `X` is an **analytic set of pure dimension `n - 1`** in `Ω ⊆ ℂⁿ` (or empty): every `p ∈ Ω` has
an open neighbourhood `V ⊆ Ω` and `f ∈ H(V)`, not identically zero on any nonempty open subset of
`V`, with `X ∩ V = {f = 0}`. -/
def IsAnalyticHypersurface (Ω X : Set E) : Prop :=
  X ⊆ Ω ∧ ∀ p ∈ Ω, ∃ (V : Set E) (f : E → ℂ), IsOpen V ∧ p ∈ V ∧ V ⊆ Ω ∧
    DifferentiableOn ℂ f V ∧ (∀ W ⊆ V, IsOpen W → W.Nonempty → ∃ z ∈ W, f z ≠ 0) ∧
    X ∩ V = {z ∈ V | f z = 0}

/-- `Θ` is the **current of the divisor** of the Cousin datum `(U_i, f_i)` of the bidisc:
`Θ = i∂∂̄ log|f_i|` in `U_i`, that is, `θ_jk = ∂_j ∂̄_k log|f_i|` as distributions in `U_i`. -/
def IsDivisorCurrent {ι : Type v} (U : ι → Set (ℂ × ℂ)) (f : ι → ℂ × ℂ → ℂ)
    (Θ : ZB.ClosedPositiveCurrent) : Prop :=
  ∀ (i : ι) (φ : 𝓓(ZB.bidisc, ℂ)), tsupport φ ⊆ U i → ∀ j k : Fin 2,
    Θ.coeff j k φ = ∫ z in (ZB.bidisc : Set (ℂ × ℂ)),
      (Real.log ‖f i z‖ : ℂ) * ZB.dz j (ZB.dzbar k φ) z

end Tesi.Cousin
