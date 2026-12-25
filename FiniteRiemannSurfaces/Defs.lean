/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit

/-!
# Finite Riemann surfaces, their hyperbolic geometry and weighted spaces: definitions

An open finite Riemann surface (Definition 2) is given inside a compact Riemann surface `X` (for
instance its double): an open connected set whose boundary is a finite nonempty union of analytic
circles, each with a two-sided annular coordinate. The Poincaré metric (curvature `-1`) is defined
with holomorphic discs (Kobayashi-Royden), so that the uniformization theorem is not needed to state
the results.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped Manifold ENNReal

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Definition 2.** An open finite Riemann surface inside a compact Riemann surface `X`. -/
structure FiniteSurface (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- The surface, an open connected subset of `X`. -/
  carrier : Set X
  /-- The surface is open. -/
  isOpen_carrier : IsOpen carrier
  /-- The surface is connected. -/
  isConnected_carrier : IsConnected carrier
  /-- The number of boundary curves. -/
  numEnds : ℕ
  /-- The boundary is not empty. -/
  numEnds_pos : 0 < numEnds
  /-- The inner radius of the annular coordinate of each boundary curve. -/
  inner : Fin numEnds → ℝ
  /-- The inner radii are between `0` and `1`. -/
  inner_mem : ∀ i, inner i ∈ Ioo (0 : ℝ) 1
  /-- The annular coordinate around each boundary curve. -/
  collar : Fin numEnds → OpenPartialHomeomorph X ℂ
  /-- The annular coordinates are holomorphic. -/
  collar_mem : ∀ i, collar i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X
  /-- The image of an annular coordinate is an annulus, symmetric in the unit circle. -/
  collar_target : ∀ i, (collar i).target = {ζ : ℂ | inner i < ‖ζ‖ ∧ ‖ζ‖ < (inner i)⁻¹}
  /-- The surface is the part of the annulus inside the unit disc. -/
  mem_carrier_iff : ∀ i, ∀ x ∈ (collar i).source, x ∈ carrier ↔ ‖collar i x‖ < 1
  /-- The boundary of the surface is the union of the unit circles of the coordinates. -/
  frontier_eq : frontier carrier = ⋃ i, {x ∈ (collar i).source | ‖collar i x‖ = 1}
  /-- The domains of the annular coordinates are disjoint. -/
  disjoint_collar : Pairwise fun i j ↦ Disjoint (collar i).source (collar j).source

/-- The funnel `t < |ζ| < 1` of the end `i`. -/
def FiniteSurface.funnel (S : FiniteSurface X) (i : Fin S.numEnds) (t : ℝ) : Set X :=
  {x ∈ (S.collar i).source | t < ‖S.collar i x‖ ∧ ‖S.collar i x‖ < 1}

/-- `f` is a holomorphic disc in `V`. -/
def IsDisc (V : Set X) (f : ℂ → X) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (ball (0 : ℂ) 1) ∧ MapsTo f (ball (0 : ℂ) 1) V

/-- Distance between two points of `V` along one holomorphic disc (curvature `-1`). -/
noncomputable def discDist (V : Set X) (p q : X) : ℝ≥0∞ :=
  ⨅ (f : ℂ → X) (_ : IsDisc V f) (a ∈ ball (0 : ℂ) 1) (b ∈ ball (0 : ℂ) 1)
    (_ : f a = p) (_ : f b = q),
    ENNReal.ofReal (2 * Real.artanh (‖a - b‖ / ‖1 - (starRingEnd ℂ) a * b‖))

/-- The Poincaré (Kobayashi) distance of `V`: chains of holomorphic discs. -/
noncomputable def hypEDist (V : Set X) (p q : X) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (x : ℕ → X) (_ : x 0 = p) (_ : x n = q),
    ∑ i ∈ Finset.range n, discDist V (x i) (x (i + 1))

/-- The hyperbolic disc `D(z, r)`. -/
def hypDisc (V : Set X) (z : X) (r : ℝ) : Set X :=
  {w | w ∈ V ∧ hypEDist V z w < ENNReal.ofReal r}

/-- Density of the Poincaré metric of `V` in the coordinate `e`: the metric is
`hypDensity V e p * |dζ|`. In the unit disc it is `2 / (1 - |ζ|²)`. -/
noncomputable def hypDensity (V : Set X) (e : OpenPartialHomeomorph X ℂ) (p : X) : ℝ≥0∞ :=
  ⨅ (f : ℂ → X) (_ : IsDisc V f) (_ : f 0 = p), 2 / ENNReal.ofReal ‖deriv (e ∘ f) 0‖

/-- A continuous function is subharmonic on `U`: local submean inequality in the charts. -/
def IsSubharmonicOn (u : X → ℝ) (U : Set X) : Prop :=
  ContinuousOn u U ∧ ∀ x ∈ U, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    u x ≤ Real.circleAverage (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) r

/-- The Perron family of the Green function of the open set `V` with pole at `z`. -/
def perronFamily (V : Set X) (z : X) : Set (X → ℝ) :=
  {v | IsSubharmonicOn v (V \ {z}) ∧ (∃ K ⊆ V, IsCompact K ∧ ∀ x ∉ K, v x = 0) ∧
    ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] z, v x + Real.log ‖chartAt ℂ z x - chartAt ℂ z z‖ ≤ C}

/-- The Green function `g_V(z, w)` of the open set `V` (positive, with pole `log 1/|w - z|` at `z`;
the value at `w = z` is `0`, without meaning). -/
noncomputable def green (V : Set X) (z w : X) : ℝ :=
  ⨆ v : perronFamily V z, v.val w

variable [MeasurableSpace X]

/-- `A` is the hyperbolic area of `S`. -/
def IsHypArea (S : Set X) (A : Measure X) : Prop :=
  A Sᶜ = 0 ∧ ∀ e ∈ atlas ℂ X, (A.restrict e.source).map e =
    (volume.restrict (e.target ∩ e.symm ⁻¹' S)).withDensity fun ζ ↦ hypDensity S e (e.symm ζ) ^ 2

/-- A weight on `S`: `φ` is continuous and `Δφ = μ` in the sense of distributions in every chart. -/
def IsWeight (S : Set X) (φ : X → ℝ) (μ : Measure X) : Prop :=
  μ Sᶜ = 0 ∧ ∀ e ∈ atlas ℂ X, AnalysisToolkit.IsSubharmonicWeight (e.target ∩ e.symm ⁻¹' S)
    (φ ∘ e.symm) ((μ.restrict e.source).map e)

/-- The Laplacian `μ` of the weight is bounded above and below with respect to the hyperbolic
area. -/
def HasBoundedLaplacian (S : Set X) (μ : Measure X) : Prop :=
  ∃ c C : NNReal, 0 < c ∧ ∀ e ∈ atlas ℂ X,
    let A := (volume.restrict (e.target ∩ e.symm ⁻¹' S)).withDensity
      fun ζ ↦ hypDensity S e (e.symm ζ) ^ 2
    c • A ≤ (μ.restrict e.source).map e ∧ (μ.restrict e.source).map e ≤ C • A

/-- The norm `sup_S |f| e^{-φ}`. -/
noncomputable def supNorm (S : Set X) (φ : X → ℝ) (f : X → ℂ) : ℝ≥0∞ :=
  ⨆ z ∈ S, ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))

/-- `f` belongs to `A_φ(S)`. -/
def MemA (S : Set X) (φ : X → ℝ) (f : X → ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S ∧ supNorm S φ f < ∞

/-- `Λ` is interpolating for `A_φ(S)`. -/
def IsInterpolating (S : Set X) (φ : X → ℝ) (Λ : Set X) : Prop :=
  ∀ v : X → ℂ, supNorm Λ φ v < ∞ → ∃ f, MemA S φ f ∧ ∀ l ∈ Λ, f l = v l

/-- `E` is a sampling set for `A_φ(S)`. -/
def IsSampling (S : Set X) (φ : X → ℝ) (E : Set X) : Prop :=
  ∃ C : NNReal, ∀ f, MemA S φ f → supNorm S φ f ≤ C * supNorm E φ f

/-- `f` belongs to `A^p_φ(S)`, for the area `A`. -/
def MemAp (S : Set X) (A : Measure X) (φ : X → ℝ) (p : ℝ) (f : X → ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S ∧ ∫⁻ z in S, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z)) ∂A < ∞

/-- `Λ` is interpolating for `A^p_φ(S)` (Definition 15). -/
def IsInterpolatingLp (S : Set X) (A : Measure X) (φ : X → ℝ) (p : ℝ) (Λ : Set X) : Prop :=
  ∀ v : X → ℂ, ∑' l : Λ, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) < ∞ →
    ∃ f, MemAp S A φ p f ∧ ∀ l ∈ Λ, f l = v l

/-- `Λ` is uniformly separated. -/
def IsUniformlySeparated (S : Set X) (Λ : Set X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ Λ.PairwiseDisjoint fun l ↦ hypDisc S l ε

/-- The quotient in the densities (1.1), with the factor `1/π` that is missing in the paper:
`(i/π)∂∂̄φ = Δφ/(2π)`. -/
noncomputable def densityRatio (S : Set X) (μ : Measure X) (Λ : Set X) (r : ℝ) (z : X) : ℝ≥0∞ :=
  (∑' l : {l // l ∈ Λ ∧ ENNReal.ofReal (1 / 2) < hypEDist S z l ∧ l ∈ hypDisc S z r},
      ENNReal.ofReal (green (hypDisc S z r) z l)) /
    ((∫⁻ w in hypDisc S z r, ENNReal.ofReal (green (hypDisc S z r) z w) ∂μ) /
      ENNReal.ofReal (2 * Real.pi))

/-- The upper density `D⁺_φ(Λ)`. -/
noncomputable def upperDensity (S : Set X) (μ : Measure X) (Λ : Set X) : ℝ≥0∞ :=
  limsup (fun r ↦ ⨆ z ∈ S, densityRatio S μ Λ r z) atTop

/-- The lower density `D⁻_φ(Λ)`. -/
noncomputable def lowerDensity (S : Set X) (μ : Measure X) (Λ : Set X) : ℝ≥0∞ :=
  liminf (fun r ↦ ⨅ z ∈ S, densityRatio S μ Λ r z) atTop

end FRS
