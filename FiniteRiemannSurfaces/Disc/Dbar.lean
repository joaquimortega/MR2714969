/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar
public import OrtegaCerdaMultipliers.Theorem2

/-!
# Weights on the disc and the `L^p` estimates for `∂̄` (blueprint M07, D3)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

namespace Disc
/-- The open unit disc. -/
noncomputable abbrev 𝔻 : Set ℂ := ball (0 : ℂ) 1
/-- A subharmonic weight in the disc with Laplacian between `c` and `C` times the area. -/
structure IsDW (c C : ℝ≥0) (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  /-- `φ` is a subharmonic weight in the disc with Laplacian `μ`. -/
  weight : AnalysisToolkit.IsSubharmonicWeight 𝔻 φ μ
  /-- The Laplacian is at least `c` times the area. -/
  lower : c • areaDisc ≤ μ
  /-- The Laplacian is at most `C` times the area. -/
  upper : μ ≤ C • areaDisc
/-- Lebesgue measure in the disc with the density `1 / (1 - |z|²)`. -/
noncomputable def dm1 : Measure ℂ :=
  (volume.restrict 𝔻).withDensity fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2))
/-- The function `f e^{-φ}`. -/
noncomputable def wt (φ : ℂ → ℝ) (f : ℂ → ℂ) : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ)
/-- The weighted `L^p` estimates in the disc: one weak solution of `∂̄u = f` for all `p`. -/
def DbarEstimate : Prop := ∀ c C : ℝ≥0, 0 < c → ∃ B : ℝ≥0, ∀ φ μ, IsDW c C φ μ →
  ∀ f : ℂ → ℂ, AEStronglyMeasurable f (volume.restrict 𝔻) →
    (∃ p : ℝ≥0∞, 1 ≤ p ∧ eLpNorm (fun z ↦ f z * ((1 - ‖z‖ ^ 2) * Real.exp (-φ z) : ℝ)) p dm1 < ∞) →
    ∃ u : ℂ → ℂ, AnalysisToolkit.IsWeakDbarSol 𝔻 u f ∧ ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm (wt φ u) p dm1 ≤
        B * eLpNorm (fun z ↦ f z * ((1 - ‖z‖ ^ 2) * Real.exp (-φ z) : ℝ)) p dm1

/-- The two hyperbolic areas of the disc, of curvature `-4`, are the same measure. -/
theorem hypArea_eq : OC.hypArea = AnalysisToolkit.hyperbolicArea := rfl

/-- The area of curvature `-1` is four times the one of curvature `-4`. -/
theorem smul_areaDisc (c : ℝ≥0) : c • areaDisc = ENNReal.ofReal (4 * c) • OC.hypArea := by
  rw [areaDisc, hypArea_eq, smul_smul]
  have : ENNReal.ofReal (4 * c) = ((c * 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; ring
  rw [this]; rfl

/-- The weighted `L^p` estimates in the disc, with one solution for all `p`. -/
theorem dbarEstimate : DbarEstimate := by
  intro c C hc
  have ha : (0 : ℝ) < 4 * c := by positivity
  obtain ⟨B, hB⟩ := OC.theorem2_uniform ((4 * C : ℝ).toNNReal * 16 / (4 * c : ℝ).toNNReal)
    ((2 * ⌈1 / ((4 * c : ℝ) * Real.pi)⌉₊ + 1) * 1) (by positivity)
  refine ⟨B, fun φ μ h f hf hp ↦ ?_⟩
  have M : OC.MeasClassDisc μ _ _ := OC.measClassDisc_of_le_hypArea (b := 4 * C) ha
    (smul_areaDisc c ▸ h.lower) (smul_areaDisc C ▸ h.upper)
  exact hB φ μ ⟨h.weight.continuousOn, h.weight.measure_lt_top, h.weight.measure_compl,
    h.weight.integral_mul_laplacian⟩ M.doubling M.mass f hf hp

end Disc

end FRS
