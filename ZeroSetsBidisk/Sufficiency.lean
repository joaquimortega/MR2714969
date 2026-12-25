/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Sufficiency.Verification

/-!
# Sufficiency of the condition of Theorem 2.1

J. Ortega-Cerdà, *Zero sets of holomorphic functions in the bidisk*, §2.3: if
`f(z) = θ₁₁(D_{z₁}, z₂) + θ₂₂(z₁, D_{z₂})` belongs to `Lᵖ(D²)`, the explicit solution `ZB.sol` of
`i ∂∂̄u = Θ` satisfies `‖u‖_p ≤ C ‖f‖_p`.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Distributions

namespace ZB

/-- The norm estimate in the sufficiency part of Theorem 2.1 (§2.3). -/
theorem sufficiency {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ (Θ : ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ), IsSlicing Θ κ₁ κ₂ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p < ∞ →
        ∃ u : ℂ × ℂ → ℝ, IsSolution Θ u ∧
          eLpNorm u (ENNReal.ofReal p) (volume.restrict bidisc) ≤
            ENNReal.ofReal C *
              eLpNorm (sliceMass κ₁ κ₂ ε) (ENNReal.ofReal p) (volume.restrict bidisc) := by
  obtain ⟨C, hC⟩ := exists_lintegral_sol_rpow_le hp hε0 hε1
  have hp0 : 0 < p := by linarith
  have hpE : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  refine ⟨(C : ℝ) ^ (1 / p), fun Θ κ₁ κ₂ hκ hf ↦ ?_⟩
  obtain ⟨σ, H, h⟩ := Θ.exists_density
  have hm := hasMass_of_lt_top h hκ
    ((lintegral_sliceMass_lt_top_iff hκ.left hκ.right hε0 hε1).1 (lintegral_lt_top_of_rpow hp hf))
  have := hκ.left.isSFiniteKernel
  have := hκ.right.isSFiniteKernel
  have hsm : StronglyMeasurable (sol κ₁ κ₂ σ H) := stronglyMeasurable_sol h
  have hfm : AEStronglyMeasurable (sliceMass κ₁ κ₂ ε) (volume.restrict bidisc) :=
    (measurable_sliceMass hκ.left hκ.right ε).aestronglyMeasurable
  have hle := hC h hκ
  refine ⟨sol κ₁ κ₂ σ H, ⟨?_, coeff_eq_integral_sol h hκ hm⟩, ?_⟩
  · refine IntegrableOn.locallyIntegrableOn ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact lintegral_lt_top_of_rpow hp
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf))
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE ENNReal.ofReal_ne_top
        hsm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE ENNReal.ofReal_ne_top hfm,
      ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg (by positivity), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow hle (by positivity)

end ZB
