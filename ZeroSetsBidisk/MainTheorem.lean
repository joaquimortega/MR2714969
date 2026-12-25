/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Sufficiency
public import ZeroSetsBidisk.Necessity

/-!
# The main theorem

J. Ortega-Cerdà, *Zero sets of holomorphic functions in the bidisk*, Theorem 2.1, for `1 ≤ p < ∞`,
and Theorem 2.4 (Charpentier), which is the case `p = 1`.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal ComplexConjugate Distributions

namespace ZB

/-- **Theorem 2.1.** There is a solution `u ∈ Lᵖ(D²)` of `i∂∂̄u = Θ` if and only if the function
(1) is in `Lᵖ(D²)`. -/
theorem theorem21 {Θ : ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : IsSlicing Θ κ₁ κ₂)
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∃ u : ℂ × ℂ → ℝ, IsSolution Θ u ∧ MemLp u (ENNReal.ofReal p) (volume.restrict bidisc)) ↔
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p < ∞ := by
  have hp0 : 0 < p := by linarith
  have hpE : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hfm : AEStronglyMeasurable (sliceMass κ₁ κ₂ ε) (volume.restrict bidisc) :=
    (measurable_sliceMass hκ.left hκ.right ε).aestronglyMeasurable
  have hiff : eLpNorm (sliceMass κ₁ κ₂ ε) (ENNReal.ofReal p) (volume.restrict bidisc) < ∞ ↔
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p < ∞ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hpE ENNReal.ofReal_ne_top hfm,
      ENNReal.toReal_ofReal hp0.le]
    rfl
  constructor
  · rintro ⟨u, hu, hup⟩
    obtain ⟨C, hC⟩ := necessity hp hε0 hε1
    exact hiff.1 ((hC Θ κ₁ κ₂ hκ u hu).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hup.eLpNorm_lt_top))
  · intro hf
    obtain ⟨C, hC⟩ := sufficiency hp hε0 hε1
    obtain ⟨u, hu, hup⟩ := hC Θ κ₁ κ₂ hκ hf
    exact ⟨u, hu, (memLp_iff_eLpNorm_of_ne_zero hpE).2
      (hup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hiff.2 hf)))⟩

/-- **Theorem 2.4** (Charpentier). There is a solution `u ∈ L¹(D²)` of `i∂∂̄u = Θ` if and only if
`Θ` satisfies the weighted Blaschke condition. -/
theorem theorem24 {Θ : ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : IsSlicing Θ κ₁ κ₂) :
    (∃ u : ℂ × ℂ → ℝ, IsSolution Θ u ∧ IntegrableOn u bidisc) ↔
      (∫⁻ z₂ in disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₁ z₂)) +
        ∫⁻ z₁ in disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₂ z₁) < ∞ := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h := theorem21 hκ le_rfl h0 h1
  simp only [ENNReal.ofReal_one, memLp_one_iff_integrable, ENNReal.rpow_one] at h
  exact h.trans (lintegral_sliceMass_lt_top_iff hκ.left hκ.right h0 h1)

/-- **The remark after Theorem 2.4** (p. 105): for `p = 1` condition (1), the integrability of
`sliceMass`, is equivalent to the weighted Blaschke condition of Theorem 2.4. -/
theorem blaschke_iff_condition_one {Θ : ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}
    (hκ : IsSlicing Θ κ₁ κ₂) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z < ∞ ↔
      (∫⁻ z₂ in disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₁ z₂)) +
        ∫⁻ z₁ in disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₂ z₁) < ∞ :=
  lintegral_sliceMass_lt_top_iff hκ.left hκ.right hε0 hε1

end ZB
