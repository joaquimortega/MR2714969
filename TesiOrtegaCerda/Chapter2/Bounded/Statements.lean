/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Defs

/-! Scaffold: the statements of module M24 (chapter 2, Lemmas 2.4–2.7 and Theorem 2.1'). -/

public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Topology ContDiff

namespace Tesi.Bounded

variable {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}

/-- **Lemma 2.4**, first part: near the tori of the curve `θ₁₂` vanishes and the masses of the slices
are constant, `π / 2` times the numbers of zeros. -/
theorem lemma2_4_slices {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : COC.IsRadiusCurve η₁ η₂) (hE : COC.AvoidsTori h η₁ η₂)
    (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖h z‖) (hκ : ZB.IsSlicing Θ κ₁ κ₂) :
    ∃ M N : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus (η₁ t) (η₂ t) ⊆ U ∧
      VanishesOn Θ U ∧ ∀ᵐ z ∂volume.restrict (U ∩ ball 0 1),
        κ₁ z.2 (ball 0 (η₁ t)) = ENNReal.ofReal (Real.pi / 2) * M ∧
          κ₂ z.1 (ball 0 (η₂ t)) = ENNReal.ofReal (Real.pi / 2) * N := by sorry

/-- **Lemma 2.4**, second part: the Blaschke condition, in a stronger form. -/
theorem lemma2_4_blaschke {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : COC.IsRadiusCurve η₁ η₂) (hE : COC.AvoidsTori h η₁ η₂)
    (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖h z‖) (hκ : ZB.IsSlicing Θ κ₁ κ₂) :
    (∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ₁ w) < ⊤ ∧
      (∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ₂ w) < ⊤ ∧
        blaschkeMass κ₁ κ₂ < ⊤ := by sorry

/-- **Lemma 2.5**, with the sign of the last term corrected: the equation has a solution, smooth up to the boundary,
with explicit values on the torus. -/
theorem lemma2_5 {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∃ v : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∃ G : ℂ × ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ ∀ z ∈ ball 0 1, v z = u z + (G z).re) ∧
        ∀ z ∈ COC.torus 1 1, v z = slicePotential u z + torusTerm u z := by sorry

/-- **Lemma 2.7** (a formula of Jensen type in the bidisc). -/
theorem lemma2_7 {u : ℂ × ℂ → ℝ} {R r₀ r : ℝ} (hu : ContDiffOn ℝ 2 u (ball 0 R)) (h0 : 0 < r₀)
    (hr : r₀ ≤ r) (hR : r < R) :
    crossIntegral u r = 2 * (∫ t in r₀..r, t * torusIntegral u t) + crossIntegral u r₀ +
      4 * ∫ t in r₀..r, (∫ z in ball (0 : ℂ × ℂ) t,
        ((leviCoeff u 0 0 z).re + (leviCoeff u 1 1 z).re)) / t := by sorry

/-- **Lemma 2.6**: Rudin's theorem with bounds, for currents. The constant is absolute. -/
theorem lemma2_6 : ∃ C : ℝ≥0, ∀ (Θ : ZB.ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ) (r : ℝ)
    (M A : ℝ≥0), ZB.IsSlicing Θ κ₁ κ₂ → r < 1 → VanishesOn Θ (COC.corner r) →
      (∀ᵐ z ∂volume.restrict (COC.corner r), κ₁ z.2 ZB.disc + κ₂ z.1 ZB.disc ≤ M) →
        blaschkeMass κ₁ κ₂ ≤ A → ∃ u, ZB.IsSolution Θ u ∧
          (∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0) ∧
            ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ C * (M + A) := by sorry

/-- **Theorem 2.1'**: sufficient conditions for the existence of a negative solution. -/
theorem theorem2_1_prime (hκ : ZB.IsSlicing Θ κ₁ κ₂) {r₁ r₂ : ℕ → ℝ}
    (hr₁ : ∀ n, r₁ n ∈ Ico (0 : ℝ) 1) (hr₂ : ∀ n, r₂ n ∈ Ico (0 : ℝ) 1)
    (hr₁1 : Tendsto r₁ atTop (𝓝 1)) (hr₂1 : Tendsto r₂ atTop (𝓝 1))
    (ha : ∀ n, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus (r₁ n) (r₂ n) ⊆ U ∧ VanishesOn Θ U)
    (hb : ∃ M : ℝ≥0, ∀ n, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ COC.torus (r₁ n) (r₂ n) ⊆ U ∧
      ∀ᵐ z ∂volume.restrict U, κ₁ z.2 (ball 0 (r₁ n)) + κ₂ z.1 (ball 0 (r₂ n)) ≤ M)
    (hc : blaschkeMass κ₁ κ₂ < ⊤) :
    ∃ u, ZB.IsSolution Θ u ∧ IntegrableOn u ZB.bidisc ∧
      ∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0 := by sorry

end Tesi.Bounded
