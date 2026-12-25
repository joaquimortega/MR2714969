/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Defs

/-!
Scaffold: the statements of module M23 (chapter 2, §3), to be moved to the files with their
proofs.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate Distributions

namespace Tesi.Growth

variable {Θ : ZB.ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

/-! ### Interface: the symmetric solution and its averages -/

/-- The symmetric solution: if the integrals of `θ₁₁` and `θ₂₂` in Proposition 3.2 are finite at the
origin for an integer exponent `n ≥ 1`, there is a solution whose averages over `D_{z₁} × D_{z₂}`
are controlled by the integrals at `z`, for every `z`. The constant depends only on `n`. -/
theorem exists_solution_average_le {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ≥0,
    ∀ (Θ : ZB.ClosedPositiveCurrent) (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ),
      ZB.IsDensity Θ σ H → leftIntegral n σ H 0 < ∞ → rightIntegral n σ H 0 < ∞ →
        ∃ u, ZB.IsSolution Θ u ∧ ∀ z ∈ ZB.bidisc,
          ∫⁻ w in halfDisc z.1 ×ˢ halfDisc z.2, ‖u w‖ₑ ≤
            C * volume (halfDisc z.1 ×ˢ halfDisc z.2) *
              (mixedIntegral n σ H z + leftIntegral n σ H z.1 + rightIntegral n σ H z.2) := by
  sorry

/-! ### The results of the thesis -/

/-- **Proposition 3.1**: `A^{-∞}(D²)` is the union of the Bergman spaces `B_α(D²)`, `α > 0`. -/
theorem proposition3_1 {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f ZB.bidisc) :
    MemAInfty f ↔
      ∃ α : ℝ, 0 < α ∧ ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖f z‖ₑ ^ α < ∞ := by sorry

/-- **Proposition 3.2**, for every real exponent `α` (the thesis asks for some `α > 0`). -/
theorem proposition3_2 (hH : ZB.IsDensity Θ σ H) {α C : ℝ}
    (h : KernelCondition α σ H C) : ∃ u, ZB.IsSolution Θ u ∧ GrowthBound u := by sorry

/-- **Lemma 3.3**: the current of the graph `{(λ, g(λ))}`, with its constant `π / 2` and with the
sign of `θ₁₂` corrected. Points of the graph outside the bidisc do not count, because `φ = 0` there.
-/
theorem lemma3_3 {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g ZB.disc)
    (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖z.2 - g z.1‖) (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)) :
    Θ.coeff j k φ = (Real.pi / 2 : ℝ) *
      ∫ w in ZB.disc, φ (w, g w) * (graphNormal g j w * conj (graphNormal g k w)) := by sorry

/-- **The example of §3**, for every `g : D → D`: the current of the graph satisfies the conditions
of Proposition 3.2. -/
theorem example3_graph {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g ZB.disc)
    (hgd : MapsTo g ZB.disc ZB.disc) (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖z.2 - g z.1‖)
    (hH : ZB.IsDensity Θ σ H) {α : ℝ} (hα : 0 ≤ α) : ∃ C, KernelCondition α σ H C := by sorry

/-- **The mass of `θ₁₂` in the example of §3**: `∫ |θ₁₂| = (π / 2) ∫ |g'|`. It is infinite for the
function of `exists_not_integrable_deriv`. -/
theorem example3_mixed_eq {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g ZB.disc)
    (hgd : MapsTo g ZB.disc ZB.disc) (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖z.2 - g z.1‖)
    (hH : ZB.IsDensity Θ σ H) :
    ∫⁻ ζ, ‖H 0 1 ζ‖ₑ ∂σ = ENNReal.ofReal (Real.pi / 2) * ∫⁻ w in ZB.disc, ‖deriv g w‖ₑ := by
  sorry

/-- **The function of the example of §3** (Rudin): a bounded holomorphic function whose derivative
is not integrable. -/
theorem exists_not_integrable_deriv : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g ZB.disc ∧
    MapsTo g ZB.disc ZB.disc ∧ ∫⁻ w in ZB.disc, ‖deriv g w‖ₑ = ∞ := by sorry

/-- **Theorem 3.4.** -/
theorem theorem3_4 (hH : ZB.IsDensity Θ σ H) {C : ℝ} (h : CylinderCondition σ H C) :
    ∃ u, ZB.IsSolution Θ u ∧ GrowthBound u := by sorry

/-- **Corollary 3.5**, for the zero variety `V`, with multiplicities, of a holomorphic function
`h ≢ 0` in the bidisc. The current of `V` is `i∂∂̄ log |h|`, and `θ₁₁ + θ₂₂` is the area measure of
`V` up to a constant factor. -/
theorem corollary3_5 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h ZB.bidisc)
    (h0 : ∃ z ∈ ZB.bidisc, h z ≠ 0) (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖h z‖)
    (hH : ZB.IsDensity Θ σ H) {C : ℝ} (hC : CylinderCondition σ H C) :
    ∃ f, ZB.SameZeros f h ∧ MemAInfty f := by sorry

end Tesi.Growth
