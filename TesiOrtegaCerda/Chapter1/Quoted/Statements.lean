/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Theorem34
import BrunaOrtegaCerda.Harmonic.Tent

/-! # Chapter 1, section 9: Theorem 9.4 and Propositions 9.5 and 9.6 (statements) -/

open MeasureTheory Metric Set Module
open scoped ENNReal Laplacian

noncomputable section

namespace Tesi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The functional `C[ν](x) = sup_{r > 0} ν(B(x, r) × (0, r)) / |B(x, r)|`. -/
def carlesonBox (ν : Measure (E × ℝ)) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), ν (ball x r ×ˢ Ioo 0 r) / volume (ball x r)

/-- **Theorem 9.4** (Coifman, Meyer, Stein). The functionals `C[ν]` and
`A[ν](x) = ∫_{|z - x| < y} y^{-n} dν(z, y)` have comparable `L^p` norms, `1 < p < ∞`. -/
theorem theorem9_4 [Nontrivial E] {p : ℝ} (hp : 1 < p) : ∃ K : ℝ,
    ∀ (ν : Measure (E × ℝ)) [SFinite ν], ν {q | q.2 ≤ 0} = 0 →
      ∫⁻ x, carlesonBox ν x ^ p ≤
          ENNReal.ofReal K * ∫⁻ x, BrOC.Harmonic.coneIntegral ν x ^ p ∧
        ∫⁻ x, BrOC.Harmonic.coneIntegral ν x ^ p ≤
          ENNReal.ofReal K * ∫⁻ x, carlesonBox ν x ^ p := by
  sorry

/-- **Proposition 9.5.** The second derivatives of a `C²` function with compact support are
controlled in `L^p`, `1 < p < ∞`, by its Laplacian. -/
theorem proposition9_5 {p : ℝ} (hp : 1 < p) : ∃ A : ℝ, ∀ f : E → ℝ, ContDiff ℝ 2 f →
    HasCompactSupport f → ∀ v w : E,
      eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (A * ‖v‖ * ‖w‖) * eLpNorm (Δ f) (ENNReal.ofReal p) volume := by
  sorry

/-- **Proposition 9.6** (Triebel), corrected: the inequality holds for test functions, and then the
integral over a compact part of `Ω` is not needed. For `f = 1` the printed statement is false. -/
theorem proposition9_6 (hn : 2 ≤ finrank ℝ E) {Ω : Set E} (hΩ : BrOC.IsC2Domain Ω) {p : ℝ}
    (hp : 1 < p) : ∃ K : ℝ, ∀ f : E → ℝ, BrOC.IsTestFunction Ω f →
      ∫⁻ x in Ω, ENNReal.ofReal (|f x| ^ p / BrOC.bdist Ω x ^ (2 * p)) ≤
        ENNReal.ofReal K * ∫⁻ x in Ω, ENNReal.ofReal (‖iteratedFDeriv ℝ 2 f x‖ ^ p) := by
  sorry

end Tesi
