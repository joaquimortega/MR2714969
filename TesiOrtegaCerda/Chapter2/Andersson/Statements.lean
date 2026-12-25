/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Defs

/-! Scaffold: the statements of module M21 (chapter 2, Theorem 1.4). -/

public section

open MeasureTheory Metric
open scoped ComplexConjugate

namespace Tesi.Andersson

/-- **Theorem 1.4** (Andersson), with the sign of the kernel `k` corrected. The constant of `Π` is
`1 / π²` (the thesis prints `1 / π`), and `L` is applied to `i∂∂̄u`. -/
theorem theorem1_4 {u : ℂ × ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hu : ContDiffOn ℝ 2 u (ball 0 R))
    {z : ℂ × ℂ} (hz : z ∈ ZB.bidisc) : u z = pluriharmonicPart u z + anderssonSolution u z := by
  sorry

/-- `Π` is the orthogonal projection of `L²(D²)` on the pluriharmonic functions `f + ḡ`, with `f`,
`g` in the Bergman space of the bidisc. -/
theorem pluriharmonicPart_isProjection {u : ℂ × ℂ → ℂ}
    (hu : MemLp u 2 (volume.restrict ZB.bidisc)) :
    (∃ f g : ℂ × ℂ → ℂ, DifferentiableOn ℂ f ZB.bidisc ∧ DifferentiableOn ℂ g ZB.bidisc ∧
      MemLp f 2 (volume.restrict ZB.bidisc) ∧ MemLp g 2 (volume.restrict ZB.bidisc) ∧
        ∀ z ∈ ZB.bidisc, pluriharmonicPart u z = f z + conj (g z)) ∧
      ∀ w : ℂ × ℂ → ℂ, DifferentiableOn ℂ w ZB.bidisc → MemLp w 2 (volume.restrict ZB.bidisc) →
        ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * conj (w z) = 0 ∧
          ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * w z = 0 := by sorry

/-- `u - Πu` is orthogonal to every pluriharmonic function `f + ḡ` of `L²(D²)`, where `f` and `g`
are only assumed holomorphic. -/
theorem pluriharmonicPart_orthogonal {u f g : ℂ × ℂ → ℂ}
    (hu : MemLp u 2 (volume.restrict ZB.bidisc)) (hf : DifferentiableOn ℂ f ZB.bidisc)
    (hg : DifferentiableOn ℂ g ZB.bidisc)
    (hfg : MemLp (fun z ↦ f z + conj (g z)) 2 (volume.restrict ZB.bidisc)) :
    ∫ z in (ZB.bidisc : Set (ℂ × ℂ)), (u z - pluriharmonicPart u z) * conj (f z + conj (g z)) =
      0 := by sorry

end Tesi.Andersson
