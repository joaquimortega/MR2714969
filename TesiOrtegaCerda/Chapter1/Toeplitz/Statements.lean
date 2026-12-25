/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter1.Toeplitz.Defs

/-!
# Theorem 4.1 of chapter 1: statements (scaffold)
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal ComplexConjugate

namespace Tesi.Toeplitz

/-- **Theorem 4.1 of chapter 1**, (1) ⟺ (2) ⟺ (3), `1 ≤ p < ∞`. The thesis assumes
that `ν` is finite; it is enough that it is finite on the compact subsets of the disc. -/
theorem theorem4_1 {p : ℝ} {q : ℝ≥0∞} (hpq : (ENNReal.ofReal p).HolderConjugate q)
    {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ BrOC.disc → ν K < ∞) :
    List.TFAE
      [∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞,
       ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict BrOC.disc) ∧
         BrOC.IsWeakLaplacian BrOC.disc u (BrOC.Disc.weightedMeasure ν),
       IsCarlesonFor ν q] := by
  sorry

/-- **Theorem 4.1 of chapter 1**, (1) ⟺ (5), for `1 < p < ∞`. -/
theorem theorem4_1_berezin {p : ℝ} (hp : 1 < p) {ν : Measure ℂ} :
    ∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞ ↔
      ∫⁻ z in BrOC.disc, BrOC.berezin ν z ^ p < ∞ := by
  sorry

/-- **Theorem 4.1 of chapter 1**, (1) ⟺ (4) ⟺ (5) with the invariant area, `1 ≤ p < ∞`. -/
theorem theorem4_1_schatten {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ} :
    List.TFAE
      [∫⁻ z, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p ∂invArea < ∞,
       ∃ T, IsToeplitz ν T ∧ MemSchatten p T,
       ∫⁻ z, BrOC.berezin ν z ^ p ∂invArea < ∞] := by
  sorry

/-- **Theorem 4.1 of chapter 1**, (4) ⇒ (1) as printed, with the area measure. -/
theorem theorem4_1_four_one {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    {T : BergmanDisc →L[ℂ] BergmanDisc} (hT : IsToeplitz ν T) (h : MemSchatten p T) :
    ∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞ := by
  sorry

/-- **Theorem 4.1 of chapter 1**, (4) ⇒ (5) as printed, with the area measure. -/
theorem theorem4_1_four_five {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    {T : BergmanDisc →L[ℂ] BergmanDisc} (hT : IsToeplitz ν T) (h : MemSchatten p T) :
    ∫⁻ z in BrOC.disc, BrOC.berezin ν z ^ p < ∞ := by
  sorry

/-- The implications (1) ⇒ (4) and (5) ⇒ (4) of Theorem 4.1 are false with the area measure: for the
Lebesgue measure of the disc, (1) and (5) hold for every `p` and `T_ν` is not compact. -/
theorem theorem4_1_one_four_false :
    ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧
      (∀ p : ℝ, ∫⁻ z in BrOC.disc, BrOC.Disc.bergmanRatio ν (1 / 2) z ^ p < ∞) ∧
      (∀ p : ℝ, ∫⁻ z in BrOC.disc, BrOC.berezin ν z ^ p < ∞) ∧
      ∃ T, IsToeplitz ν T ∧ ¬ IsCompactOperator T := by
  sorry

end Tesi.Toeplitz
