/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Defs
public import TesiOrtegaCerda.Chapter2.Complements.GaussBasic

/-!
# Andersson's formula for currents: definitions

The operator `L` of Theorem 1.4 of chapter 2 on a closed positive current, and plurisubharmonic
functions with values in `[-∞, ∞)` (blueprint `M50_GeneralData.md`, part C).
-/

@[expose] public noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ComplexConjugate

namespace Tesi.Andersson

/-- The six integrals of `L[Θ](z)` for a current `θ_jk = H_jk σ` with slices `κ₁` of `θ₁₁`. -/
def currentSolution (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (κ₁ : Kernel ℂ ℂ)
    (z : ℂ × ℂ) : ℂ :=
  (∫ ζ, (1 / Real.pi : ℝ) * mKer ζ.2 z.2 * H 1 1 ζ ∂σ) +
    (∫ ζ, (1 / Real.pi : ℝ) * mKer ζ.1 z.1 * H 0 0 ζ ∂σ) +
    (∫ ζ, (tKer ζ.1 z.1 * sKer ζ.2 z.2 + conj (sKer ζ.1 z.1) * conj (tKer ζ.2 z.2) -
      tKer ζ.1 z.1 * conj (tKer ζ.2 z.2)) * H 0 1 ζ ∂σ) +
    (∫ w, (mKer w z.1 : ℂ) ∂(κ₁ z.2)) -
    (∫ ζ, mKer ζ.1 z.1 * conj (bKer ζ.2 z.2) * H 0 0 ζ ∂σ) +
    ∫ ζ, conj (tKer ζ.1 z.1) * conj (sKer ζ.2 z.2) * H 1 0 ζ ∂σ

/-- The integrals of `L[Θ](z)` converge absolutely. -/
structure HasCurrentSolution (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ)
    (κ₁ : Kernel ℂ ℂ) (z : ℂ × ℂ) : Prop where
  snd : Integrable (fun ζ ↦ (1 / Real.pi : ℝ) * mKer ζ.2 z.2 * H 1 1 ζ) σ
  fst : Integrable (fun ζ ↦ (1 / Real.pi : ℝ) * mKer ζ.1 z.1 * H 0 0 ζ) σ
  mixed : Integrable (fun ζ ↦ (tKer ζ.1 z.1 * sKer ζ.2 z.2 +
    conj (sKer ζ.1 z.1) * conj (tKer ζ.2 z.2) - tKer ζ.1 z.1 * conj (tKer ζ.2 z.2)) * H 0 1 ζ) σ
  slice : Integrable (fun w ↦ (mKer w z.1 : ℂ)) (κ₁ z.2)
  bergman : Integrable (fun ζ ↦ mKer ζ.1 z.1 * conj (bKer ζ.2 z.2) * H 0 0 ζ) σ
  mixed' : Integrable (fun ζ ↦ conj (tKer ζ.1 z.1) * conj (sKer ζ.2 z.2) * H 1 0 ζ) σ

/-- `u : Ω → [-∞, ∞)` is **plurisubharmonic**: upper semicontinuous, and subharmonic (or `-∞`) on
each complex line. -/
structure IsPlurisubharmonicOn (Ω : Set (ℂ × ℂ)) (u : ℂ × ℂ → EReal) : Prop where
  upperSemicontinuousOn : UpperSemicontinuousOn u Ω
  subharmonicOn_line : ∀ z v : ℂ × ℂ,
    Chapter2.IsSubharmonicOn {l : ℂ | z + l • v ∈ Ω} fun l ↦ u (z + l • v)

end Tesi.Andersson
