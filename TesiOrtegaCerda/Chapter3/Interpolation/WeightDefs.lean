/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import BerndtssonOrtegaCerda.Defs

/-!
# The hypothesis on the weight in Proposition 4.4

The Laplacian is `Δ = ∂²/∂z∂z̄`, as in the thesis: a quarter of the usual one (`BOC.lap`).
-/

@[expose] public section

open MeasureTheory

namespace Tesi.Interpolation

/-- `Δψ ≥ δ` in `ℂ` in the sense of distributions, `Δ = ∂²/∂z∂z̄`, for `ψ` with values in
`[-∞, ∞)`. It is meant for `ψ` locally integrable, such as a subharmonic `ψ ≢ -∞`; then `ψ = -∞`
only on a null set, where `toReal` is `0`. -/
def HasLapGE (ψ : ℂ → EReal) (δ : ℝ) : Prop :=
  ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → (∀ z, 0 ≤ χ z) →
    δ * ∫ z, χ z ≤ ∫ z, (ψ z).toReal * BOC.lap χ z

end Tesi.Interpolation
