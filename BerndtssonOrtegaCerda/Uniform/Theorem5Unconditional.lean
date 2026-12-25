/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.Theorem5
import BerndtssonOrtegaCerda.Uniform.TheoremFProof

/-!
# Theorem 5, unconditionally

Combining `BOC.theorem5_of_theoremF` (Theorem 5 assuming `TheoremF`) with `BOC.theoremF_holds`.
-/

namespace BOC

/-- **Theorem 5** (unconditional): a uniformly separated sequence satisfying the hypothesis of
Theorem 2(a) is interpolating for `BF_φ`. -/
theorem theorem5 (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAvg φ Γ) : IsBFInterpolating φ Γ :=
  theorem5_of_theoremF theoremF_holds φ hφ Γ hΓ ht

/-- Alias of `theorem5` (its name before 2026-11-01). -/
theorem theorem5_uncond (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAvg φ Γ) : IsBFInterpolating φ Γ :=
  theorem5 φ hφ Γ hΓ ht

end BOC
