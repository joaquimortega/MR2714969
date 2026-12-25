/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.DiscNecessity
import TesiOrtegaCerda.Chapter3.Interpolation.DiscSufficiency

/-!
# Theorem 3.2 of chapter 3

The sampling sequences of the weighted Bergman spaces of the disc (Seip). The necessity is proved
in `DiscNecessity` and the sufficiency in `DiscSufficiency`.
-/

open scoped ENNReal

namespace Tesi.Interpolation

variable {Γ : Set ℂ} {α : ℝ}

/-- **Theorem 3.2** (Seip). -/
theorem theorem3_2 (hα : 0 < α) (hΓ : Γ ⊆ Bergman.disc) :
    BOC.IsDiskSampling (discWeight α) Γ ↔ IsFiniteUnionDiskSeparated Γ ∧
      ∃ Γ' ⊆ Γ, BOC.IsDiskSeparated Γ' ∧ ENNReal.ofReal α < lowerDensityDisc Γ' :=
  ⟨theorem3_2_necessity hα hΓ, fun h ↦ theorem3_2_sufficiency hα h.1 h.2⟩

end Tesi.Interpolation
