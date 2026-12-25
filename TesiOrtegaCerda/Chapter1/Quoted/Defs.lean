/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-! # Chapter 1, section 9: definitions -/

open MeasureTheory Metric Set
open scoped ENNReal

@[expose] public noncomputable section

namespace Tesi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The functional `C[ν](x) = sup_{r > 0} ν(B(x, r) × (0, r)) / |B(x, r)|`. -/
def carlesonBox (ν : Measure (E × ℝ)) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), ν (ball x r ×ˢ Ioo 0 r) / volume (ball x r)

end Tesi
