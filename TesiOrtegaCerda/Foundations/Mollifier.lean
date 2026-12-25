/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Weights.Mollifier

/-!
# The mollifying kernel of `AnalysisToolkit` is even
-/

public section

namespace Tesi

open AnalysisToolkit

/-- The mollifying kernel is even. -/
theorem mollifierKernel_sub_comm (s : ℝ) (z w : ℂ) :
    mollifierKernel s (z - w) = mollifierKernel s (w - z) := by
  simp only [mollifierKernel, averagingKernel, radialKernel, norm_sub_rev z w]

end Tesi
