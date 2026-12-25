/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Section2
import BrunaOrtegaCerda.Theorem21

/-!
# §2: subharmonic `L^p` solutions and the fractional maximal function (M11)

See `blueprint/M11_Section2.md` §8.  Paper: p. 573.

The paper reduces the existence of a subharmonic `u ∈ L^p(ℝⁿ)` with `Δu = μ` to "the description of
the positive measures `μ` for which the Riesz potential of order 2 is in `L^p(ℝⁿ)`"
(`exists_subharmonic_Lp_iff`), which Theorem 2.1 (`theorem2_1`, M04) characterizes by
`μ*_2 ∈ L^p` for `1 < p < ∞`.  This file combines the two.

It is a plain file (not a `module`) because `Theorem21.lean` is one (README §2.9).
-/

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

namespace BrOC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- §2 and Theorem 2.1 with `α = 2`: for `n ≥ 3` and `1 < p < ∞`, there is a subharmonic
`u ∈ L^p(E)` with `Δu = μ` iff the fractional maximal function `μ*_2` is in `L^p(E)`. -/
theorem exists_subharmonic_Lp_iff_fracMaximal (hn : 3 ≤ finrank ℝ E) {p : ℝ} (hp : 1 < p)
    {μ : Measure E} (hμ : ∀ K : Set E, IsCompact K → μ K < ∞) :
    (∃ u : E → ℝ, MemLp u (ENNReal.ofReal p) volume ∧ IsWeakLaplacian univ u μ) ↔
      ∫⁻ x, fracMaximal 2 μ x ^ p < ∞ :=
  (exists_subharmonic_Lp_iff hn hp.le hμ).trans
    (theorem2_1 two_pos (by exact_mod_cast (show 2 < finrank ℝ E by omega)) hp μ)

end BrOC
