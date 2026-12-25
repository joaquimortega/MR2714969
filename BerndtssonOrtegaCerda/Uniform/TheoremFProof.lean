/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Uniform.TheoremFAux

/-!
# M21 — A proof of Theorem F for the weights used in Theorem 5

See `blueprint/M21_TheoremF.md`.  The formal `TheoremF` (one variable, weights with finitely many
logarithmic poles, smooth compactly supported data) is proved by:
* a twisted `L²` estimate (twist `η = -2 log(1 + (δ/8)|z-z₀|²)`, Hörmander on `ℂ ∖ S`,
  extension of `V - v` across `S`, minimality, absorption): `tf_twisted_L2`;
* localisation: `tf_local_L2`;
* a pointwise bound via the Cauchy transform and the mean value inequality: `tf_pointwise`;
* a countable cover by balls `B(q, 1/4)`: `tf_ae_of_forall_ball`.

The auxiliary lemmas are in `Uniform/TheoremFAux.lean`.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- **Theorem F** of [Be3] (paper, p. 125) holds for the weights considered in `TheoremF`. -/
theorem theoremF_holds : TheoremF := by
  intro δ hδ
  refine ⟨Real.sqrt (54 + 64 * tfK1 δ / Real.pi),
    fun ψ₀ S hψ₀ hlap f u B hf hfc hfB hu ↦ ?_⟩
  refine tf_ae_of_forall_ball (r := 1 / 4) (by norm_num) fun z₀ ↦ ?_
  exact tf_pointwise hψ₀.continuous hf hfc hfB hu.1 (tf_K1_nonneg hδ) z₀
    (tf_local_L2 hδ hψ₀ hlap hfB hu z₀)

end BOC
