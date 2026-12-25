/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Defs
import TesiOrtegaCerda.Chapter0.CechH2
import TesiOrtegaCerda.Chapter0.Contractible
import TesiOrtegaCerda.Chapter0.DomainOfHolomorphy
import TesiOrtegaCerda.Chapter0.Hypersurface
import TesiOrtegaCerda.Chapter0.Principal

/-!
# Theorem 1.3 in pseudoconvex sets with `H²(Ω, ℤ) = 0`

Blueprint `M41_CousinGeneral.md`, E. The second Cousin problem is solved with the first one and the
condition `H²(Ω, ℤ) = 0`; with Theorem 1.1, every divisor is principal. An analytic set of pure
dimension `n - 1` is the set of zeros of a Cousin datum.
-/

open Set

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Theorem 1.3** for divisors: if `Ω` is pseudoconvex and `H²(Ω, ℤ) = 0`, every divisor, given by
a Cousin datum, is principal. -/
theorem theorem1_3_divisor {Ω : Set E} (hΩ : IsPseudoconvex Ω) (hH : CechH2Zero Ω) {ι : Type v}
    {U : ι → Set E} {f : ι → E → ℂ} (hf : IsCousinDatum Ω U f) : IsPrincipal Ω U f :=
  theorem1_1 (cousinTwo_of_cechH2Zero (theorem1_2_pseudoconvex hΩ) hH) hf

/-- **Theorem 1.3**: if `Ω` is pseudoconvex and `H²(Ω, ℤ) = 0`, every analytic set `X ⊆ Ω` of pure
dimension `n - 1` is the set of zeros of a function holomorphic in `Ω`. -/
theorem theorem1_3 {Ω X : Set E} (hΩ : IsPseudoconvex Ω) (hH : CechH2Zero Ω)
    (hX : IsAnalyticHypersurface Ω X) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F Ω ∧ X = {z ∈ Ω | F z = 0} := by
  obtain ⟨U, f, hf, hXf⟩ := hX.exists_isCousinDatum
  obtain ⟨F, hF, hFf⟩ := theorem1_3_divisor hΩ hH hf
  refine ⟨F, hF, Subset.antisymm (fun z hz ↦ ⟨hX.1 hz, ?_⟩) fun z ⟨hz, hz0⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hf.iUnion_eq.symm ▸ hX.1 hz)
    obtain ⟨g, -, hg⟩ := hFf i
    have h0 : z ∈ {z ∈ U i | f i z = 0} := hXf i ▸ ⟨hz, hi⟩
    rw [hg z hi, h0.2, mul_zero]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hf.iUnion_eq.symm ▸ hz)
    obtain ⟨g, hgu, hg⟩ := hFf i
    have h0 : z ∈ X ∩ U i :=
      hXf i ▸ ⟨hi, (mul_eq_zero.1 ((hg z hi).symm.trans hz0)).resolve_left (hgu.2 z hi)⟩
    exact h0.1

/-- **The remark after Theorem 1.3**: in a convex open set, such as a ball or a polydisc, every
analytic set of pure dimension `n - 1` is the set of zeros of a holomorphic function. -/
theorem theorem1_3_convex {Ω X : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (hX : IsAnalyticHypersurface Ω X) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F Ω ∧ X = {z ∈ Ω | F z = 0} :=
  theorem1_3 (isPseudoconvex_of_convex hΩ hc) (cechH2Zero_of_convex hc) hX

end Tesi.Cousin
