/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.CousinOne
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviExhaustionProof
import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexHormander

/-!
# Theorem 1.2 in domains of holomorphy and in pseudoconvex sets

Blueprint `M41_CousinGeneral.md`, A. The solvability of `∂̄` (Hörmander) and the theorem of
Cartan-Thullen in `ℂⁿ` are those of PaperLib (see `VENDORED.md`). Here they are carried to a complex
normed space of finite dimension and joined to the argument of the thesis.
-/

open Set Complex
open scoped ContDiff

public section

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The definition of domain of holomorphy is that of PaperLib. -/
theorem isDomainOfHolomorphy_iff {Ω : Set E} :
    IsDomainOfHolomorphy Ω ↔ Complex.IsDomainOfHolomorphy Ω := Iff.rfl

/-- The definition of pseudoconvex set is equivalent to that of PaperLib. -/
theorem isPseudoconvex_iff {Ω : Set E} : IsPseudoconvex Ω ↔ Complex.IsPseudoconvex Ω := by
  refine and_congr_right fun _ ↦ exists_congr fun ψ ↦ and_congr_right fun hψ ↦
    and_congr_left fun _ ↦ ?_
  rw [Complex.isPlurisubharmonicOn_coe_iff hψ]
  refine forall₃_congr fun z _ v ↦ imp_congr_left ?_
  simp [subset_def]

/-- Linear coordinates in `E`. -/
private theorem exists_coordinates (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    Nonempty (E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)) :=
  ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩

/-- An open set of `ℂⁿ` in which the hulls of the compact sets with respect to the plurisubharmonic
functions are compact has a smooth strictly plurisubharmonic exhaustion, so `∂̄` is solvable. -/
private theorem dbarSolvable_of_isPshConvex [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsOpen Ω)
    (h : Complex.IsPshConvex Ω) : DbarSolvable Ω := by
  obtain ⟨L⟩ := exists_coordinates E
  have hpre : L.symm ⁻¹' Ω = L '' Ω := (L.image_eq_preimage_symm Ω).symm
  have hexh : Complex.HasSmoothStrictlyPshExhaustion (L.symm ⁻¹' Ω) :=
    Complex.hasSmoothStrictlyPshExhaustion_of_isPshConvex (hΩ.preimage L.symm.continuous)
      (hpre ▸ (Complex.isPshConvex_image_continuousLinearEquiv L).2 h)
  exact dbarSolvable_of_coordinates L.symm hΩ fun f hf hcl ↦
    Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_hasSmoothStrictlyPshExhaustion hexh hf hcl

/-- A holomorphically convex open set is pseudoconvex. -/
private theorem isPseudoconvex_of_isHolomorphicallyConvex [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) (h : Complex.IsHolomorphicallyConvex Ω) : IsPseudoconvex Ω := by
  obtain ⟨L⟩ := exists_coordinates E
  have hexh := Complex.hasSmoothStrictlyPshExhaustion_of_isPshConvex
    (L.toHomeomorph.isOpenMap Ω hΩ)
    ((Complex.isPshConvex_image_continuousLinearEquiv L).2 (h.isPshConvex hΩ))
  exact isPseudoconvex_iff.2
    ((Complex.hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv L).1 hexh).isPseudoconvex

/-- A domain of holomorphy is pseudoconvex. -/
theorem IsDomainOfHolomorphy.isPseudoconvex [FiniteDimensional ℂ E] {Ω : Set E}
    (h : IsDomainOfHolomorphy Ω) : IsPseudoconvex Ω := by
  obtain ⟨L⟩ := exists_coordinates E
  have hL := ((Complex.isDomainOfHolomorphy_image_continuousLinearEquiv L).2
    (isDomainOfHolomorphy_iff.1 h)).isHolomorphicallyConvex
  exact isPseudoconvex_of_isHolomorphicallyConvex h.1
    ((Complex.isHolomorphicallyConvex_image_continuousLinearEquiv L).1 hL)

/-- **Hörmander's theorem**: the equation `∂̄u = η` is solvable in every pseudoconvex set. -/
theorem IsPseudoconvex.dbarSolvable [FiniteDimensional ℂ E] {Ω : Set E}
    (h : IsPseudoconvex Ω) : DbarSolvable Ω :=
  dbarSolvable_of_isPshConvex h.1 (isPseudoconvex_iff.1 h).isPshConvex

/-- **Theorem 1.2** for pseudoconvex sets. -/
theorem theorem1_2_pseudoconvex [FiniteDimensional ℂ E] {Ω : Set E} (h : IsPseudoconvex Ω) :
    CousinOne.{u, v} Ω :=
  theorem1_2_of_dbarSolvable h.dbarSolvable

/-- **Theorem 1.2**: if `Ω` is a domain of holomorphy, the first Cousin problem is always solvable
in `Ω`. -/
theorem theorem1_2 [FiniteDimensional ℂ E] {Ω : Set E} (h : IsDomainOfHolomorphy Ω) :
    CousinOne.{u, v} Ω :=
  theorem1_2_pseudoconvex h.isPseudoconvex

/-- A convex open set is pseudoconvex. -/
theorem isPseudoconvex_of_convex [FiniteDimensional ℂ E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hc : Convex ℝ Ω) : IsPseudoconvex Ω :=
  isPseudoconvex_of_isHolomorphicallyConvex hΩ
    (Complex.isHolomorphicallyConvex_of_isOpen_of_convex hΩ hc)

end Tesi.Cousin
