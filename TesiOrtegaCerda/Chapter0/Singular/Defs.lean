/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The condition `H²(X, ℤ) = 0` in singular cohomology: definitions

Singular cochains with integer values are functions on the singular simplices. The definition is
written without categories; `singularH2Zero_iff_isZero_homology` (`Singular/Cochains.lean`) says
that it is the vanishing of the cohomology in degree 2 of `Hom(C_•(X), ℤ)`, with the singular
chains of Mathlib, and `singularH2Zero_iff_isZero` that it agrees with the singular cohomology of
Tau Ceti.
-/

@[expose] public noncomputable section

open Convexity

namespace Tesi.Cousin

/-- The `i`-th face of the singular simplex `σ` of dimension `n + 1`: the restriction of `σ` to the
face of the standard simplex opposite to the vertex `i`. -/
def singularFace {X : Type*} [TopologicalSpace X] {n : ℕ} (i : Fin (n + 2))
    (σ : C(StdSimplex ℝ (Fin (n + 2)), X)) : C(StdSimplex ℝ (Fin (n + 1)), X) :=
  σ.comp ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ _⟩

/-- The coboundary of a singular cochain `g`, a function on the singular simplices of dimension
`n`: `(dg)(σ) = ∑ (-1)^i g(∂_i σ)`. -/
def singularCoboundary {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : C(StdSimplex ℝ (Fin (n + 1)), X) → ℤ) (σ : C(StdSimplex ℝ (Fin (n + 2)), X)) : ℤ :=
  ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) * g (singularFace i σ)

/-- The second singular cohomology group of `X` with integer coefficients is zero, `H²(X, ℤ) = 0`:
every singular 2-cocycle is a coboundary. -/
def SingularH2Zero (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ g : C(StdSimplex ℝ (Fin 3), X) → ℤ, (∀ σ, singularCoboundary g σ = 0) →
    ∃ h : C(StdSimplex ℝ (Fin 2), X) → ℤ, ∀ σ, g σ = singularCoboundary h σ

end Tesi.Cousin
