/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Defs

/-!
# The Bergman space of the disc

The definition used in the statement of Theorem 4.1 of chapter 1.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Tesi.Toeplitz

/-- The Bergman space `A²(𝔻)`, as a subspace of `L²(𝔻, dm)`: the classes with a holomorphic
representative. It is `TauCeti.bergmanSpace ℂ discOpens`, written here with the whole of Mathlib
imported, so that the definition can be compared with the one of the challenge file. -/
def bergmanSubmodule : Submodule ℂ (Lp ℂ 2 (volume.restrict BrOC.disc)) where
  carrier := {u | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f BrOC.disc ∧ u =ᵐ[volume.restrict BrOC.disc] f}
  zero_mem' := ⟨0, differentiableOn_const 0, by simpa using Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    exact ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    exact ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- The Bergman space `A²(𝔻)` as a type. -/
abbrev BergmanDisc : Type := bergmanSubmodule

/-- The value at `z ∈ 𝔻` of the holomorphic representative of `f ∈ A²(𝔻)`. -/
def value (f : BergmanDisc) (z : ℂ) : ℂ := f.property.choose z

end Tesi.Toeplitz
