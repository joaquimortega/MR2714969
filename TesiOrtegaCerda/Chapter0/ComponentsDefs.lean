/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter0.Defs

/-!
# Divisors as irreducible hypersurfaces with multiplicities: definitions

The first definition of divisor of §1 of chapter 0: regular points, irreducible components and
multiplicities (blueprint `M50_GeneralData.md`, part D).
-/

@[expose] public section

open Set Filter Topology

namespace Tesi.Cousin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `g` is a **regular equation** of `X` at `z`: `g` is holomorphic at `z`, `dg(z) ≠ 0`, and
`X = {g = 0}` near `z`. The thesis asks for holomorphic coordinates in which `X` is a coordinate
hyperplane; this is equivalent by the implicit function theorem. -/
def IsRegularEquation (X : Set E) (z : E) (g : E → ℂ) : Prop :=
  AnalyticAt ℂ g z ∧ fderiv ℂ g z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, w ∈ X ↔ g w = 0

/-- The set `R(X)` of the regular points of `X`. -/
def regularPart (X : Set E) : Set E := {z ∈ X | ∃ g, IsRegularEquation X z g}

/-- `X` is an **irreducible hypersurface** of `Ω`: an analytic set of pure dimension `n - 1` whose
regular part is connected, not empty, and dense in it. -/
structure IsIrreducibleHypersurface (Ω X : Set E) : Prop where
  isAnalyticHypersurface : IsAnalyticHypersurface Ω X
  isConnected : IsConnected (regularPart X)
  subset_closure : X ⊆ closure (regularPart X)

/-- `(X_i, m_i)` is a **divisor** of `Ω`: distinct irreducible hypersurfaces, finitely many near
each point of `Ω`, with multiplicities `m_i ≥ 1`. -/
structure IsDivisor {ι : Type v} (Ω : Set E) (X : ι → Set E) (m : ι → ℕ) : Prop where
  irreducible : ∀ i, IsIrreducibleHypersurface Ω (X i)
  injective : Function.Injective X
  locallyFinite : ∀ p ∈ Ω, ∃ V ∈ 𝓝 p, {i | (X i ∩ V).Nonempty}.Finite
  one_le : ∀ i, 1 ≤ m i

/-- `f` is a **reduced equation** of `X` at `p`: `X = {f = 0}` near `p`, and `f` divides every
germ of holomorphic function at `p` that vanishes on `X`. -/
def IsReducedEquation (X : Set E) (p : E) (f : E → ℂ) : Prop :=
  AnalyticAt ℂ f p ∧ (∀ᶠ z in 𝓝 p, z ∈ X ↔ f z = 0) ∧
    ∀ g : E → ℂ, AnalyticAt ℂ g p → (∀ᶠ z in 𝓝 p, z ∈ X → g z = 0) →
      ∃ h : E → ℂ, AnalyticAt ℂ h p ∧ g =ᶠ[𝓝 p] fun z ↦ h z * f z

/-- `F ∈ H(Ω)` **defines the divisor** `(X_i, m_i)`: its zero set is `⋃ X_i`; at each regular point
of `X_i` that is in no other `X_j`, `F = h g ^ m_i` with `h ≠ 0`, for the regular equations `g` of
`X_i`; and at every point `p`, `F` is a unit times the product of the `f_i ^ m_i`, for the `X_i`
through `p` and their reduced equations `f_i`. -/
structure DefinesDivisor {ι : Type v} (Ω : Set E) (X : ι → Set E) (m : ι → ℕ) (F : E → ℂ) :
    Prop where
  differentiableOn : DifferentiableOn ℂ F Ω
  zeros : {z ∈ Ω | F z = 0} = ⋃ i, X i
  order : ∀ i, ∀ z ∈ X i, (∀ j, j ≠ i → z ∉ X j) → ∀ g, IsRegularEquation (X i) z g →
    ∃ h : E → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧ F =ᶠ[𝓝 z] fun w ↦ h w * g w ^ m i
  local_form : ∀ p ∈ Ω, ∀ s : Finset ι, (∀ i, i ∈ s ↔ p ∈ X i) → ∀ f : ι → E → ℂ,
    (∀ i ∈ s, IsReducedEquation (X i) p (f i)) →
      ∃ h : E → ℂ, AnalyticAt ℂ h p ∧ h p ≠ 0 ∧ F =ᶠ[𝓝 p] fun z ↦ h z * ∏ i ∈ s, f i z ^ m i

/-- The **irreducible components** of `X` in `Ω`: the closures of the connected components of the
regular part. -/
def irreducibleComponents (Ω X : Set E) : Set (Set E) :=
  {Y | ∃ z ∈ regularPart X, Y = Ω ∩ closure (connectedComponentIn (regularPart X) z)}

end Tesi.Cousin
