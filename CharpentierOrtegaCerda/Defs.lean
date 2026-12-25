/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

P. Charpentier and J. Ortega-Cerdà, *On the zero sets of bounded holomorphic functions in the
bidisc*, Pacific J. Math. **174** (1996), no. 2, 327–346 (MR1405591).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.  It is copied verbatim into `COCChallenge.lean` (the self-contained file
checked by `comparator`), so it must stay free of project imports.

Conventions (see `blueprint/M00_Defs.md`):

* Mathlib's norm on `ℂ × ℂ` is the sup norm, so `Metric.ball (0 : ℂ × ℂ) 1` is the bidisc
  `D² = D × D` and `Metric.ball (0 : ℂ × ℂ) R` is the polydisc `D_R × D_R`.
* *Holomorphic* on an open set `U ⊆ ℂ × ℂ` means `DifferentiableOn ℂ f U` (complex Fréchet
  differentiability; equivalent to analyticity by Osgood's lemma).
* *Divisors.*  Mathlib has no currents and no analytic sets in several variables.  A divisor of
  `D²` is encoded by a holomorphic defining function `h` (every divisor of `D²` is the divisor of
  a holomorphic function, by the solution of the second Cousin problem on `D²`; this fact is used,
  not formalized).  Two holomorphic functions define the same divisor on `U` iff their quotient is
  a holomorphic unit on `U` (`SameDivisorOn`).  The support `Supp E` of the divisor of `h` is the
  zero set of `h`.  The masses of the slices of the current of integration `θ_E`,
  `∫_{|ξ₁|<r} θ₁₁(ξ₁, z₂)`, are the numbers of zeros of the slice `h(·, z₂)` in the disc `D_r`,
  counted with multiplicity (`zeroCount`).
-/

open Metric Set Filter Topology

@[expose] public noncomputable section

namespace COC

/-- The torus `T_{r₁} × T_{r₂} = {(z₁, z₂) : |z₁| = r₁, |z₂| = r₂}`.  For `r₁ = r₂ = 1` it is the
distinguished boundary `T²` of the bidisc. -/
def torus (r₁ r₂ : ℝ) : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ = r₁ ∧ ‖z.2‖ = r₂}

/-- The *corner* `{(z₁, z₂) ∈ D² : r < |z₁|, r < |z₂|}`, a neighbourhood of the distinguished
boundary `T²` in the bidisc. -/
def corner (r : ℝ) : Set (ℂ × ℂ) :=
  {z | r < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧ r < ‖z.2‖ ∧ ‖z.2‖ < 1}

/-- `f ∈ H^∞(U)`: `f` is holomorphic and bounded on `U`. -/
def IsBoundedHolomorphicOn (f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  DifferentiableOn ℂ f U ∧ ∃ C : ℝ, ∀ z ∈ U, ‖f z‖ ≤ C

/-- `f` and `h` define the same divisor on `U`: `f = g * h` on `U` for a holomorphic function `g`
without zeros on `U`. -/
def SameDivisorOn (f h : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧ ∀ z ∈ U, f z = g z * h z

/-- The divisor of `h` is contained in the divisor of `f` on `U` (with multiplicities):
`f = g * h` on `U` for a holomorphic function `g`.  The relation is meaningful only for `f ≢ 0`:
`DivisorLEOn h 0 U` holds for every `h` (take `g = 0`), so a statement of the form
`∃ f, … ∧ DivisorLEOn F f U` is trivial unless it also excludes `f = 0`. -/
def DivisorLEOn (h f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, f z = g z * h z

/-- The number of zeros of `g : ℂ → ℂ` in the open disc `D_ρ = {|w| < ρ}`, counted with
multiplicity.  (Only meaningful when `g` has finitely many zeros there and is not locally zero;
otherwise the `finsum` is `0` by convention.) -/
def zeroCount (g : ℂ → ℂ) (ρ : ℝ) : ℕ :=
  ∑ᶠ a ∈ ball (0 : ℂ) ρ, analyticOrderNatAt g a

/-- The mean of `u` over the torus `T_{r₁} × T_{r₂}` with respect to its normalized Haar
measure: `∫_{T_{r₁} × T_{r₂}} u dσ`. -/
def torusAverage (u : ℂ × ℂ → ℝ) (r₁ r₂ : ℝ) : ℝ :=
  Real.circleAverage (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ u (w₁, w₂)) 0 r₂) 0 r₁

/-- The hypotheses of Theorem 1 on the radii: `η₁, η₂ : [0, 1) → [0, 1)` are continuous and
`η_i(t) → 1` as `t → 1`. -/
structure IsRadiusCurve (η₁ η₂ : ℝ → ℝ) : Prop where
  continuousOn_fst : ContinuousOn η₁ (Ico 0 1)
  continuousOn_snd : ContinuousOn η₂ (Ico 0 1)
  mapsTo_fst : MapsTo η₁ (Ico 0 1) (Ico 0 1)
  mapsTo_snd : MapsTo η₂ (Ico 0 1) (Ico 0 1)
  tendsto_fst : Tendsto η₁ (𝓝[<] 1) (𝓝 1)
  tendsto_snd : Tendsto η₂ (𝓝[<] 1) (𝓝 1)

/-- The support of the divisor of `h` does not meet the tori `T_{η₁(t)} × T_{η₂(t)}`,
`t ∈ [0, 1)` (the hypothesis of Theorem 1). -/
def AvoidsTori (h : ℂ × ℂ → ℂ) (η₁ η₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t), h z ≠ 0

end COC
