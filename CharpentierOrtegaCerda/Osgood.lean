/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Defs
public import CharpentierOrtegaCerda.Osgood.Cauchy2

/-!
# M01 — Osgood's lemma in two variables (interface)

Mathlib has no several-variable Cauchy theory.  Osgood's lemma (continuous and separately
holomorphic functions of two complex variables are holomorphic) is the tool that turns
one-variable results into two-variable ones: holomorphy of parametric circle integrals,
of locally uniform limits, of power series in two variables.

The proof is vendored (and ported to Lean/Mathlib v4.36.0) from Geoffrey Irving's `ray`
library, `Ray/Hartogs/Osgood.lean` (Apache-2.0, github.com/girving/ray, commit 53f1708),
see `blueprint/M01_Osgood.md`.
-/

@[expose] public section

open Metric Set

namespace COC

/-- **Osgood's lemma**: a continuous function on an open subset of `ℂ × ℂ` that is analytic in
each variable separately is jointly analytic. -/
theorem osgood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ × ℂ → E} {s : Set (ℂ × ℂ)} (o : IsOpen s) (fc : ContinuousOn f s)
    (fa0 : ∀ z0 z1 : ℂ, (z0, z1) ∈ s → AnalyticAt ℂ (fun z0 ↦ f (z0, z1)) z0)
    (fa1 : ∀ z0 z1 : ℂ, (z0, z1) ∈ s → AnalyticAt ℂ (fun z1 ↦ f (z0, z1)) z1) :
    AnalyticOnNhd ℂ f s := by
  exact Osgood.osgood_ray o fc fa0 fa1

/-- Osgood's lemma, `DifferentiableOn` form: continuous and separately complex differentiable
on an open set implies jointly complex differentiable. -/
theorem differentiableOn_of_separately {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ × ℂ → E} {s : Set (ℂ × ℂ)} (o : IsOpen s) (fc : ContinuousOn f s)
    (h1 : ∀ z ∈ s, DifferentiableAt ℂ (fun w ↦ f (w, z.2)) z.1)
    (h2 : ∀ z ∈ s, DifferentiableAt ℂ (fun w ↦ f (z.1, w)) z.2) :
    DifferentiableOn ℂ f s := by
  refine (osgood o fc (fun z0 z1 hz ↦ ?_) (fun z0 z1 hz ↦ ?_)).differentiableOn
  · have hV : IsOpen {w : ℂ | (w, z1) ∈ s} := o.preimage (by fun_prop)
    have hd : DifferentiableOn ℂ (fun w ↦ f (w, z1)) {w : ℂ | (w, z1) ∈ s} :=
      fun w hw ↦ (h1 (w, z1) hw).differentiableWithinAt
    exact hd.analyticAt (hV.mem_nhds hz)
  · have hV : IsOpen {w : ℂ | (z0, w) ∈ s} := o.preimage (by fun_prop)
    have hd : DifferentiableOn ℂ (fun w ↦ f (z0, w)) {w : ℂ | (z0, w) ∈ s} :=
      fun w hw ↦ (h2 (z0, w) hw).differentiableWithinAt
    exact hd.analyticAt (hV.mem_nhds hz)

/-- On open subsets of `ℂ × ℂ`, complex differentiability implies analyticity. -/
theorem analyticOnNhd_of_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ × ℂ → E} {s : Set (ℂ × ℂ)} (o : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : AnalyticOnNhd ℂ f s := by
  have hd : ∀ z ∈ s, DifferentiableAt ℂ f z := fun z hz ↦ hf.differentiableAt (o.mem_nhds hz)
  refine osgood o hf.continuousOn (fun z0 z1 hz ↦ ?_) (fun z0 z1 hz ↦ ?_)
  · have hV : IsOpen {w : ℂ | (w, z1) ∈ s} := o.preimage (by fun_prop)
    have hd' : DifferentiableOn ℂ (fun w ↦ f (w, z1)) {w : ℂ | (w, z1) ∈ s} := fun w hw ↦
      ((hd _ hw).comp w
        (differentiableAt_id.prodMk (differentiableAt_const z1))).differentiableWithinAt
    exact hd'.analyticAt (hV.mem_nhds hz)
  · have hV : IsOpen {w : ℂ | (z0, w) ∈ s} := o.preimage (by fun_prop)
    have hd' : DifferentiableOn ℂ (fun w ↦ f (z0, w)) {w : ℂ | (z0, w) ∈ s} := fun w hw ↦
      ((hd _ hw).comp w
        ((differentiableAt_const z0).prodMk differentiableAt_id)).differentiableWithinAt
    exact hd'.analyticAt (hV.mem_nhds hz)

end COC
