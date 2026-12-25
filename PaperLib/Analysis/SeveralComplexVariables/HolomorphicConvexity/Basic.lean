module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Holomorphic Hulls, Holomorphic Convexity, and Basic Structural Properties

This module defines the $\mathcal{O}(\Omega)$-hull `Complex.holomorphicHull` and holomorphic
convexity `Complex.IsHolomorphicallyConvex` in complex normed spaces, establishes closure,
monotonicity, idempotence, and continuous $\mathbb{C}$-linear equivalence transport properties,
compares holomorphic hulls with polynomial and closed real convex hulls, deduces holomorphic
convexity for convex open sets, polynomially convex open sets, and open intersections, and proves
plurisubharmonic domination of $\|f\|^p$ ($p > 0$) and $\log\|f\| \in [-\infty, \infty]$ on
$\widehat{K}_{\mathcal{O}(\Omega)}$.

## Main declarations

* `Complex.holomorphicHull`, `Complex.IsHolomorphicallyConvex`: the $\mathcal{O}(\Omega)$-hull
  $\widehat{K}_{\mathcal{O}(\Omega)}$ of $K$ in $\Omega$ and holomorphic convexity of $\Omega$,
  with `@[simp, grind =]` membership/iff APIs, continuous $\mathbb{C}$-linear equivalence transport
  (`Complex.holomorphicHull_image_continuousLinearEquiv`,
  `Complex.isHolomorphicallyConvex_image_continuousLinearEquiv`), and the `[Nontrivial]` positive
  witness `Complex.exists_isOpen_isHolomorphicallyConvex`.
* `Complex.closure_holomorphicHull_inter_eq`, `Complex.isClosed_preimage_val_holomorphicHull`,
  `Complex.isClosed_holomorphicHull_of_closure_subset`,
  `Complex.holomorphicHull_subset_inter_polynomialHull`,
  `Complex.holomorphicHull_subset_inter_closedConvexHull`,
  `Complex.norm_le_of_mem_holomorphicHull`, `Complex.isBounded_holomorphicHull`: closure and
  idempotence properties, relative closedness in open domains, comparison with
  `TauCeti.polynomialHull` and the closed real convex hull via Hahn--Banach separation, and
  boundedness preservation.
* `Complex.isHolomorphicallyConvex_of_isOpen_of_convex`,
  `Convex.isHolomorphicallyConvex_of_isOpen`,
  `Complex.isHolomorphicallyConvex_of_isOpen_of_isPolynomiallyConvex`,
  `Complex.isHolomorphicallyConvex_iInter`, `Complex.IsHolomorphicallyConvex.inter`:
  holomorphic convexity of geometrically convex open sets in finite dimension, polynomially convex
  open sets in $\mathbb{C}^\iota$, and open intersections of nonempty families.
* `Complex.rpow_norm_le_of_mem_holomorphicHull`,
  `Complex.ennreal_log_norm_le_of_mem_holomorphicHull`,
  `Complex.ennreal_log_nnnorm_le_of_mem_holomorphicHull`: plurisubharmonic domination of
  $\|f\|^p$ ($p > 0$) and $\log\|f\| \in [-\infty, \infty]$ on $\widehat{K}_{\mathcal{O}(\Omega)}$.
-/

public section

open Bornology Filter Metric Set
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### Holomorphic Hulls, Basic Closure Properties, and Linear Equivalence Transport -/

section DefsAndBasic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The *holomorphic hull* ($\mathcal{O}(\Omega)$-hull) of a subset `K ⊆ V` in `Ω ⊆ V`:
the set of points `z ∈ Ω` at which every complex differentiable function `f : V → ℂ` on `Ω`
inherits every real modulus bound `‖f w‖ ≤ c` holding across `w ∈ K`. -/
def holomorphicHull (Ω K : Set V) : Set V :=
  {z ∈ Ω | ∀ f : V → ℂ, DifferentiableOn ℂ f Ω → ∀ c : ℝ, (∀ w ∈ K, ‖f w‖ ≤ c) → ‖f z‖ ≤ c}

/-- Definitional unfolding of `Complex.holomorphicHull`. -/
theorem holomorphicHull_def (Ω K : Set V) :
    holomorphicHull Ω K = {z ∈ Ω |
      ∀ f : V → ℂ, DifferentiableOn ℂ f Ω → ∀ c : ℝ, (∀ w ∈ K, ‖f w‖ ≤ c) → ‖f z‖ ≤ c} := by
  rw [holomorphicHull]

/-- Membership characterization of `Complex.holomorphicHull`. -/
@[simp, grind =]
theorem mem_holomorphicHull_iff {Ω K : Set V} {z : V} :
    z ∈ holomorphicHull Ω K ↔ z ∈ Ω ∧
      ∀ f : V → ℂ, DifferentiableOn ℂ f Ω → ∀ c : ℝ, (∀ w ∈ K, ‖f w‖ ≤ c) → ‖f z‖ ≤ c := by
  rw [holomorphicHull]; rfl

/-- A subset `Ω ⊆ V` is *holomorphically convex* if the holomorphic hull `holomorphicHull Ω K`
is compact for every compact subset `K ⊆ Ω`. -/
def IsHolomorphicallyConvex (Ω : Set V) : Prop :=
  ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → IsCompact (holomorphicHull Ω K)

/-- Definitional unfolding of `Complex.IsHolomorphicallyConvex`. -/
theorem isHolomorphicallyConvex_def (Ω : Set V) :
    IsHolomorphicallyConvex Ω =
      ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → IsCompact (holomorphicHull Ω K) := by
  rw [IsHolomorphicallyConvex]

/-- Equivalence characterization of `Complex.IsHolomorphicallyConvex`. -/
@[simp, grind =]
theorem isHolomorphicallyConvex_iff {Ω : Set V} :
    IsHolomorphicallyConvex Ω ↔
      ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → IsCompact (holomorphicHull Ω K) := by
  rw [IsHolomorphicallyConvex]

/-- `holomorphicHull Ω K` is contained in `Ω`. -/
theorem holomorphicHull_subset (Ω K : Set V) : holomorphicHull Ω K ⊆ Ω :=
  fun _ hz ↦ hz.1

/-- Every point of `K ∩ Ω` belongs to `holomorphicHull Ω K`. -/
theorem inter_subset_holomorphicHull (Ω K : Set V) : K ∩ Ω ⊆ holomorphicHull Ω K :=
  fun z ⟨hzK, hzΩ⟩ ↦ ⟨hzΩ, fun _ _ _ hc ↦ hc z hzK⟩

/-- When `K ⊆ Ω`, `K` is contained in `holomorphicHull Ω K`. -/
theorem subset_holomorphicHull {Ω K : Set V} (hK : K ⊆ Ω) : K ⊆ holomorphicHull Ω K :=
  fun z hzK ↦ ⟨hK hzK, fun _ _ _ hc ↦ hc z hzK⟩

/-- The holomorphic hull of the empty set is empty. -/
@[simp, grind =]
theorem holomorphicHull_empty (Ω : Set V) : holomorphicHull Ω (∅ : Set V) = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦
    (hz.2 (fun _ ↦ 1) (differentiableOn_const 1) 0 (by simp)).not_gt (by simp)

/-- The holomorphic hull in the empty ambient set is empty. -/
@[simp, grind =]
theorem empty_holomorphicHull (K : Set V) : holomorphicHull (∅ : Set V) K = ∅ :=
  subset_empty_iff.mp (holomorphicHull_subset ∅ K)

/-- `holomorphicHull Ω K` is nonempty whenever `K ∩ Ω` is nonempty. -/
theorem Nonempty.holomorphicHull {Ω K : Set V} (h : (K ∩ Ω).Nonempty) :
    (holomorphicHull Ω K).Nonempty :=
  h.mono (inter_subset_holomorphicHull Ω K)

/-- Monotonicity of `holomorphicHull Ω K` in `K`. -/
@[gcongr]
theorem holomorphicHull_mono_right {Ω K₁ K₂ : Set V} (hK : K₁ ⊆ K₂) :
    holomorphicHull Ω K₁ ⊆ holomorphicHull Ω K₂ :=
  fun _ hz ↦ ⟨hz.1, fun f hf c hc ↦ hz.2 f hf c fun w hw ↦ hc w (hK hw)⟩

/-- Anti-monotonicity of `holomorphicHull Ω K` in the ambient set `Ω`: enlarging `Ω₁ ⊆ Ω₂`
shrinks the hull inside `Ω₁`. -/
theorem holomorphicHull_anti_left {Ω₁ Ω₂ : Set V} (hΩ : Ω₁ ⊆ Ω₂) (K : Set V) :
    holomorphicHull Ω₁ K ⊆ Ω₁ ∩ holomorphicHull Ω₂ K :=
  fun _ hz ↦ ⟨hz.1, hΩ hz.1, fun f hf c hc ↦ hz.2 f (hf.mono hΩ) c hc⟩

/-- Taking the holomorphic hull in a fixed `Ω` is idempotent. -/
@[simp, grind =]
theorem holomorphicHull_idem (Ω K : Set V) :
    holomorphicHull Ω (holomorphicHull Ω K) = holomorphicHull Ω K :=
  Subset.antisymm
    (fun _ hz ↦ ⟨hz.1, fun f hf c hc ↦ hz.2 f hf c fun _ hw ↦ hw.2 f hf c hc⟩)
    (subset_holomorphicHull (holomorphicHull_subset Ω K))

/-- The empty set is holomorphically convex. -/
theorem isHolomorphicallyConvex_empty : IsHolomorphicallyConvex (∅ : Set V) := by
  intro K _ _
  rw [empty_holomorphicHull]
  exact isCompact_empty

/-- When `Ω ⊆ V` is open, `holomorphicHull Ω K` equals `closure (holomorphicHull Ω K) ∩ Ω`
(relative closedness of `holomorphicHull Ω K` in `Ω`). -/
theorem closure_holomorphicHull_inter_eq {Ω : Set V} (hΩ : IsOpen Ω) (K : Set V) :
    closure (holomorphicHull Ω K) ∩ Ω = holomorphicHull Ω K := by
  refine Subset.antisymm ?_ (subset_inter subset_closure (holomorphicHull_subset Ω K))
  rintro z ⟨hz_cl, hzΩ⟩
  refine ⟨hzΩ, fun f hf c hc ↦ ?_⟩
  have hne : (𝓝[holomorphicHull Ω K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
  have hcont : ContinuousAt (fun w ↦ ‖f w‖) z :=
    (hf.continuousOn.continuousAt (hΩ.mem_nhds hzΩ)).norm
  exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun w (hw : w ∈ holomorphicHull Ω K) ↦ hw.2 f hf c hc)

/-- When `Ω ⊆ V` is open, `holomorphicHull Ω K` is relatively closed in the subspace topology on
`Ω`. -/
theorem isClosed_preimage_val_holomorphicHull {Ω : Set V} (hΩ : IsOpen Ω) (K : Set V) :
    IsClosed ((Subtype.val : Ω → V) ⁻¹' holomorphicHull Ω K) := by
  rw [isClosed_preimage_val, inter_eq_self_of_subset_right (holomorphicHull_subset Ω K),
    inter_comm, closure_holomorphicHull_inter_eq hΩ K]

/-- When `Ω ⊆ V` is open and `closure (holomorphicHull Ω K) ⊆ Ω`, the holomorphic hull
`holomorphicHull Ω K` is closed in `V`. -/
theorem isClosed_holomorphicHull_of_closure_subset {Ω K : Set V} (hΩ : IsOpen Ω)
    (hcl : closure (holomorphicHull Ω K) ⊆ Ω) : IsClosed (holomorphicHull Ω K) :=
  closure_subset_iff_isClosed.mp
    ((subset_inter Subset.rfl hcl).trans_eq (closure_holomorphicHull_inter_eq hΩ K))

end DefsAndBasic

section ContinuousLinearEquiv

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Continuous `ℂ`-linear equivalences commute with `holomorphicHull`. -/
theorem holomorphicHull_image_continuousLinearEquiv (e : V ≃L[ℂ] W) (Ω K : Set V) :
    holomorphicHull (e '' Ω) (e '' K) = e '' holomorphicHull Ω K := by
  ext y
  simp only [mem_holomorphicHull_iff, mem_image]
  constructor
  · rintro ⟨⟨z, hzΩ, rfl⟩, hy⟩
    refine ⟨z, ⟨hzΩ, fun f hf c hc ↦ ?_⟩, rfl⟩
    have hfe : DifferentiableOn ℂ (f ∘ e.symm) (e '' Ω) :=
      hf.comp e.symm.differentiable.differentiableOn fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ by simpa using hx
    simpa using hy (f ∘ e.symm) hfe c fun _ ⟨w, hwK, hwe⟩ ↦ hwe ▸ by simpa using hc w hwK
  · rintro ⟨z, ⟨hzΩ, hz⟩, rfl⟩
    refine ⟨⟨z, hzΩ, rfl⟩, fun g hg c hc ↦ ?_⟩
    exact hz (g ∘ e) (hg.comp e.differentiable.differentiableOn (mapsTo_image e Ω)) c
      fun w hwK ↦ hc (e w) ⟨w, hwK, rfl⟩

/-- Continuous `ℂ`-linear equivalences preserve `IsHolomorphicallyConvex`. -/
theorem IsHolomorphicallyConvex.image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V}
    (hΩ : IsHolomorphicallyConvex Ω) : IsHolomorphicallyConvex (e '' Ω) := by
  intro K hKΩ hKc
  have hK_eq : e '' (e.symm '' K) = K := (image_image e e.symm K).trans (by simp)
  rw [← hK_eq, holomorphicHull_image_continuousLinearEquiv]
  have hsub : e.symm '' K ⊆ Ω := by
    rintro z ⟨y, hyK, rfl⟩
    obtain ⟨x, hxΩ, rfl⟩ := hKΩ hyK
    simpa using hxΩ
  exact (hΩ hsub (hKc.image e.symm.continuous)).image e.continuous

/-- Invariance of `IsHolomorphicallyConvex` under a continuous `ℂ`-linear equivalence. -/
theorem isHolomorphicallyConvex_image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V} :
    IsHolomorphicallyConvex (e '' Ω) ↔ IsHolomorphicallyConvex Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩

end ContinuousLinearEquiv

/-! ### Comparison with Polynomial and Closed Convex Hulls, Convex Domains, and Intersections -/

section ConvexAndPolynomialHulls

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- In any complex normed space `V`, `holomorphicHull Ω K` is contained in
`Ω ∩ closure (convexHull ℝ K)`, proved by complexifying separating continuous real linear
functionals and exponentiating. -/
theorem holomorphicHull_subset_inter_closedConvexHull (Ω K : Set V) :
    holomorphicHull Ω K ⊆ Ω ∩ closure (convexHull ℝ K) := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_contra hnot
  obtain ⟨φ, u, hφK, huφz⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ K).closure isClosed_closure hnot
  let ℓ : StrongDual ℂ V := φ.extendRCLike
  let f : V → ℂ := fun w ↦ Complex.exp (ℓ w)
  have hf : DifferentiableOn ℂ f Ω :=
    (Complex.differentiable_exp.comp ℓ.differentiable).differentiableOn
  have hnorm (w : V) : ‖f w‖ = Real.exp (φ w) := by
    simp only [f, Complex.norm_exp]
    exact congrArg Real.exp (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) φ w)
  have hbnd : ∀ w ∈ K, ‖f w‖ ≤ Real.exp u := fun w hw ↦ by
    rw [hnorm w]
    exact Real.exp_le_exp.mpr (hφK w (subset_closure (subset_convexHull ℝ K hw))).le
  have hz_le : ‖f z‖ ≤ Real.exp u := hz.2 f hf (Real.exp u) hbnd
  rw [hnorm z, Real.exp_le_exp] at hz_le
  linarith

/-- Norm domination on `holomorphicHull Ω K`: if `‖w‖ ≤ R` for every `w ∈ K` (forcing `0 ≤ R`
when `holomorphicHull Ω K` is nonempty), then `‖z‖ ≤ R` for every `z ∈ holomorphicHull Ω K`. -/
theorem norm_le_of_mem_holomorphicHull {Ω K : Set V} {R : ℝ}
    (hK : ∀ w ∈ K, ‖w‖ ≤ R) {z : V} (hz : z ∈ holomorphicHull Ω K) : ‖z‖ ≤ R := by
  have hcl : closure (convexHull ℝ K) ⊆ closedBall (0 : V) R :=
    closure_minimal
      (convexHull_min (fun w hw ↦ by simpa only [mem_closedBall_zero_iff] using hK w hw)
        (convex_closedBall (0 : V) R))
      isClosed_closedBall
  simpa only [mem_closedBall_zero_iff] using
    hcl (holomorphicHull_subset_inter_closedConvexHull Ω K hz).2

/-- If `K ⊆ V` is bounded, then `holomorphicHull Ω K` is bounded. -/
theorem isBounded_holomorphicHull (Ω : Set V) {K : Set V} (hK : IsBounded K) :
    IsBounded (holomorphicHull Ω K) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  exact (isBounded_closedBall (x := (0 : V)) (r := R)).subset fun _ hz ↦
    mem_closedBall_zero_iff.mpr
      (norm_le_of_mem_holomorphicHull (fun _ hw ↦ mem_closedBall_zero_iff.mp (hR hw)) hz)

/-- On `ι → ℂ` for a finite index type `ι`, `holomorphicHull Ω K` is contained in
`Ω ∩ TauCeti.polynomialHull K`. -/
theorem holomorphicHull_subset_inter_polynomialHull {ι : Type*} [Fintype ι]
    (Ω K : Set (ι → ℂ)) : holomorphicHull Ω K ⊆ Ω ∩ TauCeti.polynomialHull K := by
  intro z hz
  refine ⟨hz.1, TauCeti.mem_polynomialHull_iff.mpr fun p c hc ↦ ?_⟩
  exact hz.2 _ ((AnalyticOnNhd.eval_mvPolynomial p).differentiableOn.mono (subset_univ Ω)) c hc

/-- Every geometrically `ℝ`-convex open subset `Ω ⊆ V` of a finite-dimensional complex normed space
`V` is holomorphically convex. -/
theorem isHolomorphicallyConvex_of_isOpen_of_convex [FiniteDimensional ℂ V] {Ω : Set V}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) : IsHolomorphicallyConvex Ω := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  intro K hKΩ hKc
  have hconv_cpct : IsCompact (convexHull ℝ K) := hKc.convexHull
  have hsub_conv : holomorphicHull Ω K ⊆ convexHull ℝ K := fun z hz ↦ by
    have hmem := (holomorphicHull_subset_inter_closedConvexHull Ω K hz).2
    rwa [hconv_cpct.isClosed.closure_eq] at hmem
  have hcl_sub_Ω : closure (holomorphicHull Ω K) ⊆ Ω :=
    (hconv_cpct.isClosed.closure_subset_iff.mpr hsub_conv).trans (convexHull_min hKΩ hconv)
  exact hconv_cpct.of_isClosed_subset
    (isClosed_holomorphicHull_of_closure_subset hΩ hcl_sub_Ω) hsub_conv

/-- Dot-notation alias of `isHolomorphicallyConvex_of_isOpen_of_convex`: every geometrically
`ℝ`-convex open subset `Ω ⊆ V` of a finite-dimensional complex normed space `V` is
holomorphically convex. -/
theorem _root_.Convex.isHolomorphicallyConvex_of_isOpen [FiniteDimensional ℂ V] {Ω : Set V}
    (hconv : Convex ℝ Ω) (hΩ : IsOpen Ω) : IsHolomorphicallyConvex Ω :=
  isHolomorphicallyConvex_of_isOpen_of_convex hΩ hconv

/-- The ambient space `Set.univ` in any finite-dimensional complex normed space is holomorphically
convex. -/
theorem isHolomorphicallyConvex_univ [FiniteDimensional ℂ V] :
    IsHolomorphicallyConvex (univ : Set V) :=
  isHolomorphicallyConvex_of_isOpen_of_convex isOpen_univ convex_univ

/-- Positive non-vacuity witness on any nontrivial finite-dimensional complex normed space `V`:
the open unit ball `Metric.ball 0 1` is open, nonempty, proper (`ball 0 1 ≠ univ`), and
holomorphically convex. -/
theorem exists_isOpen_isHolomorphicallyConvex [FiniteDimensional ℂ V] [Nontrivial V] :
    ∃ Ω : Set V, IsOpen Ω ∧ Ω.Nonempty ∧ Ω ≠ univ ∧ IsHolomorphicallyConvex Ω := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨ball 0 1, isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩, fun huniv ↦ ?_,
    isHolomorphicallyConvex_of_isOpen_of_convex isOpen_ball (convex_ball 0 1)⟩
  let w : V := ((2 / ‖v‖ : ℝ) : ℂ) • v
  have hw_mem : w ∈ ball (0 : V) 1 := huniv ▸ trivial
  rw [mem_ball_zero_iff] at hw_mem
  have hw_norm : ‖w‖ = 2 := by
    simp only [w, norm_smul, norm_real,
      Real.norm_of_nonneg (div_nonneg zero_le_two (norm_nonneg _)),
      div_mul_cancel₀ 2 (norm_ne_zero_iff.mpr hv)]
  linarith

/-- On `ι → ℂ` (`ι` finite), every open polynomially convex subset `Ω`
(`TauCeti.IsPolynomiallyConvex Ω`) is holomorphically convex. -/
theorem isHolomorphicallyConvex_of_isOpen_of_isPolynomiallyConvex {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hpoly : TauCeti.IsPolynomiallyConvex Ω) :
    IsHolomorphicallyConvex Ω := by
  intro K hKΩ hKc
  have hsub_poly : holomorphicHull Ω K ⊆ TauCeti.polynomialHull K :=
    (holomorphicHull_subset_inter_polynomialHull Ω K).trans inter_subset_right
  have hcl_sub_Ω : closure (holomorphicHull Ω K) ⊆ Ω :=
    ((TauCeti.isClosed_polynomialHull K).closure_subset_iff.mpr hsub_poly).trans
      ((TauCeti.polynomialHull.monotone hKΩ).trans (TauCeti.isPolynomiallyConvex_iff.mp hpoly))
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_holomorphicHull_of_closure_subset hΩ hcl_sub_Ω)
    (isBounded_holomorphicHull Ω hKc.isBounded)

/-- If `(Ω a)_{a : α}` is a nonempty family of holomorphically convex sets whose intersection
`⋂ a, Ω a` is open in `V`, then `⋂ a, Ω a` is holomorphically convex. -/
theorem isHolomorphicallyConvex_iInter {α : Sort*} [Nonempty α] {Ω : α → Set V}
    (hinter_open : IsOpen (⋂ a, Ω a)) (hconv : ∀ a, IsHolomorphicallyConvex (Ω a)) :
    IsHolomorphicallyConvex (⋂ a, Ω a) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  intro K hKΩ hKc
  have hsub_a (a : α) : holomorphicHull (⋂ b, Ω b) K ⊆ holomorphicHull (Ω a) K :=
    (holomorphicHull_anti_left (iInter_subset Ω a) K).trans inter_subset_right
  have hcpct_a (a : α) : IsCompact (holomorphicHull (Ω a) K) :=
    hconv a (hKΩ.trans (iInter_subset Ω a)) hKc
  have hcl_sub : closure (holomorphicHull (⋂ b, Ω b) K) ⊆ ⋂ a, Ω a :=
    subset_iInter fun a ↦
      ((hcpct_a a).isClosed.closure_subset_iff.mpr (hsub_a a)).trans
        (holomorphicHull_subset (Ω a) K)
  exact (hcpct_a a₀).of_isClosed_subset
    (isClosed_holomorphicHull_of_closure_subset hinter_open hcl_sub) (hsub_a a₀)

/-- The intersection `Ω₁ ∩ Ω₂` of two holomorphically convex open subsets of `V` is
holomorphically convex. -/
theorem IsHolomorphicallyConvex.inter {Ω₁ Ω₂ : Set V}
    (h₁ : IsHolomorphicallyConvex Ω₁) (h₂ : IsHolomorphicallyConvex Ω₂)
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) : IsHolomorphicallyConvex (Ω₁ ∩ Ω₂) := by
  rw [inter_eq_iInter]
  refine isHolomorphicallyConvex_iInter (by rw [← inter_eq_iInter]; exact hΩ₁.inter hΩ₂) fun b ↦ ?_
  cases b
  · exact h₂
  · exact h₁

end ConvexAndPolynomialHulls

/-! ### Plurisubharmonic Domination of `‖f‖^p` and `log ‖f‖` on the Holomorphic Hull -/

section PshDomination

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Power-modulus domination on the holomorphic hull.** For `z ∈ holomorphicHull Ω K`,
`f : V → ℂ` complex differentiable on `Ω`, `0 < p`, and `0 ≤ M`, if `‖f w‖ ^ p ≤ M` for every
`w ∈ K`, then `‖f z‖ ^ p ≤ M`. -/
theorem rpow_norm_le_of_mem_holomorphicHull {Ω K : Set V} {z : V} (hz : z ∈ holomorphicHull Ω K)
    {f : V → ℂ} (hf : DifferentiableOn ℂ f Ω) {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hb : ∀ w ∈ K, ‖f w‖ ^ p ≤ M) : ‖f z‖ ^ p ≤ M := by
  have hp_inv : 0 ≤ p⁻¹ := inv_nonneg.mpr hp.le
  have hb_norm : ∀ w ∈ K, ‖f w‖ ≤ M ^ p⁻¹ := fun w hw ↦
    calc
      ‖f w‖ = (‖f w‖ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hp.ne').symm
      _ ≤ M ^ p⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) (hb w hw) hp_inv
  calc
    ‖f z‖ ^ p ≤ (M ^ p⁻¹) ^ p := Real.rpow_le_rpow (norm_nonneg _) (hz.2 f hf _ hb_norm) hp.le
    _ = M := Real.rpow_inv_rpow hM hp.ne'

/-- **Extended logarithmic modulus domination on the holomorphic hull (`ENNReal.ofReal` form).**
For `z ∈ holomorphicHull Ω K`, `f : V → ℂ` complex differentiable on `Ω`, and `c : ℝ`, if
`ENNReal.log (ENNReal.ofReal ‖f w‖) ≤ (c : EReal)` for all `w ∈ K`, then
`ENNReal.log (ENNReal.ofReal ‖f z‖) ≤ (c : EReal)`. -/
theorem ennreal_log_norm_le_of_mem_holomorphicHull {Ω K : Set V} {z : V}
    (hz : z ∈ holomorphicHull Ω K) {f : V → ℂ} (hf : DifferentiableOn ℂ f Ω) {c : ℝ}
    (hb : ∀ w ∈ K, ENNReal.log (ENNReal.ofReal ‖f w‖) ≤ (c : EReal)) :
    ENNReal.log (ENNReal.ofReal ‖f z‖) ≤ (c : EReal) := by
  have hiff (u : ℝ) : ENNReal.log (ENNReal.ofReal u) ≤ (c : EReal) ↔ u ≤ Real.exp c := by
    rw [← EReal.log_exp (c : EReal), ENNReal.log_le_log_iff, EReal.exp_coe,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_pos c).le]
  exact (hiff ‖f z‖).mpr (hz.2 f hf (Real.exp c) fun w hw ↦ (hiff ‖f w‖).mp (hb w hw))

/-- **Extended logarithmic modulus domination on the holomorphic hull (`‖f w‖₊` form).**
For `z ∈ holomorphicHull Ω K`, `f : V → ℂ` complex differentiable on `Ω`, and `c : ℝ`, if
`ENNReal.log (‖f w‖₊ : ℝ≥0∞) ≤ (c : EReal)` for all `w ∈ K`, then
`ENNReal.log (‖f z‖₊ : ℝ≥0∞) ≤ (c : EReal)`. -/
theorem ennreal_log_nnnorm_le_of_mem_holomorphicHull {Ω K : Set V} {z : V}
    (hz : z ∈ holomorphicHull Ω K) {f : V → ℂ} (hf : DifferentiableOn ℂ f Ω) {c : ℝ}
    (hb : ∀ w ∈ K, ENNReal.log (‖f w‖₊ : ℝ≥0∞) ≤ (c : EReal)) :
    ENNReal.log (‖f z‖₊ : ℝ≥0∞) ≤ (c : EReal) := by
  have heq (v : V) : (‖f v‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖f v‖ := by
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  simp_rw [heq] at hb ⊢
  exact ennreal_log_norm_le_of_mem_holomorphicHull hz hf hb

end PshDomination

end Complex
