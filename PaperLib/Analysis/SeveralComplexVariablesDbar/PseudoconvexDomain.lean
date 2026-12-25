/-
From PaperLib (https://github.com/google-deepmind/formal-papers, commit da9b15a), by The Formal
Papers Authors, Apache 2.0 license. Modified in this repository: see VENDORED.md.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicConvexity.Basic
public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicConvexity.CartanThullen
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import TauCeti.Analysis.Complex.Pseudoconvex

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.BargmannExtension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.NegLogOneSubNormSq

/-!
# Plurisubharmonic Hulls, Pseudoconvex Domains, and Domains of Holomorphy

Theory (under standard Lean axioms) of plurisubharmonic hulls (`Complex.pshHull`), plurisubharmonic
convexity
(`Complex.IsPshConvex`), pseudoconvex open sets (`Complex.IsPseudoconvex`), smooth strictly
plurisubharmonic exhaustions (`Complex.HasSmoothStrictlyPshExhaustion`), domains of holomorphy
(`Complex.IsDomainOfHolomorphy`), Euclidean balls (`Complex.euclideanBall`), the Cartan–Thullen
implication, and base cases in dimension one and on convex domains, balls, and polydiscs.

## Main declarations

* `Complex.pshHull`, `Complex.IsPshConvex`: hull, closure, comparison with `holomorphicHull`,
  intersection stability, and `≃L[ℂ]` invariance.
* `Complex.IsPseudoconvex`, `Complex.HasSmoothStrictlyPshExhaustion`: exhaustion-based
  pseudoconvexity, `HasSmoothStrictlyPshExhaustion → IsPseudoconvex → IsPshConvex`, finite
  intersections, and `≃L[ℂ]` invariance.
* `Complex.IsDomainOfHolomorphy`, `Complex.IsDomainOfHolomorphy.isHolomorphicallyConvex`:
  Hörmander domains of holomorphy, `≃L[ℂ]` invariance, and the (under standard Lean axioms)
  Cartan–Thullen implication.
* `Complex.euclideanBall` and base cases under standard Lean axioms (`univ`, boundary-distance
  exhaustion criterion,
  open subsets of `ℂ` and `Fin 1 → ℂ`, finite-dimensional convex open sets, balls, polydiscs,
  `[Nontrivial]` proper witnesses, and punctured-polydisc counterexamples).
-/

@[expose] public section

open Bornology Filter Metric Set
open scoped ContDiff Topology

namespace Complex

open PaperLib.Analysis.SeveralComplexVariablesDbar

/-! ### Plurisubharmonic Hull and Plurisubharmonic Convexity -/

section PshHull
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The **plurisubharmonic hull** of `K ⊆ V` in `Ω ⊆ V`: points `z ∈ Ω` at which every continuous
real-valued plurisubharmonic function on `Ω` inherits every real upper bound holding on `K`. -/
def pshHull (Ω K : Set V) : Set V :=
  {z ∈ Ω | ∀ u : V → ℝ, ContinuousOn u Ω →
    IsPlurisubharmonicOn (fun w ↦ (u w : EReal)) Ω → ∀ c : ℝ, (∀ w ∈ K, u w ≤ c) → u z ≤ c}

/-- Explicit unfolding of `Complex.pshHull`. -/
theorem pshHull_def (Ω K : Set V) : pshHull Ω K = {z ∈ Ω | ∀ u : V → ℝ, ContinuousOn u Ω →
    IsPlurisubharmonicOn (fun w ↦ (u w : EReal)) Ω → ∀ c : ℝ, (∀ w ∈ K, u w ≤ c) → u z ≤ c} := rfl

/-- Membership characterization for the plurisubharmonic hull `Complex.pshHull`. -/
@[simp, grind =] theorem mem_pshHull_iff {Ω K : Set V} {z : V} : z ∈ pshHull Ω K ↔ z ∈ Ω ∧
    ∀ u : V → ℝ, ContinuousOn u Ω → IsPlurisubharmonicOn (fun w ↦ (u w : EReal)) Ω →
      ∀ c : ℝ, (∀ w ∈ K, u w ≤ c) → u z ≤ c := Iff.rfl

/-- `pshHull Ω K` is contained in `Ω`. -/
theorem pshHull_subset (Ω K : Set V) : pshHull Ω K ⊆ Ω := fun _ hz ↦ hz.1

/-- When `K ⊆ Ω`, `K` is contained in `pshHull Ω K`. -/
theorem subset_pshHull {Ω K : Set V} (hK : K ⊆ Ω) : K ⊆ pshHull Ω K :=
  fun z hzK ↦ ⟨hK hzK, fun _ _ _ _ hc ↦ hc z hzK⟩

/-- The plurisubharmonic hull of the empty set is empty. -/
@[simp, grind =] theorem pshHull_empty (Ω : Set V) : pshHull Ω (∅ : Set V) = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦
    (hz.2 (fun _ ↦ 1) continuousOn_const (isPlurisubharmonicOn_coe_const 1 Ω) 0 (by simp)).not_gt
      zero_lt_one

/-- The plurisubharmonic hull in the empty ambient set is empty. -/
@[simp, grind =] theorem empty_pshHull (K : Set V) : pshHull (∅ : Set V) K = ∅ :=
  subset_empty_iff.mp (pshHull_subset ∅ K)

/-- Monotonicity of `pshHull Ω K` in `K`. -/
@[gcongr] theorem pshHull_mono_right {Ω K₁ K₂ : Set V} (hK : K₁ ⊆ K₂) :
    pshHull Ω K₁ ⊆ pshHull Ω K₂ :=
  fun _ hz ↦ ⟨hz.1, fun u huc hup c hc ↦ hz.2 u huc hup c fun w hw ↦ hc w (hK hw)⟩

private lemma pshHull_anti_left {Ω₁ Ω₂ : Set V} (hΩ : Ω₁ ⊆ Ω₂) (K : Set V) :
    pshHull Ω₁ K ⊆ Ω₁ ∩ pshHull Ω₂ K :=
  fun _ hz ↦ ⟨hz.1, hΩ hz.1, fun u huc hup c hc ↦ hz.2 u (huc.mono hΩ) (hup.mono hΩ) c hc⟩

/-- Taking the plurisubharmonic hull in a fixed `Ω` is idempotent. -/
@[simp, grind =] theorem pshHull_idem (Ω K : Set V) : pshHull Ω (pshHull Ω K) = pshHull Ω K :=
  Subset.antisymm
    (fun _ hz ↦ ⟨hz.1, fun u huc hup c hc ↦ hz.2 u huc hup c fun _ hw ↦ hw.2 u huc hup c hc⟩)
    (subset_pshHull (pshHull_subset Ω K))

/-- When `Ω ⊆ V` is open, `pshHull Ω K` is relatively closed in `Ω`. -/
theorem closure_pshHull_inter_eq {Ω : Set V} (hΩ : IsOpen Ω) (K : Set V) :
    closure (pshHull Ω K) ∩ Ω = pshHull Ω K := by
  refine Subset.antisymm ?_ (subset_inter subset_closure (pshHull_subset Ω K))
  rintro z ⟨hz_cl, hzΩ⟩
  refine ⟨hzΩ, fun u huc hup c hc ↦ ?_⟩
  have hne : (𝓝[pshHull Ω K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
  exact le_of_tendsto ((huc.continuousAt (hΩ.mem_nhds hzΩ)).tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ pshHull Ω K) ↦ hw.2 u huc hup c hc)

private lemma isClosed_pshHull_of_closure_subset {Ω K : Set V} (hΩ : IsOpen Ω)
    (hcl : closure (pshHull Ω K) ⊆ Ω) : IsClosed (pshHull Ω K) :=
  closure_subset_iff_isClosed.mp
    ((subset_inter Subset.rfl hcl).trans_eq (closure_pshHull_inter_eq hΩ K))

/-- For open `Ω ⊆ V`, `pshHull Ω K` is contained in `holomorphicHull Ω K`. -/
theorem pshHull_subset_holomorphicHull {Ω : Set V} (hΩ : IsOpen Ω) (K : Set V) :
    pshHull Ω K ⊆ holomorphicHull Ω K := fun _ hz ↦
  mem_holomorphicHull_iff.mpr ⟨hz.1, fun f hf c hc ↦
    hz.2 (fun w ↦ ‖f w‖) hf.continuousOn.norm
      (by simpa only [Real.rpow_one] using isPlurisubharmonicOn_norm_rpow hΩ hf zero_lt_one) c hc⟩

/-- A subset `Ω ⊆ V` is **plurisubharmonically convex** if `pshHull Ω K` is compact for every
compact subset `K ⊆ Ω`. -/
def IsPshConvex (Ω : Set V) : Prop :=
  ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → IsCompact (pshHull Ω K)

/-- Explicit unfolding of `Complex.IsPshConvex`. -/
theorem isPshConvex_def (Ω : Set V) :
    IsPshConvex Ω = ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → IsCompact (pshHull Ω K) := rfl

/-- Characterization of `Complex.IsPshConvex` via compactness of plurisubharmonic hulls. -/
@[simp, grind =] theorem isPshConvex_iff {Ω : Set V} :
    IsPshConvex Ω ↔ ∀ ⦃K : Set V⦄, K ⊆ Ω → IsCompact K → IsCompact (pshHull Ω K) := Iff.rfl

/-- The empty set is plurisubharmonically convex. -/
theorem isPshConvex_empty : IsPshConvex (∅ : Set V) := fun _ _ _ ↦ by
  rw [empty_pshHull]; exact isCompact_empty

/-- Every holomorphically convex open subset of `V` is plurisubharmonically convex. -/
theorem IsHolomorphicallyConvex.isPshConvex {Ω : Set V} (hΩ : IsOpen Ω)
    (h : IsHolomorphicallyConvex Ω) : IsPshConvex Ω := fun K hKΩ hKc ↦ by
  have hhol := isHolomorphicallyConvex_iff.mp h hKΩ hKc
  have hsub := pshHull_subset_holomorphicHull hΩ K
  exact hhol.of_isClosed_subset (isClosed_pshHull_of_closure_subset hΩ
    ((hhol.isClosed.closure_subset_iff.mpr hsub).trans (holomorphicHull_subset Ω K))) hsub

/-- If `(Ω a)_{a : α}` is a nonempty family of plurisubharmonically convex sets whose intersection
`⋂ a, Ω a` is open in `V`, then `⋂ a, Ω a` is plurisubharmonically convex. -/
theorem isPshConvex_iInter {α : Sort*} [Nonempty α] {Ω : α → Set V}
    (hinter_open : IsOpen (⋂ a, Ω a)) (hconv : ∀ a, IsPshConvex (Ω a)) :
    IsPshConvex (⋂ a, Ω a) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  intro K hKΩ hKc
  have hsub_a (a : α) : pshHull (⋂ b, Ω b) K ⊆ pshHull (Ω a) K :=
    (pshHull_anti_left (iInter_subset Ω a) K).trans inter_subset_right
  have hcpct_a (a : α) : IsCompact (pshHull (Ω a) K) := hconv a (hKΩ.trans (iInter_subset Ω a)) hKc
  exact (hcpct_a a₀).of_isClosed_subset
    (isClosed_pshHull_of_closure_subset hinter_open (subset_iInter fun a ↦
      ((hcpct_a a).isClosed.closure_subset_iff.mpr (hsub_a a)).trans (pshHull_subset (Ω a) K)))
    (hsub_a a₀)

/-- The intersection `Ω₁ ∩ Ω₂` of two plurisubharmonically convex open subsets of `V` is
plurisubharmonically convex. -/
theorem IsPshConvex.inter {Ω₁ Ω₂ : Set V} (h₁ : IsPshConvex Ω₁) (h₂ : IsPshConvex Ω₂)
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) : IsPshConvex (Ω₁ ∩ Ω₂) := by
  rw [inter_eq_iInter]
  refine isPshConvex_iInter (by rw [← inter_eq_iInter]; exact hΩ₁.inter hΩ₂) fun b ↦ ?_
  cases b <;> assumption

end PshHull

section PshHullEquiv
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma preimage_symm_eq_image (e : V ≃L[ℂ] W) (s : Set V) :
    (e.symm : W →L[ℂ] V) ⁻¹' s = e '' s := by
  ext w
  exact ⟨fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩, fun ⟨_, hv, h⟩ ↦ h ▸ by simpa using hv⟩

/-- Continuous `ℂ`-linear equivalences commute with `Complex.pshHull`. -/
theorem pshHull_image_continuousLinearEquiv (e : V ≃L[ℂ] W) (Ω K : Set V) :
    pshHull (e '' Ω) (e '' K) = e '' pshHull Ω K := by
  ext y; simp only [mem_pshHull_iff, mem_image]; constructor
  · rintro ⟨⟨z, hzΩ, rfl⟩, hy⟩
    refine ⟨z, ⟨hzΩ, fun u huc hup c hc ↦ ?_⟩, rfl⟩
    have hup' : IsPlurisubharmonicOn (fun w ↦ (u (e.symm w) : EReal)) (e '' Ω) := by
      rw [← preimage_symm_eq_image e Ω]; exact hup.comp_continuousLinearMap (e.symm : W →L[ℂ] V)
    simpa using hy (u ∘ e.symm)
      (huc.comp e.symm.continuous.continuousOn fun _ ⟨_, hx, h⟩ ↦ h ▸ by simpa using hx) hup' c
      fun _ ⟨w, hwK, h⟩ ↦ h ▸ by simpa using hc w hwK
  · rintro ⟨z, ⟨hzΩ, hz⟩, rfl⟩
    refine ⟨⟨z, hzΩ, rfl⟩, fun v hvc hvp c hc ↦ ?_⟩
    have hvp' : IsPlurisubharmonicOn (fun w ↦ (v (e w) : EReal)) Ω := by
      have hpre : (e : V →L[ℂ] W) ⁻¹' (e '' Ω) = Ω := by ext w; simp [e.injective.mem_set_image]
      rw [← hpre]; exact hvp.comp_continuousLinearMap (e : V →L[ℂ] W)
    exact hz (v ∘ e) (hvc.comp e.continuous.continuousOn (mapsTo_image e Ω)) hvp' c
      fun w hwK ↦ hc (e w) ⟨w, hwK, rfl⟩

private lemma IsPshConvex.image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V}
    (hΩ : IsPshConvex Ω) : IsPshConvex (e '' Ω) := fun K hKΩ hKc ↦ by
  rw [← (image_image e e.symm K).trans (by simp : (e ∘ e.symm) '' K = K),
    pshHull_image_continuousLinearEquiv]
  exact (hΩ (by rintro _ ⟨y, hyK, rfl⟩; obtain ⟨x, hxΩ, rfl⟩ := hKΩ hyK; simpa using hxΩ)
    (hKc.image e.symm.continuous)).image e.continuous

/-- Invariance of `Complex.IsPshConvex` under a continuous `ℂ`-linear equivalence. -/
theorem isPshConvex_image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V} :
    IsPshConvex (e '' Ω) ↔ IsPshConvex Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩
end PshHullEquiv

/-! ### Pseudoconvex Open Sets and Smooth Strictly Plurisubharmonic Exhaustions -/

section Pseudoconvex
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A subset `Ω ⊆ V` is **pseudoconvex** if it is open and admits a continuous real-valued
plurisubharmonic exhaustion function `ψ : V → ℝ` whose sublevel sets `{z ∈ Ω | ψ z ≤ c}` are
compact for every `c : ℝ`. -/
def IsPseudoconvex (Ω : Set V) : Prop :=
  IsOpen Ω ∧ ∃ ψ : V → ℝ, ContinuousOn ψ Ω ∧ IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω ∧
    ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c}

/-- Explicit unfolding of `Complex.IsPseudoconvex`. -/
theorem isPseudoconvex_def (Ω : Set V) : IsPseudoconvex Ω = (IsOpen Ω ∧ ∃ ψ : V → ℝ,
    ContinuousOn ψ Ω ∧ IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω ∧
      ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c}) := rfl

/-- Characterization of `Complex.IsPseudoconvex` via continuous plurisubharmonic exhaustions. -/
@[simp, grind =] theorem isPseudoconvex_iff {Ω : Set V} : IsPseudoconvex Ω ↔ IsOpen Ω ∧
    ∃ ψ : V → ℝ, ContinuousOn ψ Ω ∧ IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω ∧
      ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c} := Iff.rfl

/-- Every pseudoconvex set is open. -/
theorem IsPseudoconvex.isOpen {Ω : Set V} (hΩ : IsPseudoconvex Ω) : IsOpen Ω := hΩ.1

/-- The empty set is pseudoconvex. -/
theorem isPseudoconvex_empty : IsPseudoconvex (∅ : Set V) :=
  ⟨isOpen_empty, fun _ ↦ 0, continuousOn_empty _, isPlurisubharmonicOn_empty _, fun _ ↦ by simp⟩

/-- Every pseudoconvex open set is plurisubharmonically convex. -/
theorem IsPseudoconvex.isPshConvex {Ω : Set V} (hΩ : IsPseudoconvex Ω) : IsPshConvex Ω := by
  obtain ⟨hopen, ψ, hψ_cont, hψ_psh, hψ_exh⟩ := hΩ
  intro K hKΩ hKc
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [pshHull_empty]; exact isCompact_empty
  · obtain ⟨w₀, _, hw₀_max⟩ := hKc.exists_isMaxOn hKne (hψ_cont.mono hKΩ)
    have hsub : pshHull Ω K ⊆ {z ∈ Ω | ψ z ≤ ψ w₀} := fun z hz ↦
      ⟨hz.1, hz.2 ψ hψ_cont hψ_psh (ψ w₀) fun w hw ↦ hw₀_max hw⟩
    have hcpct := hψ_exh (ψ w₀)
    exact hcpct.of_isClosed_subset (isClosed_pshHull_of_closure_subset hopen
      ((hcpct.isClosed.closure_subset_iff.mpr hsub).trans fun _ hz ↦ hz.1)) hsub

/-- The intersection `Ω₁ ∩ Ω₂` of two pseudoconvex open sets is pseudoconvex, with exhaustion
`z ↦ max (ψ₁ z) (ψ₂ z)`. -/
theorem IsPseudoconvex.inter {Ω₁ Ω₂ : Set V} (h₁ : IsPseudoconvex Ω₁) (h₂ : IsPseudoconvex Ω₂) :
    IsPseudoconvex (Ω₁ ∩ Ω₂) := by
  obtain ⟨hopen₁, ψ₁, hcont₁, hpsh₁, hexh₁⟩ := h₁
  obtain ⟨hopen₂, ψ₂, hcont₂, hpsh₂, hexh₂⟩ := h₂
  refine ⟨hopen₁.inter hopen₂, fun z ↦ max (ψ₁ z) (ψ₂ z),
    (hcont₁.mono inter_subset_left).sup (hcont₂.mono inter_subset_right),
    ((hpsh₁.mono inter_subset_left).max (hpsh₂.mono inter_subset_right)).congr fun _ _ ↦
      (EReal.coe_strictMono.monotone.map_max).symm, fun c ↦ ?_⟩
  have heq : {z ∈ Ω₁ ∩ Ω₂ | max (ψ₁ z) (ψ₂ z) ≤ c} =
      {z ∈ Ω₁ | ψ₁ z ≤ c} ∩ {z ∈ Ω₂ | ψ₂ z ≤ c} := by
    ext z; simp only [mem_ofPred_eq, mem_inter_iff, max_le_iff]; tauto
  rw [heq]; exact (hexh₁ c).inter (hexh₂ c)

/-- A subset `Ω ⊆ V` **has a smooth strictly plurisubharmonic exhaustion** if it is open and
admits a `C^∞` function `ψ : V → ℝ` on `Ω` that is strictly plurisubharmonic at every point of `Ω`
(`TauCeti.IsStrictlyPlurisubharmonicAt`) and has compact sublevel sets `{z ∈ Ω | ψ z ≤ c}`. -/
def HasSmoothStrictlyPshExhaustion (Ω : Set V) : Prop :=
  IsOpen Ω ∧ ∃ ψ : V → ℝ, ContDiffOn ℝ ∞ ψ Ω ∧
    (∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ z) ∧ ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c}

/-- Explicit unfolding of `Complex.HasSmoothStrictlyPshExhaustion`. -/
theorem hasSmoothStrictlyPshExhaustion_def (Ω : Set V) : HasSmoothStrictlyPshExhaustion Ω =
    (IsOpen Ω ∧ ∃ ψ : V → ℝ, ContDiffOn ℝ ∞ ψ Ω ∧
      (∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ z) ∧
      ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c}) := rfl

/-- Characterization of `Complex.HasSmoothStrictlyPshExhaustion` via `C^∞` strictly
plurisubharmonic exhaustions. -/
@[simp, grind =] theorem hasSmoothStrictlyPshExhaustion_iff {Ω : Set V} :
    HasSmoothStrictlyPshExhaustion Ω ↔ IsOpen Ω ∧ ∃ ψ : V → ℝ, ContDiffOn ℝ ∞ ψ Ω ∧
      (∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ z) ∧
      ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c} := Iff.rfl

/-- Every set admitting a smooth strictly plurisubharmonic exhaustion is open. -/
theorem HasSmoothStrictlyPshExhaustion.isOpen {Ω : Set V}
    (hΩ : HasSmoothStrictlyPshExhaustion Ω) : IsOpen Ω := hΩ.1

/-- Every open set admitting a smooth strictly plurisubharmonic exhaustion is pseudoconvex. -/
theorem HasSmoothStrictlyPshExhaustion.isPseudoconvex {Ω : Set V}
    (hΩ : HasSmoothStrictlyPshExhaustion Ω) : IsPseudoconvex Ω := by
  obtain ⟨hopen, ψ, hψ_smooth, hψ_strict, hψ_exh⟩ := hΩ
  exact ⟨hopen, ψ, hψ_smooth.continuousOn,
    isPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt hopen (hψ_smooth.of_le (by simp))
      hψ_strict, hψ_exh⟩

/-- The empty set admits a smooth strictly plurisubharmonic exhaustion. -/
theorem hasSmoothStrictlyPshExhaustion_empty : HasSmoothStrictlyPshExhaustion (∅ : Set V) :=
  ⟨isOpen_empty, fun _ ↦ 0, contDiffOn_empty, fun _ hz ↦ False.elim hz, fun _ ↦ by simp⟩
end Pseudoconvex

section PseudoconvexEquiv
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma sublevel_image_continuousLinearEquiv (e : V ≃L[ℂ] W) (Ω : Set V) (ψ : V → ℝ)
    (c : ℝ) : {w ∈ e '' Ω | ψ (e.symm w) ≤ c} = e '' {z ∈ Ω | ψ z ≤ c} := by
  ext w; constructor
  · rintro ⟨⟨z, hzΩ, rfl⟩, hle⟩; exact ⟨z, ⟨hzΩ, by simpa using hle⟩, rfl⟩
  · rintro ⟨z, ⟨hzΩ, hle⟩, rfl⟩; exact ⟨⟨z, hzΩ, rfl⟩, by simpa using hle⟩

private lemma IsPseudoconvex.image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V}
    (hΩ : IsPseudoconvex Ω) : IsPseudoconvex (e '' Ω) := by
  obtain ⟨hopen, ψ, hcont, hpsh, hexh⟩ := hΩ
  refine ⟨e.toHomeomorph.isOpenMap Ω hopen, ψ ∘ e.symm,
    hcont.comp e.symm.continuous.continuousOn fun _ ⟨_, hz, h⟩ ↦ h ▸ by simpa using hz,
    by rw [← preimage_symm_eq_image e Ω]; exact hpsh.comp_continuousLinearMap (e.symm : W →L[ℂ] V),
    fun c ↦ ?_⟩
  change IsCompact {w ∈ e '' Ω | ψ (e.symm w) ≤ c}
  rw [sublevel_image_continuousLinearEquiv]; exact (hexh c).image e.continuous

/-- Invariance of `Complex.IsPseudoconvex` under a continuous `ℂ`-linear equivalence. -/
theorem isPseudoconvex_image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V} :
    IsPseudoconvex (e '' Ω) ↔ IsPseudoconvex Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩

private lemma HasSmoothStrictlyPshExhaustion.image_continuousLinearEquiv (e : V ≃L[ℂ] W)
    {Ω : Set V} (hΩ : HasSmoothStrictlyPshExhaustion Ω) :
    HasSmoothStrictlyPshExhaustion (e '' Ω) := by
  obtain ⟨hopen, ψ, hsmooth, hstrict, hexh⟩ := hΩ
  refine ⟨e.toHomeomorph.isOpenMap Ω hopen, ψ ∘ e.symm,
    hsmooth.comp ((e.symm.contDiff (n := ∞)).restrict_scalars ℝ).contDiffOn
      (fun _ ⟨_, hz, h⟩ ↦ h ▸ by simpa using hz),
    fun _ ⟨z, hzΩ, h⟩ ↦ ?_, fun c ↦ ?_⟩
  · subst h
    have hψ2 : ContDiffAt ℝ 2 ψ (e.symm (e z)) := by
      simpa using (hsmooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt (hopen.mem_nhds hzΩ)
    have hst : TauCeti.IsStrictlyPlurisubharmonicAt ψ (e.symm (e z)) := by simpa using hstrict z hzΩ
    exact hst.comp hψ2 (e.symm.contDiff (n := 2)).contDiffAt
      (by rw [e.symm.fderiv]; exact e.symm.injective)
  · change IsCompact {w ∈ e '' Ω | ψ (e.symm w) ≤ c}
    rw [sublevel_image_continuousLinearEquiv]; exact (hexh c).image e.continuous

/-- Invariance of `Complex.HasSmoothStrictlyPshExhaustion` under a continuous `ℂ`-linear
equivalence. -/
theorem hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V} :
    HasSmoothStrictlyPshExhaustion (e '' Ω) ↔ HasSmoothStrictlyPshExhaustion Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩
end PseudoconvexEquiv

/-! ### Domains of Holomorphy and the Cartan–Thullen Implication -/

section DomainOfHolomorphy
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A subset `Ω ⊆ V` is a **domain of holomorphy** (Hörmander's definition) if it is open and for
every pair of open sets `U₁, U₂ ⊆ V` with `U₁` nonempty, `U₁ ⊆ Ω ∩ U₂`, `U₂` connected, and
`¬ U₂ ⊆ Ω`, there exists a holomorphic function `f : V → ℂ` on `Ω` admitting no holomorphic
function `g : V → ℂ` on `U₂` agreeing with `f` on `U₁`. -/
def IsDomainOfHolomorphy (Ω : Set V) : Prop :=
  IsOpen Ω ∧ ∀ U₁ U₂ : Set V, IsOpen U₁ → IsOpen U₂ → U₁.Nonempty → U₁ ⊆ Ω ∩ U₂ →
    IsConnected U₂ → ¬ U₂ ⊆ Ω →
    ∃ f : V → ℂ, DifferentiableOn ℂ f Ω ∧ ∀ g : V → ℂ, DifferentiableOn ℂ g U₂ → ¬ EqOn f g U₁

/-- Explicit unfolding of `Complex.IsDomainOfHolomorphy`. -/
theorem isDomainOfHolomorphy_def (Ω : Set V) : IsDomainOfHolomorphy Ω = (IsOpen Ω ∧
    ∀ U₁ U₂ : Set V, IsOpen U₁ → IsOpen U₂ → U₁.Nonempty → U₁ ⊆ Ω ∩ U₂ → IsConnected U₂ →
      ¬ U₂ ⊆ Ω → ∃ f : V → ℂ, DifferentiableOn ℂ f Ω ∧
        ∀ g : V → ℂ, DifferentiableOn ℂ g U₂ → ¬ EqOn f g U₁) := rfl

/-- Characterization of `Complex.IsDomainOfHolomorphy` via non-extendability across every
protruding connected open set. -/
@[simp, grind =] theorem isDomainOfHolomorphy_iff {Ω : Set V} : IsDomainOfHolomorphy Ω ↔
    IsOpen Ω ∧ ∀ U₁ U₂ : Set V, IsOpen U₁ → IsOpen U₂ → U₁.Nonempty → U₁ ⊆ Ω ∩ U₂ →
      IsConnected U₂ → ¬ U₂ ⊆ Ω → ∃ f : V → ℂ, DifferentiableOn ℂ f Ω ∧
        ∀ g : V → ℂ, DifferentiableOn ℂ g U₂ → ¬ EqOn f g U₁ := Iff.rfl

/-- Every domain of holomorphy is open. -/
theorem IsDomainOfHolomorphy.isOpen {Ω : Set V} (hΩ : IsDomainOfHolomorphy Ω) : IsOpen Ω := hΩ.1

/-- The empty set is vacuously a domain of holomorphy. -/
theorem isDomainOfHolomorphy_empty : IsDomainOfHolomorphy (∅ : Set V) :=
  ⟨isOpen_empty, fun _ _ _ _ ⟨_, hz⟩ hsub _ _ ↦ False.elim (hsub hz).1⟩

/-- The full ambient space `Set.univ` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_univ : IsDomainOfHolomorphy (univ : Set V) :=
  ⟨isOpen_univ, fun _ U₂ _ _ _ _ _ hnot ↦ False.elim (hnot (subset_univ U₂))⟩
end DomainOfHolomorphy

section DomainOfHolomorphyEquiv
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma IsDomainOfHolomorphy.image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V}
    (hΩ : IsDomainOfHolomorphy Ω) : IsDomainOfHolomorphy (e '' Ω) := by
  refine ⟨e.toHomeomorph.isOpenMap Ω hΩ.1, fun U₁ U₂ hU₁ hU₂ hne hsub hconn hnot ↦ ?_⟩
  obtain ⟨f, hf, hnoext⟩ := hΩ.2 (e.symm '' U₁) (e.symm '' U₂)
    (e.symm.toHomeomorph.isOpenMap U₁ hU₁) (e.symm.toHomeomorph.isOpenMap U₂ hU₂)
    (hne.image e.symm)
    (by rintro _ ⟨w, hw, rfl⟩; obtain ⟨⟨_, hxΩ, hx⟩, hw₂⟩ := hsub hw
        exact ⟨by simpa [← hx] using hxΩ, ⟨w, hw₂, rfl⟩⟩)
    (hconn.image e.symm e.symm.continuous.continuousOn)
    (fun h ↦ hnot fun w hw ↦ ⟨e.symm w, h ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩)
  refine ⟨f ∘ e.symm,
    hf.comp e.symm.differentiable.differentiableOn fun _ ⟨_, hx, h⟩ ↦ h ▸ by simpa using hx,
    fun g hg heq ↦ hnoext (g ∘ e)
      (hg.comp e.differentiable.differentiableOn fun _ ⟨_, hw, h⟩ ↦ h ▸ by simpa using hw)
      fun _ ⟨w, hw, h⟩ ↦ h ▸ by simpa only [Function.comp_apply, e.apply_symm_apply] using heq hw⟩

/-- Invariance of `Complex.IsDomainOfHolomorphy` under a continuous `ℂ`-linear equivalence. -/
theorem isDomainOfHolomorphy_image_continuousLinearEquiv (e : V ≃L[ℂ] W) {Ω : Set V} :
    IsDomainOfHolomorphy (e '' Ω) ↔ IsDomainOfHolomorphy Ω :=
  ⟨fun h ↦ by simpa [image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩
end DomainOfHolomorphyEquiv

section CartanThullenImplication

private lemma isHolomorphicallyConvex_of_isDomainOfHolomorphy_fin {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsDomainOfHolomorphy Ω) : IsHolomorphicallyConvex Ω := by
  by_cases huniv : Ω = univ
  · subst huniv; exact isHolomorphicallyConvex_univ
  · rw [isHolomorphicallyConvex_iff_exists_pos_le_infDist hΩ.isOpen huniv]
    have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr huniv
    intro K hKΩ hKc hKne
    obtain ⟨w₀, hw₀K, hw₀_min⟩ := hKc.exists_isMinOn hKne (continuous_infDist_pt Ωᶜ).continuousOn
    have hδ₀_pos : 0 < infDist w₀ Ωᶜ :=
      (hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp (not_not.mpr (hKΩ hw₀K))
    let δ : ℝ := infDist w₀ Ωᶜ / 2
    have hδ_pos : 0 < δ := half_pos hδ₀_pos
    have hΔ : ∀ w ∈ K, (univ.pi fun j ↦ closedBall (w j) δ) ⊆ Ω := fun w hw u hu ↦ by
      have hdist : dist u w ≤ δ :=
        (dist_pi_le_iff hδ_pos.le).mpr fun j ↦ mem_closedBall.mp (hu j trivial)
      by_contra huΩ
      have hle : infDist w Ωᶜ ≤ dist u w := by
        rw [dist_comm]; exact infDist_le_dist_of_mem (mem_compl huΩ)
      have hw₀_le : infDist w₀ Ωᶜ ≤ infDist w Ωᶜ := hw₀_min hw
      linarith [show δ = infDist w₀ Ωᶜ / 2 from rfl]
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨p, hp_compl, hzp⟩ := (infDist_lt_iff hcompl_ne).mp hlt
    obtain ⟨ε₀, hε₀_pos, hball_Ω⟩ :=
      Metric.isOpen_iff.mp hΩ.isOpen z (mem_holomorphicHull_iff.mp hz).1
    let ε : ℝ := min ε₀ δ; have hε_pos : 0 < ε := lt_min hε₀_pos hδ_pos
    have hU₁_sub : ball z ε ⊆ Ω ∩ ball z δ := fun u hu ↦
      ⟨hball_Ω (ball_subset_ball (min_le_left _ _) hu), ball_subset_ball (min_le_right _ _) hu⟩
    obtain ⟨f, hf, hnoext⟩ := hΩ.2 (ball z ε) (ball z δ) isOpen_ball isOpen_ball
      ⟨z, mem_ball_self hε_pos⟩ hU₁_sub ((convex_ball z δ).isConnected ⟨z, mem_ball_self hδ_pos⟩)
      (fun h ↦ hp_compl (h (by simpa [dist_comm] using hzp)))
    obtain ⟨_, _, _, hg_an, hg_diff, hgerm⟩ :=
      cartan_thullen_simultaneous_taylor hΩ.isOpen hKc (R := fun _ ↦ δ) (fun _ ↦ hδ_pos) hΔ hz hf
    rw [← ball_pi z hδ_pos] at hg_an hg_diff
    exact hnoext _ hg_diff
      ((hg_an.mono (ball_subset_ball (min_le_right _ _))).eqOn_of_preconnected_of_eventuallyEq
        ((hf.mono (hU₁_sub.trans inter_subset_left)).analyticOnNhd_of_finiteDimensional isOpen_ball)
        (convex_ball z ε).isPreconnected (mem_ball_self hε_pos) hgerm).symm

/-- **standard Lean axioms Cartan–Thullen implication**: on `ι → ℂ` (`ι` finite), every domain
of holomorphy is
holomorphically convex. -/
theorem IsDomainOfHolomorphy.isHolomorphicallyConvex {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)}
    (hΩ : IsDomainOfHolomorphy Ω) : IsHolomorphicallyConvex Ω := by
  let e : (ι → ℂ) ≃L[ℂ] (Fin (Fintype.card ι) → ℂ) :=
    ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) (Fintype.equivFin ι)
  rw [← isHolomorphicallyConvex_image_continuousLinearEquiv e]
  exact isHolomorphicallyConvex_of_isDomainOfHolomorphy_fin
    ((isDomainOfHolomorphy_image_continuousLinearEquiv e).mpr hΩ)

end CartanThullenImplication

/-! ### Euclidean Balls, Exhaustion Criterion, and Base Cases (under standard Lean axioms) -/

section EuclideanBallAndBaseCases

private lemma norm_sq_le_sum_norm_sq {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ‖z‖ ^ 2 ≤ ∑ j : ι, ‖z j‖ ^ 2 := by
  have hsum : 0 ≤ ∑ j : ι, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖z‖ ≤ Real.sqrt (∑ j : ι, ‖z j‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖z i‖) (Finset.mem_univ j)))
  exact (sq_le_sq' (by linarith [norm_nonneg z]) hle).trans_eq (Real.sq_sqrt hsum)

private lemma neg_log_one_sub_sq_le_iff {t c : ℝ} (ht0 : 0 ≤ t) :
    (t < 1 ∧ -Real.log (1 - t ^ 2) ≤ c) ↔ t ^ 2 ≤ 1 - Real.exp (-c) := by
  constructor
  · rintro ⟨ht1, hle⟩
    have := (Real.exp_le_exp.mpr (by linarith : -c ≤ Real.log (1 - t ^ 2))).trans_eq
      (Real.exp_log (by nlinarith))
    linarith
  · intro hle
    have : -c ≤ Real.log (1 - t ^ 2) := by
      rw [← Real.log_exp (-c)]; exact Real.log_le_log (Real.exp_pos (-c)) (by linarith)
    exact ⟨by nlinarith [Real.exp_pos (-c)], by linarith⟩

/-- The open **Euclidean ball** `{z | ∑ j, ‖z j - c j‖ ^ 2 < R ^ 2}` in `ι → ℂ`. -/
def euclideanBall {ι : Type*} [Fintype ι] (c : ι → ℂ) (R : ℝ) : Set (ι → ℂ) :=
  {z | ∑ j : ι, ‖z j - c j‖ ^ 2 < R ^ 2}

/-- Explicit unfolding of `Complex.euclideanBall`. -/
theorem euclideanBall_def {ι : Type*} [Fintype ι] (c : ι → ℂ) (R : ℝ) :
    euclideanBall c R = {z | ∑ j : ι, ‖z j - c j‖ ^ 2 < R ^ 2} := rfl

/-- Membership characterization for `Complex.euclideanBall`. -/
@[simp, grind =] theorem mem_euclideanBall_iff {ι : Type*} [Fintype ι] {c : ι → ℂ} {R : ℝ}
    {z : ι → ℂ} : z ∈ euclideanBall c R ↔ ∑ j : ι, ‖z j - c j‖ ^ 2 < R ^ 2 := Iff.rfl

private lemma euclideanBall_eq_image_ball {ι : Type*} [Fintype ι] (c : ι → ℂ) (R : ℝ) :
    euclideanBall c R =
      (EuclideanSpace.equiv ι ℂ) '' ball ((EuclideanSpace.equiv ι ℂ).symm c) |R| := by
  let e := EuclideanSpace.equiv ι ℂ
  ext z; simp only [mem_euclideanBall_iff, mem_image, mem_ball, dist_eq_norm]; constructor
  · intro hz; refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    have : ‖e.symm z - e.symm c‖ ^ 2 < |R| ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq, sq_abs, e] using hz
    nlinarith [norm_nonneg (e.symm z - e.symm c), abs_nonneg R]
  · rintro ⟨x, hx, rfl⟩
    simpa [EuclideanSpace.norm_sq_eq, sq_abs, e] using
      sq_lt_sq' (by linarith [norm_nonneg (x - e.symm c), abs_nonneg R]) hx

/-- Every Euclidean ball `euclideanBall c R` is open in `ι → ℂ`. -/
theorem isOpen_euclideanBall {ι : Type*} [Fintype ι] (c : ι → ℂ) (R : ℝ) :
    IsOpen (euclideanBall c R) :=
  euclideanBall_eq_image_ball c R ▸ (EuclideanSpace.equiv ι ℂ).toHomeomorph.isOpenMap _ isOpen_ball

/-- Every Euclidean ball `euclideanBall c R` is `ℝ`-convex. -/
theorem convex_euclideanBall {ι : Type*} [Fintype ι] (c : ι → ℂ) (R : ℝ) :
    Convex ℝ (euclideanBall c R) :=
  euclideanBall_eq_image_ball c R ▸
    (convex_ball _ _).linear_image ((EuclideanSpace.equiv ι ℂ).toLinearMap.restrictScalars ℝ)

/-- Every Euclidean ball `euclideanBall c R` of positive radius `0 < R` is connected. -/
theorem isConnected_euclideanBall {ι : Type*} [Fintype ι] (c : ι → ℂ) {R : ℝ} (hR : 0 < R) :
    IsConnected (euclideanBall c R) :=
  (convex_euclideanBall c R).isConnected ⟨c, by simp [euclideanBall_def, pow_pos hR 2]⟩

/-- Every Euclidean ball `euclideanBall c R` is bounded in `ι → ℂ`. -/
theorem isBounded_euclideanBall {ι : Type*} [Fintype ι] (c : ι → ℂ) (R : ℝ) :
    IsBounded (euclideanBall c R) :=
  (isBounded_closedBall (x := c) (r := |R|)).subset fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖z - c‖ ^ 2 < |R| ^ 2 :=
      (norm_sq_le_sum_norm_sq (z - c)).trans_lt (by simpa [sq_abs] using hz)
    nlinarith [norm_nonneg (z - c), abs_nonneg R]

private lemma hasSmoothStrictlyPshExhaustion_univ_pi {ι : Type*} [Fintype ι] :
    HasSmoothStrictlyPshExhaustion (univ : Set (ι → ℂ)) := by
  refine ⟨isOpen_univ, bargmannFockWeight 1, (contDiff_bargmannFockWeight 1).contDiffOn,
    fun z _ ↦ TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ by
      rw [re_leviForm_bargmannFockWeight_self, one_mul]
      exact (pow_pos (norm_pos_iff.mpr hv) 2).trans_le (norm_sq_le_sum_norm_sq v),
    fun c ↦ ?_⟩
  rw [show {z : ι → ℂ | z ∈ univ ∧ bargmannFockWeight 1 z ≤ c} =
      bargmannFockWeight 1 ⁻¹' Iic c by ext z; simp]
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_Iic.preimage (contDiff_bargmannFockWeight (n := 0) 1).continuous)
    ((isBounded_closedBall (x := (0 : ι → ℂ)) (r := max 1 c)).subset fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 ≤ c :=
        (norm_sq_le_sum_norm_sq z).trans (by simpa [bargmannFockWeight_def] using hz)
      by_cases h1 : ‖z‖ ≤ 1
      · exact h1.trans (le_max_left 1 c)
      · exact (by nlinarith : ‖z‖ ≤ c).trans (le_max_right 1 c))

/-- `Set.univ` in any finite-dimensional complex normed space (including `ι → ℂ`, `ℂ`, and
`EuclideanSpace ℂ (Fin n)`) admits a smooth strictly plurisubharmonic exhaustion. -/
theorem hasSmoothStrictlyPshExhaustion_univ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : HasSmoothStrictlyPshExhaustion (univ : Set V) := by
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFunL
  rw [← hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv e,
    image_univ_of_surjective e.surjective]
  exact hasSmoothStrictlyPshExhaustion_univ_pi

/-- `Set.univ` in any finite-dimensional complex normed space (including `ι → ℂ`, `ℂ`, and
`EuclideanSpace ℂ (Fin n)`) is pseudoconvex. -/
theorem isPseudoconvex_univ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : IsPseudoconvex (univ : Set V) :=
  hasSmoothStrictlyPshExhaustion_univ.isPseudoconvex

private lemma isClosed_sublevel_of_closure_subset {V : Type*} [TopologicalSpace V] {Ω : Set V}
    (hΩ : IsOpen Ω) {ψ : V → ℝ} (hψ : ContinuousOn ψ Ω) {c : ℝ}
    (hcl : closure {z ∈ Ω | ψ z ≤ c} ⊆ Ω) : IsClosed {z ∈ Ω | ψ z ≤ c} :=
  closure_subset_iff_isClosed.mp fun z hz_cl ↦ by
    have hne : (𝓝[{z ∈ Ω | ψ z ≤ c}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact ⟨hcl hz_cl, le_of_tendsto
      ((hψ.continuousAt (hΩ.mem_nhds (hcl hz_cl))).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ {z ∈ Ω | ψ z ≤ c}) ↦ hw.2)⟩

/-- **Boundary-distance exhaustion criterion on `ι → ℂ`**: if `Ω ⊆ ι → ℂ` is a proper open set
(`Ω ≠ univ`) such that `z ↦ -Real.log (Metric.infDist z Ωᶜ)` is plurisubharmonic on `Ω`, then `Ω`
is pseudoconvex (via `-Real.log (Metric.infDist z Ωᶜ) + bargmannFockWeight 1 z`). -/
theorem isPseudoconvex_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist {ι : Type*} [Fintype ι]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hne : Ω ≠ univ)
    (hpsh : IsPlurisubharmonicOn (fun z ↦ ((-Real.log (infDist z Ωᶜ) : ℝ) : EReal)) Ω) :
    IsPseudoconvex Ω := by
  obtain ⟨p, hp⟩ := nonempty_compl.mpr hne
  have hinf_pos : ∀ z ∈ Ω, 0 < infDist z Ωᶜ := fun z hz ↦
    (hΩ.isClosed_compl.notMem_iff_infDist_pos ⟨p, hp⟩).mp (not_not.mpr hz)
  let ψ : (ι → ℂ) → ℝ := fun z ↦ -Real.log (infDist z Ωᶜ) + bargmannFockWeight 1 z
  have hcont_ψ : ContinuousOn ψ Ω :=
    ((continuous_infDist_pt Ωᶜ).continuousOn.log fun z hz ↦ (hinf_pos z hz).ne').neg.add
      (contDiff_bargmannFockWeight (n := 0) 1).continuous.continuousOn
  have hpsh_bf : IsPlurisubharmonicOn (fun z ↦ (bargmannFockWeight (ι := ι) 1 z : EReal)) Ω :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hΩ
      (contDiff_bargmannFockWeight (n := 2) 1).contDiffOn).2 fun _ _ _ ↦ by
      rw [re_leviForm_bargmannFockWeight_self, one_mul]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨hΩ, ψ, hcont_ψ, (hpsh.add hpsh_bf).congr fun _ _ ↦ (EReal.coe_add _ _).symm, fun c ↦ ?_⟩
  let S : Set (ι → ℂ) := {z ∈ Ω | ψ z ≤ c}
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_sublevel_of_closure_subset hΩ hcont_ψ fun z hz_cl ↦ by
      have hne_nhds : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
      have hinf_ge : Real.exp (-c) ≤ infDist z Ωᶜ :=
        ge_of_tendsto ((continuous_infDist_pt Ωᶜ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun w (hw : w ∈ S) ↦ by
            have := bargmannFockWeight_nonneg zero_le_one w
            exact (Real.exp_le_exp.mpr (by linarith [hw.2])).trans_eq
              (Real.exp_log (hinf_pos w hw.1)))
      by_contra hnot; linarith [infDist_zero_of_mem (mem_compl hnot), Real.exp_pos (-c)])
    ((isBounded_closedBall (x := (0 : ι → ℂ)) (r := max 2 (c + ‖p‖))).subset fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      have hinf_le : infDist z Ωᶜ ≤ ‖z‖ + ‖p‖ :=
        (infDist_le_dist_of_mem hp).trans (by rw [dist_eq_norm]; exact norm_sub_le z p)
      have hlog_le : Real.log (infDist z Ωᶜ) ≤ ‖z‖ + ‖p‖ :=
        (Real.log_le_log (hinf_pos z hz.1) hinf_le).trans
          ((Real.log_le_sub_one_of_pos ((hinf_pos z hz.1).trans_le hinf_le)).trans (by linarith))
      have hsq_le : ‖z‖ ^ 2 ≤ bargmannFockWeight 1 z := by
        simpa [bargmannFockWeight_def] using norm_sq_le_sum_norm_sq z
      by_cases h2 : ‖z‖ ≤ 2
      · exact h2.trans (le_max_left _ _)
      · exact (by nlinarith [hz.2] : ‖z‖ ≤ c + ‖p‖).trans (le_max_right _ _))

private lemma isPlurisubharmonicOn_neg_log_infDist_complex {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hne : Ω ≠ univ) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ ((-Real.log (infDist z Ωᶜ) : ℝ) : EReal)) Ω := by
  have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr hne
  have hinf_pos : ∀ z ∈ Ω, 0 < infDist z Ωᶜ := fun z hz ↦
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp (not_not.mpr hz)
  have hcont : ContinuousOn (fun z : ℂ ↦ -Real.log (infDist z Ωᶜ)) Ω :=
    ((continuous_infDist_pt Ωᶜ).continuousOn.log fun z hz ↦ (hinf_pos z hz).ne').neg
  refine (isPlurisubharmonicOn_coe_iff hcont).2 fun z hz v hD ↦ ?_
  obtain ⟨p, hp, hdist_eq⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hcompl_ne z
  have hsub_ne : ∀ w ∈ Ω, w - p ≠ 0 := fun w hw h0 ↦ hp (sub_eq_zero.mp h0 ▸ hw)
  have hu_cont : ContinuousOn (fun w : ℂ ↦ -Real.log ‖w - p‖) Ω :=
    ((continuous_id.sub continuous_const).norm.continuousOn.log
      fun w hw ↦ norm_ne_zero_iff.mpr (hsub_ne w hw)).neg
  have hu_psh : IsPlurisubharmonicOn (fun w : ℂ ↦ ((-Real.log ‖w - p‖ : ℝ) : EReal)) Ω :=
    (isPlurisubharmonicOn_log_ofReal_norm hΩ
      ((differentiable_id.sub_const p).differentiableOn.inv hsub_ne)).congr fun w hw ↦ by
      simp only [Pi.inv_apply, id_eq, norm_inv]
      rw [ENNReal.log_ofReal_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hsub_ne w hw))), Real.log_inv]
  have hci (φ : ℂ → ℝ) (hφ : ContinuousOn φ Ω) :
      CircleIntegrable (fun ζ : ℂ ↦ φ (z + ζ • v)) 0 1 :=
    (hφ.comp (by fun_prop) fun ζ hζ ↦
      hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩).circleIntegrable'
  calc -Real.log (infDist z Ωᶜ) = -Real.log ‖z - p‖ := by rw [hdist_eq, dist_eq_norm]
    _ ≤ Real.circleAverage (fun ζ : ℂ ↦ -Real.log ‖z + ζ • v - p‖) 0 1 :=
        hu_psh.le_circleAverage hu_cont hz hD
    _ ≤ Real.circleAverage (fun ζ : ℂ ↦ -Real.log (infDist (z + ζ • v) Ωᶜ)) 0 1 :=
        Real.circleAverage_mono (hci _ hu_cont) (hci _ hcont) fun ζ hζ ↦
          neg_le_neg (Real.log_le_log
            (hinf_pos _ (hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩))
            (by simpa [dist_eq_norm] using infDist_le_dist_of_mem hp))

/-- **Under standard Lean axioms, dimension-one base case**: every open subset of `ℂ` is
pseudoconvex. -/
theorem isPseudoconvex_of_isOpen_complex {Ω : Set ℂ} (hΩ : IsOpen Ω) : IsPseudoconvex Ω := by
  by_cases huniv : Ω = univ
  · subst huniv; exact isPseudoconvex_univ
  · let e : ℂ ≃L[ℂ] (Fin 1 → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    have hiso : Isometry e := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; simp [e, Pi.norm_def]
    have hne' : e '' Ω ≠ univ := fun h ↦ huniv <| by
      ext z; simp only [mem_univ, iff_true]
      obtain ⟨w, hw, hwe⟩ := (h ▸ mem_univ (e z) : e z ∈ e '' Ω); exact e.injective hwe ▸ hw
    have hpull : IsPlurisubharmonicOn
        (fun w : Fin 1 → ℂ ↦ ((-Real.log (infDist (e.symm w) Ωᶜ) : ℝ) : EReal)) (e '' Ω) := by
      rw [← preimage_symm_eq_image e Ω]
      exact (isPlurisubharmonicOn_neg_log_infDist_complex hΩ huniv).comp_continuousLinearMap
        (e.symm : (Fin 1 → ℂ) →L[ℂ] ℂ)
    rw [← isPseudoconvex_image_continuousLinearEquiv e]
    exact isPseudoconvex_of_isOpen_of_isPlurisubharmonicOn_neg_log_infDist
      (e.toHomeomorph.isOpenMap Ω hΩ) hne' (hpull.congr fun w _ ↦ by
        have hcompl : (e '' Ω)ᶜ = e '' Ωᶜ := (e.toEquiv.image_compl Ω).symm
        dsimp only; rw [hcompl, ← e.apply_symm_apply w, infDist_image hiso, e.symm_apply_apply])

/-- **Under standard Lean axioms, dimension-one base case**: every open subset of `Fin 1 → ℂ` is
pseudoconvex. -/
theorem isPseudoconvex_of_isOpen_fin_one {Ω : Set (Fin 1 → ℂ)} (hΩ : IsOpen Ω) :
    IsPseudoconvex Ω := by
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  rw [← isPseudoconvex_image_continuousLinearEquiv e]
  exact isPseudoconvex_of_isOpen_complex (e.toHomeomorph.isOpenMap Ω hΩ)

private lemma isDomainOfHolomorphy_of_exists_sep {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {Ω : Set V} (hΩ : IsOpen Ω)
    (hsep : ∀ p ∉ Ω, ∃ ℓ : StrongDual ℂ V, ∀ z ∈ Ω, ℓ z - ℓ p ≠ 0) :
    IsDomainOfHolomorphy Ω := by
  refine ⟨hΩ, fun U₁ U₂ hU₁ hU₂ ⟨z₀, hz₀⟩ hsub hconn hnot ↦ ?_⟩
  obtain ⟨p, hpU₂, hpΩ⟩ := not_subset.mp hnot
  obtain ⟨ℓ, hℓ_ne⟩ := hsep p hpΩ
  refine ⟨fun z ↦ (ℓ z - ℓ p)⁻¹,
    (ℓ.differentiable.sub_const (ℓ p)).differentiableOn.inv hℓ_ne, fun g hg heq ↦ ?_⟩
  let h : V → ℂ := fun z ↦ (ℓ z - ℓ p) * g z - 1
  have hh_an : AnalyticOnNhd ℂ h U₂ :=
    (((ℓ.differentiable.sub_const (ℓ p)).differentiableOn.mul hg).sub
      (differentiableOn_const 1)).analyticOnNhd_of_finiteDimensional hU₂
  have hh_ev : h =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU₁.mem_nhds hz₀] with z hz
    simp only [h, Pi.zero_apply, ← heq hz, mul_inv_cancel₀ (hℓ_ne z (hsub hz).1), sub_self]
  have hp0 := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconn.isPreconnected (hsub hz₀).2 hh_ev hpU₂
  simp [h] at hp0

/-- **Under standard Lean axioms, dimension-one base case**: every open subset of `ℂ` is a domain
of holomorphy. -/
theorem isDomainOfHolomorphy_of_isOpen_complex {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsDomainOfHolomorphy Ω :=
  isDomainOfHolomorphy_of_exists_sep hΩ fun p hp ↦
    ⟨ContinuousLinearMap.id ℂ ℂ, fun z hz h0 ↦ hp ((show z = p from sub_eq_zero.mp h0) ▸ hz)⟩

/-- **Under standard Lean axioms, dimension-one base case**: every open subset of `Fin 1 → ℂ` is a
domain of
holomorphy. -/
theorem isDomainOfHolomorphy_of_isOpen_fin_one {Ω : Set (Fin 1 → ℂ)} (hΩ : IsOpen Ω) :
    IsDomainOfHolomorphy Ω := by
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  rw [← isDomainOfHolomorphy_image_continuousLinearEquiv e]
  exact isDomainOfHolomorphy_of_isOpen_complex (e.toHomeomorph.isOpenMap Ω hΩ)

/-- **Under standard Lean axioms, convex base case**: every geometrically `ℝ`-convex open subset
of a
finite-dimensional complex normed space `V` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_of_isOpen_of_convex {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {Ω : Set V} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) :
    IsDomainOfHolomorphy Ω :=
  isDomainOfHolomorphy_of_exists_sep hΩ fun p hpΩ ↦ by
    obtain ⟨φ, hφ_lt⟩ := geometric_hahn_banach_open_point hconv hΩ hpΩ
    refine ⟨φ.extendRCLike, fun z hz h0 ↦ ?_⟩
    have h1 := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) φ z
    have h2 := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) φ p
    simp only [RCLike.re_to_complex] at h1 h2
    exact (hφ_lt z hz).ne (h1.symm.trans ((congrArg Complex.re (sub_eq_zero.mp h0)).trans h2))

private lemma hasSmoothStrictlyPshExhaustion_ball_innerProduct {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (c : E) {R : ℝ} (hR : 0 < R) :
    HasSmoothStrictlyPshExhaustion (ball c R) := by
  let g : E → E := fun z ↦ (R : ℂ)⁻¹ • (z - c)
  let L : E →L[ℂ] E := (R : ℂ)⁻¹ • ContinuousLinearMap.id ℂ E
  have hg_lt_iff (z : E) : ‖g z‖ < 1 ↔ z ∈ ball c R := by
    dsimp only [g]
    rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hR.le, ← div_eq_inv_mul,
      div_lt_one hR, mem_ball, dist_eq_norm]
  have hg_cd_C : ContDiff ℂ ∞ g := (contDiff_id.sub contDiff_const).const_smul (R : ℂ)⁻¹
  have hg_cd_R : ContDiff ℝ ∞ g := hg_cd_C.restrict_scalars ℝ
  have hg_fderiv (z : E) : HasFDerivAt g L z :=
    ((hasFDerivAt_id z).sub_const c).const_smul (R : ℂ)⁻¹
  let ψ : E → ℝ := fun z ↦ -Real.log (1 - ‖g z‖ ^ 2)
  refine ⟨isOpen_ball, ψ, fun z hz ↦ ?_,
    fun z hz ↦ TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ ?_, fun c₀ ↦ ?_⟩
  · have hpos : 0 < 1 - ‖g z‖ ^ 2 := by nlinarith [(hg_lt_iff z).mpr hz, norm_nonneg (g z)]
    exact ((contDiffAt_const.sub (hg_cd_R.contDiffAt.norm_sq ℂ)).log hpos.ne').neg.contDiffWithinAt
  · have hLv : L v ≠ 0 := by
      simp only [L, smul_apply, ContinuousLinearMap.id_apply]
      exact smul_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr hR.ne')) hv
    have hpos : 0 < ‖fderiv ℂ g z v‖ ^ 2 := by
      rw [(hg_fderiv z).fderiv]; exact pow_pos (norm_pos_iff.mpr hLv) 2
    exact hpos.trans_le (TauCeti.norm_fderiv_apply_sq_le_re_leviForm_neg_log_one_sub_norm_sq
      (hg_cd_C.of_le (by simp)).contDiffAt ((hg_lt_iff z).mpr hz) v)
  · rw [show {z ∈ ball c R | ψ z ≤ c₀} = {z : E | ‖g z‖ ^ 2 ≤ 1 - Real.exp (-c₀)} by
      ext z; simp only [mem_ofPred_eq, ψ, ← hg_lt_iff z, neg_log_one_sub_sq_le_iff (norm_nonneg _)]]
    exact Metric.isCompact_of_isClosed_isBounded
      (isClosed_Iic.preimage (hg_cd_R.continuous.norm.pow 2))
      (isBounded_ball.subset fun z hz ↦ (hg_lt_iff z).mp
        ((neg_log_one_sub_sq_le_iff (norm_nonneg (g z))).mpr hz).1)

/-- Every open ball `Metric.ball c R` (`0 < R`) in `EuclideanSpace ℂ (Fin n)` admits a smooth
strictly plurisubharmonic exhaustion. -/
theorem hasSmoothStrictlyPshExhaustion_ball_euclideanSpace {n : ℕ}
    (c : EuclideanSpace ℂ (Fin n)) {R : ℝ} (hR : 0 < R) :
    HasSmoothStrictlyPshExhaustion (ball c R) :=
  hasSmoothStrictlyPshExhaustion_ball_innerProduct c hR

/-- Every open ball `Metric.ball c R` (`0 < R`) in `EuclideanSpace ℂ (Fin n)` is pseudoconvex. -/
theorem isPseudoconvex_ball_euclideanSpace {n : ℕ} (c : EuclideanSpace ℂ (Fin n)) {R : ℝ}
    (hR : 0 < R) : IsPseudoconvex (ball c R) :=
  (hasSmoothStrictlyPshExhaustion_ball_euclideanSpace c hR).isPseudoconvex

/-- Every open ball `Metric.ball c R` in `EuclideanSpace ℂ (Fin n)` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_ball_euclideanSpace {n : ℕ} (c : EuclideanSpace ℂ (Fin n)) (R : ℝ) :
    IsDomainOfHolomorphy (ball c R) :=
  isDomainOfHolomorphy_of_isOpen_of_convex isOpen_ball (convex_ball c R)

/-- Every open Euclidean ball `euclideanBall c R` (`0 < R`) in `ι → ℂ` admits a smooth strictly
plurisubharmonic exhaustion. -/
theorem hasSmoothStrictlyPshExhaustion_euclideanBall {ι : Type*} [Fintype ι] (c : ι → ℂ) {R : ℝ}
    (hR : 0 < R) : HasSmoothStrictlyPshExhaustion (euclideanBall c R) := by
  rw [euclideanBall_eq_image_ball, abs_of_pos hR,
    hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv]
  exact hasSmoothStrictlyPshExhaustion_ball_innerProduct ((EuclideanSpace.equiv ι ℂ).symm c) hR

/-- Every open Euclidean ball `euclideanBall c R` (`0 < R`) in `ι → ℂ` is pseudoconvex. -/
theorem isPseudoconvex_euclideanBall {ι : Type*} [Fintype ι] (c : ι → ℂ) {R : ℝ} (hR : 0 < R) :
    IsPseudoconvex (euclideanBall c R) :=
  (hasSmoothStrictlyPshExhaustion_euclideanBall c hR).isPseudoconvex

/-- Every open Euclidean ball `euclideanBall c R` in `ι → ℂ` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_euclideanBall {ι : Type*} [Fintype ι] (c : ι → ℂ) (R : ℝ) :
    IsDomainOfHolomorphy (euclideanBall c R) :=
  isDomainOfHolomorphy_of_isOpen_of_convex (isOpen_euclideanBall c R) (convex_euclideanBall c R)

/-- Every open polydisc `univ.pi fun j ↦ ball (c j) (R j)` (`∀ j, 0 < R j`) in `ι → ℂ` admits a
smooth strictly plurisubharmonic exhaustion. -/
theorem hasSmoothStrictlyPshExhaustion_ball_pi {ι : Type*} [Fintype ι] (c : ι → ℂ) {R : ι → ℝ}
    (hR : ∀ j, 0 < R j) : HasSmoothStrictlyPshExhaustion (univ.pi fun j ↦ ball (c j) (R j)) := by
  let Δ : Set (ι → ℂ) := univ.pi fun j ↦ ball (c j) (R j)
  have hΔ_open : IsOpen Δ := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  let g (j : ι) : (ι → ℂ) → ℂ := fun z ↦ (R j : ℂ)⁻¹ * (z j - c j)
  let L (j : ι) : (ι → ℂ) →L[ℂ] ℂ :=
    (R j : ℂ)⁻¹ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j
  have hg_lt_iff (j : ι) (z : ι → ℂ) : ‖g j z‖ < 1 ↔ z j ∈ ball (c j) (R j) := by
    dsimp only [g]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (hR j).le, ← div_eq_inv_mul,
      div_lt_one (hR j), mem_ball, dist_eq_norm]
  have hg_cd_C (j : ι) : ContDiff ℂ ∞ (g j) :=
    contDiff_const.mul ((contDiff_apply ℂ (fun _ : ι ↦ ℂ) j).sub contDiff_const)
  have hg_cd_R (j : ι) : ContDiff ℝ ∞ (g j) := (hg_cd_C j).restrict_scalars ℝ
  have hg_fderiv (j : ι) (z : ι → ℂ) : HasFDerivAt (g j) (L j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j).hasFDerivAt.sub_const
      (c j)).const_smul (R j : ℂ)⁻¹
  let ψj (j : ι) : (ι → ℂ) → ℝ := fun z ↦ -Real.log (1 - ‖g j z‖ ^ 2)
  let ψ : (ι → ℂ) → ℝ := fun z ↦ ∑ j : ι, ψj j z
  have hψj_cd (j : ι) {z : ι → ℂ} (hz : z ∈ Δ) : ContDiffAt ℝ ∞ (ψj j) z :=
    TauCeti.contDiffAt_neg_log_one_sub_norm_sq ℂ (hg_cd_R j).contDiffAt
      ((hg_lt_iff j z).mpr (hz j trivial))
  have hψ_smooth : ContDiffOn ℝ ∞ ψ Δ := fun z hz ↦
    (ContDiffAt.sum fun j _ ↦ hψj_cd j hz).contDiffWithinAt
  refine ⟨hΔ_open, ψ, hψ_smooth,
    fun z hz ↦ TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ ?_, fun c₀ ↦ ?_⟩
  · rw [show ψ = ∑ j : ι, ψj j by ext w; simp [ψ],
      TauCeti.leviForm_sum Finset.univ fun j _ ↦ (hψj_cd j hz).of_le (by simp)]
    simp only [LinearMap.sum_apply, Complex.re_sum]
    have hlevi (j : ι) : ‖fderiv ℂ (g j) z v‖ ^ 2 ≤ (TauCeti.leviForm (ψj j) z v v).re :=
      TauCeti.norm_fderiv_apply_sq_le_re_leviForm_neg_log_one_sub_norm_sq
        ((hg_cd_C j).of_le (by simp)).contDiffAt ((hg_lt_iff j z).mpr (hz j trivial)) v
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, v j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    have hne : L j₀ v ≠ 0 := by
      simp only [L, smul_apply, ContinuousLinearMap.proj_apply]
      exact smul_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr (hR j₀).ne')) hj₀
    have hpos : 0 < ‖fderiv ℂ (g j₀) z v‖ ^ 2 := by
      rw [(hg_fderiv j₀ z).fderiv]; exact pow_pos (norm_pos_iff.mpr hne) 2
    exact (hpos.trans_le (hlevi j₀)).trans_le
      (Finset.single_le_sum (fun j _ ↦ (sq_nonneg _).trans (hlevi j)) (Finset.mem_univ j₀))
  · let K : Set (ι → ℂ) := ⋂ j : ι, {z : ι → ℂ | ‖g j z‖ ^ 2 ≤ 1 - Real.exp (-c₀)}
    have hK_sub_Δ : K ⊆ Δ := fun z hz j _ ↦
      (hg_lt_iff j z).mp ((neg_log_one_sub_sq_le_iff (norm_nonneg _)).mpr (mem_iInter.mp hz j)).1
    have hK_closed : IsClosed K :=
      isClosed_iInter fun j ↦ isClosed_Iic.preimage ((hg_cd_R j).continuous.norm.pow 2)
    have hsub_K : {z ∈ Δ | ψ z ≤ c₀} ⊆ K := fun z ⟨hzΔ, hψ_le⟩ ↦ mem_iInter.mpr fun j ↦
      (neg_log_one_sub_sq_le_iff (norm_nonneg _)).mp ⟨(hg_lt_iff j z).mpr (hzΔ j trivial),
        (Finset.single_le_sum (f := fun i ↦ ψj i z) (fun i _ ↦ neg_nonneg.mpr (Real.log_nonpos
          (by nlinarith [(hg_lt_iff i z).mpr (hzΔ i trivial), norm_nonneg (g i z)])
          (by nlinarith [norm_nonneg (g i z)]))) (Finset.mem_univ j)).trans hψ_le⟩
    exact (Metric.isCompact_of_isClosed_isBounded hK_closed
      ((isCompact_univ_pi fun j ↦ isCompact_closedBall (c j) (R j)).isBounded.subset
        fun z hz j _ ↦ ball_subset_closedBall (hK_sub_Δ hz j trivial))).of_isClosed_subset
      (isClosed_sublevel_of_closure_subset hΔ_open hψ_smooth.continuousOn
        ((hK_closed.closure_subset_iff.mpr hsub_K).trans hK_sub_Δ)) hsub_K

/-! ### Non-Vacuity and Punctured-Polydisc Counterexamples -/

private lemma exists_norm_eq_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Nontrivial V] : ∃ w : V, ‖w‖ = 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨((2 / ‖v‖ : ℝ) : ℂ) • v, ?_⟩
  simp only [norm_smul, norm_real, Real.norm_of_nonneg (div_nonneg zero_le_two (norm_nonneg _)),
    div_mul_cancel₀ 2 (norm_ne_zero_iff.mpr hv)]

/-- Positive non-vacuity witness on any nontrivial finite-dimensional complex normed space `V`:
there exists a nonempty proper pseudoconvex subset `Ω ⊂ V`. -/
theorem exists_isPseudoconvex_proper {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] :
    ∃ Ω : Set V, Ω.Nonempty ∧ Ω ≠ univ ∧ IsPseudoconvex Ω := by
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFunL
  refine ⟨e.symm '' euclideanBall 0 1, ⟨0, 0, by simp [euclideanBall_def], by simp⟩,
    fun huniv ↦ ?_, (isPseudoconvex_image_continuousLinearEquiv e.symm).mpr
      (isPseudoconvex_euclideanBall 0 one_pos)⟩
  have : Nontrivial (Fin (Module.finrank ℂ V) → ℂ) := e.symm.toEquiv.nontrivial
  obtain ⟨y, hy_norm⟩ := exists_norm_eq_two (V := Fin (Module.finrank ℂ V) → ℂ)
  obtain ⟨y', hy', hyy'⟩ := (huniv ▸ mem_univ (e.symm y) : e.symm y ∈ e.symm '' euclideanBall 0 1)
  have hlt : ‖y‖ ^ 2 < 1 := (norm_sq_le_sum_norm_sq y).trans_lt
    (by simpa [euclideanBall_def, e.symm.injective hyy'] using hy')
  rw [hy_norm] at hlt; norm_num at hlt

/-- Positive non-vacuity witness on any nontrivial finite-dimensional complex normed space `V`:
there exists a nonempty proper domain of holomorphy `Ω ⊂ V`. -/
theorem exists_isDomainOfHolomorphy_proper {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] :
    ∃ Ω : Set V, Ω.Nonempty ∧ Ω ≠ univ ∧ IsDomainOfHolomorphy Ω := by
  obtain ⟨w, hw_norm⟩ := exists_norm_eq_two (V := V)
  refine ⟨ball 0 1, ⟨0, mem_ball_self zero_lt_one⟩, fun huniv ↦ ?_,
    isDomainOfHolomorphy_of_isOpen_of_convex isOpen_ball (convex_ball 0 1)⟩
  have hw_mem : w ∈ ball (0 : V) 1 := huniv ▸ trivial
  rw [mem_ball_zero_iff, hw_norm] at hw_mem; norm_num at hw_mem

/-- In complex dimension `2 ≤ n`, the punctured polydisc `(∏ j, ball (c j) R) \ {c}` (`0 < R`) is
not plurisubharmonically convex. -/
theorem not_isPshConvex_punctured_polydisc {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ)
    {R : ℝ} (hR : 0 < R) : ¬ IsPshConvex ((univ.pi fun j ↦ ball (c j) R) \ {c}) := by
  let Ω : Set (Fin n → ℂ) := (univ.pi fun j ↦ ball (c j) R) \ {c}
  let K : Set (Fin n → ℂ) := (univ.pi fun j ↦ closedBall (c j) (R / 2)) ∩
    ⋃ j : Fin n, {z : Fin n → ℂ | ‖z j - c j‖ = R / 2}
  have hR2 : 0 < R / 2 := half_pos hR; have hR2_lt : R / 2 < R := half_lt_self hR
  have hKΩ : K ⊆ Ω := fun z ⟨hbd, _, ⟨j₀, rfl⟩, hj₀⟩ ↦
    ⟨fun j _ ↦ closedBall_subset_ball hR2_lt (hbd j trivial), fun hzc ↦ by
      subst hzc; simp only [mem_ofPred_eq, sub_self, norm_zero] at hj₀; linarith⟩
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun j ↦ isCompact_closedBall (c j) (R / 2)).inter_right
      (isClosed_iUnion_of_finite fun j ↦
        isClosed_singleton.preimage ((continuous_apply j).sub continuous_const).norm)
  intro hpsh_conv
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁]
  have hmem_hull : ∀ t : ℝ, 0 < t → t < R / 2 →
      Function.update c j₀ (c j₀ + (t : ℂ)) ∈ pshHull Ω K := fun t ht_pos ht_lt ↦ by
    let zt : Fin n → ℂ := Function.update c j₀ (c j₀ + (t : ℂ))
    let v : Fin n → ℂ := Pi.single j₁ ((R / 2 : ℝ) : ℂ)
    have hcoord (ζ : ℂ) (j : Fin n) :
        ‖(zt + ζ • v) j - c j‖ = if j = j₀ then t else if j = j₁ then ‖ζ‖ * (R / 2) else 0 := by
      by_cases hj0 : j = j₀
      · subst hj0; simp [zt, v, Pi.single_eq_of_ne hj₀₁, abs_of_pos ht_pos]
      · by_cases hj1 : j = j₁
        · subst hj1; simp [zt, v, hj₀₁.symm, abs_of_pos hR]
        · simp [zt, v, hj0, hj1]
    have hD : (fun ζ : ℂ ↦ zt + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ Ω := by
      rintro _ ⟨ζ, hζ, rfl⟩; refine ⟨fun j _ ↦ ?_, fun hzc ↦ ?_⟩
      · rw [mem_ball, dist_eq_norm, hcoord]; split_ifs
        · exact ht_lt.trans hR2_lt
        · exact (mul_le_of_le_one_left hR2.le (mem_closedBall_zero_iff.mp hζ)).trans_lt hR2_lt
        · exact hR
      · have h0 := hcoord ζ j₀
        rw [show zt + ζ • v = c from hzc, sub_self, norm_zero] at h0; simp at h0; linarith
    have hzt_Ω : zt ∈ Ω := hD ⟨0, mem_closedBall_self zero_le_one, by simp⟩
    refine ⟨hzt_Ω, fun u huc hup M hM ↦ (hup.le_circleAverage huc hzt_Ω hD).trans ?_⟩
    have hci : CircleIntegrable (fun ζ : ℂ ↦ u (zt + ζ • v)) 0 1 :=
      (huc.comp (by fun_prop) fun ζ hζ ↦
        hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩).circleIntegrable'
    simpa [Real.circleAverage_const] using
      Real.circleAverage_mono hci continuousOn_const.circleIntegrable' fun ζ hζ ↦ by
        have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
        refine hM _ ⟨fun j _ ↦ ?_, mem_iUnion.mpr ⟨j₁, ?_⟩⟩
        · rw [mem_closedBall, dist_eq_norm, hcoord]; split_ifs <;> simp [hζ1, ht_lt.le, hR2.le]
        · change ‖(zt + ζ • v) j₁ - c j₁‖ = R / 2; rw [hcoord]; simp [hj₀₁.symm, hζ1]
  have hc_cl : c ∈ closure (pshHull Ω K) := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    let t : ℝ := min (R / 4) (ε / 2); have ht_pos : 0 < t := lt_min (by linarith) (half_pos hε)
    have ht_lt : t < ε := (min_le_right (R / 4) (ε / 2)).trans_lt (half_lt_self hε)
    refine ⟨Function.update c j₀ (c j₀ + (t : ℂ)),
      hmem_hull t ht_pos ((min_le_left _ _).trans_lt (by linarith)), ?_⟩
    rw [dist_comm, ← mem_ball, ball_pi c hε]; intro j _; by_cases hj : j = j₀
    · subst hj; simpa [mem_ball, dist_eq_norm, abs_of_pos ht_pos] using ht_lt
    · simpa [Function.update_of_ne hj] using (mem_ball_self hε : c j ∈ ball (c j) ε)
  exact ((hpsh_conv hKΩ hKc).isClosed.closure_eq ▸ hc_cl).1.2 rfl

/-- In complex dimension `2 ≤ n`, the punctured polydisc `(∏ j, ball (c j) R) \ {c}` (`0 < R`) is
not pseudoconvex. -/
theorem not_isPseudoconvex_punctured_polydisc {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℂ)
    {R : ℝ} (hR : 0 < R) : ¬ IsPseudoconvex ((univ.pi fun j ↦ ball (c j) R) \ {c}) :=
  fun h ↦ not_isPshConvex_punctured_polydisc hn c hR h.isPshConvex

end EuclideanBallAndBaseCases

end Complex
