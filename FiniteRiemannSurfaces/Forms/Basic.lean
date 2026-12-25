/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Defs
public import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# (0,1)-forms: definitions and transition maps (blueprint M01)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The charts used everywhere: the maximal atlas. -/
noncomputable abbrev charts (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Set (OpenPartialHomeomorph X ℂ) := IsManifold.maximalAtlas 𝓘(ℂ) 1 X

/-- Real smooth functions on `U`. -/
def IsSmoothOn (U : Set X) (u : X → ℂ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) u U

/-- The `(0,1)`-forms: a coefficient in every chart, with the rule of change of chart. -/
@[ext] structure Form01 (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- The coefficient of `dζ̄` in the chart `ζ`. -/
  coeff : OpenPartialHomeomorph X ℂ → X → ℂ
  /-- The coefficients in two charts differ by the conjugate of the derivative of the transition
  map. -/
  change : ∀ e ∈ charts X, ∀ e' ∈ charts X, ∀ x ∈ e.source, x ∈ e'.source →
    coeff e x = coeff e' x * conj (deriv (e' ∘ e.symm) (e x))

section Transition
variable {e e' e'' : OpenPartialHomeomorph X ℂ} {x : X}

/-- The transition map between two charts of the maximal atlas is holomorphic. -/
theorem differentiableAt_transition (he : e ∈ charts X) (he' : e' ∈ charts X) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : DifferentiableAt ℂ (e' ∘ e.symm) (e x) := by
  have h1 := ((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn
    one_ne_zero).mdifferentiableAt (e.open_target.mem_nhds (e.map_source hx))
  have h2 := ((contMDiffOn_of_mem_maximalAtlas he').mdifferentiableOn
    one_ne_zero).mdifferentiableAt (e'.open_source.mem_nhds hx')
  rw [← e.left_inv hx] at h2
  exact (h2.comp (e x) h1).differentiableAt

omit [ChartedSpace ℂ X] in
/-- Near `e x`, a function read in the chart `e'` and composed with the transition map is the
function read in the chart `e`. -/
private theorem comp_transition_eventuallyEq {β : Type} (f : X → β) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : (f ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e x)] f ∘ e.symm := by
  have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hx)
  filter_upwards [hc.preimage_mem_nhds (e'.open_source.mem_nhds (by rwa [e.left_inv hx]))] with z hz
  simp only [Function.comp_apply, e'.left_inv hz]

/-- The cocycle rule for the derivatives of the transition maps. -/
theorem deriv_transition_comp (he : e ∈ charts X) (he' : e' ∈ charts X) (he'' : e'' ∈ charts X)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (hx'' : x ∈ e''.source) :
    deriv (e'' ∘ e.symm) (e x) = deriv (e'' ∘ e'.symm) (e' x) * deriv (e' ∘ e.symm) (e x) := by
  have hp : (e' ∘ e.symm) (e x) = e' x := by simp [e.left_inv hx]
  rw [← (comp_transition_eventuallyEq e'' hx hx').deriv_eq, deriv_comp, hp]
  · rw [hp]
    exact differentiableAt_transition he' he'' hx' hx''
  · exact differentiableAt_transition he he' hx hx'

/-- The derivatives of a transition map and of its inverse are inverse to each other. -/
theorem deriv_transition_mul_inv (he : e ∈ charts X) (he' : e' ∈ charts X) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) :
    deriv (e ∘ e'.symm) (e' x) * deriv (e' ∘ e.symm) (e x) = 1 := by
  rw [← deriv_transition_comp he he' he hx hx' hx]
  have h : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz using e.right_inv hz
  rw [h.deriv_eq, deriv_id]

/-- The derivative of a transition map does not vanish. -/
theorem deriv_transition_ne_zero (he : e ∈ charts X) (he' : e' ∈ charts X) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : deriv (e' ∘ e.symm) (e x) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (deriv_transition_mul_inv he he' hx hx')

/-- The change of chart rule for `∂̄u`; both sides vanish if `u` is not real differentiable. -/
theorem dbar_change (u : X → ℂ) (he : e ∈ charts X) (he' : e' ∈ charts X)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    AnalysisToolkit.dbar (u ∘ e.symm) (e x) =
      AnalysisToolkit.dbar (u ∘ e'.symm) (e' x) * conj (deriv (e' ∘ e.symm) (e x)) := by
  have hp : (e' ∘ e.symm) (e x) = e' x := by simp [e.left_inv hx]
  have hd := differentiableAt_transition he he' hx hx'
  by_cases h : DifferentiableAt ℝ (u ∘ e'.symm) (e' x)
  · have key := AnalysisToolkit.dbar_comp_of_differentiableAt (f := u ∘ e'.symm)
      (h := e' ∘ e.symm) (z := e x) (by rwa [hp]) hd
    rw [hp] at key
    rw [← key]
    exact AnalysisToolkit.dbar_congr (comp_transition_eventuallyEq u hx hx').symm
  · have h' : ¬ DifferentiableAt ℝ (u ∘ e.symm) (e x) := fun hu ↦ by
      have hp' : (e ∘ e'.symm) (e' x) = e x := by simp [e'.left_inv hx']
      refine h (DifferentiableAt.congr_of_eventuallyEq ?_
        (comp_transition_eventuallyEq u hx' hx).symm)
      exact DifferentiableAt.comp (e' x) (by rwa [hp'])
        ((differentiableAt_transition he' he hx' hx).restrictScalars ℝ)
    simp [AnalysisToolkit.dbar, fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt h']

end Transition

section Holo
variable {e : OpenPartialHomeomorph X ℂ} {U : Set X} {u : X → ℂ}

/-- A holomorphic function read in a chart is holomorphic. -/
theorem differentiableAt_comp_symm (he : e ∈ charts X) (hU : IsOpen U)
    (h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u U) {z : ℂ} (hz : z ∈ e.target) (hzU : e.symm z ∈ U) :
    DifferentiableAt ℂ (u ∘ e.symm) z := by
  have h1 := ((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn
    one_ne_zero).mdifferentiableAt (e.open_target.mem_nhds hz)
  exact ((h.mdifferentiableAt (hU.mem_nhds hzU)).comp z h1).differentiableAt

/-- A function that is holomorphic in a chart is holomorphic. -/
theorem mdifferentiableAt_of_comp_symm (he : e ∈ charts X) {x : X} (hx : x ∈ e.source)
    (h : DifferentiableAt ℂ (u ∘ e.symm) (e x)) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x := by
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((u ∘ e.symm) ∘ e) x :=
    h.mdifferentiableAt.comp x (((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn
      one_ne_zero).mdifferentiableAt (e.open_source.mem_nhds hx))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp [e.left_inv hy]

end Holo

namespace Form01

/-- Multiplication by a function (constants included). -/
noncomputable def mulFun (a : X → ℂ) (ω : Form01 X) : Form01 X :=
  ⟨fun e x ↦ a x * ω.coeff e x, fun e he e' he' x hx hx' ↦ by
    rw [ω.change e he e' he' x hx hx', mul_assoc]⟩

/-- The zero form. -/
noncomputable instance : Zero (Form01 X) := ⟨⟨fun _ _ ↦ 0, by simp⟩⟩
/-- The sum of two forms. -/
noncomputable instance : Add (Form01 X) :=
  ⟨fun ω η ↦ ⟨fun e x ↦ ω.coeff e x + η.coeff e x, fun e he e' he' x hx hx' ↦ by
    rw [ω.change e he e' he' x hx hx', η.change e he e' he' x hx hx', add_mul]⟩⟩
/-- The opposite of a form. -/
noncomputable instance : Neg (Form01 X) :=
  ⟨fun ω ↦ ⟨fun e x ↦ -ω.coeff e x, fun e he e' he' x hx hx' ↦ by
    rw [ω.change e he e' he' x hx hx', neg_mul]⟩⟩
/-- The difference of two forms. -/
noncomputable instance : Sub (Form01 X) :=
  ⟨fun ω η ↦ ⟨fun e x ↦ ω.coeff e x - η.coeff e x, fun e he e' he' x hx hx' ↦ by
    rw [ω.change e he e' he' x hx hx', η.change e he e' he' x hx hx', sub_mul]⟩⟩
/-- The product of a form by a complex number. -/
noncomputable instance : SMul ℂ (Form01 X) := ⟨fun c ω ↦ ω.mulFun fun _ ↦ c⟩
/-- The product of a form by a natural number. -/
noncomputable instance : SMul ℕ (Form01 X) := ⟨fun n ω ↦ ω.mulFun fun _ ↦ n⟩
/-- The product of a form by an integer. -/
noncomputable instance : SMul ℤ (Form01 X) := ⟨fun n ω ↦ ω.mulFun fun _ ↦ n⟩

/-- A form is determined by its coefficients. -/
theorem coeff_injective : Function.Injective (coeff : Form01 X → _) := fun _ _ h ↦ Form01.ext h

/-- The forms are an additive group. -/
noncomputable instance : AddCommGroup (Form01 X) :=
  coeff_injective.addCommGroup coeff rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by ext; exact (nsmul_eq_mul _ _).symm)
    (fun _ _ ↦ by ext; exact (zsmul_eq_mul _ _).symm)

/-- The coefficients, as an additive map. -/
noncomputable def coeffHom : Form01 X →+ (OpenPartialHomeomorph X ℂ → X → ℂ) where
  toFun := coeff
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The forms are a complex vector space. -/
noncomputable instance : Module ℂ (Form01 X) :=
  coeff_injective.module ℂ coeffHom fun _ _ ↦ rfl

/-- The coefficient of a finite sum of forms. -/
theorem coeff_sum {ι : Type} (s : Finset ι) (ω : ι → Form01 X) (e : OpenPartialHomeomorph X ℂ)
    (x : X) : (∑ i ∈ s, ω i).coeff e x = ∑ i ∈ s, (ω i).coeff e x := by
  have h := congrFun₂ (map_sum coeffHom ω s) e x
  rw [Finset.sum_apply, Finset.sum_apply] at h
  exact h

/-- The form `∂̄u`; the coefficient is `0` where `u` is not real differentiable. -/
noncomputable def dbar (u : X → ℂ) : Form01 X :=
  ⟨fun e x ↦ AnalysisToolkit.dbar (u ∘ e.symm) (e x),
    fun _ he _ he' _ hx hx' ↦ dbar_change u he he' hx hx'⟩

/-- The length for the metric of `V`. -/
noncomputable def length (V : Set X) (ω : Form01 X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal ‖ω.coeff (chartAt ℂ x) x‖ / hypDensity V (chartAt ℂ x) x

/-- Forms with smooth coefficients on `U`. -/
def IsSmoothOn (ω : Form01 X) (U : Set X) : Prop :=
  ∀ e ∈ charts X, ContDiffOn ℝ (⊤ : ℕ∞) (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' U)

/-- Data with support in `K`, measurable and locally bounded. -/
structure IsAdm (K : Set X) (ω : Form01 X) : Prop where
  /-- The form vanishes off `K`. -/
  eq_zero : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ K → ω.coeff e x = 0
  /-- The coefficients are measurable. -/
  meas : ∀ e ∈ charts X, Measurable (e.target.indicator (ω.coeff e ∘ e.symm))
  /-- The coefficients are locally bounded. -/
  bdd : ∀ e ∈ charts X, ∀ L ⊆ e.source, IsCompact L → ∃ M : ℝ, ∀ x ∈ L, ‖ω.coeff e x‖ ≤ M

end Form01

/-- `∂̄u = ω` on `S`, for functions that are real differentiable. -/
def IsDbarSol (S : Set X) (u : X → ℂ) (ω : Form01 X) : Prop :=
  ∀ e ∈ charts X, ∀ x ∈ e.source ∩ S, DifferentiableAt ℝ (u ∘ e.symm) (e x) ∧
    AnalysisToolkit.dbar (u ∘ e.symm) (e x) = ω.coeff e x

/-- `∂̄u = ω` on `S` in the sense of distributions, in every chart. -/
def IsWeakSol (S : Set X) (u : X → ℂ) (ω : Form01 X) : Prop :=
  ∀ e ∈ charts X, IsWeakDbarSol (e.target ∩ e.symm ⁻¹' S) (u ∘ e.symm) (ω.coeff e ∘ e.symm)

/-- A holomorphic function on a neighbourhood of `A`, bounded on `A`, nowhere locally constant. -/
def HasFunction (A : Set X) : Prop :=
  ∃ (H : X → ℂ) (W : Set X) (M : ℝ), IsOpen W ∧ A ⊆ W ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H W ∧
    (∀ x ∈ A, ‖H x‖ ≤ M) ∧ ∀ x ∈ W, ∀ c : ℂ, ∀ᶠ y in 𝓝[≠] x, H y ≠ c

/-- Functions that are harmonic on `U`, in every chart. -/
def IsHarmonicOn (u : X → ℝ) (U : Set X) : Prop :=
  ∀ e ∈ charts X, InnerProductSpace.HarmonicOnNhd (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' U)

/-- Conclusion of Lemma 3: bounded solutions for smooth data with compact support. -/
def HasCompactDbar (V : Set X) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : Form01 X, ω.IsSmoothOn V →
    (∀ e ∈ charts X, ∀ x ∈ e.source ∩ V, x ∉ K → ω.coeff e x = 0) →
    ∀ B : ℝ, 0 ≤ B → (∀ x ∈ V, ω.length V x ≤ ENNReal.ofReal B) →
    ∃ u : X → ℂ, IsSmoothOn V u ∧ IsDbarSol V u ω ∧ ∀ x ∈ V, ‖u x‖ ≤ C * B

/-- `HasFunction` passes to subsets. -/
theorem HasFunction.mono {A B : Set X} (h : HasFunction B) (hAB : A ⊆ B) : HasFunction A := by
  obtain ⟨H, W, M, h1, h2, h3, h4, h5⟩ := h
  exact ⟨H, W, M, h1, hAB.trans h2, h3, fun x hx ↦ h4 x (hAB hx), h5⟩

/-- The closed unit disc carries a bounded nonconstant holomorphic function: the identity. -/
theorem hasFunction_closedBall : HasFunction (closedBall (0 : ℂ) 1) := by
  refine ⟨id, univ, 1, isOpen_univ, subset_univ _, mdifferentiableOn_id,
    fun x hx ↦ by simpa using hx, fun x _ c ↦ ?_⟩
  rcases eq_or_ne x c with rfl | h
  · exact self_mem_nhdsWithin
  · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds h)

end FRS
