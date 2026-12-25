/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Defs

/-!
# Norms on functions, interpolation for a norm (blueprint M10, section Norms)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- `f` is measurable on `V`: its extension by zero is measurable. -/
def MeasOn (V : Set X) (f : X → ℂ) : Prop := Measurable (V.indicator f)

/-- What the proofs use of the norm; `P` is the class of admissible functions. -/
structure IsLatticeNorm (V : Set X) (P : (X → ℂ) → Prop) (N : (X → ℂ) → ℝ≥0∞) : Prop where
  mono : ∀ f g, P f → (∀ x ∈ V, ‖f x‖ ≤ ‖g x‖) → N f ≤ N g
  smul_le : ∀ (c : ℂ) f, P f → N (c • f) ≤ ‖c‖ₑ * N f
  add_le : ∀ f g, P f → P g → N (f + g) ≤ N f + N g
  fatou : ∀ (F : ℕ → X → ℂ) f, (∀ n, P (F n)) → P f →
    (∀ x ∈ V, Tendsto (F · x) atTop (𝓝 (f x))) → N f ≤ liminf (fun n ↦ N (F n)) atTop

/-- A norm on functions on `V`: a lattice norm that is finite on compact sets and controls the
values of holomorphic functions on compact sets. -/
structure IsWeightedNorm (V : Set X) (N : (X → ℂ) → ℝ≥0∞) : Prop
    extends IsLatticeNorm V (MeasOn V) N where
  finite_of_isCompact : ∀ K ⊆ V, IsCompact K → N (K.indicator 1) < ⊤
  exists_le : ∀ W ⊆ V, IsOpen W → ∀ K ⊆ W, IsCompact K → ∃ C : ℝ≥0, ∀ f,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f W → ∀ x ∈ K, ‖f x‖ₑ ≤ C * N (W.indicator f)

/-- The norm of the data on `Λ`. -/
structure IsDataNorm (Λ : Set X) (D : (X → ℂ) → ℝ≥0∞) : Prop
    extends IsLatticeNorm Λ (fun _ ↦ True) D where
  finite_single : ∀ l ∈ Λ, D (indicator {l} 1) < ⊤
  exists_le : ∀ l ∈ Λ, ∃ C : ℝ≥0, ∀ v, ‖v l‖ₑ ≤ C * D v

section Countable
variable {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] {Λ : Set α} {m : Measure α}

/-- Every function is a.e. strongly measurable for a measure carried by a countable set. -/
theorem aestronglyMeasurable_of_countable (hΛ : Λ.Countable) (hm : m Λᶜ = 0) (v : α → ℂ) :
    AEStronglyMeasurable v m := by
  have h : Measurable (Λ.indicator v) := by
    intro s _
    have : Λ.indicator v ⁻¹' s = (Λ ∩ v ⁻¹' s) ∪ (Λᶜ ∩ {_x | (0 : ℂ) ∈ s}) := by
      ext x; by_cases hx : x ∈ Λ <;> simp [hx]
    rw [this]
    exact (hΛ.mono inter_subset_left).measurableSet.union
      (hΛ.measurableSet.compl.inter (MeasurableSet.const _))
  refine ⟨Λ.indicator v, h.stronglyMeasurable, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 hm] with x hx
  rw [indicator_of_mem (by simpa using hx)]

end Countable

section Passage
variable {α : Type} {φ : α → ℝ}

/-- The norm of `f e^{-φ}` at a point, in `ℝ≥0∞`. -/
theorem enorm_mul_exp (f : α → ℂ) (x : α) :
    ‖f x * ((Real.exp (-φ x) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- A bound of the weighted supremum norm gives a pointwise bound. -/
theorem norm_le_of_supNorm_le {V : Set α} {f : α → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : supNorm V φ f ≤ ENNReal.ofReal K) {x : α} (hx : x ∈ V) :
    ‖f x‖ ≤ K * Real.exp (φ x) := by
  have h1 : ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) ≤ ENNReal.ofReal K :=
    (le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx).trans h
  rwa [ENNReal.ofReal_le_ofReal_iff hK, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h1

/-- A pointwise bound gives a bound of the weighted supremum norm. -/
theorem supNorm_le_of_norm_le {V : Set α} {f : α → ℂ} {K : ℝ}
    (h : ∀ x ∈ V, ‖f x‖ ≤ K * Real.exp (φ x)) : supNorm V φ f ≤ ENNReal.ofReal K := by
  refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h x hx

variable [MeasurableSpace α] {V Λ : Set α} {m : Measure α}

/-- On a countable set of atoms the `L^∞` norm with weight is the sup norm. -/
theorem eLpNorm_top_eq_supNorm_of_countable [MeasurableSingletonClass α] (hΛ : Λ.Countable)
    (hm : m Λᶜ = 0) (hpos : ∀ l ∈ Λ, m {l} ≠ 0) (v : α → ℂ) :
    eLpNorm (fun x ↦ v x * ((Real.exp (-φ x) : ℝ) : ℂ)) ∞ m = supNorm Λ φ v := by
  have hv := aestronglyMeasurable_of_countable hΛ hm (fun x ↦ v x * ((Real.exp (-φ x) : ℝ) : ℂ))
  rw [eLpNorm_exponent_top hv]
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun l hl ↦ ?_)
  · filter_upwards [compl_mem_ae_iff.2 hm] with x hx
    rw [enorm_mul_exp]
    exact le_iSup₂ (f := fun z (_ : z ∈ Λ) ↦ ENNReal.ofReal (‖v z‖ * Real.exp (-φ z))) x
      (by simpa using hx)
  · rw [← enorm_mul_exp]
    by_contra hlt
    have := ae_le_eLpNormEssSup (f := fun x ↦ v x * ((Real.exp (-φ x) : ℝ) : ℂ)) (μ := m)
    exact hpos l hl (measure_mono_null (by simpa using hlt) (ae_iff.1 this))

/-- For continuous functions on an open set, and a measure that charges its open subsets, the
`L^∞` norm with weight is the sup norm. -/
theorem eLpNorm_top_eq_supNorm_of_isOpen [TopologicalSpace α] [OpensMeasurableSpace α]
    (hV : IsOpen V)
    (hφ : ContinuousOn φ V) (hm : m Vᶜ = 0) (hpos : ∀ U ⊆ V, IsOpen U → U.Nonempty → m U ≠ 0)
    {f : α → ℂ} (hf : ContinuousOn f V) :
    eLpNorm (fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) ∞ m = supNorm V φ f := by
  have hg : ContinuousOn (fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) V :=
    hf.mul (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hφ.neg))
  have hae : ∀ᵐ x ∂m, x ∈ V := by
    filter_upwards [compl_mem_ae_iff.2 hm] with x hx using by simpa using hx
  have hv : AEStronglyMeasurable (fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) m := by
    classical
    refine ⟨V.indicator _, (hg.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const
      hV.measurableSet).stronglyMeasurable, ?_⟩
    filter_upwards [hae] with x hx
    simp [hx]
  rw [eLpNorm_exponent_top hv]
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun l hl ↦ ?_)
  · filter_upwards [hae] with x hx
    rw [enorm_mul_exp]
    exact le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx
  · rw [← enorm_mul_exp]
    by_contra hlt
    rw [not_le] at hlt
    have h := ae_le_eLpNormEssSup (f := fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) (μ := m)
    refine hpos _ inter_subset_left (hg.eNorm.isOpen_inter_preimage hV isOpen_Ioi) ⟨l, hl, hlt⟩
      (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 h))
    simpa using hx.2

end Passage

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- The sup norm is a lattice norm. -/
private theorem isLatticeNorm_supNorm (V : Set X) (P : (X → ℂ) → Prop) (φ : X → ℝ) :
    IsLatticeNorm V P (supNorm V φ) where
  mono f g _ h := iSup₂_mono fun x hx ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h x hx) (Real.exp_nonneg _))
  smul_le c f _ := iSup₂_le fun x hx ↦ by
    rw [Pi.smul_apply, norm_smul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    exact mul_le_mul_right
      (le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx) _
  add_le f g _ _ := iSup₂_le fun x hx ↦ by
    refine le_trans ?_ (add_le_add
      (le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx)
      (le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖g z‖ * Real.exp (-φ z))) x hx))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_nonneg _))
  fatou F f _ _ h := iSup₂_le fun x hx ↦ by
    have ht := ENNReal.tendsto_ofReal ((h x hx).norm.mul_const (Real.exp (-φ x)))
    rw [← ht.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦
      le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖F n z‖ * Real.exp (-φ z))) x hx)

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- The value at a point is controlled by the sup norm. -/
private theorem enorm_le_mul_supNorm {S : Set X} (φ : X → ℝ) (f : X → ℂ) {x : X} (hx : x ∈ S)
    {C : ℝ≥0} (hC : Real.exp (φ x) ≤ C) : ‖f x‖ₑ ≤ C * supNorm S φ f := by
  have e : ‖f x‖ = Real.exp (φ x) * (‖f x‖ * Real.exp (-φ x)) := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [← ofReal_norm, e, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_of_le_toReal (by simpa using hC))
    (le_iSup₂ (f := fun z (_ : z ∈ S) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx)

/-- The sup norm with a continuous weight is a weighted norm. -/
theorem isWeightedNorm_supNorm {V : Set X} {φ : X → ℝ} (hφ : ContinuousOn φ V) :
    IsWeightedNorm V (supNorm V φ) where
  toIsLatticeNorm := isLatticeNorm_supNorm V _ φ
  finite_of_isCompact K hK hKc := by
    obtain ⟨M, hM⟩ := hKc.bddAbove_image
      (Real.continuous_exp.comp_continuousOn (hφ.mono hK).neg)
    refine lt_of_le_of_lt (iSup₂_le fun x _ ↦ ?_) (ENNReal.ofReal_lt_top (r := M))
    refine ENNReal.ofReal_le_ofReal_iff'.2 ?_
    by_cases hx : x ∈ K
    · left
      rw [indicator_of_mem hx, Pi.one_apply, norm_one, one_mul]
      exact hM ⟨x, hx, rfl⟩
    · right
      rw [indicator_of_notMem hx, norm_zero, zero_mul]
  exists_le W hWV _ K hKW hKc := by
    obtain ⟨M, hM⟩ := hKc.bddAbove_image
      (Real.continuous_exp.comp_continuousOn (hφ.mono (hKW.trans hWV)))
    refine ⟨M.toNNReal, fun f _ x hx ↦ ?_⟩
    have := enorm_le_mul_supNorm φ (W.indicator f) (S := V) (hWV (hKW hx))
      (C := M.toNNReal) ((hM ⟨x, hx, rfl⟩).trans (Real.le_coe_toNNReal M))
    rwa [indicator_of_mem (hKW hx)] at this

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- The sup norm on `Λ` is a norm of data. -/
theorem isDataNorm_supNorm (Λ : Set X) (φ : X → ℝ) : IsDataNorm Λ (supNorm Λ φ) where
  toIsLatticeNorm := isLatticeNorm_supNorm Λ _ φ
  finite_single l _ := by
    refine lt_of_le_of_lt (iSup₂_le fun x _ ↦ ?_)
      (ENNReal.ofReal_lt_top (r := Real.exp (-φ l)))
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : x = l
    · simp [hx]
    · rw [indicator_of_notMem (by simpa using hx), norm_zero, zero_mul]
      exact Real.exp_nonneg _
  exists_le l hl := ⟨(Real.exp (φ l)).toNNReal, fun v ↦
    enorm_le_mul_supNorm φ v hl (Real.le_coe_toNNReal _)⟩

/-- Interpolation for a norm. -/
def IsInterpN (V : Set X) (N : (X → ℂ) → ℝ≥0∞) (Λ : Set X) (D : (X → ℂ) → ℝ≥0∞) : Prop :=
  ∀ v : X → ℂ, D (Λ.indicator v) < ⊤ →
    ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ N (V.indicator f) < ⊤ ∧ ∀ l ∈ Λ, f l = v l

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- The sup norm over `S` only sees the values on `S`. -/
private theorem supNorm_indicator (S : Set X) (φ : X → ℝ) (f : X → ℂ) :
    supNorm S φ (S.indicator f) = supNorm S φ f :=
  iSup_congr fun x ↦ iSup_congr fun hx ↦ by rw [indicator_of_mem hx]

omit [MeasurableSpace X] in
/-- For the sup norm, interpolation for a norm is the usual notion of interpolating set. -/
theorem isInterpN_supNorm_iff {V Λ : Set X} {φ : X → ℝ} :
    IsInterpN V (supNorm V φ) Λ (supNorm Λ φ) ↔ IsInterpolating V φ Λ := by
  simp only [IsInterpN, IsInterpolating, MemA, supNorm_indicator, and_assoc]

/-! ### Banach spaces of functions -/

section Banach

variable {α : Type} {S : Submodule ℂ (α → ℂ)} {p : (α → ℂ) → ℝ≥0∞}

/-- The hypotheses which make `p` a norm on the space of functions `S`. -/
private structure IsNormOn (S : Submodule ℂ (α → ℂ)) (p : (α → ℂ) → ℝ≥0∞) : Prop where
  lt_top : ∀ f ∈ S, p f < ⊤
  add_le : ∀ f ∈ S, ∀ g ∈ S, p (f + g) ≤ p f + p g
  smul_le : ∀ (c : ℂ), ∀ f ∈ S, p (c • f) ≤ ‖c‖ₑ * p f
  exists_le : ∀ x, ∃ C : ℝ≥0, ∀ f ∈ S, ‖f x‖ₑ ≤ C * p f

/-- The space `S` with the norm `p`: a copy of `S`, so as not to inherit the topology of
pointwise convergence. -/
private def NormSp (_h : IsNormOn S p) : Type := S

/-- The group structure of `S`. -/
private instance {h : IsNormOn S p} : AddCommGroup (NormSp h) := inferInstanceAs (AddCommGroup S)

/-- The vector space structure of `S`. -/
private instance {h : IsNormOn S p} : Module ℂ (NormSp h) := inferInstanceAs (Module ℂ S)

/-- The function underlying an element of `NormSp`. -/
private def NormSp.fn {h : IsNormOn S p} : NormSp h →ₗ[ℂ] (α → ℂ) := S.subtype

/-- The function underlying an element belongs to `S`. -/
private theorem NormSp.fn_mem {h : IsNormOn S p} (f : NormSp h) : NormSp.fn f ∈ S :=
  Subtype.property (p := (· ∈ S)) f

/-- An element is determined by its underlying function. -/
private theorem NormSp.fn_injective {h : IsNormOn S p} : Function.Injective (NormSp.fn (h := h)) :=
  Subtype.val_injective

/-- The element of `NormSp` given by a function of `S`. -/
private def NormSp.mk {h : IsNormOn S p} (f : α → ℂ) (hf : f ∈ S) : NormSp h := (⟨f, hf⟩ : S)

/-- The norm of `NormSp` is `p`. -/
private instance {h : IsNormOn S p} : Norm (NormSp h) := ⟨fun f ↦ (p (NormSp.fn f)).toReal⟩

/-- The axioms of a normed space. -/
private theorem NormSp.core (h : IsNormOn S p) : NormedSpace.Core ℂ (NormSp h) := by
  have hle : ∀ (c : ℂ) (f : NormSp h), ‖c • f‖ ≤ ‖c‖ * ‖f‖ := by
    intro c f
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top (h.lt_top _ f.fn_mem).ne)
      (h.smul_le c _ f.fn_mem)
    rwa [ENNReal.toReal_mul, toReal_eNorm, ← map_smul] at this
  refine
    { norm_nonneg := fun f ↦ ENNReal.toReal_nonneg
      norm_smul := fun c f ↦ le_antisymm (hle c f) ?_
      norm_triangle := fun f g ↦ ?_
      norm_eq_zero_iff := fun f ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩ }
  · rcases eq_or_ne c 0 with rfl | hc
    · rw [norm_zero, zero_mul]
      exact ENNReal.toReal_nonneg
    have h1 := hle c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc, norm_inv] at h1
    calc ‖c‖ * ‖f‖ ≤ ‖c‖ * (‖c‖⁻¹ * ‖c • f‖) := by gcongr
      _ = ‖c • f‖ := mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hc) _
  · have hf := (h.lt_top _ f.fn_mem).ne
    have hg := (h.lt_top _ g.fn_mem).ne
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, hg⟩)
      (h.add_le _ f.fn_mem _ g.fn_mem)
    rwa [ENNReal.toReal_add hf hg, ← map_add] at this
  · have hp : p (NormSp.fn f) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right (h.lt_top _ f.fn_mem).ne
    refine NormSp.fn_injective (funext fun x ↦ ?_)
    obtain ⟨C, hC⟩ := h.exists_le x
    simpa [hp] using hC _ f.fn_mem
  · have := hle 0 0
    rw [zero_smul, norm_zero, zero_mul] at this
    rw [h0]
    exact le_antisymm this ENNReal.toReal_nonneg

/-- The normed group structure given by `p`. -/
private noncomputable instance {h : IsNormOn S p} : NormedAddCommGroup (NormSp h) :=
  NormedAddCommGroup.ofCore (NormSp.core h)

/-- The normed space structure given by `p`. -/
private noncomputable instance {h : IsNormOn S p} : NormedSpace ℂ (NormSp h) :=
  NormedSpace.ofCore (NormSp.core h)

/-- A series with summable norms converges at every point. -/
private theorem IsNormOn.summable (h : IsNormOn S p) {u : ℕ → α → ℂ} (hu : ∀ n, u n ∈ S)
    (hs : ∑' n, p (u n) ≠ ⊤) (x : α) : Summable fun n ↦ u n x := by
  obtain ⟨C, hC⟩ := h.exists_le x
  refine Summable.of_eNorm
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C)) hs) ?_)
  rw [← ENNReal.tsum_mul_left]
  exact _root_.tsum_le_tsum fun n ↦ hC _ (hu n)

/-- Completeness: it is enough that the space is stable under absolutely convergent series and
that the norm is lower semicontinuous for pointwise convergence. -/
private theorem NormSp.completeSpace {h : IsNormOn S p}
    (hmem : ∀ u : ℕ → α → ℂ, (∀ n, u n ∈ S) → ∑' n, p (u n) ≠ ⊤ → (fun x ↦ ∑' n, u n x) ∈ S)
    (hfatou : ∀ (F : ℕ → α → ℂ) f, (∀ n, F n ∈ S) → f ∈ S →
      (∀ x, Tendsto (F · x) atTop (𝓝 (f x))) → p f ≤ liminf (fun n ↦ p (F n)) atTop) :
    CompleteSpace (NormSp h) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto (E := NormSp h) fun u hu ↦ ?_
  have hsum : ∑' n, p (NormSp.fn (u n)) ≠ ⊤ := by
    have e : ∀ n, p (NormSp.fn (u n)) = ENNReal.ofReal ‖u n‖ := fun n ↦
      (ENNReal.ofReal_toReal (h.lt_top _ (u n).fn_mem).ne).symm
    simp only [e]
    exact hu.tsum_ofReal_ne_top
  have hx := h.summable (fun n ↦ (u n).fn_mem) hsum
  let f : NormSp h := NormSp.mk _ (hmem (fun n ↦ NormSp.fn (u n)) (fun n ↦ (u n).fn_mem) hsum)
  refine ⟨f, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have htail := ENNReal.tendsto_sum_nat_add (fun n ↦ p (NormSp.fn (u n))) hsum
  have hbound : ∀ n, p (NormSp.fn (f - ∑ i ∈ Finset.range n, u i)) ≤
      ∑' k, p (NormSp.fn (u (k + n))) := by
    intro n
    have hpart : ∀ m, p (NormSp.fn (∑ i ∈ Finset.range m, u (i + n))) ≤
        ∑' k, p (NormSp.fn (u (k + n))) := by
      intro m
      refine le_trans ?_ (_root_.sum_le_tsum (Finset.range m))
      induction m with
      | zero =>
        have := h.smul_le 0 0 S.zero_mem
        simpa using this
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add]
        exact (h.add_le _ (NormSp.fn_mem _) _ (u (m + n)).fn_mem).trans (add_le_add ih le_rfl)
    refine le_trans (hfatou (fun m ↦ NormSp.fn (∑ i ∈ Finset.range m, u (i + n))) _
      (fun m ↦ NormSp.fn_mem _) (NormSp.fn_mem _) fun x ↦ ?_)
      (liminf_le_of_frequently_le' (Frequently.of_forall hpart))
    have hxn : Summable fun i ↦ NormSp.fn (u (i + n)) x := (summable_nat_add_iff n).2 (hx x)
    have e : NormSp.fn (f - ∑ i ∈ Finset.range n, u i) x = ∑' i, NormSp.fn (u (i + n)) x := by
      rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, sub_eq_iff_eq_add']
      exact ((hx x).sum_add_tsum_nat_add n).symm
    rw [e]
    simp only [map_sum, Finset.sum_apply]
    exact hxn.hasSum.tendsto_sum_nat
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le) hbound)
  refine h0.congr fun n ↦ ?_
  have e : (p (NormSp.fn (f - ∑ i ∈ Finset.range n, u i))).toReal =
      ‖f - ∑ i ∈ Finset.range n, u i‖ := rfl
  exact e.trans (norm_sub_rev f (∑ i ∈ Finset.range n, u i))

/-- Point evaluations are continuous. -/
private theorem NormSp.continuous_eval {h : IsNormOn S p} (x : α) :
    Continuous fun f : NormSp h ↦ NormSp.fn f x :=
  by
  obtain ⟨C, hC⟩ := h.exists_le x
  let l : NormSp h →ₗ[ℂ] ℂ := (LinearMap.proj x).comp NormSp.fn
  refine (l.mkContinuous C fun f ↦ ?_).continuous
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (h.lt_top _ f.fn_mem).ne)
    (hC _ f.fn_mem)
  rwa [ENNReal.toReal_mul, toReal_eNorm] at this

end Banach

section Interpolation

variable {V Λ : Set X} {N D : (X → ℂ) → ℝ≥0∞}

/-- The holomorphic functions on `V`, extended by zero, with finite norm. -/
private def holoSpace [OpensMeasurableSpace X] (hV : IsOpen V)
    (hN : IsLatticeNorm V (MeasOn V) N) : Submodule ℂ (X → ℂ) where
  carrier := {f | (∀ x ∉ V, f x = 0) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ N f < ⊤}
  zero_mem' := by
    have hm : MeasOn V (0 : X → ℂ) := by
      simp only [MeasOn, Pi.zero_def, indicator_zero, measurable_const]
    have h0 := hN.smul_le 0 0 hm
    rw [zero_smul, eNorm_zero, zero_mul] at h0
    exact ⟨fun _ _ ↦ rfl, mdifferentiableOn_const, lt_of_le_of_lt h0 ENNReal.zero_lt_top⟩
  add_mem' {f g} hf hg := by
    have hm : ∀ u : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u V → MeasOn V u := fun u hu ↦ by
      classical
      exact hu.continuousOn.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const
        hV.measurableSet
    exact ⟨fun x hx ↦ by rw [Pi.add_apply, hf.1 x hx, hg.1 x hx, add_zero], hf.2.1.add hg.2.1,
      lt_of_le_of_lt (hN.add_le f g (hm f hf.2.1) (hm g hg.2.1))
        (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩)⟩
  smul_mem' c f hf := by
    have hm : MeasOn V f := by
      classical
      exact hf.2.1.continuousOn.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const
        hV.measurableSet
    exact ⟨fun x hx ↦ by rw [Pi.smul_apply, hf.1 x hx, smul_zero], hf.2.1.const_smul c,
      lt_of_le_of_lt (hN.smul_le c f hm) (ENNReal.mul_lt_top eNorm_lt_top hf.2.2)⟩

/-- The data on `Λ`, extended by zero, with finite norm. -/
private def dataSpace {Λ₀ : Set X} (Λ : Set X) (hD : IsLatticeNorm Λ₀ (fun _ ↦ True) D) :
    Submodule ℂ (X → ℂ) where
  carrier := {v | (∀ x ∉ Λ, v x = 0) ∧ D v < ⊤}
  zero_mem' := by
    have h0 := hD.smul_le 0 0 trivial
    rw [zero_smul, eNorm_zero, zero_mul] at h0
    exact ⟨fun _ _ ↦ rfl, lt_of_le_of_lt h0 ENNReal.zero_lt_top⟩
  add_mem' {f g} hf hg :=
    ⟨fun x hx ↦ by rw [Pi.add_apply, hf.1 x hx, hg.1 x hx, add_zero],
      lt_of_le_of_lt (hD.add_le f g trivial trivial) (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩
  smul_mem' c f hf :=
    ⟨fun x hx ↦ by rw [Pi.smul_apply, hf.1 x hx, smul_zero],
      lt_of_le_of_lt (hD.smul_le c f trivial) (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

variable [OpensMeasurableSpace X]

/-- Holomorphic functions on an open set are measurable on it. -/
private theorem measOn_of_mdifferentiableOn (hV : IsOpen V) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V) : MeasOn V f := by
  classical
  exact hf.continuousOn.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const hV.measurableSet

/-- A weighted norm is a norm on the space of holomorphic functions. -/
private theorem isNormOn_holoSpace (hV : IsOpen V) (hN : IsWeightedNorm V N) :
    IsNormOn (holoSpace hV hN.toIsLatticeNorm) N where
  lt_top f hf := hf.2.2
  add_le f hf g hg := hN.add_le f g (measOn_of_mdifferentiableOn hV hf.2.1)
    (measOn_of_mdifferentiableOn hV hg.2.1)
  smul_le c f hf := hN.smul_le c f (measOn_of_mdifferentiableOn hV hf.2.1)
  exists_le x := by
    by_cases hx : x ∈ V
    · obtain ⟨C, hC⟩ := hN.exists_le V Subset.rfl hV {x} (singleton_subset_iff.2 hx)
        isCompact_singleton
      refine ⟨C, fun f hf ↦ ?_⟩
      have e : V.indicator f = f := indicator_eq_self.2 fun y hy ↦
        by_contra fun h ↦ hy (hf.1 y h)
      simpa only [e] using hC f hf.2.1 x rfl
    · exact ⟨0, fun f hf ↦ by simp [hf.1 x hx]⟩

/-- A series of holomorphic functions with summable norms has a holomorphic sum. -/
private theorem mdifferentiableOn_tsum [IsManifold 𝓘(ℂ) 1 X] (hV : IsOpen V)
    (hN : IsWeightedNorm V N) {u : ℕ → X → ℂ} (hu : ∀ n, u n ∈ holoSpace hV hN.toIsLatticeNorm)
    (hs : ∑' n, N (u n) ≠ ⊤) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ ∑' n, u n x) V := by
  intro x hx
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  set U := e.target ∩ e.symm ⁻¹' V
  have hUo : IsOpen U := e.isOpen_inter_preimage_symm hV
  have hxU : e x ∈ U := ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo _ hxU
  have hBU : closedBall (e x) (r / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hrU
  set K := e.symm '' closedBall (e x) (r / 2)
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun z hz ↦ (hBU hz).1)
  have hKV : K ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hBU hz).2
  obtain ⟨C, hC⟩ := hN.exists_le V Subset.rfl hV K hKV hKc
  have hbound : ∀ n, ∀ z ∈ ball (e x) (r / 2), ‖u n (e.symm z)‖ ≤ C * (N (u n)).toReal := by
    intro n z hz
    have hn := hu n
    have hi : V.indicator (u n) = u n := indicator_eq_self.2 fun y hy ↦
      by_contra fun h ↦ hy (hn.1 y h)
    have h1 := hC (u n) hn.2.1 _ ⟨z, ball_subset_closedBall hz, rfl⟩
    rw [hi] at h1
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hn.2.2.ne) h1
    rwa [ENNReal.toReal_mul, toReal_eNorm] at this
  have hsum : Summable fun n ↦ (C : ℝ) * (N (u n)).toReal := (ENNReal.summable_toReal hs).mul_left _
  have hunif := tendstoUniformlyOn_tsum_nat hsum hbound
  have hdiff : ∀ n, DifferentiableOn ℂ (u n ∘ e.symm) U := fun n ↦
    mdifferentiableOn_iff_differentiableOn.1 ((hu n).2.1.comp
      ((mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ x)).mono inter_subset_left)
      inter_subset_right)
  have hF : DifferentiableOn ℂ (fun z ↦ ∑' n, u n (e.symm z)) (ball (e x) (r / 2)) := by
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun m ↦ ?_)
      isOpen_ball
    refine DifferentiableOn.fun_sum fun n _ ↦ (hdiff n).mono ?_
    exact ball_subset_closedBall.trans hBU
  have hat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((fun z ↦ ∑' n, u n (e.symm z)) ∘ e) x :=
    (hF.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_self (half_pos hr)))).mdifferentiableAt.comp x
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hxe)
  refine hat.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

end Interpolation

/-- The space of holomorphic functions of finite weighted norm is complete. -/
private theorem completeSpace_holoSpace [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] {V : Set X}
    (hV : IsOpen V) {N : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm V N)
    (hE : IsNormOn (holoSpace hV hN.toIsLatticeNorm) N) : CompleteSpace (NormSp hE) := by
    refine NormSp.completeSpace (fun u hu hs ↦ ?_) fun F f hF hf hlim ↦
      hN.fatou F f (fun n ↦ measOn_of_mdifferentiableOn hV (hF n).2.1)
        (measOn_of_mdifferentiableOn hV hf.2.1) fun x _ ↦ hlim x
    have hmd := mdifferentiableOn_tsum hV hN hu hs
    have hx := hE.summable hu hs
    refine ⟨fun x hxV ↦ by simp [fun n ↦ (hu n).1 x hxV], hmd, ?_⟩
    have hpart : ∀ m, (fun x ↦ ∑ n ∈ Finset.range m, u n x) ∈
        holoSpace hV hN.toIsLatticeNorm ∧
        N (fun x ↦ ∑ n ∈ Finset.range m, u n x) ≤ ∑' n, N (u n) := by
      intro m
      have hmem : ∀ k, (fun x ↦ ∑ n ∈ Finset.range k, u n x) ∈
          holoSpace hV hN.toIsLatticeNorm := fun k ↦ by
        rw [show (fun x ↦ ∑ n ∈ Finset.range k, u n x) = ∑ n ∈ Finset.range k, u n from
          funext fun x ↦ (Finset.sum_apply x _ _).symm]
        exact sum_mem fun n _ ↦ hu n
      refine ⟨hmem m, le_trans ?_ (_root_.sum_le_tsum (Finset.range m))⟩
      induction m with
      | zero =>
        have := hE.smul_le 0 0 (Submodule.zero_mem _)
        simpa [← Pi.zero_def] using this
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        exact (hE.add_le _ (hmem m) _ (hu m)).trans (add_le_add ih le_rfl)
    refine lt_of_le_of_lt ?_ hs.lt_top
    exact le_trans (hN.fatou _ _ (fun m ↦ measOn_of_mdifferentiableOn hV (hpart m).1.2.1)
      (measOn_of_mdifferentiableOn hV hmd) fun x _ ↦ (hx x).hasSum.tendsto_sum_nat)
      (liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦ (hpart m).2))

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- The space of data of finite norm is complete. -/
private theorem completeSpace_dataSpace {Λ Λ₀ : Set X} {D : (X → ℂ) → ℝ≥0∞} (hD : IsDataNorm Λ₀ D)
    (hY : IsNormOn (dataSpace Λ hD.toIsLatticeNorm) D) : CompleteSpace (NormSp hY) := by
    refine NormSp.completeSpace (fun u hu hs ↦ ?_) fun F f _ _ hlim ↦
      hD.fatou F f (fun _ ↦ trivial) trivial fun x _ ↦ hlim x
    have hx := hY.summable hu hs
    refine ⟨fun x hxΛ ↦ by simp [fun n ↦ (hu n).1 x hxΛ], ?_⟩
    have hpart : ∀ m, D (∑ n ∈ Finset.range m, u n) ≤ ∑' n, D (u n) := by
      intro m
      refine le_trans ?_ (_root_.sum_le_tsum (Finset.range m))
      induction m with
      | zero =>
        have := hY.smul_le 0 0 (Submodule.zero_mem _)
        simpa using this
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (hD.add_le _ _ trivial trivial).trans (add_le_add ih le_rfl)
    refine lt_of_le_of_lt ?_ hs.lt_top
    refine le_trans (hD.fatou (fun m ↦ ∑ n ∈ Finset.range m, u n) _ (fun _ ↦ trivial) trivial
      fun x _ ↦ ?_) (liminf_le_of_frequently_le' (Frequently.of_forall hpart))
    simp only [Finset.sum_apply]
    exact (hx x).hasSum.tendsto_sum_nat

/-- I1: the constant of interpolation. -/
theorem IsInterpN.exists_const [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] {V Λ Λ₀ : Set X}
    (hV : IsOpen V) {N D : (X → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm V N) (hD : IsDataNorm Λ₀ D) (h₀ : Λ ⊆ Λ₀) (hΛ : Λ ⊆ V)
    (h : IsInterpN V N Λ D) : ∃ K : ℝ≥0, ∀ v : X → ℂ, D (Λ.indicator v) < ⊤ →
      ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ (∀ l ∈ Λ, f l = v l) ∧
        N (V.indicator f) ≤ K * D (Λ.indicator v) := by
  have hE := isNormOn_holoSpace hV hN
  have hY : IsNormOn (dataSpace Λ hD.toIsLatticeNorm) D :=
    { lt_top := fun v hv ↦ hv.2
      add_le := fun f _ g _ ↦ hD.add_le f g trivial trivial
      smul_le := fun c f _ ↦ hD.smul_le c f trivial
      exists_le := fun x ↦ by
        by_cases hx : x ∈ Λ
        · obtain ⟨C, hC⟩ := hD.exists_le x (h₀ hx)
          exact ⟨C, fun v _ ↦ hC v⟩
        · exact ⟨0, fun v hv ↦ by simp [hv.1 x hx]⟩ }
  have _ := completeSpace_holoSpace hV hN hE
  have _ := completeSpace_dataSpace hD hY
  -- the pairs of a function and its values on `Λ`
  let W : Submodule ℂ (NormSp hE × NormSp hY) :=
    { carrier := {w | ∀ l ∈ Λ, NormSp.fn w.1 l = NormSp.fn w.2 l}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun ha hb l hl ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, ha l hl, hb l hl]
      smul_mem' := fun c _ ha l hl ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, ha l hl] }
  have hWc : IsClosed (W : Set (NormSp hE × NormSp hY)) := by
    have e : (W : Set (NormSp hE × NormSp hY)) =
        ⋂ l ∈ Λ, {w | NormSp.fn w.1 l = NormSp.fn w.2 l} := by
      ext w
      rw [mem_iInter₂]
      rfl
    rw [e]
    exact isClosed_biInter fun l _ ↦ isClosed_eq ((NormSp.continuous_eval l).comp continuous_fst)
      ((NormSp.continuous_eval l).comp continuous_snd)
  have _ : CompleteSpace W := hWc.completeSpace_coe
  let π : W →L[ℂ] NormSp hY := (ContinuousLinearMap.snd ℂ _ _).comp W.subtypeL
  have hπ : Function.Surjective π := by
    intro v
    have hvS : NormSp.fn v ∈ dataSpace Λ hD.toIsLatticeNorm := v.fn_mem
    have hv : Λ.indicator (NormSp.fn v) = NormSp.fn v := indicator_eq_self.2 fun y hy ↦
      by_contra fun h' ↦ hy (hvS.1 y h')
    obtain ⟨f, hf, hfN, hfv⟩ := h (NormSp.fn v) (by rw [hv]; exact hvS.2)
    have hfE : V.indicator f ∈ holoSpace hV hN.toIsLatticeNorm :=
      ⟨fun x hx ↦ indicator_of_notMem hx f,
        hf.congr fun x hx ↦ indicator_of_mem hx f, hfN⟩
    refine ⟨⟨(NormSp.mk _ hfE, v), fun l hl ↦ ?_⟩, rfl⟩
    change V.indicator f l = NormSp.fn v l
    rw [indicator_of_mem (hΛ hl), hfv l hl]
  obtain ⟨C, hC, hpre⟩ := π.exists_preimage_norm_le hπ
  refine ⟨C.toNNReal, fun v hv ↦ ?_⟩
  have hvY : Λ.indicator v ∈ dataSpace Λ hD.toIsLatticeNorm :=
    ⟨fun x hx ↦ indicator_of_notMem hx v, hv⟩
  obtain ⟨w, hw, hwn⟩ := hpre (NormSp.mk _ hvY)
  set f : NormSp hE := (w : NormSp hE × NormSp hY).1 with hf
  have hfS : NormSp.fn f ∈ holoSpace hV hN.toIsLatticeNorm := f.fn_mem
  have hi : V.indicator (NormSp.fn f) = NormSp.fn f := indicator_eq_self.2 fun y hy ↦
    by_contra fun h' ↦ hy (hfS.1 y h')
  refine ⟨NormSp.fn f, hfS.2.1, fun l hl ↦ ?_, ?_⟩
  · rw [hf, w.property l hl]
    change NormSp.fn (π w) l = v l
    rw [hw]
    exact indicator_of_mem hl v
  · have h1 : ‖f‖ ≤ C * ‖(NormSp.mk _ hvY : NormSp hY)‖ :=
      (norm_fst_le (w : NormSp hE × NormSp hY)).trans hwn
    have h2 := ENNReal.ofReal_le_ofReal h1
    change ENNReal.ofReal (N (NormSp.fn f)).toReal ≤
      ENNReal.ofReal (C * (D (Λ.indicator v)).toReal) at h2
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hfS.2.2.ne,
      ENNReal.ofReal_toReal hv.ne] at h2
    rw [hi]
    exact h2

end FRS
