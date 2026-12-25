/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Forms.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth functions and forms, the equation `∂̄u = ω`, partitions of unity (blueprint M01)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The density of the metric changes with the chart by the modulus of the derivative of the
transition map. -/
theorem hypDensity_change {V : Set X}
    {e e' : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) (he' : e' ∈ charts X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    hypDensity V e x = hypDensity V e' x * ENNReal.ofReal ‖deriv (e' ∘ e.symm) (e x)‖ := by
  set k := ‖deriv (e' ∘ e.symm) (e x)‖
  have hk : 0 < k := norm_pos_iff.2 (deriv_transition_ne_zero he he' hx hx')
  have h0 : ENNReal.ofReal k ≠ 0 := by simpa using hk
  have hinv : ‖deriv (e ∘ e'.symm) (e' x)‖ = k⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← norm_mul, deriv_transition_mul_inv he he' hx hx', norm_one]
  rw [mul_comm]
  simp_rw [hypDensity, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine iInf_congr fun f ↦ iInf_congr fun hf ↦ iInf_congr fun hf0 ↦ ?_
  have hf' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f 0 :=
    hf.1.mdifferentiableAt (ball_mem_nhds _ one_pos)
  have hx0 : f 0 ∈ e'.source := hf0 ▸ hx'
  have hd : DifferentiableAt ℂ (e' ∘ f) 0 :=
    (((contMDiffOn_of_mem_maximalAtlas he').mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e'.open_source.mem_nhds hx0) |>.comp 0 hf').differentiableAt
  have hp : (e' ∘ f) 0 = e' x := by simp [hf0]
  have hcomp : (e ∘ e'.symm) ∘ (e' ∘ f) =ᶠ[𝓝 0] e ∘ f := by
    filter_upwards [hf'.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hx0)] with w hw
    simp only [Function.comp_apply, e'.left_inv hw]
  have hderiv : ‖deriv (e ∘ f) 0‖ = k⁻¹ * ‖deriv (e' ∘ f) 0‖ := by
    rw [← hcomp.deriv_eq, deriv_comp _ (hp ▸ differentiableAt_transition he' he hx' hx) hd,
      norm_mul, hp, hinv]
  rw [hderiv, ENNReal.ofReal_mul (inv_nonneg.2 hk.le), ENNReal.ofReal_inv_of_pos hk,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top))
      (Or.inl (ENNReal.inv_ne_top.2 h0)), inv_inv, mul_assoc]

section Smooth
variable [IsManifold 𝓘(ℂ) 1 X] {U V : Set X} {u v a : X → ℂ} {ω η : Form01 X}

/-- A complex manifold is a real smooth manifold. -/
private theorem isManifold_real : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) X :=
  IsManifold.restrictScalars_of_ne_zero _ one_ne_zero inferInstance

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Holomorphic charts are real smooth charts. -/
private theorem mem_maximalAtlas_real {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) X :=
  IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero _ one_ne_zero he

/-- A function is smooth on an open set if and only if it is smooth in every chart. -/
theorem isSmoothOn_iff (hU : IsOpen U) : IsSmoothOn U u ↔ ∀ e ∈ charts X,
    ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := by
  have := isManifold_real (X := X)
  constructor
  · intro h e he
    rw [← contMDiffOn_iff_contDiffOn]
    exact h.comp ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real he)).mono
      inter_subset_left) inter_subset_right
  · intro h x hx
    set e := chartAt ℂ x
    have he : e ∈ charts X := IsManifold.chart_mem_maximalAtlas x
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) ((u ∘ e.symm) ∘ e)
        (e.source ∩ U) :=
      (h e he).contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas
        (mem_maximalAtlas_real he)).mono inter_subset_left) fun y hy ↦
        ⟨e.map_source hy.1, by simpa [e.left_inv hy.1] using hy.2⟩
    have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) u (e.source ∩ U) :=
      h1.congr fun y hy ↦ by simp [e.left_inv hy.1]
    exact (h2.contMDiffAt ((e.open_source.inter hU).mem_nhds
      ⟨mem_chart_source ℂ x, hx⟩)).contMDiffWithinAt

/-- A holomorphic function is real smooth. -/
theorem _root_.MDifferentiableOn.isSmoothOn (hU : IsOpen U)
    (h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u U) : IsSmoothOn U u := by
  refine (isSmoothOn_iff hU).2 fun e he ↦ ?_
  have hd : DifferentiableOn ℂ (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := fun z hz ↦
    (differentiableAt_comp_symm he hU h hz.1 hz.2).differentiableWithinAt
  exact (hd.contDiffOn (e.isOpen_inter_preimage_symm hU)).restrict_scalars ℝ

namespace Form01

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A form is smooth on `U` if near each point of `U` it is smooth in some chart. -/
theorem isSmoothOn_of_chart (hU : IsOpen U) (h : ∀ x ∈ U, ∃ e ∈ charts X, x ∈ e.source ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (ω.coeff e ∘ e.symm) (e x)) : ω.IsSmoothOn U := by
  intro e' he'
  refine (e'.isOpen_inter_preimage_symm hU).contDiffOn_iff.2 fun z hz ↦ ?_
  set x := e'.symm z
  have hx' : x ∈ e'.source := e'.map_target hz.1
  have hzx : e' x = z := e'.right_inv hz.1
  obtain ⟨e, he, hx, hc⟩ := h x hz.2
  rw [← hzx]
  set φ := e ∘ e'.symm
  have hO : IsOpen (e'.target ∩ e'.symm ⁻¹' e.source) :=
    e'.isOpen_inter_preimage_symm e.open_source
  have hmem : e' x ∈ e'.target ∩ e'.symm ⁻¹' e.source :=
    ⟨e'.map_source hx', by simpa [e'.left_inv hx'] using hx⟩
  have hφd : DifferentiableOn ℂ φ (e'.target ∩ e'.symm ⁻¹' e.source) := fun w hw ↦ by
    have := differentiableAt_transition he' he (e'.map_target hw.1) hw.2
    rw [e'.right_inv hw.1] at this
    exact this.differentiableWithinAt
  have hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ (e' x) :=
    ((hφd.contDiffOn hO).contDiffAt (hO.mem_nhds hmem)).restrict_scalars ℝ
  have hφ' : ContDiffAt ℝ (⊤ : ℕ∞) (deriv φ) (e' x) :=
    (((hφd.deriv hO).contDiffOn hO).contDiffAt (hO.mem_nhds hmem)).restrict_scalars ℝ
  have hpt : φ (e' x) = e x := by simp [φ, e'.left_inv hx']
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) ((ω.coeff e ∘ e.symm) ∘ φ) (e' x) :=
    ContDiffAt.comp (e' x) (by rwa [hpt]) hφ
  have hconj : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ conj (deriv φ w)) (e' x) :=
    Complex.conjCLE.contDiff.contDiffAt.comp (e' x) hφ'
  refine (hg.mul hconj).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hmem] with w hw
  have := ω.change e' he' e he (e'.symm w) (e'.map_target hw.1) hw.2
  rw [e'.right_inv hw.1] at this
  simpa only [Function.comp_apply, φ, e.left_inv hw.2, Pi.mul_apply] using this

/-- Smoothness of a form is a local property. -/
theorem isSmoothOn_of_locally (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ ω.IsSmoothOn O) : ω.IsSmoothOn U := by
  refine isSmoothOn_of_chart hU fun x hx ↦ ?_
  obtain ⟨O, hO, hxO, hs⟩ := h x hx
  have he : chartAt ℂ x ∈ charts X := IsManifold.chart_mem_maximalAtlas x
  have hx' := mem_chart_source ℂ x
  refine ⟨_, he, hx', (hs _ he).contDiffAt
    (((chartAt ℂ x).isOpen_inter_preimage_symm hO).mem_nhds ⟨(chartAt ℂ x).map_source hx', ?_⟩)⟩
  simpa [(chartAt ℂ x).left_inv hx'] using hxO

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A form smooth on a set is smooth on its subsets. -/
theorem IsSmoothOn.mono (h : ω.IsSmoothOn V) (hUV : U ⊆ V) : ω.IsSmoothOn U :=
  fun e he ↦ ContDiffOn.mono (h e he) (inter_subset_inter_right _ (preimage_mono hUV))

/-- `∂̄u` of a smooth function is a smooth form. -/
theorem isSmoothOn_dbar (hU : IsOpen U) (h : FRS.IsSmoothOn U u) : (dbar u).IsSmoothOn U := by
  intro e he
  have hΩ : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  refine (AnalysisToolkit.contDiffOn_dbar (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) hΩ
    ((isSmoothOn_iff hU).1 h e he) le_rfl).congr fun z hz ↦ ?_
  simp only [dbar, Function.comp_apply, e.right_inv hz.1]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The sum of smooth forms is smooth. -/
theorem IsSmoothOn.add (h : ω.IsSmoothOn U) (h' : η.IsSmoothOn U) : (ω + η).IsSmoothOn U :=
  fun e he ↦ ContDiffOn.add (h e he) (h' e he)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The difference of smooth forms is smooth. -/
theorem IsSmoothOn.sub (h : ω.IsSmoothOn U) (h' : η.IsSmoothOn U) : (ω - η).IsSmoothOn U :=
  fun e he ↦ ContDiffOn.sub (h e he) (h' e he)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A finite sum of smooth forms is smooth. -/
theorem IsSmoothOn.sum {ι : Type} {s : Finset ι} {ω : ι → Form01 X}
    (h : ∀ i ∈ s, (ω i).IsSmoothOn U) : (∑ i ∈ s, ω i).IsSmoothOn U := fun e he ↦
  (ContDiffOn.sum fun i hi ↦ h i hi e he).congr fun _ _ ↦ by
    simp only [Function.comp_apply, coeff_sum]

/-- The product of a smooth function and a smooth form is smooth. -/
theorem IsSmoothOn.mulFun (hU : IsOpen U) (ha : FRS.IsSmoothOn U a) (h : ω.IsSmoothOn U) :
    (ω.mulFun a).IsSmoothOn U :=
  fun e he ↦ ContDiffOn.mul ((isSmoothOn_iff hU).1 ha e he) (h e he)

/-- Near each point the factors are smooth, or the product is zero. -/
theorem isSmoothOn_mulFun_of_locally (hU : IsOpen U) (h : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧
    ((FRS.IsSmoothOn O a ∧ ω.IsSmoothOn O) ∨
      ∀ y ∈ O, ∀ e ∈ charts X, y ∈ e.source → a y * ω.coeff e y = 0)) :
    (ω.mulFun a).IsSmoothOn U := by
  refine isSmoothOn_of_locally hU fun x hx ↦ ?_
  obtain ⟨O, hO, hxO, h1 | h0⟩ := h x hx
  · exact ⟨O, hO, hxO, h1.2.mulFun hO h1.1⟩
  · exact ⟨O, hO, hxO, fun e he ↦ (contDiffOn_const (c := (0 : ℂ))).congr fun z hz ↦
      h0 _ hz.2 e he (e.map_target hz.1)⟩

/-- The length of a form, computed in any chart around the point. -/
theorem length_eq {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {x : X} (hx : x ∈ e.source) :
    ω.length V x = ENNReal.ofReal ‖ω.coeff e x‖ / hypDensity V e x := by
  have h0 : chartAt ℂ x ∈ charts X := IsManifold.chart_mem_maximalAtlas x
  have h0x := mem_chart_source ℂ x
  have hk := deriv_transition_ne_zero h0 he h0x hx
  rw [length, ω.change _ h0 e he x h0x hx, hypDensity_change h0 he h0x hx, norm_mul,
    RCLike.norm_conj, ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.mul_div_mul_right _ _ (by simpa using hk) ENNReal.ofReal_ne_top

end Form01

/-- A smooth function solves `∂̄u = ∂̄u`. -/
theorem IsSmoothOn.isDbarSol (hU : IsOpen U) (h : IsSmoothOn U u) :
    IsDbarSol U u (Form01.dbar u) := fun e he x hx ↦ by
  refine ⟨(((isSmoothOn_iff hU).1 h e he).contDiffAt ((e.isOpen_inter_preimage_symm hU).mem_nhds
    ⟨e.map_source hx.1, ?_⟩)).differentiableAt (by simp), rfl⟩
  simpa [e.left_inv hx.1] using hx.2

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Solutions of `∂̄u = ω` add. -/
theorem IsDbarSol.add (h : IsDbarSol U u ω) (h' : IsDbarSol U v η) :
    IsDbarSol U (u + v) (ω + η) := fun e he x hx ↦ by
  obtain ⟨hu, hu'⟩ := h e he x hx
  obtain ⟨hv, hv'⟩ := h' e he x hx
  refine ⟨hu.add hv, ?_⟩
  change AnalysisToolkit.dbar (fun z ↦ (u ∘ e.symm) z + (v ∘ e.symm) z) (e x) =
    ω.coeff e x + η.coeff e x
  rw [AnalysisToolkit.dbar_add hu hv, hu', hv']

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Solutions of `∂̄u = ω` subtract. -/
theorem IsDbarSol.sub (h : IsDbarSol U u ω) (h' : IsDbarSol U v η) :
    IsDbarSol U (u - v) (ω - η) := fun e he x hx ↦ by
  obtain ⟨hu, hu'⟩ := h e he x hx
  obtain ⟨hv, hv'⟩ := h' e he x hx
  refine ⟨hu.sub hv, ?_⟩
  change AnalysisToolkit.dbar (fun z ↦ (u ∘ e.symm) z - (v ∘ e.symm) z) (e x) =
    ω.coeff e x - η.coeff e x
  rw [AnalysisToolkit.dbar_sub hu hv, hu', hv']

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Multiplying a solution of `∂̄u = ω` by a holomorphic function. -/
theorem IsDbarSol.holo_mul (hU : IsOpen U) (ha : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a U)
    (h : IsDbarSol U u ω) : IsDbarSol U (a * u) (ω.mulFun a) := fun e he x hx ↦ by
  obtain ⟨hu, hu'⟩ := h e he x hx
  have hc : DifferentiableAt ℂ (a ∘ e.symm) (e x) :=
    differentiableAt_comp_symm he hU ha (e.map_source hx.1)
      (by simpa [e.left_inv hx.1] using hx.2)
  refine ⟨(hc.restrictScalars ℝ).mul hu, ?_⟩
  change AnalysisToolkit.dbar (fun z ↦ (a ∘ e.symm) z * (u ∘ e.symm) z) (e x) =
    a x * ω.coeff e x
  rw [AnalysisToolkit.dbar_mul (hc.restrictScalars ℝ) hu,
    AnalysisToolkit.dbar_eq_zero_of_differentiableAt hc, hu', zero_mul, zero_add,
    Function.comp_apply, e.left_inv hx.1]

/-- The solutions of `∂̄u = 0` are the holomorphic functions. -/
theorem isDbarSol_zero_iff (hU : IsOpen U) :
    IsDbarSol U u 0 ↔ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u U := by
  constructor
  · intro h x hx
    set e := chartAt ℂ x
    have he : e ∈ charts X := IsManifold.chart_mem_maximalAtlas x
    have hxs : x ∈ e.source := mem_chart_source ℂ x
    obtain ⟨hr, h0⟩ := h e he x ⟨hxs, hx⟩
    have hc : DifferentiableAt ℂ (u ∘ e.symm) (e x) :=
      (AnalysisToolkit.differentiableAt_iff_dbar_eq_zero hr).2 h0
    exact (mdifferentiableAt_of_comp_symm he hxs hc).mdifferentiableWithinAt
  · intro h e he x hx
    have hc : DifferentiableAt ℂ (u ∘ e.symm) (e x) :=
      differentiableAt_comp_symm he hU h (e.map_source hx.1)
        (by simpa [e.left_inv hx.1] using hx.2)
    exact ⟨hc.restrictScalars ℝ, AnalysisToolkit.dbar_eq_zero_of_differentiableAt hc⟩

/-- A partition of unity near a compact set; `X` need not be `σ`-compact. -/
theorem exists_partition_of_isCompact [T2Space X] {L : Set X} (hL : IsCompact L) {ι : Type}
    [Fintype ι] {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) (hLU : L ⊆ ⋃ a, U a) :
    ∃ χ : ι → X → ℝ, (∀ a, IsSmoothOn univ fun x ↦ (χ a x : ℂ)) ∧ (∀ a x, 0 ≤ χ a x) ∧
      (∀ x, ∑ a, χ a x ≤ 1) ∧ (∀ a, tsupport (χ a) ⊆ U a) ∧
      ∃ O, IsOpen O ∧ L ⊆ O ∧ ∀ x ∈ O, ∑ a, χ a x = 1 := by
  classical
  have := isManifold_real (X := X)
  have bump : ∀ x : L, ∃ (a : ι) (b : SmoothBumpFunction 𝓘(ℝ, ℂ) (x : X)), tsupport b ⊆ U a := by
    intro x
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hLU x.property)
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) (x : X)).mem_iff.1
      ((hU a).mem_nhds ha)
    exact ⟨a, b, hb⟩
  choose A b hb using bump
  obtain ⟨t, ht⟩ := hL.elim_nhds_subcover' 
    (fun x hx ↦ interior {y | b ⟨x, hx⟩ y = 1})
    fun x hx ↦ interior_mem_nhds.2 (b ⟨x, hx⟩).eventuallyEq_one
  let c : Fin t.card → L := fun k ↦ t.equivFin.symm k
  set B : Fin t.card → X → ℝ := fun k x ↦ b (c k) x
  set g : Fin t.card → X → ℝ := fun k x ↦ B k x * ∏ l with l < k, (1 - B l x)
  have hB : ∀ k x, 0 ≤ B k x ∧ B k x ≤ 1 := fun k x ↦ ⟨(b (c k)).nonneg, (b (c k)).le_one⟩
  have hg0 : ∀ k x, 0 ≤ g k x := fun k x ↦
    mul_nonneg (hB k x).1 (Finset.prod_nonneg fun l _ ↦ sub_nonneg.2 (hB l x).2)
  have hsum : ∀ x, ∑ k, g k x = 1 - ∏ k, (1 - B k x) := fun x ↦ by
    rw [Finset.prod_one_sub_ordered]
    exact (sub_sub_cancel _ _).symm
  set χ : ι → X → ℝ := fun a x ↦ ∑ k with A (c k) = a, g k x
  have htot : ∀ x, ∑ a, χ a x = ∑ k, g k x := fun x ↦
    Finset.sum_fiberwise _ (fun k ↦ A (c k)) fun k ↦ g k x
  have hBs : ∀ k, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (B k) :=
    fun k ↦ (b (c k)).contMDiff
  have hχs : ∀ a, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (χ a) := fun a ↦
    ContMDiff.sum fun k _ ↦ (hBs k).mul
      (contMDiff_finsetProd fun l _ ↦ contMDiff_const.sub (hBs l))
  refine ⟨χ, fun a ↦ (Complex.ofRealCLM.contDiff.contMDiff.comp (hχs a)).contMDiffOn,
    fun a x ↦ Finset.sum_nonneg fun k _ ↦ hg0 k x, fun x ↦ ?_, fun a ↦ ?_,
    ⋃ k, interior {y | B k y = 1}, isOpen_iUnion fun _ ↦ isOpen_interior, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [htot, hsum, sub_le_self_iff]
    exact Finset.prod_nonneg fun k _ ↦ sub_nonneg.2 (hB k x).2
  · have hcl : IsClosed (⋃ k ∈ Finset.univ.filter fun k ↦ A (c k) = a, tsupport (B k)) :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_tsupport _
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans (iUnion₂_subset fun k hk ↦ ?_)
    · obtain ⟨k, hk, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact mem_iUnion₂.2 ⟨k, hk, subset_closure (left_ne_zero_of_mul h0)⟩
    · rw [← (Finset.mem_filter.1 hk).2]
      exact hb (c k)
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    refine mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, ?_⟩
    have hc : c (t.equivFin ⟨y, hy⟩) = y := by simp [c]
    change x ∈ interior {z | b (c (t.equivFin ⟨y, hy⟩)) z = 1}
    rwa [hc]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    have h1 : B k x = 1 := interior_subset hk
    rw [htot, hsum, Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h1, sub_self]), sub_zero]
end Smooth

end FRS
