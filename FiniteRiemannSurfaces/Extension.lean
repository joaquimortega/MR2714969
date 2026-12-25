/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeightTools

/-!
# Weights on the discs attached to the ends: Definition 8 (blueprint M08)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit InnerProductSpace
open scoped Manifold ENNReal NNReal ComplexConjugate Laplacian

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- A weight on the unit disc whose Laplacian is bounded above and below with respect to the
hyperbolic area. -/
structure IsDiscWeight (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  /-- `φ` is a subharmonic weight with Laplacian `μ`. -/
  weight : IsSubharmonicWeight (ball 0 1) φ μ
  /-- The Laplacian is comparable to the hyperbolic area. -/
  bounds : ∃ a b : ℝ, 0 < a ∧ ENNReal.ofReal a • hyperbolicArea ≤ μ ∧
    μ ≤ ENNReal.ofReal b • hyperbolicArea

/-- Definition 8. -/
structure IsAssociatedWeight (S : FiniteSurface X) (i : Fin S.numEnds) (φ : X → ℝ) (μ : Measure X)
    (φ' : ℂ → ℝ) (μ' : Measure ℂ) : Prop extends IsDiscWeight φ' μ' where
  /-- The two weights differ by a bounded function near the end. -/
  abs_sub_le : ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ x ∈ S.funnel i t, |φ' (S.collar i x) - φ x| ≤ C
  /-- The two weights have the same Laplacian near the end. -/
  measure_eq : ∃ s ∈ Ioo (S.inner i) 1,
    μ'.restrict {ζ | s < ‖ζ‖} = (μ.restrict (S.funnel i s)).map (S.collar i)

/-- A weight is continuous on the set where it is a weight. -/
theorem IsWeight.continuousOn {V : Set X} {φ : X → ℝ} {μ : Measure X}
    (h : IsWeight V φ μ) (hV : IsOpen V) :
    ContinuousOn φ V := by
  intro x hx
  set e := chartAt ℂ x
  have hx' : x ∈ e.source := mem_chart_source ℂ x
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' V) := e.isOpen_inter_preimage_symm hV
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source hx', by simpa [e.left_inv hx'] using hx⟩
  have hc := (h.2 e (chart_mem_atlas ℂ x)).continuousOn.continuousAt (hO.mem_nhds hmem)
  refine ((hc.comp (e.continuousAt hx')).congr ?_).continuousWithinAt
  filter_upwards [e.open_source.mem_nhds hx'] with y hy
  simp [e.left_inv hy]

/-- M08, E3: a weight is a weight in every chart of the maximal atlas. -/
theorem IsWeight.of_mem_maximalAtlas [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X]
    {S : Set X} (hS : IsOpen S) {φ : X → ℝ} {μ : Measure X} (h : IsWeight S φ μ)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    IsSubharmonicWeight (e.target ∩ e.symm ⁻¹' S) (φ ∘ e.symm) ((μ.restrict e.source).map e) := by
  refine isSubharmonicWeight_of_local (map_chart_compl hS h.1 e) fun ζ hζ ↦ ?_
  set e' := chartAt ℂ (e.symm ζ)
  have hm' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas _
  obtain ⟨τ, hτ, hτ', hsrc, htar, happ, hmeas⟩ := exists_transition hS he hm'
  have h' := (h.2 e' (chart_mem_atlas ℂ _)).mono τ.open_target htar
  have h'' := isSubharmonicWeight_comp τ hτ hτ' h'
  rw [Measure.restrict_restrict τ.open_target.measurableSet, inter_self, hmeas μ] at h''
  refine ⟨τ.source, τ.open_source, ?_, hsrc ▸ inter_subset_left, h''.congr fun z hz ↦ ?_⟩
  · rw [hsrc]
    exact ⟨hζ, mem_chart_source ℂ _⟩
  · have hz' := hz
    rw [hsrc] at hz'
    have h1 : e.symm z ∈ e'.source := hz'.2
    simp only [Function.comp_apply, happ z hz, e'.left_inv h1]

/-! ### The unit disc -/

/-- The unit disc as a finite surface, inside `ℂ`. -/
noncomputable def unitDisc (ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) : FiniteSurface ℂ where
  carrier := ball 0 1
  isOpen_carrier := isOpen_ball
  isConnected_carrier := (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 one_pos)
  numEnds := 1
  numEnds_pos := one_pos
  inner := fun _ ↦ ρ
  inner_mem := fun _ ↦ hρ
  collar := fun _ ↦ OpenPartialHomeomorph.ofSet {ζ | ρ < ‖ζ‖ ∧ ‖ζ‖ < ρ⁻¹}
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  collar_mem := fun _ ↦ StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _
    (ofSet_mem_contDiffGroupoid _)
  collar_target := fun _ ↦ rfl
  mem_carrier_iff := fun _ _ _ ↦ mem_ball_zero_iff
  frontier_eq := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    ext z
    simp only [mem_sphere_zero_iff_norm, mem_iUnion]
    refine ⟨fun h ↦ ⟨0, ⟨?_, ?_⟩, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    · rw [h]; exact hρ.2
    · rw [h]; exact (one_lt_inv₀ hρ.1).2 hρ.2
  disjoint_collar := fun i j h ↦ (h (Subsingleton.elim (α := Fin 1) i j)).elim

/-- In the unit disc a weight is a subharmonic weight in the sense of the library. -/
theorem isWeight_ball_iff {φ : ℂ → ℝ} {μ : Measure ℂ} :
    IsWeight (ball (0 : ℂ) 1) φ μ ↔ IsSubharmonicWeight (ball 0 1) φ μ := by
  have key : ∀ e ∈ atlas ℂ ℂ, e = OpenPartialHomeomorph.refl ℂ := fun e he ↦ by
    simpa using he
  have h1 : (OpenPartialHomeomorph.refl ℂ).target ∩
      (OpenPartialHomeomorph.refl ℂ).symm ⁻¹' ball (0 : ℂ) 1 = ball 0 1 := by simp
  have h2 : (μ.restrict (OpenPartialHomeomorph.refl ℂ).source).map (OpenPartialHomeomorph.refl ℂ)
      = μ := by simp
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨h.measure_compl, fun e he ↦ ?_⟩⟩
  · have := h.2 (OpenPartialHomeomorph.refl ℂ) (by simp)
    rw [h1, h2] at this
    simpa using this
  · rw [key e he, h1, h2]
    simpa using h

/-- In the unit disc the Laplacian is bounded if and only if it is comparable with the hyperbolic
area. -/
theorem hasBoundedLaplacian_ball_iff {μ : Measure ℂ} :
    HasBoundedLaplacian (ball (0 : ℂ) 1) μ ↔ ∃ a b : ℝ, 0 < a ∧
      ENNReal.ofReal a • hyperbolicArea ≤ μ ∧ μ ≤ ENNReal.ofReal b • hyperbolicArea := by
  have h1 : (OpenPartialHomeomorph.refl ℂ).target ∩
      (OpenPartialHomeomorph.refl ℂ).symm ⁻¹' ball (0 : ℂ) 1 = ball 0 1 := by simp
  have h2 : (μ.restrict (OpenPartialHomeomorph.refl ℂ).source).map (OpenPartialHomeomorph.refl ℂ)
      = μ := by simp
  have hA : (volume.restrict (ball (0 : ℂ) 1)).withDensity (fun ζ ↦
        hypDensity (ball (0 : ℂ) 1) (OpenPartialHomeomorph.refl ℂ)
          ((OpenPartialHomeomorph.refl ℂ).symm ζ) ^ 2)
      = (4 : ℝ≥0∞) • hyperbolicArea := by
    rw [hyperbolicArea, ← withDensity_smul' _ _ (by norm_num)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    have h : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    have h0 : 0 < 1 - ‖ζ‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one h
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq,
      hypDensity_ball_zero_one h, ← ENNReal.ofReal_pow (by positivity), Pi.smul_apply,
      smul_eq_mul, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  constructor
  · rintro ⟨c, C, hc, h⟩
    have h' := h (OpenPartialHomeomorph.refl ℂ) (by simp)
    simp only at h'
    rw [h1, h2, hA] at h'
    refine ⟨c * 4, C * 4, by positivity, ?_, ?_⟩
    · rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat,
        mul_smul]
      exact h'.1
    · rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat,
        mul_smul]
      exact h'.2
  · rintro ⟨a, b, ha, hl, hu⟩
    refine ⟨(a / 4).toNNReal, (b / 4).toNNReal, Real.toNNReal_pos.2 (by positivity),
      fun e he ↦ ?_⟩
    have : e = OpenPartialHomeomorph.refl ℂ := by simpa using he
    subst this
    simp only
    rw [h1, h2, hA]
    have key : ∀ x : ℝ, ((x / 4).toNNReal : ℝ≥0∞) * 4 = ENNReal.ofReal x := fun x ↦ by
      rw [← ENNReal.ofReal, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul' (by norm_num),
        div_mul_cancel₀ x (by norm_num)]
    have key' : ∀ x : ℝ, (x / 4).toNNReal • ((4 : ℝ≥0∞) • hyperbolicArea)
        = ENNReal.ofReal x • hyperbolicArea := fun x ↦ by
      rw [← key x, mul_smul]
      rfl
    rw [key', key']
    exact ⟨hl, hu⟩

/-- A disc weight is associated to itself on the unit disc. -/
theorem IsDiscWeight.isAssociatedWeight_unitDisc {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {φ : ℂ → ℝ}
    {μ : Measure ℂ} (h : IsDiscWeight φ μ) (i : Fin (unitDisc ρ hρ).numEnds) :
    IsAssociatedWeight (unitDisc ρ hρ) i φ μ φ μ := by
  refine ⟨h, fun t _ ↦ ⟨0, fun x _ ↦ ?_⟩, ?_⟩
  · have : (unitDisc ρ hρ).collar i x = x := rfl
    rw [this, sub_self, abs_zero]
  obtain ⟨s, hs, hs1⟩ := exists_between hρ.2
  refine ⟨s, ⟨hs, hs1⟩, ?_⟩
  have h1 : (1 : ℝ) < ρ⁻¹ := (one_lt_inv₀ hρ.1).2 hρ.2
  have hf : (unitDisc ρ hρ).funnel i s = {ζ : ℂ | s < ‖ζ‖} ∩ ball 0 1 := by
    ext x
    change ((ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹) ∧ s < ‖x‖ ∧ ‖x‖ < 1) ↔ s < ‖x‖ ∧ x ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hs.trans h.1, h.2.trans h1⟩, h⟩⟩
  have hc : ((unitDisc ρ hρ).collar i : ℂ → ℂ) = id := rfl
  have hD : μ.restrict (ball 0 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem h.weight.measure_compl
  rw [hc, Measure.map_id, hf, ← Measure.restrict_restrict
    (isOpen_lt continuous_const continuous_norm).measurableSet, hD]

/-! ### Comparison of the hyperbolic area with the area -/

/-- The hyperbolic area dominates the area in the disc. -/
private theorem volume_restrict_le_hyperbolicArea {s : Set ℂ} (hs : s ⊆ ball 0 1)
    (hm : MeasurableSet s) : volume.restrict s ≤ hyperbolicArea.restrict s := by
  rw [hyperbolicArea, restrict_withDensity hm, Measure.restrict_restrict_of_subset hs]
  conv_lhs => rw [← withDensity_one (μ := volume.restrict s)]
  refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  have h := mem_ball_zero_iff.1 (hs hz)
  have h0 : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one h
  rw [Pi.one_apply, ENNReal.one_le_ofReal]
  exact one_le_pow₀ ((one_le_inv₀ h0).2 (by linarith [sq_nonneg ‖z‖]))

/-- On a disc of radius `ρ < 1` the hyperbolic area is bounded by a multiple of the area. -/
private theorem hyperbolicArea_restrict_le {s : Set ℂ} {ρ : ℝ} (hρ : ρ < 1)
    (hs : ∀ z ∈ s, ‖z‖ ≤ ρ) (hm : MeasurableSet s) :
    hyperbolicArea.restrict s ≤ ENNReal.ofReal ((1 - ρ ^ 2)⁻¹ ^ 2) • volume.restrict s := by
  have hsub : s ⊆ ball 0 1 := fun z hz ↦ mem_ball_zero_iff.2 ((hs z hz).trans_lt hρ)
  rw [hyperbolicArea, restrict_withDensity hm, Measure.restrict_restrict_of_subset hsub,
    ← withDensity_const]
  refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  have h0 : 0 < 1 - ‖z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ((hs z hz).trans_lt hρ)
  have h1 : ‖z‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hs z hz) 2
  have hρ0 : 0 ≤ ρ := (norm_nonneg z).trans (hs z hz)
  have h2 : 0 < 1 - ρ ^ 2 := sub_pos.2 (pow_lt_one₀ hρ0 hρ two_ne_zero)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.2 h0.le)
    (inv_anti₀ h2 (by linarith)) 2)

/-- The hyperbolic area of a compact subset of the disc is finite. -/
private theorem hyperbolicArea_lt_top {K : Set ℂ} (hK : K ⊆ ball 0 1) (hKc : IsCompact K) :
    hyperbolicArea K < ∞ := by
  obtain ⟨ρ, hρ, hKρ⟩ := exists_pos_lt_subset_ball one_pos hKc.isClosed hK
  have h := hyperbolicArea_restrict_le hρ.2
    (fun z hz ↦ (mem_ball_zero_iff.1 (hKρ hz)).le) hKc.measurableSet K
  rw [Measure.restrict_apply_self, smul_apply, Measure.restrict_apply_self] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.measure_lt_top)

/-- The hyperbolic area is carried by the disc. -/
private theorem hyperbolicArea_compl : hyperbolicArea (ball (0 : ℂ) 1)ᶜ = 0 :=
  ae_mem_ball_hyperbolicArea

/-- The annulus `{r < |ζ| < 1}` is open. -/
private theorem isOpen_annulus (r : ℝ) : IsOpen {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Restricting the hyperbolic area outside a disc is restricting it to an annulus. -/
private theorem hyperbolicArea_restrict_annulus (r : ℝ) :
    hyperbolicArea.restrict {ζ | r < ‖ζ‖}
      = hyperbolicArea.restrict {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  refine Measure.restrict_congr_set (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_mem_ball_hyperbolicArea] with z hz
  exact ⟨fun h ↦ ⟨h, mem_ball_zero_iff.1 hz⟩, fun h ↦ h.1⟩

/-- A weight on an annulus whose measure is bounded by the hyperbolic area is locally
Lipschitz. -/
private theorem locallyLipschitzOn_annulus {r₀ b : ℝ} {f : ℂ → ℝ} {ν : Measure ℂ}
    (hf : IsSubharmonicWeight {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} f ν)
    (hu : ν ≤ ENNReal.ofReal b • hyperbolicArea) :
    LocallyLipschitzOn {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} f := by
  refine locallyLipschitzOn_of_isSubharmonicWeight hf fun z hz ↦ ?_
  have hz' : r₀ < ‖z‖ ∧ ‖z‖ < 1 := hz
  set R := min (‖z‖ - r₀) (1 - ‖z‖) / 2 with hR
  have hR0 : 0 < R := half_pos (lt_min (sub_pos.2 hz'.1) (sub_pos.2 hz'.2))
  have h1 : R ≤ (‖z‖ - r₀) / 2 := by rw [hR]; gcongr; exact min_le_left _ _
  have h2 : R ≤ (1 - ‖z‖) / 2 := by rw [hR]; gcongr; exact min_le_right _ _
  have hn : ∀ w ∈ ball z R, r₀ < ‖w‖ ∧ ‖w‖ ≤ ‖z‖ + R := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have e1 := norm_sub_norm_le z w
    have e2 := norm_sub_norm_le w z
    rw [norm_sub_rev] at e1
    have := hz'.1
    exact ⟨by linarith, by linarith⟩
  have hρ : ‖z‖ + R < 1 := by linarith [hz'.2]
  refine ⟨R, hR0, (b.toNNReal * ((1 - (‖z‖ + R) ^ 2)⁻¹ ^ 2).toNNReal),
    fun w hw ↦ ⟨(hn w hw).1, (hn w hw).2.trans_lt hρ⟩, ?_⟩
  refine (Measure.restrict_mono subset_rfl hu).trans ?_
  rw [Measure.restrict_smul]
  refine (IsOrderedSMul.smul_le_smul le_rfl (hyperbolicArea_restrict_le hρ (fun w hw ↦ (hn w hw).2)
    measurableSet_ball)).trans ?_
  rw [smul_smul]
  exact IsOrderedSMul.smul_le_smul le_rfl Measure.restrict_le_self

/-- A smooth function on the plane whose Laplacian is a nonnegative radial kernel, bounded below
on `{|ζ| < r₂}` and zero off `{|ζ| < r₃}`. -/
private theorem exists_convexifier {r₂ r₃ : ℝ} (hr₂ : 0 < r₂) (h23 : r₂ < r₃) :
    ∃ ψ k : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ z, Δ ψ z = k z) ∧ Continuous k ∧
      (∀ z, 0 ≤ k z) ∧ (∀ z, k z ≤ (Real.pi * r₂ ^ 2)⁻¹) ∧
      (∀ z : ℂ, ‖z‖ < r₂ → (Real.pi * r₃ ^ 2)⁻¹ ≤ k z) ∧ ∀ z : ℂ, r₃ ≤ ‖z‖ → k z = 0 := by
  have hr₃ : 0 < r₃ := hr₂.trans h23
  have h23s : r₂ ^ 2 < r₃ ^ 2 := pow_lt_pow_left₀ h23 hr₂.le two_ne_zero
  set p := averagingProfile (r₂ ^ 2) (r₃ ^ 2) with hpdef
  have hp : IsRadialProfile p (r₃ ^ 2) :=
    isRadialProfile_averagingProfile (pow_pos hr₂ 2) h23s
  set ψ : ℂ → ℝ := fun ζ ↦ -(4 * Real.pi)⁻¹ * regularizedNegLog p (r₃ ^ 2) (‖ζ‖ ^ 2)
  set k : ℂ → ℝ := averagingKernel (r₂ ^ 2) (r₃ ^ 2) with hkdef
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_const.mul (hp.contDiff_regularizedNegLog.comp (contDiff_norm_sq ℝ))
  have hΔψ : ∀ z, Δ ψ z = k z := by
    intro z
    have h1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ regularizedNegLog p (r₃ ^ 2) (‖w‖ ^ 2)) z :=
      ((hp.contDiff_regularizedNegLog.of_le (WithTop.coe_le_coe.2 le_top)).comp
        (contDiff_norm_sq ℝ)).contDiffAt
    have h2 : Δ (fun w : ℂ ↦ regularizedNegLog p (r₃ ^ 2) (‖w‖ ^ 2)) z
        = -(4 * Real.pi) * radialKernel p z := by
      simpa using hp.laplacian_regularizedNegLog_norm_sub_sq 0 z
    rw [show ψ = (-(4 * Real.pi)⁻¹) •
        fun w : ℂ ↦ regularizedNegLog p (r₃ ^ 2) (‖w‖ ^ 2) from rfl,
      InnerProductSpace.laplacian_smul _ h1, h2, smul_eq_mul, hkdef, averagingKernel, ← hpdef]
    field_simp
  refine ⟨ψ, k, hψ, hΔψ, (contDiff_averagingKernel _ _).continuous, fun z ↦ ?_,
    averagingKernel_le (pow_pos hr₂ 2) h23s, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hkdef, averagingKernel]
    exact hp.radialKernel_nonneg z
  · have h := indicator_le_averagingKernel (pow_pos hr₂ 2) h23s z
    rwa [Real.sqrt_sq hr₂.le, indicator_of_mem (mem_ball_zero_iff.2 hz), Pi.one_apply,
      mul_one] at h
  · rw [hkdef, averagingKernel]
    exact hp.radialKernel_eq_zero (pow_le_pow_left₀ hr₃.le hz 2)

/-- The lower bound of the measure of the extended weight. -/
private theorem lower_bound_extension {r₀ r₂ a : ℝ} (h02 : r₀ < r₂) (hr₂ : 0 < r₂)
    (hr₂1 : r₂ < 1) (ha : 0 < a) {ν : Measure ℂ}
    (hl : ENNReal.ofReal a • hyperbolicArea.restrict {ζ | r₀ < ‖ζ‖} ≤ ν) {χ g : ℂ → ℝ}
    (hχ1 : ∀ ζ : ℂ, r₂ ≤ ‖ζ‖ → χ ζ = 1)
    (hg1 : ∀ z : ℂ, ‖z‖ < r₂ → 1 ≤ g z) :
    ∃ a' : ℝ, 0 < a' ∧ ENNReal.ofReal a' • hyperbolicArea
      ≤ ν.withDensity (fun z ↦ ENNReal.ofReal (χ z))
        + (volume.restrict (ball 0 1)).withDensity fun z ↦ ENNReal.ofReal (g z) := by
  set ν₁ : Measure ℂ := ν.withDensity fun z ↦ ENNReal.ofReal (χ z) with hν₁
  set ν₂ : Measure ℂ := (volume.restrict (ball 0 1)).withDensity
    fun z ↦ ENNReal.ofReal (g z) with hν₂
  set a' : ℝ := min a ((1 - r₂ ^ 2) ^ 2)
  have hr₂s : 0 < 1 - r₂ ^ 2 := sub_pos.2 (pow_lt_one₀ hr₂.le hr₂1 two_ne_zero)
  have ha'0 : 0 < a' := lt_min ha (pow_pos hr₂s 2)
  refine ⟨a', ha'0, ?_⟩
  set s : Set ℂ := ball 0 r₂ with hs
  have hsm : MeasurableSet s := measurableSet_ball
  have h1 : (ENNReal.ofReal a' • hyperbolicArea).restrict s ≤ (ν₁ + ν₂).restrict s := by
    rw [Measure.restrict_smul]
    have e1 : hyperbolicArea.restrict s
        ≤ ENNReal.ofReal ((1 - r₂ ^ 2)⁻¹ ^ 2) • volume.restrict s :=
      hyperbolicArea_restrict_le hr₂1 (fun z hz ↦ (mem_ball_zero_iff.1 hz).le) hsm
    have e2 : ENNReal.ofReal a' * ENNReal.ofReal ((1 - r₂ ^ 2)⁻¹ ^ 2) ≤ 1 := by
      rw [← ENNReal.ofReal_mul ha'0.le, ENNReal.ofReal_le_one, inv_pow,
        mul_inv_le_iff₀ (pow_pos hr₂s 2), one_mul]
      exact min_le_right _ _
    have e3 : volume.restrict s ≤ ν₂.restrict s := by
      rw [hν₂, restrict_withDensity hsm,
        Measure.restrict_restrict_of_subset (show s ⊆ ball 0 1 from ball_subset_ball hr₂1.le)]
      conv_lhs => rw [← withDensity_one (μ := volume.restrict s)]
      refine withDensity_mono ?_
      filter_upwards [ae_restrict_mem hsm] with z hz
      exact ENNReal.one_le_ofReal.2 (hg1 z (mem_ball_zero_iff.1 hz))
    calc ENNReal.ofReal a' • hyperbolicArea.restrict s
        ≤ ENNReal.ofReal a' • (ENNReal.ofReal ((1 - r₂ ^ 2)⁻¹ ^ 2) • volume.restrict s) :=
          IsOrderedSMul.smul_le_smul le_rfl e1
      _ ≤ (1 : ℝ≥0∞) • volume.restrict s := by
          rw [smul_smul]
          exact IsOrderedSMul.smul_le_smul e2 le_rfl
      _ ≤ ν₂.restrict s := by rwa [one_smul]
      _ ≤ (ν₁ + ν₂).restrict s :=
          Measure.restrict_mono subset_rfl (Measure.le_add_left le_rfl)
  have h2 : (ENNReal.ofReal a' • hyperbolicArea).restrict sᶜ ≤ (ν₁ + ν₂).restrict sᶜ := by
    have hsub : sᶜ ⊆ {ζ : ℂ | r₀ < ‖ζ‖} := fun z hz ↦ by
      rw [hs, mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
      exact h02.trans_le hz
    have e1 : ν₁.restrict sᶜ = ν.restrict sᶜ := by
      rw [hν₁, restrict_withDensity hsm.compl]
      conv_rhs => rw [← withDensity_one (μ := ν.restrict sᶜ)]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem hsm.compl] with z hz
      rw [hs, mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
      rw [hχ1 z hz, ENNReal.ofReal_one, Pi.one_apply]
    have e2 := Measure.restrict_mono (subset_refl sᶜ) hl
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hsub] at e2
    rw [Measure.restrict_smul]
    refine (IsOrderedSMul.smul_le_smul (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl).trans
      (e2.trans ?_)
    rw [← e1]
    exact Measure.restrict_mono subset_rfl (Measure.le_add_right le_rfl)
  rw [← Measure.restrict_add_restrict_compl (μ := ENNReal.ofReal a' • hyperbolicArea) hsm,
    ← Measure.restrict_add_restrict_compl (μ := ν₁ + ν₂) hsm]
  exact add_le_add h1 h2

/-! ### E6₀: extension of a weight given near the circle -/

/-- Two functions which differ by a bounded function near the circle, and whose difference is
continuous on a compact annulus, differ by a bounded function on the whole annulus. -/
private theorem exists_abs_sub_le_of_annulus {F G : ℂ → ℝ} {t r : ℝ}
    (hc : ContinuousOn (fun z ↦ F z - G z) (closedBall 0 r ∩ {z | t ≤ ‖z‖}))
    (h : ∃ C : ℝ, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → |F z - G z| ≤ C) :
    ∃ C : ℝ, ∀ z : ℂ, t < ‖z‖ → ‖z‖ < 1 → |F z - G z| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := h
  obtain ⟨C₂, hC₂⟩ := ((isCompact_closedBall (0 : ℂ) r).inter_right
    (isClosed_le continuous_const continuous_norm)).exists_bound_of_continuousOn hc
  refine ⟨max C₁ C₂, fun z hz hz1 ↦ ?_⟩
  rcases le_or_gt ‖z‖ r with h | h
  · exact (hC₂ z ⟨mem_closedBall_zero_iff.2 h, hz.le⟩).trans (le_max_right _ _)
  · exact (hC₁ z h hz1).trans (le_max_left _ _)

/-- A smooth radial cut-off which vanishes for `‖ζ‖ ≤ r₁` and equals `1` for `‖ζ‖ ≥ r₂`. -/
private theorem exists_radial_cutoff {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ ζ : ℂ, ‖ζ‖ ≤ r₁ → χ ζ = 0) ∧
      (∀ ζ : ℂ, r₂ ≤ ‖ζ‖ → χ ζ = 1) ∧ ∀ ζ, 0 ≤ χ ζ ∧ χ ζ ≤ 1 := by
  have h12s : r₁ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ h₁₂ h₁.le two_ne_zero
  have hr₂ : 0 < r₂ := h₁.trans h₁₂
  refine ⟨fun ζ ↦ 1 - smoothCutoff (r₁ ^ 2) (r₂ ^ 2) (‖ζ‖ ^ 2),
    contDiff_const.sub ((contDiff_smoothCutoff _ _).comp (contDiff_norm_sq ℝ)),
    fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun ζ ↦ ?_⟩
  · simp only
    rw [smoothCutoff_of_le h12s (pow_le_pow_left₀ (norm_nonneg _) hζ 2), sub_self]
  · simp only
    rw [smoothCutoff_of_ge h12s (pow_le_pow_left₀ hr₂.le hζ 2), sub_zero]
  · have h := smoothCutoff_mem_Icc (r₁ ^ 2) (r₂ ^ 2) (‖ζ‖ ^ 2)
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The weak equation for a cut-off `χ f` corrected by `M ψ`: if `χ f` satisfies the product
rule with the remainder `q` and `Δψ = k`, then the Riesz measure of `χ f + M ψ` is
`χ ν + (q + M k) dA`. -/
private theorem integral_cutoff_add_mul_laplacian {χ f q ψ k η : ℂ → ℝ} {ν : Measure ℂ}
    {M Q : ℝ} (hχ : Continuous χ) (hχ0 : ∀ z, 0 ≤ χ z)
    (hχf : ContinuousOn (fun z ↦ χ z * f z) (ball 0 1)) (hqm : Measurable q) (hQ : ∀ z, |q z| ≤ Q)
    (hg0 : ∀ᵐ z : ℂ, 0 ≤ q z + M * k z) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hΔψ : ∀ z, Δ ψ z = k z)
    (hkc : Continuous k) (hk0 : ∀ z, 0 ≤ k z)
    (hfin : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K →
      (ν.withDensity (fun z ↦ ENNReal.ofReal (χ z))
        + (volume.restrict (ball 0 1)).withDensity fun z ↦ ENNReal.ofReal (q z + M * k z)) K < ∞)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ ball 0 1)
    (hprod : ∫ z, χ z * f z * Δ η z = (∫ z, χ z * η z ∂ν) + ∫ z, q z * η z) :
    ∫ z, (χ z * f z + M * ψ z) * Δ η z
      = ∫ z, η z ∂(ν.withDensity (fun z ↦ ENNReal.ofReal (χ z))
        + (volume.restrict (ball 0 1)).withDensity fun z ↦ ENNReal.ofReal (q z + M * k z)) := by
  set D : Set ℂ := ball 0 1
  set g : ℂ → ℝ := fun z ↦ q z + M * k z with hgdef
  set ν₁ : Measure ℂ := ν.withDensity fun z ↦ ENNReal.ofReal (χ z) with hν₁
  set ν₂ : Measure ℂ := (volume.restrict D).withDensity fun z ↦ ENNReal.ofReal (g z) with hν₂
  have hgm : Measurable g := hqm.add (hkc.measurable.const_mul M)
  have hΔηc : Continuous (Δ η) :=
    (hη.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  have I1 : Integrable fun z ↦ χ z * f z * Δ η z := by
    refine (ContinuousOn.continuous_of_tsupport_subset (f := fun z ↦ χ z * f z * Δ η z)
      (s := D) (hχf.mul hΔηc.continuousOn) isOpen_ball ?_).integrable_of_hasCompactSupport
      hηc.laplacian.mul_left
    exact ((tsupport_mul_subset_right (f := fun z ↦ χ z * f z)).trans
      (TauCeti.tsupport_laplacian_subset _)).trans hηs
  have I2 : Integrable fun z ↦ ψ z * Δ η z :=
    (hψ.continuous.mul hΔηc).integrable_of_hasCompactSupport hηc.laplacian.mul_left
  have hψeq : ∫ z, ψ z * Δ η z = ∫ z, k z * η z := by
    have hw := isSubharmonicWeight_of_contDiffOn isOpen_univ
      (u := ψ) (hψ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
      (fun z _ ↦ by rw [hΔψ]; exact hk0 z)
    rw [hw.integral_mul_laplacian η hη hηc (subset_univ _), Measure.restrict_univ,
      integral_withDensity_eq_integral_toReal_smul
        (by simp_rw [hΔψ]; exact hkc.measurable.ennreal_ofReal)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun z ↦ by
      simp only [hΔψ, ENNReal.toReal_ofReal (hk0 z), smul_eq_mul])
  have hηint : Integrable η (ν₁ + ν₂) :=
    hη.continuous.integrable_of_measure_tsupport_lt_top hηc (hfin _ hηs hηc.isCompact)
  have J1 : ∫ z, η z ∂ν₁ = ∫ z, χ z * η z ∂ν := by
    rw [hν₁, integral_withDensity_eq_integral_toReal_smul
      hχ.measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun z ↦ by
      simp only [ENNReal.toReal_ofReal (hχ0 z), smul_eq_mul])
  have J2 : ∫ z, η z ∂ν₂ = ∫ z, g z * η z := by
    rw [hν₂, integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        (f := fun z ↦ g z * η z) fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hηs h), mul_zero]]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hg0] with z hz
    rw [ENNReal.toReal_ofReal hz, smul_eq_mul]
  have I3 : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
  have I4 : Integrable fun z ↦ q z * η z :=
    I3.bdd_mul hqm.aestronglyMeasurable (.of_forall fun z ↦ hQ z)
  have I5 : Integrable fun z ↦ k z * η z :=
    (hkc.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left
  have J3 : ∫ z, g z * η z = (∫ z, q z * η z) + M * ∫ z, k z * η z := by
    rw [← integral_const_mul, ← integral_add I4 (I5.const_mul M)]
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [hgdef]; ring)
  have J4 : ∫ z, (χ z * f z + M * ψ z) * Δ η z
      = (∫ z, χ z * f z * Δ η z) + M * ∫ z, ψ z * Δ η z := by
    rw [← integral_const_mul, ← integral_add I1 (I2.const_mul M)]
    exact integral_congr_ae (.of_forall fun z ↦ by ring)
  rw [J4, hprod, hψeq,
    integral_add_measure (hηint.mono_measure (Measure.le_add_right le_rfl))
      (hηint.mono_measure (Measure.le_add_left le_rfl)), J1, J2, J3]
  ring

/-- Where the cut-off is `1` and the correction vanishes, the new measure is the old one. -/
private theorem restrict_add_withDensity_eq {χ g : ℂ → ℝ} {ν : Measure ℂ} {s D : Set ℂ}
    (hs : MeasurableSet s) (hχ : ∀ z ∈ s, χ z = 1) (hg : ∀ z ∈ s, g z = 0) :
    (ν.withDensity (fun z ↦ ENNReal.ofReal (χ z))
      + (volume.restrict D).withDensity fun z ↦ ENNReal.ofReal (g z)).restrict s
      = ν.restrict s := by
  have e1 : (ν.withDensity fun z ↦ ENNReal.ofReal (χ z)).restrict s = ν.restrict s := by
    rw [restrict_withDensity hs]
    conv_rhs => rw [← withDensity_one (μ := ν.restrict s)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hs] with z hz
    rw [hχ z hz, ENNReal.ofReal_one, Pi.one_apply]
  have e2 : ((volume.restrict D).withDensity fun z ↦ ENNReal.ofReal (g z)).restrict s = 0 := by
    rw [restrict_withDensity hs]
    conv_rhs => rw [← withDensity_zero (μ := (volume.restrict D).restrict s)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hs] with z hz
    rw [hg z hz, ENNReal.ofReal_zero, Pi.zero_apply]
  rw [Measure.restrict_add, e1, e2, add_zero]

/-- A cut-off of `f` plus a bounded correction differs from `f` by a bounded function on every
annulus `{t < |ζ| < 1}` with `t > r₀`. -/
private theorem exists_abs_cutoff_add_sub_le {χ f ψ : ℂ → ℝ} {r₀ r₂ t M : ℝ}
    (hf : ContinuousOn f {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}) (hr₂ : r₂ < 1)
    (hχ1 : ∀ ζ : ℂ, r₂ ≤ ‖ζ‖ → χ ζ = 1) (hχI : ∀ ζ, 0 ≤ χ ζ ∧ χ ζ ≤ 1) (hψ : Continuous ψ)
    (hM : 0 ≤ M) (ht : r₀ < t) :
    ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 → |χ ζ * f ζ + M * ψ ζ - f ζ| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hψ.continuousOn
  set K : Set ℂ := closedBall 0 r₂ ∩ {z | t ≤ ‖z‖}
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 r₂).inter_right (isClosed_le continuous_const continuous_norm)
  have hKΩ : K ⊆ {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} := fun z hz ↦
    ⟨ht.trans_le hz.2, (mem_closedBall_zero_iff.1 hz.1).trans_lt hr₂⟩
  obtain ⟨C₂, hC₂⟩ := hKc.exists_bound_of_continuousOn (hf.mono hKΩ)
  refine ⟨max C₂ 0 + M * C₁, fun z hz hz1 ↦ ?_⟩
  have h1 : |(χ z - 1) * f z| ≤ max C₂ 0 := by
    rcases le_or_gt r₂ ‖z‖ with h | h
    · rw [hχ1 z h, sub_self, zero_mul, abs_zero]
      exact le_max_right _ _
    · have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.2 h.le, hz.le⟩
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((hC₂ z hzK).trans (le_max_left _ _))
      rw [abs_le]
      exact ⟨by linarith [(hχI z).1], by linarith [(hχI z).2]⟩
  have h2 : |M * ψ z| ≤ M * C₁ := by
    rw [abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left (hC₁ z (mem_closedBall_zero_iff.2 hz1.le)) hM
  have h3 : χ z * f z + M * ψ z - f z = (χ z - 1) * f z + M * ψ z := by ring
  rw [h3]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- M08, E6₀: a weight that is given only on `{r₀ < |ζ| < 1}`. -/
theorem exists_discWeight_of_annulus {r₀ r₃ a b : ℝ} (h₀ : 0 < r₀) (h₃ : r₀ < r₃) (h₁ : r₃ < 1)
    (ha : 0 < a) {f : ℂ → ℝ} {ν : Measure ℂ}
    (hf : IsSubharmonicWeight {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} f ν)
    (hl : ENNReal.ofReal a • hyperbolicArea.restrict {ζ | r₀ < ‖ζ‖} ≤ ν)
    (hu : ν ≤ ENNReal.ofReal b • hyperbolicArea) :
    ∃ φ' μ', IsDiscWeight φ' μ' ∧ μ'.restrict {ζ | r₃ < ‖ζ‖} = ν.restrict {ζ | r₃ < ‖ζ‖} ∧
      ∀ t, r₀ < t → ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 → |φ' ζ - f ζ| ≤ C := by
  set Ω : Set ℂ := {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hΩ : IsOpen Ω := isOpen_annulus r₀
  obtain ⟨r₁, h01, h13⟩ := exists_between h₃
  obtain ⟨r₂, h12, h23⟩ := exists_between h13
  have hr₁ : 0 < r₁ := h₀.trans h01
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hr₃ : 0 < r₃ := hr₂.trans h23
  have hr₂1 : r₂ < 1 := h23.trans h₁
  have hlip : LocallyLipschitzOn Ω f := locallyLipschitzOn_annulus hf hu
  -- the cut-off and the weak product rule
  obtain ⟨χ, hχ, hχ0, hχ1, hχI⟩ := exists_radial_cutoff hr₁ h12
  obtain ⟨q, Q, hqm, hQ, hq0, hprod⟩ :=
    exists_weak_product_rule h₀ h01 h12 hr₂1 hf hlip hχ hχ0 hχ1
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0)
  obtain ⟨ψ, k, hψ, hΔψ, hkc, hk0, hk1, hkl, hkz⟩ := exists_convexifier hr₂ h23
  -- the new weight
  set M : ℝ := Real.pi * r₃ ^ 2 * (Q + 1) with hM
  have hM0 : 0 ≤ M := by positivity
  set g : ℂ → ℝ := fun z ↦ q z + M * k z with hgdef
  set G : ℝ := Q + M * (Real.pi * r₂ ^ 2)⁻¹
  have hG0 : 0 ≤ G := by positivity
  have hgG : ∀ z, |g z| ≤ G := fun z ↦ by
    refine (abs_add_le _ _).trans (add_le_add (hQ z) ?_)
    rw [abs_of_nonneg (mul_nonneg hM0 (hk0 z))]
    exact mul_le_mul_of_nonneg_left (hk1 z) hM0
  have hg1 : ∀ z : ℂ, ‖z‖ < r₂ → 1 ≤ g z := fun z hz ↦ by
    have h1 : Q + 1 ≤ M * k z := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hkl z hz) hM0)
      rw [hM]
      field_simp
    have h2 := (abs_le.1 (hQ z)).1
    simp only [hgdef]
    linarith
  have hg0 : ∀ᵐ z : ℂ, 0 ≤ g z := by
    have hs : ∀ᵐ z : ℂ, z ∉ sphere (0 : ℂ) r₂ :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 r₂)
    filter_upwards [hs] with z hz
    rcases lt_trichotomy ‖z‖ r₂ with h | h | h
    · exact zero_le_one.trans (hg1 z h)
    · exact (hz (mem_sphere_zero_iff_norm.2 h)).elim
    · simp only [hgdef, hq0 z (Or.inr h), zero_add]
      exact mul_nonneg hM0 (hk0 z)
  set D : Set ℂ := ball 0 1
  set ν₁ : Measure ℂ := ν.withDensity fun z ↦ ENNReal.ofReal (χ z)
  set ν₂ : Measure ℂ := (volume.restrict D).withDensity fun z ↦ ENNReal.ofReal (g z)
  -- the bounds
  have hν₁le : ν₁ ≤ ν := by
    conv_rhs => rw [← withDensity_one (μ := ν)]
    refine withDensity_mono (.of_forall fun z ↦ ?_)
    exact ENNReal.ofReal_le_one.2 (hχI z).2
  have hupper : ν₁ + ν₂ ≤ ENNReal.ofReal (max b 0 + G) • hyperbolicArea := by
    rw [ENNReal.ofReal_add (le_max_right _ _) hG0, add_smul]
    refine add_le_add ?_ ?_
    · exact (hν₁le.trans hu).trans
        (IsOrderedSMul.smul_le_smul (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
    · have h1 : ν₂ ≤ ENNReal.ofReal G • volume.restrict D := by
        rw [← withDensity_const]
        exact withDensity_mono (.of_forall fun z ↦
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hgG z)))
      refine h1.trans (IsOrderedSMul.smul_le_smul le_rfl ?_)
      exact (volume_restrict_le_hyperbolicArea subset_rfl measurableSet_ball).trans
        Measure.restrict_le_self
  obtain ⟨a', ha'0, hlower⟩ : ∃ a' : ℝ, 0 < a' ∧
      ENNReal.ofReal a' • hyperbolicArea ≤ ν₁ + ν₂ :=
    lower_bound_extension (h01.trans h12) hr₂ hr₂1 ha hl hχ1 hg1
  have hfin : ∀ K ⊆ D, IsCompact K → (ν₁ + ν₂) K < ∞ := fun K hK hKc ↦
    (hupper K).trans_lt (by
      rw [smul_apply]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hyperbolicArea_lt_top hK hKc))
  -- the equation
  set φ' : ℂ → ℝ := fun z ↦ χ z * f z + M * ψ z
  have hχf : ContinuousOn (fun z ↦ χ z * f z) D := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_ge ‖z‖ r₁ with h | h
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      rw [hχ0 y (le_of_lt hy), zero_mul]
    · exact hχ.continuous.continuousAt.mul (hf.continuousOn.continuousAt
        (hΩ.mem_nhds ⟨h01.trans_le h, mem_ball_zero_iff.1 hz⟩))
  have hweight : IsSubharmonicWeight D φ' (ν₁ + ν₂) := by
    refine ⟨hχf.add (continuousOn_const.mul hψ.continuous.continuousOn), hfin, ?_,
      fun η hη hηc hηs ↦ ?_⟩
    · refine le_antisymm ((hupper _).trans ?_) zero_le
      rw [smul_apply, hyperbolicArea_compl, smul_zero]
    exact integral_cutoff_add_mul_laplacian hχ.continuous (fun z ↦ (hχI z).1) hχf hqm hQ hg0
      hψ hΔψ hkc hk0 hfin hη hηc hηs (hprod η hη hηc hηs)
  refine ⟨φ', ν₁ + ν₂, ⟨hweight, a', max b 0 + G, ha'0, hlower, hupper⟩, ?_, fun t ht ↦ ?_⟩
  · refine restrict_add_withDensity_eq (isOpen_lt continuous_const continuous_norm).measurableSet
      (fun z hz ↦ hχ1 z (h23.trans hz).le) fun z hz ↦ ?_
    simp only [hgdef, hq0 z (Or.inr (h23.trans hz)), hkz z (le_of_lt hz), mul_zero, add_zero]
  -- the estimate
  exact exists_abs_cutoff_add_sub_le (hf.continuousOn) hr₂1 hχ1 hχI hψ.continuous hM0 ht

/-! ### E9: subtraction of area -/

/-- `-log (1 - |ζ|²)` is a weight on the disc, with Laplacian four times the hyperbolic area. -/
private theorem integral_neg_log_mul_laplacian {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball 0 1) :
    ∫ z, -Real.log (1 - ‖z‖ ^ 2) * Δ χ z = 4 * ∫ z, χ z ∂hyperbolicArea := by
  have hu : ContDiffOn ℝ 2 (fun z : ℂ ↦ -Real.log (1 - ‖z‖ ^ 2)) (ball 0 1) := fun z hz ↦
    ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
        (mem_ball_zero_iff.1 hz)).ne').neg.contDiffWithinAt
  have hΔ : ∀ z ∈ ball (0 : ℂ) 1,
      Δ (fun z : ℂ ↦ -Real.log (1 - ‖z‖ ^ 2)) z = 4 * (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
    intro z hz
    have h1 : ‖z‖ ^ 2 < 1 :=
      pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero
    set F : ℝ → ℝ := fun t ↦ -Real.log (1 - t)
    have hd : ∀ t < (1 : ℝ), HasDerivAt F (1 - t)⁻¹ t := fun t ht ↦ by
      have := (((hasDerivAt_id t).const_sub 1).log (sub_pos.2 ht).ne').neg
      exact this.congr_deriv (by simp [neg_div])
    have hd2 : HasDerivAt (deriv F) ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) (‖z‖ ^ 2) := by
      have h2 : deriv F =ᶠ[𝓝 (‖z‖ ^ 2)] fun t ↦ (1 - t)⁻¹ := by
        filter_upwards [Iio_mem_nhds h1] with t ht
        exact (hd t ht).deriv
      have h3 := ((hasDerivAt_id (‖z‖ ^ 2)).const_sub 1).inv (sub_pos.2 h1).ne'
      exact (h3.congr_deriv (by simp [inv_pow])).congr_of_eventuallyEq h2
    have hFc : ContDiffAt ℝ 2 F (‖z‖ ^ 2) :=
      ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.2 h1).ne').neg
    have h4 : ∀ (f : ℂ → ℝ) (w : ℂ), Δ f w = 4 * ddbar f w := fun f w ↦ by rw [ddbar]; ring
    rw [h4, show (fun z : ℂ ↦ -Real.log (1 - ‖z‖ ^ 2)) = fun w ↦ F (‖w‖ ^ 2) from rfl,
      ddbar_comp_norm_sq hFc, (hd _ h1).deriv, hd2.deriv]
    have := (sub_pos.2 h1).ne'
    field_simp
    ring
  have hw := isSubharmonicWeight_of_contDiffOn isOpen_ball hu fun z hz ↦ by
    rw [hΔ z hz]; positivity
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by fun_prop
  have hμ : (volume.restrict (ball (0 : ℂ) 1)).withDensity
        (fun z ↦ ENNReal.ofReal (Δ (fun z : ℂ ↦ -Real.log (1 - ‖z‖ ^ 2)) z))
      = (4 : ℝ≥0) • hyperbolicArea := by
    change _ = (4 : ℝ≥0∞) • hyperbolicArea
    rw [hyperbolicArea, ← withDensity_smul _ hm]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [hΔ z hz, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [hw.integral_mul_laplacian χ hχ hc hs, hμ, integral_smul_nnreal_measure, NNReal.smul_def,
    smul_eq_mul, NNReal.coe_ofNat]

/-- M08, E9: subtraction of a multiple of the hyperbolic area. -/
theorem IsSubharmonicWeight_sub_area {Ω : Set ℂ} (hΩ : IsOpen Ω) (hD : Ω ⊆ ball 0 1) {a b s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) {f : ℂ → ℝ} {ν : Measure ℂ} (hf : IsSubharmonicWeight Ω f ν)
    (hl : ENNReal.ofReal (a + s) • hyperbolicArea.restrict Ω ≤ ν)
    (hu : ν ≤ ENNReal.ofReal b • hyperbolicArea) :
    ∃ ν', IsSubharmonicWeight Ω (fun ζ ↦ f ζ + s / 4 * Real.log (1 - ‖ζ‖ ^ 2)) ν' ∧
      ν' + ENNReal.ofReal s • hyperbolicArea.restrict Ω = ν ∧
      ENNReal.ofReal a • hyperbolicArea.restrict Ω ≤ ν' ∧
      ν' ≤ ENNReal.ofReal b • hyperbolicArea := by
  set A := hyperbolicArea.restrict Ω
  have : SigmaFinite ν := hf.sigmaFinite hΩ
  have hνA : ν ≤ ENNReal.ofReal b • A := by
    have h := Measure.restrict_mono (subset_refl Ω) hu
    rwa [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ z ∂ν, z ∈ Ω from hf.measure_compl)] at h
  have hac : ν ≪ A :=
    (Measure.absolutelyContinuous_of_le hνA).trans Measure.smul_absolutelyContinuous
  set d := ν.rnDeriv A
  have hνd : A.withDensity d = ν := Measure.withDensity_rnDeriv_eq _ _ hac
  have hlow : ∀ᵐ z ∂A, ENNReal.ofReal (a + s) ≤ d z := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun t ht _ ↦ ?_
    have h := hl t
    rwa [← hνd, smul_apply, withDensity_apply _ ht, smul_eq_mul, ← setLIntegral_const] at h
  have hsle : ∀ᵐ z ∂A, ENNReal.ofReal s ≤ d z := by
    filter_upwards [hlow] with z hz
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hz
  set ν' := A.withDensity fun z ↦ d z - ENNReal.ofReal s with hν'
  have hsum : ν' + ENNReal.ofReal s • A = ν := by
    rw [hν', ← withDensity_const, ← withDensity_add_right _ measurable_const, ← hνd]
    refine withDensity_congr_ae ?_
    filter_upwards [hsle] with z hz
    exact tsub_add_cancel_of_le hz
  have hν'le : ν' ≤ ν := hsum ▸ Measure.le_add_right le_rfl
  have hsle' : ENNReal.ofReal s • A ≤ ν := hsum ▸ Measure.le_add_left le_rfl
  have hlow' : ENNReal.ofReal a • A ≤ ν' := by
    rw [hν', ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [hlow] with z hz
    refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
    rwa [← ENNReal.ofReal_add ha.le hs]
  refine ⟨ν', ?_, hsum, hlow', hν'le.trans hu⟩
  have hlog : ContinuousOn (fun z : ℂ ↦ Real.log (1 - ‖z‖ ^ 2)) Ω := by
    refine ContinuousOn.log (by fun_prop) fun z hz ↦ ?_
    exact (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 (hD hz))).ne'
  refine ⟨hf.continuousOn.add (continuousOn_const.mul hlog),
    fun K hK hKc ↦ (hν'le K).trans_lt (hf.measure_lt_top K hK hKc), ?_, fun χ hχ hc hsχ ↦ ?_⟩
  · exact le_antisymm ((hν'le _).trans_eq hf.measure_compl) zero_le
  have hΔc : Continuous (Δ χ) := (hχ.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  have hint : ∀ u : ℂ → ℝ, ContinuousOn u Ω → Integrable fun z ↦ u z * Δ χ z := fun u hu ↦
    (ContinuousOn.continuous_of_tsupport_subset (f := fun z ↦ u z * Δ χ z) (s := Ω)
      (hu.mul hΔc.continuousOn) hΩ (((tsupport_mul_subset_right (f := u)).trans
        (TauCeti.tsupport_laplacian_subset _)).trans hsχ)).integrable_of_hasCompactSupport
      hc.laplacian.mul_left
  have hχν : Integrable χ ν := hf.integrable_test hχ.continuous hc hsχ
  have hχs : Integrable χ (ENNReal.ofReal s • A) := hχν.mono_measure hsle'
  have hχA : ∫ z, χ z ∂A = ∫ z, χ z ∂hyperbolicArea :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hz (hsχ h)
  have h1 : ∫ z, (f z + s / 4 * Real.log (1 - ‖z‖ ^ 2)) * Δ χ z
      = (∫ z, f z * Δ χ z) - s / 4 * ∫ z, -Real.log (1 - ‖z‖ ^ 2) * Δ χ z := by
    rw [← integral_const_mul, ← integral_sub (hint f hf.continuousOn)
      ((hint (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) hlog.neg).const_mul _)]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)
  have h2 : ∫ z, χ z ∂ν = (∫ z, χ z ∂ν') + s * ∫ z, χ z ∂A := by
    rw [← hsum, integral_add_measure (hχν.mono_measure hν'le) hχs, integral_smul_measure,
      ENNReal.toReal_ofReal hs, smul_eq_mul]
  rw [h1, hf.integral_mul_laplacian χ hχ hc hsχ,
    integral_neg_log_mul_laplacian hχ hc (hsχ.trans hD), h2, hχA]
  ring

/-! ### E6 and E10: the weights attached to the ends -/

/-- The push-forward to the disc of a measure restricted to a funnel. -/
private theorem map_funnel [BorelSpace X] (S : FiniteSurface X) (i : Fin S.numEnds) (t : ℝ)
    (μ : Measure X) : (μ.restrict (S.funnel i t)).map (S.collar i)
      = ((μ.restrict (S.collar i).source).map (S.collar i)).restrict
          {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  set e := S.collar i
  have hfo : IsOpen (S.funnel i t) := e.isOpen_inter_preimage (isOpen_annulus t)
  have haem : AEMeasurable e (μ.restrict (S.funnel i t)) :=
    (e.continuousOn.mono (show S.funnel i t ⊆ e.source from fun _ hx ↦ hx.1)).aemeasurable
      hfo.measurableSet
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply_of_aemeasurable haem hs, Measure.restrict_apply' hfo.measurableSet,
    Measure.restrict_apply hs,
    map_restrict_source_apply e μ (hs.inter (isOpen_annulus t).measurableSet)]
  congr 1
  ext x
  exact ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2⟩, fun h ↦ ⟨h.2.1, h.1, h.2.2⟩⟩

/-- A measure restricted to a smaller annulus. -/
private theorem restrict_annulus_restrict (m : Measure ℂ) {r t : ℝ} (h : r ≤ t) :
    (m.restrict {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1}).restrict {ζ | t < ‖ζ‖}
      = m.restrict {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  rw [Measure.restrict_restrict (isOpen_lt continuous_const continuous_norm).measurableSet]
  congr 1
  ext z
  exact ⟨fun h' ↦ ⟨h'.1, h'.2.2⟩, fun h' ↦ ⟨h'.1, h.trans_lt h'.1, h'.2⟩⟩

omit [MeasurableSpace X] in
/-- Points of the annulus `{inner < |ζ| < 1}` lie in the chart of the collar, over the surface. -/
private theorem annulus_subset_collar (S : FiniteSurface X) (i : Fin S.numEnds) {t : ℝ}
    (ht : S.inner i ≤ t) : {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1}
      ⊆ (S.collar i).target ∩ (S.collar i).symm ⁻¹' S.carrier := by
  intro ζ hζ
  have hr := S.inner_mem i
  have htar : ζ ∈ (S.collar i).target := by
    rw [S.collar_target]
    exact ⟨ht.trans_lt hζ.1, hζ.2.trans ((one_lt_inv₀ hr.1).2 hr.2)⟩
  refine ⟨htar, (S.mem_carrier_iff i _ ((S.collar i).map_target htar)).2 ?_⟩
  rw [(S.collar i).right_inv htar]
  exact hζ.2

omit [MeasurableSpace X] in
/-- In the annulus of a collar the measure of density `ρ²`, where `ρ` is the hyperbolic density
of the surface, is comparable to the hyperbolic area of the disc. -/
private theorem exists_hypDensity_annulus_bounds [T2Space X]
    (S : FiniteSurface X) (hf : HasFunction (closure S.carrier)) (i : Fin S.numEnds) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (S.inner i) 1) :
    ∃ k : ℝ, 1 ≤ k ∧
      ENNReal.ofReal (4 / k ^ 2) • hyperbolicArea.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
        ≤ (volume.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}).withDensity
          (fun ζ ↦ hypDensity S.carrier (S.collar i) ((S.collar i).symm ζ) ^ 2) ∧
      (volume.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}).withDensity
          (fun ζ ↦ hypDensity S.carrier (S.collar i) ((S.collar i).symm ζ) ^ 2)
        ≤ ENNReal.ofReal (4 * k ^ 2)
          • hyperbolicArea.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  set e := S.collar i with he
  set Ω : Set ℂ := {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hΩ : IsOpen Ω := isOpen_annulus r₀
  have hΩsub : Ω ⊆ e.target ∩ e.symm ⁻¹' S.carrier := annulus_subset_collar S i hr₀.1.le
  obtain ⟨k, hk1, hk⟩ := S.hypDensity_collar_global hf i (t := r₀) hr₀
  have hk0 : 0 < k := one_pos.trans_le hk1
  set d : ℂ → ℝ≥0∞ := fun ζ ↦ hypDensity S.carrier e (e.symm ζ) ^ 2
  set w : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2)⁻¹ ^ 2) with hw'
  have hwm : Measurable w := by fun_prop
  have hdens : ∀ ζ ∈ Ω, ENNReal.ofReal (4 / k ^ 2) * w ζ ≤ d ζ ∧
      d ζ ≤ ENNReal.ofReal (4 * k ^ 2) * w ζ := by
    intro ζ hζ
    have htar := (hΩsub hζ).1
    have hx : e.symm ζ ∈ S.funnel i r₀ := by
      refine ⟨e.map_target htar, ?_⟩
      rw [← he, e.right_inv htar]
      exact hζ
    have h1 := hk _ hx
    rw [← he, e.right_inv htar] at h1
    have h0ζ : 0 < 1 - ‖ζ‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hζ.2
    have key : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (x * (2 / (1 - ‖ζ‖ ^ 2))) ^ 2
        = ENNReal.ofReal (4 * x ^ 2) * w ζ := fun x hx ↦ by
      rw [← ENNReal.ofReal_pow (by positivity), hw', ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    constructor
    · have := pow_left_mono 2 h1.1
      dsimp only at this
      rwa [key _ (inv_nonneg.2 hk0.le), inv_pow, ← div_eq_mul_inv] at this
    · have := pow_left_mono 2 h1.2
      dsimp only at this
      rwa [key _ hk0.le] at this
  have hA : hyperbolicArea.restrict Ω = (volume.restrict Ω).withDensity w := by
    rw [hyperbolicArea, restrict_withDensity hΩ.measurableSet,
      Measure.restrict_restrict_of_subset
        (show Ω ⊆ ball (0 : ℂ) 1 from fun z hz ↦ mem_ball_zero_iff.2 hz.2)]
  have hcmp : ∀ x : ℝ, ENNReal.ofReal x • hyperbolicArea.restrict Ω
      = (volume.restrict Ω).withDensity (ENNReal.ofReal x • w) := fun x ↦ by
    rw [hA, withDensity_smul _ hwm]
  have hAlo : ENNReal.ofReal (4 / k ^ 2) • hyperbolicArea.restrict Ω
      ≤ (volume.restrict Ω).withDensity d := by
    rw [hcmp]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact (hdens z hz).1
  have hAup : (volume.restrict Ω).withDensity d
      ≤ ENNReal.ofReal (4 * k ^ 2) • hyperbolicArea.restrict Ω := by
    rw [hcmp]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact (hdens z hz).2
  exact ⟨k, hk1, hAlo, hAup⟩

/-- M08, E6: every end of a finite surface has an associated weight. -/
theorem exists_isAssociatedWeight [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    (S : FiniteSurface X) (hf : HasFunction (closure S.carrier)) {φ : X → ℝ} {μ : Measure X}
    (h : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) (i : Fin S.numEnds) :
    ∃ φ' μ', IsAssociatedWeight S i φ μ φ' μ' := by
  set e := S.collar i with he
  have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := S.collar_mem i
  have hr := S.inner_mem i
  obtain ⟨r₀, h0, h01⟩ := exists_between hr.2
  obtain ⟨r₃, h03, h31⟩ := exists_between h01
  have hr₀ : 0 < r₀ := hr.1.trans h0
  set Ω : Set ℂ := {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hΩ : IsOpen Ω := isOpen_annulus r₀
  have hΩsub : Ω ⊆ e.target ∩ e.symm ⁻¹' S.carrier := annulus_subset_collar S i h0.le
  have hw := h.of_mem_maximalAtlas S.isOpen_carrier hem
  set ν := ((μ.restrict e.source).map e).restrict Ω with hν
  have hwΩ : IsSubharmonicWeight Ω (φ ∘ e.symm) ν := hw.mono hΩ hΩsub
  -- the bounds
  obtain ⟨c, C, hc0, hcC⟩ := HasBoundedLaplacian.of_mem_maximalAtlas S.isOpen_carrier h hb
  obtain ⟨hlo, hup⟩ := hcC e hem
  obtain ⟨k, hk1, hAlo, hAup⟩ := exists_hypDensity_annulus_bounds S hf i (r₀ := r₀) ⟨h0, h01⟩
  set d : ℂ → ℝ≥0∞ := fun ζ ↦ hypDensity S.carrier e (e.symm ζ) ^ 2
  have hAe : ((volume.restrict (e.target ∩ e.symm ⁻¹' S.carrier)).withDensity d).restrict Ω
      = (volume.restrict Ω).withDensity d := by
    rw [restrict_withDensity hΩ.measurableSet, Measure.restrict_restrict_of_subset hΩsub]
  set a : ℝ := c * (4 / k ^ 2) with ha
  set b : ℝ := C * (4 * k ^ 2) with hbdef
  have ha0 : 0 < a := by
    have : (0 : ℝ) < c := hc0
    positivity
  have hlow : ENNReal.ofReal a • hyperbolicArea.restrict {ζ | r₀ < ‖ζ‖} ≤ ν := by
    rw [hyperbolicArea_restrict_annulus, ha, ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, mul_smul]
    have h1 := Measure.restrict_mono (subset_refl Ω) hlo
    rw [← hν] at h1
    change ((c : ℝ≥0∞) • (volume.restrict (e.target ∩ e.symm ⁻¹' S.carrier)).withDensity
      d).restrict Ω ≤ ν at h1
    rw [Measure.restrict_smul, hAe] at h1
    exact (IsOrderedSMul.smul_le_smul le_rfl hAlo).trans h1
  have hupp : ν ≤ ENNReal.ofReal b • hyperbolicArea := by
    have h1 := Measure.restrict_mono (subset_refl Ω) hup
    rw [← hν] at h1
    change ν ≤ ((C : ℝ≥0∞) • (volume.restrict (e.target ∩ e.symm ⁻¹' S.carrier)).withDensity
      d).restrict Ω at h1
    rw [Measure.restrict_smul, hAe] at h1
    refine h1.trans ?_
    rw [hbdef, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_smul]
    exact IsOrderedSMul.smul_le_smul le_rfl
      (hAup.trans (IsOrderedSMul.smul_le_smul le_rfl Measure.restrict_le_self))
  obtain ⟨φ', μ', hdw, hμ', hest⟩ :=
    exists_discWeight_of_annulus hr₀ h03 h31 ha0 hwΩ hlow hupp
  refine ⟨φ', μ', hdw, fun t ht ↦ ?_, r₃, ⟨h0.trans h03, h31⟩, ?_⟩
  · have hKD : closedBall (0 : ℂ) r₃ ∩ {z | t ≤ ‖z‖} ⊆ ball 0 1 :=
      inter_subset_left.trans (closedBall_subset_ball h31)
    have hKe : closedBall 0 r₃ ∩ {z | t ≤ ‖z‖} ⊆ e.target ∩ e.symm ⁻¹' S.carrier := fun z hz ↦
      annulus_subset_collar S i le_rfl ⟨ht.1.trans_le hz.2, mem_ball_zero_iff.1 (hKD hz)⟩
    obtain ⟨C, hC⟩ := exists_abs_sub_le_of_annulus (r := r₃)
      ((hdw.weight.continuousOn.mono hKD).sub (hw.continuousOn.mono hKe)) (hest r₃ h03)
    refine ⟨C, fun x hx ↦ ?_⟩
    have hx' : x ∈ e.source ∧ t < ‖e x‖ ∧ ‖e x‖ < 1 := hx
    have hφx : φ x = (φ ∘ e.symm) (e x) := by rw [Function.comp_apply, e.left_inv hx'.1]
    rw [← he, hφx]
    exact hC (e x) hx'.2.1 hx'.2.2
  · rw [hμ', map_funnel, ← he, hν, restrict_annulus_restrict _ h03.le]

/-- The measure of the extended weight, multiplied by `p` and with `areaDisc` added, is the
given measure near the circle. -/
private theorem restrict_smul_add_areaDisc {m ν' : Measure ℂ} {p : ℝ≥0} (hp : 0 < p) {r₀ r₃ : ℝ}
    (h : r₀ < r₃) (hm : m.restrict {ζ | r₃ < ‖ζ‖} = (p⁻¹ • ν').restrict {ζ | r₃ < ‖ζ‖}) :
    (p • m + areaDisc).restrict {ζ | r₃ < ‖ζ‖}
      = (ν' + ENNReal.ofReal ((4 : ℝ≥0) : ℝ)
        • hyperbolicArea.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}).restrict {ζ | r₃ < ‖ζ‖} := by
  have hsm : MeasurableSet {ζ : ℂ | r₃ < ‖ζ‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h1 : (p • m).restrict {ζ | r₃ < ‖ζ‖} = ν'.restrict {ζ | r₃ < ‖ζ‖} := by
    rw [Measure.restrict_smul, hm, Measure.restrict_smul, smul_smul,
      mul_inv_cancel₀ hp.ne', one_smul]
  have h2 : areaDisc.restrict {ζ | r₃ < ‖ζ‖}
      = (ENNReal.ofReal ((4 : ℝ≥0) : ℝ)
        • hyperbolicArea.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}).restrict {ζ | r₃ < ‖ζ‖} := by
    have hofReal : ∀ B : Measure ℂ, ENNReal.ofReal ((4 : ℝ≥0) : ℝ) • B = (4 : ℝ≥0) • B :=
      fun B ↦ by
        rw [ENNReal.ofReal_coe_nnreal]
        rfl
    rw [hofReal, areaDisc, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_restrict hsm, hyperbolicArea_restrict_annulus]
    congr 2
    ext z
    exact ⟨fun h' ↦ ⟨h'.1, h.trans h'.1, h'.2⟩, fun h' ↦ ⟨h'.1, h'.2.2⟩⟩
  rw [Measure.restrict_add, h1, h2, ← Measure.restrict_add]

/-- If the area of the surface is comparable to `areaDisc` in an annulus of a collar with
constant `1 + η`, `η = ε / (2 + ε)`, then `A + ν` with `ε A ≤ ν ≤ M A` satisfies explicit
two-sided bounds there. -/
private theorem map_add_annulus_bounds [BorelSpace X] (S : FiniteSurface X) (i : Fin S.numEnds)
    (r₀ : ℝ) {A ν : Measure X} {ε M η : ℝ≥0} (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) (hη : η = ε / (2
    + ε))
    (hlo : (1 + η)⁻¹ • (4 : ℝ≥0) • hyperbolicArea.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
      ≤ (A.restrict (S.funnel i r₀)).map (S.collar i))
    (hup : (A.restrict (S.funnel i r₀)).map (S.collar i)
      ≤ (1 + η) • (4 : ℝ≥0) • hyperbolicArea.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}) :
    (2 * ε + 4) • hyperbolicArea.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
        ≤ ((A + ν).restrict (S.funnel i r₀)).map (S.collar i) ∧
      ((A + ν).restrict (S.funnel i r₀)).map (S.collar i)
        ≤ ((1 + M) * (1 + η) * 4) • hyperbolicArea.restrict {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  set e := S.collar i
  set Ω : Set ℂ := {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hΩ : IsOpen Ω := isOpen_annulus r₀
  set hA' := hyperbolicArea.restrict Ω
  -- the bounds of the measure
  have hpush : ∀ m : Measure X, (m.restrict (S.funnel i r₀)).map e
      = ((m.restrict e.source).map e).restrict Ω := fun m ↦ map_funnel S i r₀ m
  have hmono : ∀ m₁ m₂ : Measure X, m₁ ≤ m₂ →
      (m₁.restrict (S.funnel i r₀)).map e ≤ (m₂.restrict (S.funnel i r₀)).map e := by
    intro m₁ m₂ h
    rw [hpush, hpush]
    refine Measure.restrict_mono subset_rfl (Measure.le_iff.2 fun s hs ↦ ?_)
    rw [map_restrict_source_apply e m₁ hs, map_restrict_source_apply e m₂ hs]
    exact h _
  have hsmul : ∀ (x : ℝ≥0) (m : Measure X),
      ((x • m).restrict (S.funnel i r₀)).map e = x • (m.restrict (S.funnel i r₀)).map e := by
    intro x m
    rw [hpush, hpush]
    refine Measure.ext fun s hs ↦ ?_
    rw [smul_apply, Measure.restrict_apply hs, Measure.restrict_apply hs,
      map_restrict_source_apply e _ (hs.inter hΩ.measurableSet),
      map_restrict_source_apply e _ (hs.inter hΩ.measurableSet), smul_apply]
  refine ⟨?_, ?_⟩
  · have h1 : (1 + ε) • A ≤ A + ν := by
      rw [add_smul, one_smul]
      exact add_le_add le_rfl h₁
    have h2 := hmono _ _ h1
    rw [hsmul] at h2
    refine le_trans ?_ h2
    have h3 : (1 + ε : ℝ≥0) • ((1 + η)⁻¹ • (4 : ℝ≥0) • hA') ≤ (1 + ε : ℝ≥0) • _ :=
      IsOrderedSMul.smul_le_smul (a := ((1 + ε : ℝ≥0) : ℝ≥0∞)) le_rfl hlo
    refine le_trans (le_of_eq ?_) h3
    rw [smul_smul, smul_smul]
    congr 1
    have h2ε : (2 + ε : ℝ≥0) ≠ 0 := by positivity
    have h1η : 1 + η = (2 + 2 * ε) / (2 + ε) := by
      rw [hη, eq_div_iff h2ε, add_mul, div_mul_cancel₀ _ h2ε]
      ring
    rw [h1η, inv_div]
    field_simp
    ring
  · have h1 : A + ν ≤ (1 + M) • A := by
      rw [add_smul, one_smul]
      exact add_le_add le_rfl h₂
    have h2 := hmono _ _ h1
    rw [hsmul] at h2
    refine h2.trans ((show (1 + M : ℝ≥0) • _ ≤ (1 + M : ℝ≥0) • ((1 + η) • (4 : ℝ≥0) • hA') from
      IsOrderedSMul.smul_le_smul (a := ((1 + M : ℝ≥0) : ℝ≥0∞)) le_rfl hup).trans_eq ?_)
    rw [smul_smul, smul_smul]

/-- M08, E10: the disc weights of Section 4, for the exponent `p`. -/
theorem exists_disc_weight_Lp [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    (S : FiniteSurface X) (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {A ν : Measure X} (hA : IsHypArea S.carrier A)
    {φ : X → ℝ} (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν)
    (h₂ : ν ≤ M • A) {p : ℝ≥0} (hp : 1 ≤ p) (i : Fin S.numEnds) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (S.inner i) 1) :
    ∃ (Φ : ℂ → ℝ) (m : Measure ℂ), IsDiscWeight Φ m ∧
      (∃ C : ℝ, ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 →
        |Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2)) / p| ≤ C) ∧
      ∃ s₁ < (1 : ℝ), (p • m + areaDisc).restrict {ζ | s₁ < ‖ζ‖} =
        (((A + ν).restrict (S.funnel i s₀)).map (S.collar i)).restrict {ζ | s₁ < ‖ζ‖} := by
  set e := S.collar i with he
  have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := S.collar_mem i
  have hr := S.inner_mem i
  set η : ℝ≥0 := ε / (2 + ε) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨s₂, hs₂, hratio⟩ := S.area_collar_ratio hc hf hA i hη0
  obtain ⟨t₀, ht₀, ht₀1⟩ := exists_between hs₀.2
  set r₀ := max s₂ t₀
  have hr₀1 : r₀ < 1 := max_lt hs₂.2 ht₀1
  have hsr₀ : s₀ < r₀ := ht₀.trans_le (le_max_right _ _)
  have hir₀ : S.inner i < r₀ := hs₀.1.trans hsr₀
  have hr₀0 : 0 < r₀ := hr.1.trans hir₀
  obtain ⟨r₃, h03, h31⟩ := exists_between hr₀1
  set Ω : Set ℂ := {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hΩ : IsOpen Ω := isOpen_annulus r₀
  have hΩD : Ω ⊆ ball 0 1 := fun z hz ↦ mem_ball_zero_iff.2 hz.2
  have hΩsub : Ω ⊆ e.target ∩ e.symm ⁻¹' S.carrier := annulus_subset_collar S i hir₀.le
  have hwe := hw.of_mem_maximalAtlas S.isOpen_carrier hem
  set n := (((A + ν).restrict e.source).map e).restrict Ω with hn
  have hwΩ : IsSubharmonicWeight Ω (φ ∘ e.symm) n := hwe.mono hΩ hΩsub
  set hA' := hyperbolicArea.restrict Ω
  -- the bounds of the measure
  have harea : areaDisc.restrict {ζ | r₀ < ‖ζ‖} = (4 : ℝ≥0) • hA' := by
    rw [areaDisc, Measure.restrict_smul, hyperbolicArea_restrict_annulus]
  obtain ⟨hlo, hup⟩ := hratio r₀ ⟨le_max_left _ _, hr₀1⟩
  rw [← he, harea] at hlo hup
  obtain ⟨hnlo, hnup⟩ := map_add_annulus_bounds S i r₀ h₁ h₂ hη hlo hup
  have hn' : n = ((A + ν).restrict (S.funnel i r₀)).map e := (map_funnel S i r₀ _).symm
  rw [← he, ← hn'] at hnlo hnup
  set b : ℝ := (((1 + M) * (1 + η) * 4 : ℝ≥0) : ℝ) with hb
  have hofReal : ∀ (x : ℝ≥0) (m : Measure ℂ), ENNReal.ofReal x • m = x • m := fun x m ↦ by
    rw [ENNReal.ofReal_coe_nnreal]
    rfl
  -- subtraction of the area
  have hl9 : ENNReal.ofReal ((2 * ε : ℝ≥0) + (4 : ℝ≥0)) • hA' ≤ n := by
    rw [← NNReal.coe_add, hofReal]
    exact hnlo
  have hu9 : n ≤ ENNReal.ofReal b • hyperbolicArea := by
    rw [hb, hofReal]
    exact hnup.trans (IsOrderedSMul.smul_le_smul le_rfl Measure.restrict_le_self)
  have h2ε0 : (0 : ℝ) < (2 * ε : ℝ≥0) := NNReal.coe_pos.2 (by positivity)
  obtain ⟨ν', hν', hsum, hν'lo, hν'up⟩ :=
    IsSubharmonicWeight_sub_area hΩ hΩD h2ε0 (NNReal.coe_nonneg 4) hwΩ hl9 hu9
  have hp0 : 0 < p := one_pos.trans_le hp
  -- the extension
  have hl6 : ENNReal.ofReal ((p⁻¹ * (2 * ε) : ℝ≥0)) • hyperbolicArea.restrict {ζ | r₀ < ‖ζ‖}
      ≤ p⁻¹ • ν' := by
    rw [hofReal, hyperbolicArea_restrict_annulus, mul_smul]
    rw [hofReal] at hν'lo
    exact IsOrderedSMul.smul_le_smul (a := ((p⁻¹ : ℝ≥0) : ℝ≥0∞)) le_rfl hν'lo
  have hu6 : p⁻¹ • ν' ≤ ENNReal.ofReal ((p⁻¹ * ((1 + M) * (1 + η) * 4) : ℝ≥0))
      • hyperbolicArea := by
    rw [hofReal, mul_smul]
    rw [hb, hofReal] at hν'up
    exact IsOrderedSMul.smul_le_smul (a := ((p⁻¹ : ℝ≥0) : ℝ≥0∞)) le_rfl hν'up
  have ha6 : (0 : ℝ) < (p⁻¹ * (2 * ε) : ℝ≥0) := by
    have : 0 < p⁻¹ * (2 * ε) := by
      have := inv_pos.2 hp0
      positivity
    exact_mod_cast this
  obtain ⟨Φ, m, hdw, hm, hest⟩ :=
    exists_discWeight_of_annulus hr₀0 h03 h31 ha6 (hν'.smul p⁻¹) hl6 hu6
  have hf₁ : ∀ z : ℂ, ((p⁻¹ : ℝ≥0) : ℝ) * ((φ ∘ e.symm) z
        + ((4 : ℝ≥0) : ℝ) / 4 * Real.log (1 - ‖z‖ ^ 2))
      = (φ (e.symm z) + Real.log (1 - ‖z‖ ^ 2)) / p := fun z ↦ by
    rw [NNReal.coe_inv, NNReal.coe_ofNat, Function.comp_apply]
    ring
  refine ⟨Φ, m, hdw, ?_, r₃, h31, ?_⟩
  · obtain ⟨C₁, hC₁⟩ := hest r₃ h03
    have hKD : closedBall (0 : ℂ) r₃ ∩ {z | s₀ ≤ ‖z‖} ⊆ ball 0 1 :=
      inter_subset_left.trans (closedBall_subset_ball h31)
    have hKe : closedBall 0 r₃ ∩ {z | s₀ ≤ ‖z‖} ⊆ e.target ∩ e.symm ⁻¹' S.carrier := fun z hz ↦
      annulus_subset_collar S i le_rfl ⟨hs₀.1.trans_le hz.2, mem_ball_zero_iff.1 (hKD hz)⟩
    have hlog : ContinuousOn (fun z : ℂ ↦ Real.log (1 - ‖z‖ ^ 2))
        (closedBall 0 r₃ ∩ {z | s₀ ≤ ‖z‖}) := by
      refine ContinuousOn.log (by fun_prop) fun z hz ↦ ?_
      exact (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 (hKD hz))).ne'
    refine exists_abs_sub_le_of_annulus (r := r₃) ((hdw.weight.continuousOn.mono hKD).sub
      (((hwe.continuousOn.mono hKe).add hlog).div_const (p : ℝ))) ⟨C₁, fun z h hz1 ↦ ?_⟩
    have := hC₁ z h hz1
    rwa [hf₁] at this
  · have h3 : (((A + ν).restrict (S.funnel i s₀)).map e).restrict {ζ | r₃ < ‖ζ‖}
        = n.restrict {ζ | r₃ < ‖ζ‖} := by
      rw [map_funnel, ← he, hn, restrict_annulus_restrict _ (hsr₀.trans h03).le,
        restrict_annulus_restrict _ h03.le]
    rw [h3, ← hsum]
    exact restrict_smul_add_areaDisc hp0 h03 hm

end FRS
