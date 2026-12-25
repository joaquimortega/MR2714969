/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar.Compact

/-!
# The hyperbolic area of a finite surface (blueprint M04, step 8)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Chart
variable [MeasurableSpace X] [BorelSpace X]

omit [ChartedSpace ℂ X] in
/-- The preimage of a measurable set under a chart, inside the source, is measurable. -/
theorem measurableSet_source_inter_preimage (e : OpenPartialHomeomorph X ℂ) {Z : Set ℂ}
    (hZ : MeasurableSet Z) : MeasurableSet (e.source ∩ e ⁻¹' Z) := by
  have h : e.source ∩ e ⁻¹' Z = Subtype.val '' (e.source.domRestrict e ⁻¹' Z) := by
    ext x
    constructor
    · exact fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
  rw [h]
  exact e.open_source.measurableSet.subtype_image
    ((continuousOn_iff_continuous_domRestrict.1 e.continuousOn).measurable hZ)

omit [ChartedSpace ℂ X] in
/-- The image of a measurable subset of the source of a chart is measurable. -/
theorem measurableSet_image_chart (e : OpenPartialHomeomorph X ℂ) {W : Set X}
    (hW : MeasurableSet W) (h : W ⊆ e.source) : MeasurableSet (e '' W) := by
  have heq : e '' W = Subtype.val '' (e.target.domRestrict e.symm ⁻¹' W) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨e x, e.map_source (h hx)⟩, ?_, rfl⟩
      change e.symm (e x) ∈ W
      rwa [e.left_inv (h hx)]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.symm y, hy, e.right_inv y.property⟩
  rw [heq]
  exact e.open_target.measurableSet.subtype_image
    ((continuousOn_iff_continuous_domRestrict.1 e.continuousOn_symm).measurable hW)

variable [IsManifold 𝓘(ℂ) 1 X] {V : Set X} {e e' : OpenPartialHomeomorph X ℂ}

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The area computed with the density in one chart equals that computed in another one. -/
private theorem lintegral_density_change (he : e ∈ charts X) (he' : e' ∈ charts X) {W : Set X}
    (hW : MeasurableSet W) (h : W ⊆ e.source) (h' : W ⊆ e'.source) :
    ∫⁻ ζ in e '' W, hypDensity V e (e.symm ζ) ^ 2
      = ∫⁻ ζ in e' '' W, hypDensity V e' (e'.symm ζ) ^ 2 := by
  set f : ℂ → ℂ := e' ∘ e.symm with hf
  have himage : f '' (e '' W) = e' '' W := by
    rw [image_image]
    exact image_congr fun x hx ↦ by rw [hf, Function.comp_apply, e.left_inv (h hx)]
  have hmem : ∀ ζ ∈ e '' W, ∃ x ∈ W, e x = ζ ∧ e.symm ζ = x := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl, e.left_inv (h hx)⟩
  have hinj : InjOn f (e '' W) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl, hx'⟩ := hmem a ha
    obtain ⟨y, hy, rfl, hy'⟩ := hmem b hb
    rw [hf, Function.comp_apply, Function.comp_apply, hx', hy'] at hab
    rw [e'.injOn (h' hx) (h' hy) hab]
  have hderiv : ∀ ζ ∈ e '' W, HasFDerivWithinAt f
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f ζ)).restrictScalars ℝ) (e '' W) ζ := by
    intro ζ hζ
    obtain ⟨x, hx, rfl, -⟩ := hmem ζ hζ
    have hd := differentiableAt_transition he he' (h hx) (h' hx)
    exact (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_image_chart e hW h) hderiv hinj]
  refine setLIntegral_congr_fun (measurableSet_image_chart e hW h) fun ζ hζ ↦ ?_
  obtain ⟨x, hx, rfl, hx'⟩ := hmem ζ hζ
  have hfx : f (e x) = e' x := by rw [hf, Function.comp_apply, hx']
  have hdet : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f (e x))).restrictScalars ℝ).det
      = ‖deriv f (e x)‖ ^ 2 := by
    change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ
      (deriv f (e x))).toLinearMap.restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars, LinearMap.det_ring, Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq]
    simp
  simp only [hdet, hfx, hx', e'.left_inv (h' hx), abs_of_nonneg (sq_nonneg ‖deriv f (e x)‖)]
  rw [hypDensity_change he he' (h hx) (h' hx), mul_pow, ENNReal.ofReal_pow (norm_nonneg _),
    mul_comm]

end Chart

/-- A finite surface is cut into finitely many measurable pieces, each in the domain of a
chart. -/
private theorem FiniteSurface.exists_partition [MeasurableSpace X] [BorelSpace X]
    (S : FiniteSurface X) (hc : IsCompact (closure S.carrier)) :
    ∃ (n : ℕ) (e : Fin n → OpenPartialHomeomorph X ℂ) (F : Fin n → Set X),
      (∀ k, e k ∈ atlas ℂ X) ∧ (∀ k, MeasurableSet (F k)) ∧ (∀ k, F k ⊆ (e k).source) ∧
      Pairwise (Function.onFun Disjoint F) ∧ ⋃ k, F k = S.carrier := by
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x : X ↦ (chartAt ℂ x).source)
    (fun x ↦ (chartAt ℂ x).open_source) fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source ℂ x⟩
  set u : Fin t.card → X := fun k ↦ (t.equivFin.symm k).val with hu
  set G : Fin t.card → Set X := fun k ↦ S.carrier ∩ (chartAt ℂ (u k)).source
  refine ⟨t.card, fun k ↦ chartAt ℂ (u k), disjointed G, fun k ↦ chart_mem_atlas ℂ _,
    fun k ↦ ?_, fun k ↦ (disjointed_subset G k).trans inter_subset_right,
    disjoint_disjointed G, ?_⟩
  · have hm : ∀ j, MeasurableSet (G j) := fun j ↦
      (S.isOpen_carrier.inter (chartAt ℂ (u j)).open_source).measurableSet
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hm k).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hm j)
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun k ↦ inter_subset_left) fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (subset_closure hx))
    refine mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, hx, ?_⟩
    simpa [hu] using hxy

section Sum
variable [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] (S : FiniteSurface X)

/-- The sum of the areas of the pieces of a set is its area in any chart containing it. -/
private theorem FiniteSurface.sum_lintegral_partition {n : ℕ}
    {e : Fin n → OpenPartialHomeomorph X ℂ} {F : Fin n → Set X} (he : ∀ k, e k ∈ atlas ℂ X)
    (hF : ∀ k, MeasurableSet (F k)) (hsub : ∀ k, F k ⊆ (e k).source)
    (hd : Pairwise (Function.onFun Disjoint F)) (hU : ⋃ k, F k = S.carrier)
    {e' : OpenPartialHomeomorph X ℂ} (he' : e' ∈ charts X) {Y : Set X} (hY : MeasurableSet Y)
    (hYs : Y ⊆ e'.source) :
    ∑ k, ∫⁻ ζ in e k '' (F k ∩ Y), hypDensity S.carrier (e k) ((e k).symm ζ) ^ 2
      = ∫⁻ ζ in e' '' (Y ∩ S.carrier), hypDensity S.carrier e' (e'.symm ζ) ^ 2 := by
  have hm : ∀ k, MeasurableSet (F k ∩ Y) := fun k ↦ (hF k).inter hY
  have h1 : ∀ k, ∫⁻ ζ in e k '' (F k ∩ Y), hypDensity S.carrier (e k) ((e k).symm ζ) ^ 2
      = ∫⁻ ζ in e' '' (F k ∩ Y), hypDensity S.carrier e' (e'.symm ζ) ^ 2 := fun k ↦
    lintegral_density_change (IsManifold.subset_maximalAtlas (he k)) he' (hm k)
      (inter_subset_left.trans (hsub k)) (inter_subset_right.trans hYs)
  have h2 : e' '' (Y ∩ S.carrier) = ⋃ k, e' '' (F k ∩ Y) := by
    rw [← image_iUnion, ← iUnion_inter, hU, inter_comm]
  rw [h2, lintegral_iUnion, tsum_fintype]
  · exact Finset.sum_congr rfl fun k _ ↦ h1 k
  · exact fun k ↦ measurableSet_image_chart e' (hm k) (inter_subset_right.trans hYs)
  · intro j k hjk
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h := e'.injOn (hYs hy.2) (hYs hx.2) hxy
    exact disjoint_left.1 (hd hjk) hx.1 (h ▸ hy.1)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The area of a measurable set inside a chart, for a hyperbolic area given on the atlas. -/
private theorem FiniteSurface.hypArea_apply_atlas {A : Measure X} (hA : IsHypArea S.carrier A)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) {Y : Set X} (hY : MeasurableSet Y)
    (hYs : Y ⊆ e.source) :
    A Y = ∫⁻ ζ in e '' (Y ∩ S.carrier), hypDensity S.carrier e (e.symm ζ) ^ 2 := by
  have hm : AEMeasurable e (A.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hZ : MeasurableSet (e '' Y) := measurableSet_image_chart e hY hYs
  have h := congrArg (fun μ : Measure ℂ ↦ μ (e '' Y)) (hA.2 e he)
  have hpre : e ⁻¹' (e '' Y) ∩ e.source = Y := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hx⟩
      exact e.injOn (hYs hy) hx hxy ▸ hy
    · exact fun hx ↦ ⟨mem_image_of_mem e hx, hYs hx⟩
  have himage : e '' Y ∩ (e.target ∩ e.symm ⁻¹' S.carrier) = e '' (Y ∩ S.carrier) := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, -, hS⟩
      rw [mem_preimage, e.left_inv (hYs hx)] at hS
      exact ⟨x, ⟨hx, hS⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, e.map_source (hYs hx.1), ?_⟩
      rw [mem_preimage, e.left_inv (hYs hx.1)]
      exact hx.2
  rw [Measure.map_apply_of_aemeasurable hm hZ,
    Measure.restrict_apply' e.open_source.measurableSet, hpre, withDensity_apply _ hZ,
    Measure.restrict_restrict hZ, himage] at h
  exact h

/-- The area of a measurable set inside any chart of the maximal atlas. -/
theorem FiniteSurface.hypArea_apply (hc : IsCompact (closure S.carrier)) {A : Measure X}
    (hA : IsHypArea S.carrier A) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {Y : Set X}
    (hY : MeasurableSet Y) (hYs : Y ⊆ e.source) :
    A Y = ∫⁻ ζ in e '' (Y ∩ S.carrier), hypDensity S.carrier e (e.symm ζ) ^ 2 := by
  obtain ⟨n, c, F, hcA, hF, hsub, hd, hU⟩ := S.exists_partition hc
  have h1 : A Y = A (⋃ k, F k ∩ Y) := by
    rw [← iUnion_inter, hU, inter_comm]
    exact (measure_inter_conull hA.1).symm
  rw [h1, measure_iUnion (fun j k hjk ↦ (hd hjk).mono inter_subset_left inter_subset_left)
    (fun k ↦ (hF k).inter hY), tsum_fintype,
    ← S.sum_lintegral_partition hcA hF hsub hd hU he hY hYs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 : F k ∩ Y ∩ S.carrier = F k ∩ Y :=
    inter_eq_left.2 (inter_subset_left.trans (hU ▸ subset_iUnion F k))
  rw [S.hypArea_apply_atlas hA (hcA k) ((hF k).inter hY) (inter_subset_left.trans (hsub k)), h2]

end Sum

section Collar
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] (S : FiniteSurface X)
  (hc : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))
include hc hH

section
variable [MeasurableSpace X] [BorelSpace X] {A : Measure X}

omit [T2Space X] hc hH in
/-- A finite surface has a hyperbolic area. -/
theorem FiniteSurface.exists_isHypArea (hc : IsCompact (closure S.carrier)) :
    ∃ A : Measure X, IsHypArea S.carrier A := by
  obtain ⟨n, c, F, hcA, hF, hsub, hd, hU⟩ := S.exists_partition hc
  set g : Fin n → ℂ → ℝ≥0∞ := fun k ζ ↦ hypDensity S.carrier (c k) ((c k).symm ζ) ^ 2
  set ν : Fin n → Measure X := fun k ↦
    ((volume.restrict (c k '' F k)).withDensity (g k)).map (c k).symm with hν
  have hνY : ∀ k Y, MeasurableSet Y → ν k Y = ∫⁻ ζ in c k '' (F k ∩ Y), g k ζ := by
    intro k Y hY
    have hZ : MeasurableSet (c k '' F k) := measurableSet_image_chart (c k) (hF k) (hsub k)
    have htar : c k '' F k ⊆ (c k).target := by
      rintro _ ⟨x, hx, rfl⟩
      exact (c k).map_source (hsub k hx)
    have hm : AEMeasurable (c k).symm ((volume.restrict (c k '' F k)).withDensity (g k)) :=
      (((c k).continuousOn_symm.mono htar).aemeasurable hZ).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have himage : (c k).symm ⁻¹' Y ∩ c k '' F k = c k '' (F k ∩ Y) := by
      ext z
      constructor
      · rintro ⟨hzY, x, hx, rfl⟩
        rw [mem_preimage, (c k).left_inv (hsub k hx)] at hzY
        exact ⟨x, ⟨hx, hzY⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, x, hx.1, rfl⟩
        rw [mem_preimage, (c k).left_inv (hsub k hx.1)]
        exact hx.2
    simp only [hν]
    rw [Measure.map_apply_of_aemeasurable hm hY, withDensity_apply',
      Measure.restrict_restrict' hZ, himage]
  have hAY : ∀ Y, MeasurableSet Y →
      Measure.sum ν Y = ∑ k, ∫⁻ ζ in c k '' (F k ∩ Y), g k ζ := fun Y hY ↦ by
    rw [Measure.sum_apply _ hY, tsum_fintype]
    exact Finset.sum_congr rfl fun k _ ↦ hνY k Y hY
  refine ⟨Measure.sum ν, ?_, fun e he ↦ Measure.ext fun Z hZ ↦ ?_⟩
  · rw [hAY _ S.isOpen_carrier.measurableSet.compl]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h : F k ∩ S.carrierᶜ = ∅ :=
      disjoint_iff_inter_eq_empty.1
        (disjoint_compl_right_iff_subset.2 (hU ▸ subset_iUnion F k))
    rw [h, image_empty, Measure.restrict_empty, lintegral_zero_measure]
  · have hm : AEMeasurable e ((Measure.sum ν).restrict e.source) :=
      e.continuousOn.aemeasurable e.open_source.measurableSet
    have hY : MeasurableSet (e.source ∩ e ⁻¹' Z) := measurableSet_source_inter_preimage e hZ
    have himage : Z ∩ (e.target ∩ e.symm ⁻¹' S.carrier)
        = e '' (e.source ∩ e ⁻¹' Z ∩ S.carrier) := by
      ext z
      constructor
      · rintro ⟨hz, ht, hS⟩
        refine ⟨e.symm z, ⟨⟨e.map_target ht, ?_⟩, hS⟩, e.right_inv ht⟩
        rwa [mem_preimage, e.right_inv ht]
      · rintro ⟨x, ⟨⟨hx, hxZ⟩, hxS⟩, rfl⟩
        refine ⟨hxZ, e.map_source hx, ?_⟩
        rwa [mem_preimage, e.left_inv hx]
    rw [Measure.map_apply_of_aemeasurable hm hZ,
      Measure.restrict_apply' e.open_source.measurableSet, inter_comm, hAY _ hY,
      withDensity_apply _ hZ, Measure.restrict_restrict hZ, himage]
    exact S.sum_lintegral_partition hcA hF hsub hd hU (IsManifold.subset_maximalAtlas he) hY
      inter_subset_left

omit [T2Space X] hH in
/-- The area of a funnel, read in the collar coordinate. -/
private theorem FiniteSurface.map_area_funnel (hA : IsHypArea S.carrier A) (i : Fin S.numEnds)
    {s : ℝ} (hs : S.inner i ≤ s) :
    (A.restrict (S.funnel i s)).map (S.collar i)
      = (volume.restrict {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1}).withDensity
        fun ζ ↦ hypDensity S.carrier (S.collar i) ((S.collar i).symm ζ) ^ 2 := by
  have hfo : MeasurableSet (S.funnel i s) := (FiniteSurface.isOpen_funnel s).measurableSet
  have hm : AEMeasurable (S.collar i) (A.restrict (S.funnel i s)) :=
    ((S.collar i).continuousOn.mono fun _ (hx : _ ∈ S.funnel i s) ↦ hx.1).aemeasurable hfo
  refine Measure.ext fun Z hZ ↦ ?_
  set Y := (S.collar i).source ∩ S.collar i ⁻¹' Z ∩ S.funnel i s
  have hY : MeasurableSet Y := (measurableSet_source_inter_preimage _ hZ).inter hfo
  have h1 : S.collar i ⁻¹' Z ∩ S.funnel i s = Y := by
    ext x
    exact ⟨fun hx ↦ ⟨⟨hx.2.1, hx.1⟩, hx.2⟩, fun hx ↦ ⟨hx.1.2, hx.2⟩⟩
  have h2 : Y ∩ S.carrier = Y :=
    inter_eq_left.2 (inter_subset_right.trans (FiniteSurface.funnel_subset_carrier s))
  have h3 : S.collar i '' Y = Z ∩ {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.1.2, hx.2.2⟩
    · rintro ⟨hz, h4, h5⟩
      have ht := FiniteSurface.mem_collar_target (hs.trans_lt h4) h5
      have h6 := (S.collar i).right_inv ht
      have h7 := (S.collar i).map_target ht
      refine ⟨(S.collar i).symm z, ⟨⟨h7, ?_⟩, h7, ?_, ?_⟩, h6⟩
      · rwa [mem_preimage, h6]
      · rwa [h6]
      · rwa [h6]
  rw [Measure.map_apply_of_aemeasurable hm hZ, Measure.restrict_apply' hfo, h1,
    S.hypArea_apply hc hA (S.collar_mem i) hY fun x hx ↦ hx.1.1, h2, h3,
    withDensity_apply _ hZ, Measure.restrict_restrict hZ]

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] hc hH [BorelSpace X] [MeasurableSpace X] in
/-- The area of the disc outside a radius, as a density. -/
private theorem areaDisc_restrict {s : ℝ} :
    areaDisc.restrict {ζ : ℂ | s < ‖ζ‖} = (volume.restrict {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1}).withDensity
      fun ζ ↦ ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2)) ^ 2 := by
  have hm : MeasurableSet {ζ : ℂ | s < ‖ζ‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hset : {ζ : ℂ | s < ‖ζ‖} ∩ ball 0 1 = {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
    ext ζ
    simp
  have hW : MeasurableSet {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} := hm.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have h : ((4 : ℝ≥0∞) • fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2)⁻¹ ^ 2))
      =ᵐ[volume.restrict {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1}]
        fun ζ ↦ ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2)) ^ 2 := by
    filter_upwards [ae_restrict_mem hW] with ζ hζ
    have h1 : 0 ≤ 2 / (1 - ‖ζ‖ ^ 2) :=
      div_nonneg two_pos.le (by nlinarith [norm_nonneg ζ, hζ.2])
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_pow h1, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [areaDisc, hyperbolicArea, Measure.restrict_smul, restrict_withDensity hm,
    Measure.restrict_restrict hm, hset, ← withDensity_congr_ae h,
    withDensity_smul _ (by fun_prop)]
  rfl

omit [T2Space X] hH in
/-- Bounds of the density on a funnel give bounds of the area. -/
private theorem FiniteSurface.area_bounds (hA : IsHypArea S.carrier A) (i : Fin S.numEnds)
    {s k : ℝ} (hs : S.inner i ≤ s) (hk : 1 ≤ k)
    (h : ∀ x ∈ S.funnel i s, ENNReal.ofReal (k⁻¹ * (2 / (1 - ‖S.collar i x‖ ^ 2)))
        ≤ hypDensity S.carrier (S.collar i) x ∧
      hypDensity S.carrier (S.collar i) x
        ≤ ENNReal.ofReal (k * (2 / (1 - ‖S.collar i x‖ ^ 2)))) :
    (k ^ 2).toNNReal⁻¹ • areaDisc.restrict {ζ | s < ‖ζ‖}
        ≤ (A.restrict (S.funnel i s)).map (S.collar i) ∧
      (A.restrict (S.funnel i s)).map (S.collar i)
        ≤ (k ^ 2).toNNReal • areaDisc.restrict {ζ | s < ‖ζ‖} := by
  have hk0 : 0 < k := by linarith
  have hB : (k ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hBv : (((k ^ 2).toNNReal : NNReal) : ℝ≥0∞) = ENNReal.ofReal k ^ 2 := by
    rw [← ENNReal.ofReal_pow hk0.le]
    rfl
  set W := {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hWm : MeasurableSet W := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet
  set g : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2)) ^ 2
  have hgm : Measurable g := by fun_prop
  set d : ℂ → ℝ≥0∞ := fun ζ ↦ hypDensity S.carrier (S.collar i) ((S.collar i).symm ζ) ^ 2
  have hpt : ∀ ζ ∈ W, ((k ^ 2).toNNReal : ℝ≥0∞)⁻¹ * g ζ ≤ d ζ ∧
      d ζ ≤ ((k ^ 2).toNNReal : ℝ≥0∞) * g ζ := by
    intro ζ hζ
    have ht := FiniteSurface.mem_collar_target (hs.trans_lt hζ.1) hζ.2
    have h6 := (S.collar i).right_inv ht
    have hx : (S.collar i).symm ζ ∈ S.funnel i s :=
      ⟨(S.collar i).map_target ht, h6.symm ▸ hζ.1, h6.symm ▸ hζ.2⟩
    obtain ⟨h1, h2⟩ := h _ hx
    rw [h6] at h1 h2
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hk0.le), ENNReal.ofReal_inv_of_pos hk0] at h1
    rw [ENNReal.ofReal_mul hk0.le] at h2
    rw [hBv, ENNReal.inv_pow]
    change _ * ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2)) ^ 2
        ≤ hypDensity S.carrier (S.collar i) ((S.collar i).symm ζ) ^ 2 ∧
      hypDensity S.carrier (S.collar i) ((S.collar i).symm ζ) ^ 2
        ≤ _ * ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2)) ^ 2
    rw [← mul_pow, ← mul_pow]
    exact ⟨pow_le_pow_left₀ zero_le h1 2, pow_le_pow_left₀ zero_le h2 2⟩
  have hae : ∀ᵐ ζ ∂volume.restrict W, ζ ∈ W := ae_restrict_mem hWm
  rw [S.map_area_funnel hc hA i hs, areaDisc_restrict]
  change ((k ^ 2).toNNReal⁻¹ • (volume.restrict W).withDensity g
      ≤ (volume.restrict W).withDensity d) ∧
    (volume.restrict W).withDensity d ≤ (k ^ 2).toNNReal • (volume.restrict W).withDensity g
  constructor
  · rw [ENNReal.smul_def, ENNReal.coe_inv hB, ← withDensity_smul _ hgm]
    exact withDensity_mono (hae.mono fun ζ hζ ↦ (hpt ζ hζ).1)
  · rw [ENNReal.smul_def, ← withDensity_smul _ hgm]
    exact withDensity_mono (hae.mono fun ζ hζ ↦ (hpt ζ hζ).2)

/-- Near an end the hyperbolic area is comparable with the area of the disc. -/
theorem FiniteSurface.area_collar (hA : IsHypArea S.carrier A) (i : Fin S.numEnds) {s : ℝ}
    (hs : s ∈ Ioo (S.inner i) 1) : ∃ B : NNReal, 1 ≤ B ∧
      B⁻¹ • areaDisc.restrict {ζ | s < ‖ζ‖} ≤ (A.restrict (S.funnel i s)).map (S.collar i) ∧
      (A.restrict (S.funnel i s)).map (S.collar i) ≤ B • areaDisc.restrict {ζ | s < ‖ζ‖} := by
  obtain ⟨k, hk, h⟩ := S.hypDensity_collar_global hH i hs
  refine ⟨(k ^ 2).toNNReal, ?_, S.area_bounds hc hA i hs.1.le hk h⟩
  rw [Real.one_le_toNNReal]
  exact one_le_pow₀ hk

/-- Near an end the ratio of the hyperbolic area and the area of the disc tends to `1`. -/
theorem FiniteSurface.area_collar_ratio (hA : IsHypArea S.carrier A) (i : Fin S.numEnds)
    {η : NNReal} (hη : 0 < η) :
    ∃ s₁ ∈ Ioo (S.inner i) 1, ∀ s ∈ Ico s₁ 1,
      (1 + η)⁻¹ • areaDisc.restrict {ζ | s < ‖ζ‖} ≤ (A.restrict (S.funnel i s)).map (S.collar i) ∧
      (A.restrict (S.funnel i s)).map (S.collar i)
        ≤ (1 + η) • areaDisc.restrict {ζ | s < ‖ζ‖} := by
  set ε : ℝ := min ((η : ℝ) / 3) 1
  have : (0 : ℝ) < η := hη
  have hε0 : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεη : ε ≤ η / 3 := min_le_left _ _
  have hsq : (1 + ε) ^ 2 ≤ 1 + η := by
    nlinarith
  obtain ⟨t, ht, h⟩ := S.hypDensity_collar hH i hε0
  refine ⟨t, ht, fun s hs ↦ ?_⟩
  obtain ⟨h1, h2⟩ := S.area_bounds hc hA i (ht.1.le.trans hs.1) (k := 1 + ε) (by linarith)
    fun x hx ↦ h x (FiniteSurface.funnel_anti hs.1 hx)
  have hB : ((1 + ε) ^ 2).toNNReal ≤ 1 + η := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact_mod_cast hsq
  have hB0 : 0 < ((1 + ε) ^ 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
  constructor
  · refine le_trans (Measure.le_iff'.2 fun Z ↦ ?_) h1
    simp only [smul_apply]
    exact smul_le_smul_of_nonneg_right (inv_anti₀ hB0 hB) zero_le
  · refine h2.trans (Measure.le_iff'.2 fun Z ↦ ?_)
    simp only [smul_apply]
    exact smul_le_smul_of_nonneg_right hB zero_le

end
end Collar

end FRS
