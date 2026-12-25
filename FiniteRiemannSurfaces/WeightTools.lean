/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar
public import TauCeti.Analysis.Complex.Conformal.Laplacian

/-!
# Tools on subharmonic weights (blueprint M08, E1-E5)

Change of variables, localization, local Lipschitz continuity and a weak product rule for the
weights `AnalysisToolkit.IsSubharmonicWeight`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit InnerProductSpace
open scoped Manifold ENNReal NNReal Laplacian

namespace FRS

/-! ### Measures -/

/-- The preimage of a measurable set under a map continuous on a measurable set, cut with that
set, is measurable. -/
theorem measurableSet_inter_preimage_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {f : α → β} {t : Set α} {s : Set β} (hf : ContinuousOn f t)
    (ht : MeasurableSet t) (hs : MeasurableSet s) : MeasurableSet (t ∩ f ⁻¹' s) := by
  have h : MeasurableSet (t.domRestrict f ⁻¹' s) := hf.domRestrict.measurable hs
  have h' := ht.subtype_image h
  rwa [show t.domRestrict f = f ∘ Subtype.val from rfl, preimage_comp,
    Subtype.image_preimage_coe] at h'

/-- The push-forward by a partial homeomorphism of the restriction of a measure to its source. -/
theorem map_restrict_source_apply {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) (μ : Measure X) {s : Set Y} (hs : MeasurableSet s) :
    (μ.restrict e.source).map e s = μ (e.source ∩ e ⁻¹' s) := by
  have hm := e.open_source.measurableSet
  rw [Measure.map_apply_of_aemeasurable (e.continuousOn.aemeasurable hm) hs,
    Measure.restrict_apply' hm, inter_comm]

/-- An inequality of measures that holds on each set of a countable cover of a carrier. -/
theorem measure_le_of_restrict_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {U : ℕ → Set α} (hU : ∀ n, MeasurableSet (U n)) (h0 : μ (⋃ n, U n)ᶜ = 0)
    (h : ∀ n, μ.restrict (U n) ≤ ν.restrict (U n)) : μ ≤ ν := by
  have key : μ.restrict (⋃ n, U n) ≤ ν.restrict (⋃ n, U n) := by
    have hd : ∀ n, MeasurableSet (disjointed U n) := fun n ↦ MeasurableSet.disjointed hU n
    rw [← iUnion_disjointed,
      Measure.restrict_iUnion (disjoint_disjointed U) hd,
      Measure.restrict_iUnion (disjoint_disjointed U) hd]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    refine tsum_le_tsum fun n ↦ ?_
    have h' : μ.restrict (disjointed U n) ≤ ν.restrict (disjointed U n) := by
      have := Measure.restrict_mono (μ := μ.restrict (U n)) (ν := ν.restrict (U n))
        (Subset.refl (disjointed U n)) (h n)
      rwa [Measure.restrict_restrict_of_subset (disjointed_subset U n),
        Measure.restrict_restrict_of_subset (disjointed_subset U n)] at this
    exact Measure.le_iff'.1 h' s
  have hμ : μ.restrict (⋃ n, U n) = μ :=
    Measure.restrict_eq_self_of_ae_mem h0
  rw [← hμ]
  exact key.trans Measure.restrict_le_self

/-! ### E1. Change of variables -/

/-- **Conformal invariance** of weights: pull-back by a biholomorphism of plane open sets. -/
theorem isSubharmonicWeight_comp (e : OpenPartialHomeomorph ℂ ℂ)
    (he : DifferentiableOn ℂ e e.source) (he' : DifferentiableOn ℂ e.symm e.target)
    {φ : ℂ → ℝ} {ν : Measure ℂ} (h : IsSubharmonicWeight e.target φ ν) :
    IsSubharmonicWeight e.source (φ ∘ e) ((ν.restrict e.target).map e.symm) := by
  have happ : ∀ s, MeasurableSet s → (ν.restrict e.target).map e.symm s
      = ν (e.target ∩ e.symm ⁻¹' s) := fun s hs ↦ by
    have := map_restrict_source_apply e.symm ν hs
    rwa [e.symm_source] at this
  refine ⟨h.continuousOn.comp e.continuousOn e.mapsTo, fun K hK hKc ↦ ?_, ?_,
    fun χ hχ hc hs ↦ ?_⟩
  · rw [happ K hKc.measurableSet]
    refine (measure_mono (t := e '' K) ?_).trans_lt
      (h.measure_lt_top _ (e.mapsTo.mono_left hK).image_subset
        (hKc.image_of_continuousOn (e.continuousOn.mono hK)))
    rintro y ⟨hy, hyK⟩
    exact ⟨e.symm y, hyK, e.right_inv hy⟩
  · rw [happ _ e.open_source.measurableSet.compl]
    have : e.target ∩ e.symm ⁻¹' e.sourceᶜ = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ hy.2 (e.map_target hy.1)
    rw [this, measure_empty]
  classical
  set η : ℂ → ℝ := e.target.indicator (χ ∘ e.symm) with hη
  set L := e '' tsupport χ
  have hLc : IsCompact L := hc.isCompact.image_of_continuousOn (e.continuousOn.mono hs)
  have hLt : L ⊆ e.target := (e.mapsTo.mono_left hs).image_subset
  have hη0 : ∀ y ∉ L, η y = 0 := fun y hy ↦ by
    by_cases hyt : y ∈ e.target
    · rw [hη, indicator_of_mem hyt, Function.comp_apply]
      exact image_eq_zero_of_notMem_tsupport fun h' ↦ hy ⟨e.symm y, h', e.right_inv hyt⟩
    · exact indicator_of_notMem hyt _
  have hsη : tsupport η ⊆ L :=
    closure_minimal (fun y hy ↦ by_contra fun h' ↦ hy (hη0 y h')) hLc.isClosed
  have hcη : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact hLc
    ((subset_tsupport η).trans hsη)
  have hsymm : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target :=
    (he'.contDiffOn e.open_target).restrict_scalars ℝ
  have hηs : ContDiff ℝ (⊤ : ℕ∞) η := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ e.target
    · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (χ ∘ e.symm) y :=
        hχ.contDiffAt.comp y (hsymm.contDiffAt (e.open_target.mem_nhds hy))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hy] with w hw
      rw [hη, indicator_of_mem hw]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds fun h' ↦ hy (hLt h')] with w hw
      exact hη0 w hw
  have hηχ : ∀ z ∈ e.source, η (e z) = χ z := fun z hz ↦ by
    rw [hη, indicator_of_mem (e.map_source hz), Function.comp_apply,
      e.left_inv hz]
  have hΔ : ∀ z ∈ e.source, Δ χ z = ‖deriv e z‖ ^ 2 * Δ η (e z) := fun z hz ↦ by
    have h1 : χ =ᶠ[𝓝 z] η ∘ e := by
      filter_upwards [e.open_source.mem_nhds hz] with w hw
      exact (hηχ w hw).symm
    rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds,
      TauCeti.laplacian_comp_eq_norm_deriv_sq_smul
        (hηs.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
        ((he.contDiffOn e.open_source (n := 2)).contDiffAt (e.open_source.mem_nhds hz)),
        smul_eq_mul]
  have hd : ∀ z ∈ e.source, HasFDerivWithinAt e
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv e z)).restrictScalars ℝ) e.source z :=
    fun z hz ↦ (((he.differentiableAt (e.open_source.mem_nhds hz)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ)).hasFDerivWithinAt
  have hdet : ∀ c : ℂ,
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := fun c ↦ by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume e.open_source.measurableSet
    hd e.injOn (fun y ↦ φ y * Δ η y)
  rw [e.image_source_eq_target] at hcov
  have h1 : ∫ z, (φ ∘ e) z * Δ χ z = ∫ z in e.source, (φ ∘ e) z * Δ χ z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [TauCeti.laplacian_of_notMem_tsupport fun h' ↦ hz (hs h'), mul_zero]).symm
  have h2 : ∫ y in e.target, φ y * Δ η y = ∫ y, φ y * Δ η y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [TauCeti.laplacian_of_notMem_tsupport fun h' ↦ hy (hLt (hsη h')), mul_zero]
  have h3 : ∫ z in e.source, (φ ∘ e) z * Δ χ z = ∫ y in e.target, φ y * Δ η y := by
    rw [hcov]
    refine setIntegral_congr_fun e.open_source.measurableSet fun z hz ↦ ?_
    simp only [hdet, abs_pow, abs_norm, smul_eq_mul, Function.comp_apply, hΔ z hz]
    ring
  rw [h1, h3, h2, h.integral_mul_laplacian η hηs hcη (hsη.trans hLt),
    integral_map (show AEMeasurable e.symm (ν.restrict e.target) from
      e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
      hχ.continuous.aestronglyMeasurable, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := e.target) fun y hy ↦ hη0 y fun h' ↦ hy (hLt h')]
  refine setIntegral_congr_fun e.open_target.measurableSet fun y hy ↦ ?_
  simp only [hη, indicator_of_mem hy, Function.comp_apply]

/-! ### E2. Localization -/

/-- **Localization**: a pair which is a weight near each point of `Ω` is a weight on `Ω`. -/
theorem isSubharmonicWeight_of_local {Ω : Set ℂ} {φ : ℂ → ℝ} {ν : Measure ℂ} (hν : ν Ωᶜ = 0)
    (h : ∀ z ∈ Ω, ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧
      IsSubharmonicWeight U φ (ν.restrict U)) :
    IsSubharmonicWeight Ω φ ν := by
  choose! U hUo hzU hUΩ hU using h
  have hcont : ContinuousOn φ Ω := fun z hz ↦
    ((hU z hz).continuousOn.continuousAt ((hUo z hz).mem_nhds (hzU z hz))).continuousWithinAt
  have hfin : ∀ K ⊆ Ω, IsCompact K → ν K < ∞ := by
    intro K hK hKc
    refine hKc.measure_lt_top_of_nhdsWithin fun z hz ↦ ?_
    obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
      ((hUo z (hK hz)).mem_nhds (hzU z (hK hz)))
    refine ⟨closedBall z r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr), ?_⟩
    have := (hU z (hK hz)).measure_lt_top _ hrU (isCompact_closedBall z r)
    rwa [Measure.restrict_eq_self _ hrU] at this
  refine ⟨hcont, hfin, hν, fun χ hχ hc hs ↦ ?_⟩
  obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover (fun z : Ω ↦ U z)
    (fun z ↦ hUo z z.property) (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hs hz⟩, hzU z (hs hz)⟩)
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    (isClosed_tsupport χ) (fun z : t ↦ U z.val.val) (fun z ↦ hUo _ z.val.property)
    (fun z hz ↦ by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩)
  set χ' : t → ℂ → ℝ := fun i z ↦ θ i z * χ z with hχ'
  have hsm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (χ' i) := fun i ↦ (θ i).contMDiff.contDiff.mul hχ
  have hcs : ∀ i, HasCompactSupport (χ' i) := fun i ↦ hc.mul_left
  have hsub : ∀ i, tsupport (χ' i) ⊆ U i.val.val := fun i ↦
    (tsupport_mul_subset_left (g := χ)).trans (hθ i)
  have hsubχ : ∀ i, tsupport (χ' i) ⊆ tsupport χ := fun i ↦
    tsupport_mul_subset_right (f := θ i)
  have hsum : χ = fun z ↦ ∑ i, χ' i z := by
    funext z
    by_cases hz : z ∈ tsupport χ
    · have h1 := θ.sum_eq_one hz
      rw [finsum_eq_sum_of_fintype] at h1
      rw [hχ', ← Finset.sum_mul, h1, one_mul]
    · simp [hχ', image_eq_zero_of_notMem_tsupport hz]
  have hΔ : ∀ z, Δ χ z = ∑ i, Δ (χ' i) z := by
    intro z
    have key : ∀ s : Finset t, Δ (fun z ↦ ∑ i ∈ s, χ' i z) z = ∑ i ∈ s, Δ (χ' i) z := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have h2 : ∀ g : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ContDiffAt ℝ 2 g z := fun g hg ↦
          (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
        rw [← ih]
        exact (h2 _ (hsm a)).laplacian_add (h2 _ (ContDiff.sum fun i _ ↦ hsm i))
    conv_lhs => rw [hsum]
    exact key Finset.univ
  have hint : ∀ i, Integrable (fun z ↦ φ z * Δ (χ' i) z) := by
    intro i
    have hcΔ : Continuous (Δ (χ' i)) :=
      ((hsm i).of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
    have hsΔ : tsupport (Δ (χ' i)) ⊆ tsupport (χ' i) := TauCeti.tsupport_laplacian_subset _
    refine (ContinuousOn.continuous_of_tsupport_subset (f := fun z ↦ φ z * Δ (χ' i) z)
      (s := Ω) ?_ ?_ ?_).integrable_of_hasCompactSupport ((hcs i).laplacian.mul_left)
    · exact hcont.mul hcΔ.continuousOn
    · exact isOpen_iff_mem_nhds.2 fun z hz ↦
        mem_of_superset ((hUo z hz).mem_nhds (hzU z hz)) (hUΩ z hz)
    · exact ((tsupport_mul_subset_right (f := φ)).trans hsΔ).trans ((hsubχ i).trans hs)
  have hint' : ∀ i, Integrable (χ' i) ν := fun i ↦
    (hsm i).continuous.integrable_of_measure_tsupport_lt_top (hcs i)
      (hfin _ ((hsubχ i).trans hs) (hcs i).isCompact)
  have heach : ∀ i, ∫ z, φ z * Δ (χ' i) z = ∫ z, χ' i z ∂ν := by
    intro i
    rw [(hU _ i.val.property).integral_mul_laplacian _ (hsm i) (hcs i) (hsub i),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hsub i h')
  calc ∫ z, φ z * Δ χ z = ∫ z, ∑ i, φ z * Δ (χ' i) z := by
        simp_rw [hΔ, Finset.mul_sum]
    _ = ∑ i, ∫ z, χ' i z ∂ν := by
        rw [integral_finsetSum _ fun i _ ↦ hint i]
        exact Finset.sum_congr rfl fun i _ ↦ heach i
    _ = ∫ z, χ z ∂ν := by
        rw [← integral_finsetSum _ fun i _ ↦ hint' i]
        conv_rhs => rw [hsum]

/-! ### E4. Local Lipschitz continuity -/

/-- A weight whose measure is locally bounded by a multiple of the area is locally Lipschitz. -/
theorem locallyLipschitzOn_of_isSubharmonicWeight {Ω : Set ℂ} {φ : ℂ → ℝ}
    {ν : Measure ℂ} (h : IsSubharmonicWeight Ω φ ν)
    (hM : ∀ a ∈ Ω, ∃ R > 0, ∃ M : ℝ≥0, ball a R ⊆ Ω ∧ ν.restrict (ball a R) ≤ M • volume) :
    LocallyLipschitzOn Ω φ := by
  intro a ha
  obtain ⟨R, hR, M, hsub, hle⟩ := hM a ha
  obtain ⟨g, hg, -, hlip⟩ := h.exists_differentiableOn_re_approx_of_le_smul hsub hle
  have hsub' : closedBall a (R / 2) ⊆ ball a R := closedBall_subset_ball (by linarith)
  have hg1 : ContDiffOn ℝ 1 (fun z ↦ (g z).re) (ball a R) :=
    Complex.reCLM.contDiff.comp_contDiffOn
      ((hg.contDiffOn isOpen_ball (n := 1)).restrict_scalars ℝ)
  obtain ⟨K, hK⟩ := (hg1.mono hsub').exists_lipschitzOnWith one_ne_zero
    (convex_closedBall a (R / 2)) (isCompact_closedBall a (R / 2))
  refine ⟨4 * M * R.toNNReal + K, closedBall a (R / 2),
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a (half_pos hR)), ?_⟩
  have := (hlip.mono hsub').add hK
  simpa only [Pi.add_def, sub_add_cancel] using this

/-! ### E5. The weak product rule -/

/-- The second derivative of a product along a direction. -/
private theorem fderiv_fderiv_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v z : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun x ↦ f x * g x) w v) z v =
      f z * fderiv ℝ (fun w ↦ fderiv ℝ g w v) z v
        + 2 * (fderiv ℝ f z v * fderiv ℝ g z v)
        + g z * fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v := by
  have hd : ∀ h : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h → Differentiable ℝ h := fun h hh ↦
    hh.differentiable (by simp)
  have hD : ∀ h : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h →
      Differentiable ℝ (fun w ↦ fderiv ℝ h w v) := fun h hh ↦
    hd _ ((hh.fderiv_right (m := (⊤ : ℕ∞)) (mod_cast le_rfl)).clm_apply contDiff_const)
  have e1 : (fun w ↦ fderiv ℝ (fun x ↦ f x * g x) w v)
      = fun w ↦ f w * fderiv ℝ g w v + g w * fderiv ℝ f w v := by
    funext w
    rw [fderiv_fun_mul (hd f hf w) (hd g hg w)]
    simp
  have d1 : DifferentiableAt ℝ (fun w ↦ f w * fderiv ℝ g w v) z := (hd f hf z).mul (hD g hg z)
  have d2 : DifferentiableAt ℝ (fun w ↦ g w * fderiv ℝ f w v) z := (hd g hg z).mul (hD f hf z)
  rw [e1, fderiv_fun_add d1 d2, fderiv_fun_mul (hd f hf z) (hD g hg z),
    fderiv_fun_mul (hd g hg z) (hD f hf z)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The Laplacian in the plane with directional derivatives. -/
private theorem laplacian_eq_fderiv_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    Δ f z = fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1
      + fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I := by
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (mod_cast le_rfl)).differentiable (by simp)
  have h : ∀ v : ℂ, fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v = iteratedFDeriv ℝ 2 f z ![v, v] := by
    intro v
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply (hD z) (differentiableAt_const v)]
    simp
  rw [h, h, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]

/-- The directional derivative of a smooth function is smooth. -/
private theorem contDiff_fderiv_dir {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ fderiv ℝ f w v) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (mod_cast le_rfl)).clm_apply contDiff_const

/-- Integration by parts in one direction for a Lipschitz function against `η ∂ᵥχ`. -/
private theorem integral_lineDeriv_parts {f η χ : ℂ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (v : ℂ) :
    ∫ z, lineDeriv ℝ f z v * (η z * fderiv ℝ χ z v) =
      -∫ z, f z * (fderiv ℝ η z v * fderiv ℝ χ z v
        + η z * fderiv ℝ (fun w ↦ fderiv ℝ χ w v) z v) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ η z * fderiv ℝ χ z v) :=
    hη.mul (contDiff_fderiv_dir hχ v)
  have hgc : HasCompactSupport (fun z ↦ η z * fderiv ℝ χ z v) := hηc.mul_right
  obtain ⟨D, hD⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
  rw [hf.integral_lineDeriv_mul_eq hD hgc v, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have h1 : DifferentiableAt ℝ η z := hη.differentiable (by simp) z
  have h2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ χ w v) z :=
    (contDiff_fderiv_dir hχ v).differentiable (by simp) z
  have h3 : DifferentiableAt ℝ (fun w ↦ η w * fderiv ℝ χ w v) z := h1.mul h2
  dsimp only
  rw [h3.lineDeriv_eq_fderiv, fderiv_fun_mul h1 h2]
  simp only [map_neg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- A locally Lipschitz function with compact support is Lipschitz. -/
private theorem exists_lipschitzWith_of_locallyLipschitz {f : ℂ → ℝ} (hf : LocallyLipschitz f)
    {R : ℝ} (h0 : ∀ z, R ≤ ‖z‖ → f z = 0) : ∃ K, LipschitzWith K f := by
  obtain ⟨K, hK⟩ := (hf.locallyLipschitzOn (s := closedBall (0 : ℂ) (R + 1)))
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have key : ∀ x y : ℂ, ‖x‖ ≤ R → R + 1 < ‖y‖ → |f x - f y| ≤ (max B 0) * dist x y := by
    intro x y hx hy
    have h1 : 1 ≤ dist x y := by
      rw [dist_comm, dist_eq_norm]
      linarith [norm_sub_norm_le y x]
    rw [h0 y (by linarith), sub_zero]
    calc |f x| ≤ B := hB x (mem_closedBall_zero_iff.2 (by linarith))
      _ ≤ max B 0 * 1 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  refine ⟨max K (max B 0).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hmax : max B 0 ≤ (max K (max B 0).toNNReal : ℝ≥0) := by
    rw [NNReal.coe_max, Real.coe_toNNReal _ (le_max_right _ _)]
    exact le_max_right _ _
  have hKm : (K : ℝ) ≤ (max K (max B 0).toNNReal : ℝ≥0) := mod_cast le_max_left _ _
  have hbig : ∀ x y : ℂ, ‖x‖ ≤ R → R + 1 < ‖y‖ →
      dist (f x) (f y) ≤ (max K (max B 0).toNNReal : ℝ≥0) * dist x y := fun x y hx hy ↦
    (key x y hx hy).trans (mul_le_mul_of_nonneg_right hmax dist_nonneg)
  have hin : x ∈ closedBall (0 : ℂ) (R + 1) → y ∈ closedBall (0 : ℂ) (R + 1) →
      dist (f x) (f y) ≤ (max K (max B 0).toNNReal : ℝ≥0) * dist x y := fun hx hy ↦
    (hK.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hKm dist_nonneg)
  have hzero : R ≤ ‖x‖ → R ≤ ‖y‖ →
      dist (f x) (f y) ≤ (max K (max B 0).toNNReal : ℝ≥0) * dist x y := fun hx hy ↦ by
    rw [h0 x hx, h0 y hy, dist_self]
    positivity
  simp only [mem_closedBall_zero_iff] at hin
  rcases le_or_gt ‖x‖ (R + 1) with hx | hx <;> rcases le_or_gt ‖y‖ (R + 1) with hy | hy
  · exact hin hx hy
  · rcases le_or_gt ‖x‖ R with hx' | hx'
    · exact hbig x y hx' hy
    · exact hzero hx'.le (by linarith)
  · rcases le_or_gt ‖y‖ R with hy' | hy'
    · rw [dist_comm (f x), dist_comm x]
      exact hbig y x hy' hx
    · exact hzero (by linarith) hy'.le
  · exact hzero (by linarith) (by linarith)

/-- A function on an annulus, locally Lipschitz there, agrees near a smaller annulus with a
Lipschitz function supported in a disc of radius less than `1`. -/
private theorem exists_lipschitz_cutoff {r₀ r₁ r₂ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < r₁)
    (h₂ : r₁ < r₂) (h₃ : r₂ < 1) {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hlip : LocallyLipschitzOn {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} φ) :
    ∃ b c : ℝ, ∃ f : ℂ → ℝ, ∃ K : ℝ≥0, b < r₁ ∧ r₂ < c ∧ LipschitzWith K f ∧
      (∀ z : ℂ, b ≤ ‖z‖ → ‖z‖ ≤ c → f z = φ z) ∧
      ∃ d < (1 : ℝ), ∀ z : ℂ, d ≤ ‖z‖ → f z = 0 := by
  set Ω : Set ℂ := {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hr₁ : 0 < r₁ := h₀.trans h₁
  have hr₂ : 0 < r₂ := hr₁.trans h₂
  -- a cut-off with compact support in the annulus, equal to `1` near the transition region
  obtain ⟨a, ha, ha'⟩ : ∃ a, r₀ < a ∧ a < r₁ := exists_between h₁
  obtain ⟨d, hd, hd'⟩ : ∃ d, r₂ < d ∧ d < 1 := exists_between h₃
  obtain ⟨b, hb, hb'⟩ : ∃ b, a < b ∧ b < r₁ := exists_between ha'
  obtain ⟨c, hc, hc'⟩ : ∃ c, r₂ < c ∧ c < d := exists_between hd
  have ha0 : 0 < a := h₀.trans ha
  have hb0 : 0 < b := ha0.trans hb
  have hc0 : 0 < c := hr₂.trans hc
  have hd0 : 0 < d := hr₂.trans hd
  have sq_lt : ∀ {x y : ℝ}, 0 ≤ x → x < y → x ^ 2 < y ^ 2 := fun hx hxy ↦
    pow_lt_pow_left₀ hxy hx two_ne_zero
  set κ : ℂ → ℝ := fun ζ ↦
    (1 - smoothCutoff (a ^ 2) (b ^ 2) (‖ζ‖ ^ 2)) * smoothCutoff (c ^ 2) (d ^ 2) (‖ζ‖ ^ 2)
    with hκdef
  have hκ : ContDiff ℝ (⊤ : ℕ∞) κ :=
    (contDiff_const.sub ((contDiff_smoothCutoff _ _).comp (contDiff_norm_sq ℝ))).mul
      ((contDiff_smoothCutoff _ _).comp (contDiff_norm_sq ℝ))
  have hκ0 : ∀ ζ : ℂ, ‖ζ‖ ≤ a ∨ d ≤ ‖ζ‖ → κ ζ = 0 := by
    rintro ζ (hζ | hζ)
    · simp only [hκdef]
      rw [smoothCutoff_of_le (sq_lt ha0.le hb) (pow_le_pow_left₀ (norm_nonneg _) hζ 2), sub_self,
        zero_mul]
    · simp only [hκdef]
      rw [smoothCutoff_of_ge (sq_lt hc0.le hc') (pow_le_pow_left₀ hd0.le hζ 2), mul_zero]
  have hκ1 : ∀ ζ : ℂ, b ≤ ‖ζ‖ → ‖ζ‖ ≤ c → κ ζ = 1 := by
    intro ζ hζ hζ'
    simp only [hκdef]
    rw [smoothCutoff_of_ge (sq_lt ha0.le hb) (pow_le_pow_left₀ hb0.le hζ 2),
      smoothCutoff_of_le (sq_lt hc0.le hc') (pow_le_pow_left₀ (norm_nonneg _) hζ' 2), sub_zero,
      one_mul]
  set f : ℂ → ℝ := fun ζ ↦ κ ζ * φ ζ with hfdef
  have hfloc : LocallyLipschitz f := by
    intro x
    by_cases hx : x ∈ Ω
    · have hκl : LocallyLipschitz κ := (hκ.of_le (WithTop.coe_le_coe.2 le_top)).locallyLipschitz
      obtain ⟨K₁, t₁, ht₁, hK₁⟩ := hlip hx
      rw [hΩ.nhdsWithin_eq hx] at ht₁
      obtain ⟨K₂, t₂, ht₂, hK₂⟩ := hκl x
      have hpair : LocallyLipschitz fun p : ℝ × ℝ ↦ p.1 * p.2 :=
        (contDiff_fst.mul contDiff_snd : ContDiff ℝ 1 _).locallyLipschitz
      obtain ⟨K₃, t₃, ht₃, hK₃⟩ := hpair (κ x, φ x)
      have hcont : ContinuousAt (fun ζ ↦ (κ ζ, φ ζ)) x :=
        hκ.continuous.continuousAt.prodMk (hφ.continuousAt (hΩ.mem_nhds hx))
      refine ⟨K₃ * max K₂ K₁, t₁ ∩ t₂ ∩ (fun ζ ↦ (κ ζ, φ ζ)) ⁻¹' t₃,
        inter_mem (inter_mem ht₁ ht₂) (hcont.preimage_mem_nhds ht₃), ?_⟩
      have hpr : LipschitzOnWith (max K₂ K₁) (fun ζ ↦ (κ ζ, φ ζ))
          (t₁ ∩ t₂ ∩ (fun ζ ↦ (κ ζ, φ ζ)) ⁻¹' t₃) := by
        intro y hy z hz
        rw [Prod.edist_eq, ENNReal.coe_max, max_mul_of_nonneg _ _ zero_le]
        exact max_le_max (hK₂ hy.1.2 hz.1.2) (hK₁ hy.1.1 hz.1.1)
      exact hK₃.comp hpr fun y hy ↦ hy.2
    · have hx' : ‖x‖ < a ∨ d < ‖x‖ := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hx ⟨ha.trans_le hcon.1, hcon.2.trans_lt hd'⟩
      have hev : ∀ᶠ y in 𝓝 x, f y = 0 := by
        rcases hx' with hx' | hx'
        · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx'] with y hy
          rw [hfdef]; dsimp only
          rw [hκ0 y (Or.inl (le_of_lt hy)), zero_mul]
        · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx'] with y hy
          rw [hfdef]; dsimp only
          rw [hκ0 y (Or.inr (le_of_lt hy)), zero_mul]
      refine ⟨0, {y | f y = 0}, hev, fun y hy z hz ↦ ?_⟩
      rw [mem_ofPred_eq] at hy hz
      simp [hy, hz]
  have hf0 : ∀ z : ℂ, d ≤ ‖z‖ → f z = 0 := fun z hz ↦ by
    rw [hfdef]; dsimp only
    rw [hκ0 z (Or.inr hz), zero_mul]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_locallyLipschitz hfloc hf0
  refine ⟨b, c, f, K, hb', hc, hK, fun z hz hz' ↦ ?_, d, hd', hf0⟩
  simp only [hfdef, hκ1 z hz hz', one_mul]

/-- The remainder `f Δχ + 2 ∇f · ∇χ` of the product rule is bounded, if `f` is Lipschitz and the
remainder vanishes outside the unit disc. -/
private theorem exists_abs_cutoff_remainder_le {f χ : ℂ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K f)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (h0 : ∀ z : ℂ, 1 < ‖z‖ → f z * Δ χ z + 2 * (lineDeriv ℝ f z 1 * fderiv ℝ χ z 1
      + lineDeriv ℝ f z Complex.I * fderiv ℝ χ z Complex.I) = 0) :
    ∃ Q : ℝ, ∀ z, |f z * Δ χ z + 2 * (lineDeriv ℝ f z 1 * fderiv ℝ χ z 1
      + lineDeriv ℝ f z Complex.I * fderiv ℝ χ z Complex.I)| ≤ Q := by
  set χ₁ : ℂ → ℝ := fun z ↦ fderiv ℝ χ z 1
  set χ₂ : ℂ → ℝ := fun z ↦ fderiv ℝ χ z Complex.I
  have hχc : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hχ₁c : Continuous χ₁ := (contDiff_fderiv_dir hχ 1).continuous
  have hχ₂c : Continuous χ₂ := (contDiff_fderiv_dir hχ Complex.I).continuous
  have hfc : Continuous f := hK.continuous
  set g : ℂ → ℝ := fun z ↦ |f z * Δ χ z| + 2 * (K * ‖(1 : ℂ)‖ * |χ₁ z|
    + K * ‖Complex.I‖ * |χ₂ z|)
  have hgc : Continuous g :=
    (hfc.mul hχc.continuous_laplacian).abs.add
      (((continuous_const.mul hχ₁c.abs).add (continuous_const.mul hχ₂c.abs)).const_mul 2)
  obtain ⟨Q, hQ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hgc.continuousOn
  refine ⟨max Q 0, fun z ↦ ?_⟩
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · refine le_trans ?_ ((le_abs_self _).trans ((hQ z (mem_closedBall_zero_iff.2 hz)).trans
      (le_max_left _ _)))
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) zero_le_two <;>
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (norm_lineDeriv_le_of_lipschitz ℝ hK) (abs_nonneg _)
  · rw [h0 z hz, abs_zero]
    exact le_max_right _ _

/-- Integration by parts for a product of a cut-off `χ` and a test function `η`: the function `φ`
may be replaced by a Lipschitz `f` in the terms which involve derivatives of `χ`. -/
private theorem integral_mul_laplacian_cutoff_mul {φ f χ η : ℂ → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K f) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (I4 : Integrable fun z ↦ χ z * φ z * Δ η z)
    (hfφ : ∀ z : ℂ, φ z * (2 * (fderiv ℝ χ z 1 * fderiv ℝ η z 1
          + fderiv ℝ χ z Complex.I * fderiv ℝ η z Complex.I) + η z * Δ χ z)
      = f z * (2 * (fderiv ℝ χ z 1 * fderiv ℝ η z 1
          + fderiv ℝ χ z Complex.I * fderiv ℝ η z Complex.I) + η z * Δ χ z)) :
    ∫ z, φ z * Δ (fun z ↦ χ z * η z) z = (∫ z, χ z * φ z * Δ η z)
      - ∫ z, (f z * Δ χ z + 2 * (lineDeriv ℝ f z 1 * fderiv ℝ χ z 1
        + lineDeriv ℝ f z Complex.I * fderiv ℝ χ z Complex.I)) * η z := by
  set χ₁ : ℂ → ℝ := fun z ↦ fderiv ℝ χ z 1 with hχ₁
  set χ₂ : ℂ → ℝ := fun z ↦ fderiv ℝ χ z Complex.I with hχ₂
  set q : ℂ → ℝ := fun z ↦ f z * Δ χ z
    + 2 * (lineDeriv ℝ f z 1 * χ₁ z + lineDeriv ℝ f z Complex.I * χ₂ z) with hqdef
  have hχη : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ χ z * η z) := hχ.mul hη
  have hχc : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hχ₁c : Continuous χ₁ := (contDiff_fderiv_dir hχ 1).continuous
  have hχ₂c : Continuous χ₂ := (contDiff_fderiv_dir hχ Complex.I).continuous
  have hfc : Continuous f := hK.continuous
  set η₁ : ℂ → ℝ := fun z ↦ fderiv ℝ η z 1 with hη₁
  set η₂ : ℂ → ℝ := fun z ↦ fderiv ℝ η z Complex.I with hη₂
  set χ₁₁ : ℂ → ℝ := fun z ↦ fderiv ℝ χ₁ z 1
  set χ₂₂ : ℂ → ℝ := fun z ↦ fderiv ℝ χ₂ z Complex.I
  have hΔχ : ∀ z, Δ χ z = χ₁₁ z + χ₂₂ z := fun z ↦ laplacian_eq_fderiv_fderiv hχ z
  have hΔm : ∀ z, Δ (fun z ↦ χ z * η z) z
      = χ z * Δ η z + 2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z := by
    intro z
    rw [laplacian_eq_fderiv_fderiv hχη, laplacian_eq_fderiv_fderiv hη,
      laplacian_eq_fderiv_fderiv hχ, fderiv_fderiv_mul hχ hη, fderiv_fderiv_mul hχ hη]
    simp only [hχ₁, hχ₂, hη₁, hη₂]
    ring
  have hη₁c : Continuous η₁ := (contDiff_fderiv_dir hη 1).continuous
  have hη₂c : Continuous η₂ := (contDiff_fderiv_dir hη Complex.I).continuous
  have hηd : Continuous η := hη.continuous
  have hχ₁₁c : Continuous χ₁₁ :=
    (contDiff_fderiv_dir (contDiff_fderiv_dir hχ 1) 1).continuous
  have hχ₂₂c : Continuous χ₂₂ :=
    (contDiff_fderiv_dir (contDiff_fderiv_dir hχ Complex.I) Complex.I).continuous
  have hη₁s : HasCompactSupport η₁ := hηc.fderiv_apply ℝ 1
  have hη₂s : HasCompactSupport η₂ := hηc.fderiv_apply ℝ Complex.I
  have icc : ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g → Integrable g := fun g hg hgc ↦
    hg.integrable_of_hasCompactSupport hgc
  -- the four basic integrals
  have I1 : Integrable fun z ↦ f z * (η₁ z * χ₁ z + η z * χ₁₁ z) :=
    icc _ (hfc.mul ((hη₁c.mul hχ₁c).add (hηd.mul hχ₁₁c)))
      ((hη₁s.mul_right.add hηc.mul_right).mul_left)
  have I2 : Integrable fun z ↦ f z * (η₂ z * χ₂ z + η z * χ₂₂ z) :=
    icc _ (hfc.mul ((hη₂c.mul hχ₂c).add (hηd.mul hχ₂₂c)))
      ((hη₂s.mul_right.add hηc.mul_right).mul_left)
  have I3 : Integrable fun z ↦ f z * (η z * Δ χ z) :=
    icc _ (hfc.mul (hηd.mul hχc.continuous_laplacian)) (hηc.mul_right.mul_left)
  have I5 : ∀ v : ℂ, ∀ g : ℂ → ℝ, Continuous g →
      Integrable fun z ↦ lineDeriv ℝ f z v * (η z * g z) := fun v g hg ↦ by
    have h1 : Integrable fun z ↦ η z * g z := icc _ (hηd.mul hg) hηc.mul_right
    exact h1.bdd_mul (measurable_lineDeriv hfc).aestronglyMeasurable
      (.of_forall fun z ↦ norm_lineDeriv_le_of_lipschitz ℝ hK)
  have J1 := integral_lineDeriv_parts hK hη hηc hχ 1
  have J2 := integral_lineDeriv_parts hK hη hηc hχ Complex.I
  -- assembling
  have I6 : Integrable fun z ↦ f z * (2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z) :=
    icc _ (hfc.mul ((((hχ₁c.mul hη₁c).add (hχ₂c.mul hη₂c)).const_mul 2).add
      (hηd.mul hχc.continuous_laplacian)))
      ((((hη₁s.mul_left.add hη₂s.mul_left).mul_left).add hηc.mul_right).mul_left)
  have E1 : ∫ z, φ z * Δ (fun z ↦ χ z * η z) z = (∫ z, χ z * φ z * Δ η z)
      + ∫ z, f z * (2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z) := by
    rw [← integral_add I4 I6]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [hΔm, ← hfφ]
    ring
  have E2 : ∫ z, f z * (2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z)
      = 2 * (∫ z, f z * (η₁ z * χ₁ z + η z * χ₁₁ z))
        + 2 * (∫ z, f z * (η₂ z * χ₂ z + η z * χ₂₂ z)) - ∫ z, f z * (η z * Δ χ z) := by
    have i12 : Integrable fun z ↦ 2 * (f z * (η₁ z * χ₁ z + η z * χ₁₁ z))
        + 2 * (f z * (η₂ z * χ₂ z + η z * χ₂₂ z)) := (I1.const_mul 2).add (I2.const_mul 2)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (I1.const_mul 2) (I2.const_mul 2), ← integral_sub i12 I3]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hΔχ]
    ring
  have E3 : ∫ z, q z * η z = (∫ z, f z * (η z * Δ χ z))
      + 2 * (∫ z, lineDeriv ℝ f z 1 * (η z * χ₁ z))
      + 2 * (∫ z, lineDeriv ℝ f z Complex.I * (η z * χ₂ z)) := by
    have i1 := (I5 1 χ₁ hχ₁c).const_mul 2
    have i2 := (I5 Complex.I χ₂ hχ₂c).const_mul 2
    have i12 : Integrable fun z ↦ f z * (η z * Δ χ z)
        + 2 * (lineDeriv ℝ f z 1 * (η z * χ₁ z)) := I3.add i1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add I3 i1, ← integral_add i12 i2]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hqdef]
    ring
  change ∫ z, lineDeriv ℝ f z 1 * (η z * χ₁ z) = _ at J1
  change ∫ z, lineDeriv ℝ f z Complex.I * (η z * χ₂ z) = _ at J2
  change ∫ z, lineDeriv ℝ f z 1 * (η z * χ₁ z)
    = -∫ z, f z * (η₁ z * χ₁ z + η z * χ₁₁ z) at J1
  change ∫ z, lineDeriv ℝ f z Complex.I * (η z * χ₂ z)
    = -∫ z, f z * (η₂ z * χ₂ z + η z * χ₂₂ z) at J2
  rw [E1, E2, E3, J1, J2]
  linarith

/-- **Weak product rule**: the product of a locally Lipschitz weight on an annulus with a cut-off
`χ` which vanishes inside and is `1` near the outer circle. -/
theorem exists_weak_product_rule {r₀ r₁ r₂ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ < r₂)
    (h₃ : r₂ < 1) {φ χ : ℂ → ℝ} {ν : Measure ℂ}
    (h : IsSubharmonicWeight {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} φ ν)
    (hlip : LocallyLipschitzOn {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} φ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : ∀ ζ : ℂ, ‖ζ‖ ≤ r₁ → χ ζ = 0)
    (hχ1 : ∀ ζ : ℂ, r₂ ≤ ‖ζ‖ → χ ζ = 1) :
    ∃ q : ℂ → ℝ, ∃ Q : ℝ, Measurable q ∧ (∀ ζ, |q ζ| ≤ Q) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₁ ∨ r₂ < ‖ζ‖ → q ζ = 0) ∧
      ∀ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ ball 0 1 →
        ∫ z, χ z * φ z * Δ η z = (∫ z, χ z * η z ∂ν) + ∫ z, q z * η z := by
  set Ω : Set ℂ := {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  obtain ⟨b, c, f, K, hb', hc, hK, hffφ, -⟩ :=
    exists_lipschitz_cutoff h₀ h₁ h₂ h₃ h.continuousOn hlip
  set χ₁ : ℂ → ℝ := fun z ↦ fderiv ℝ χ z 1 with hχ₁
  set χ₂ : ℂ → ℝ := fun z ↦ fderiv ℝ χ z Complex.I with hχ₂
  set q : ℂ → ℝ := fun z ↦ f z * Δ χ z
    + 2 * (lineDeriv ℝ f z 1 * χ₁ z + lineDeriv ℝ f z Complex.I * χ₂ z) with hqdef
  -- the derivatives of `χ` vanish off the transition region
  have hconst : ∀ z : ℂ, ‖z‖ < r₁ ∨ r₂ < ‖z‖ → χ₁ z = 0 ∧ χ₂ z = 0 ∧ Δ χ z = 0 := by
    intro z hz
    have : ∃ k : ℝ, χ =ᶠ[𝓝 z] fun _ ↦ k := by
      rcases hz with hz | hz
      · refine ⟨0, ?_⟩
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
        exact hχ0 y (le_of_lt hy)
      · refine ⟨1, ?_⟩
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
        exact hχ1 y (le_of_lt hy)
    obtain ⟨k, hk⟩ := this
    have hfd : fderiv ℝ χ z = 0 := by rw [hk.fderiv_eq]; simp
    refine ⟨by simp [hχ₁, hfd], by simp [hχ₂, hfd], ?_⟩
    rw [(InnerProductSpace.laplacian_congr_nhds hk).eq_of_nhds,
      InnerProductSpace.laplacian_const]
    rfl
  have hχc : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hq0 : ∀ z : ℂ, ‖z‖ < r₁ ∨ r₂ < ‖z‖ → q z = 0 := fun z hz ↦ by
    obtain ⟨e1, e2, e3⟩ := hconst z hz
    simp [hqdef, e1, e2, e3]
  have hχ₁c : Continuous χ₁ := (contDiff_fderiv_dir hχ 1).continuous
  have hχ₂c : Continuous χ₂ := (contDiff_fderiv_dir hχ Complex.I).continuous
  have hfc : Continuous f := hK.continuous
  have hqm : Measurable q :=
    (hfc.measurable.mul hχc.continuous_laplacian.measurable).add
      (((measurable_lineDeriv hfc).mul hχ₁c.measurable).add
        ((measurable_lineDeriv hfc).mul hχ₂c.measurable) |>.const_mul 2)
  obtain ⟨Q, hQ⟩ := exists_abs_cutoff_remainder_le hK hχ fun z hz ↦ hq0 z (Or.inr (h₃.trans hz))
  refine ⟨q, Q, hqm, hQ, hq0, fun η hη hηc hηs ↦ ?_⟩
  -- the test function `χ η` on the annulus
  have hχη : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ χ z * η z) := hχ.mul hη
  have hχηc : HasCompactSupport (fun z ↦ χ z * η z) := hηc.mul_left
  have hχηs : tsupport (fun z ↦ χ z * η z) ⊆ Ω := by
    intro z hz
    have h1 : z ∈ ball (0 : ℂ) 1 := hηs (tsupport_mul_subset_right (f := χ) hz)
    have h2 : z ∈ {ζ : ℂ | r₁ ≤ ‖ζ‖} := by
      refine closure_minimal (t := {ζ : ℂ | r₁ ≤ ‖ζ‖}) (fun y hy ↦ ?_)
        (isClosed_le continuous_const continuous_norm) hz
      rw [mem_ofPred_eq]
      refine le_of_not_gt fun hlt ↦ hy ?_
      dsimp only
      rw [hχ0 y hlt.le, zero_mul]
    exact ⟨h₁.trans_le h2, mem_ball_zero_iff.1 h1⟩
  have hmain := h.integral_mul_laplacian _ hχη hχηc hχηs
  have hΔηc : Continuous (Δ η) :=
    (hη.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  have I4 : Integrable fun z ↦ χ z * φ z * Δ η z := by
    have : Continuous fun z ↦ χ z * φ z * Δ η z := by
      refine continuous_iff_continuousAt.2 fun z ↦ ?_
      rcases lt_or_ge ‖z‖ r₁ with hz | hz
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
        rw [hχ0 y (le_of_lt hy), zero_mul, zero_mul]
      · rcases lt_or_ge ‖z‖ 1 with hz1 | hz1
        · exact (hχ.continuous.continuousAt.mul
            (h.continuousOn.continuousAt (hΩ.mem_nhds ⟨h₁.trans_le hz, hz1⟩))).mul
            hΔηc.continuousAt
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          have hz' : z ∉ tsupport η := fun h' ↦ by
            have := mem_ball_zero_iff.1 (hηs h')
            linarith
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hz'] with y hy
          rw [TauCeti.laplacian_of_notMem_tsupport hy, mul_zero]
    exact this.integrable_of_hasCompactSupport hηc.laplacian.mul_left
  -- `φ` may be replaced by `f` where the derivatives of `χ` live
  have hfφ : ∀ z : ℂ, φ z * (2 * (χ₁ z * fderiv ℝ η z 1 + χ₂ z * fderiv ℝ η z Complex.I)
        + η z * Δ χ z)
      = f z * (2 * (χ₁ z * fderiv ℝ η z 1 + χ₂ z * fderiv ℝ η z Complex.I) + η z * Δ χ z) := by
    intro z
    by_cases hz : b ≤ ‖z‖ ∧ ‖z‖ ≤ c
    · rw [hffφ z hz.1 hz.2]
    · have : ‖z‖ < r₁ ∨ r₂ < ‖z‖ := by
        rw [not_and_or, not_le, not_le] at hz
        rcases hz with hz | hz
        · exact Or.inl (hz.trans hb')
        · exact Or.inr (hc.trans hz)
      obtain ⟨e1, e2, e3⟩ := hconst z this
      simp [e1, e2, e3]
  rw [integral_mul_laplacian_cutoff_mul hK hχ hη hηc I4 hfφ] at hmain
  linarith

/-! ### E3. All charts -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The change of coordinates between two charts of the maximal atlas is holomorphic. -/
theorem differentiableOn_transition {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    DifferentiableOn ℂ (e.symm.trans e') (e.symm.trans e').source := by
  have h := (IsManifold.compatible_of_mem_maximalAtlas he he').1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, inter_univ, preimage_id_eq, id_eq, Function.comp_id, Function.id_comp] at h
  exact h.differentiableOn one_ne_zero

variable [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The transition from the chart `e` to the chart `e'`, restricted to the points of `S`: it is a
biholomorphism, and the push-forwards of a measure by the two charts correspond. -/
theorem exists_transition {S : Set X} (hS : IsOpen S) {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    ∃ τ : OpenPartialHomeomorph ℂ ℂ, DifferentiableOn ℂ τ τ.source ∧
      DifferentiableOn ℂ τ.symm τ.target ∧
      τ.source = e.target ∩ e.symm ⁻¹' S ∩ e.symm ⁻¹' e'.source ∧
      τ.target ⊆ e'.target ∩ e'.symm ⁻¹' S ∧
      (∀ z ∈ τ.source, τ z = e' (e.symm z)) ∧
      ∀ μ : Measure X, (((μ.restrict e'.source).map e').restrict τ.target).map τ.symm
        = ((μ.restrict e.source).map e).restrict τ.source := by
  set Ω := e.target ∩ e.symm ⁻¹' S with hΩ
  have hΩo : IsOpen Ω := e.isOpen_inter_preimage_symm hS
  set τ := (e.symm.trans e').restrOpen Ω hΩo with hτ
  have hsrc : τ.source = Ω ∩ e.symm ⁻¹' e'.source := by
    ext z
    simp only [hτ, hΩ, OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_preimage]
    tauto
  have htar : ∀ w ∈ τ.target, w ∈ e'.target ∧ e'.symm w ∈ e.source ∧ e (e'.symm w) ∈ Ω ∧
      τ.symm w = e (e'.symm w) := by
    intro w hw
    have h1 := τ.map_target hw
    rw [hsrc] at h1
    have h2 : w ∈ (e.symm.trans e').target := hw.1
    rw [OpenPartialHomeomorph.trans_target] at h2
    exact ⟨h2.1, h2.2, h1.1, rfl⟩
  have htarS : τ.target ⊆ e'.target ∩ e'.symm ⁻¹' S := fun w hw ↦ by
    obtain ⟨h1, h2, h3, -⟩ := htar w hw
    refine ⟨h1, ?_⟩
    have := h3.2
    rwa [mem_preimage, e.left_inv h2] at this
  have happ : ∀ z ∈ τ.source, τ z = e' (e.symm z) := fun z _ ↦ rfl
  refine ⟨τ, ?_, ?_, hsrc, htarS, happ, fun μ ↦ ?_⟩
  · exact (differentiableOn_transition he he').mono fun z hz ↦ by
      rw [hτ, OpenPartialHomeomorph.restrOpen_source] at hz
      exact hz.1
  · refine (differentiableOn_transition he' he).mono fun w hw ↦ ?_
    obtain ⟨h1, h2, -, -⟩ := htar w hw
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h1, h2⟩
  refine Measure.ext fun s hs ↦ ?_
  have hm : MeasurableSet (τ.target ∩ τ.symm ⁻¹' s) :=
    measurableSet_inter_preimage_of_continuousOn τ.symm.continuousOn τ.open_target.measurableSet hs
  have h1 := map_restrict_source_apply τ.symm ((μ.restrict e'.source).map e') hs
  rw [τ.symm_source] at h1
  rw [h1, map_restrict_source_apply e' μ hm, Measure.restrict_apply hs,
    map_restrict_source_apply e μ (hs.inter τ.open_source.measurableSet)]
  congr 1
  ext x
  constructor
  · rintro ⟨hx', hxt, hxs⟩
    obtain ⟨-, h2, h3, h4⟩ := htar _ hxt
    rw [e'.left_inv hx'] at h2 h3 h4
    rw [mem_preimage, h4] at hxs
    refine ⟨h2, hxs, ?_⟩
    rw [hsrc]
    exact ⟨h3, by rwa [mem_preimage, e.left_inv h2]⟩
  · rintro ⟨hx, hxs, hxsrc⟩
    have hxsrc' := hxsrc
    rw [hsrc] at hxsrc
    have hx' : x ∈ e'.source := by
      have := hxsrc.2
      rwa [mem_preimage, e.left_inv hx] at this
    have hτx : τ (e x) = e' x := by rw [happ _ hxsrc', e.left_inv hx]
    refine ⟨hx', ?_, ?_⟩
    · rw [← hτx]; exact τ.map_source hxsrc'
    · rw [mem_preimage, ← hτx, τ.left_inv hxsrc']
      exact hxs

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The push-forward of a measure carried by `S` by a chart is carried by the image of `S`. -/
theorem map_chart_compl {S : Set X} (hS : IsOpen S) {μ : Measure X} (h : μ Sᶜ = 0)
    (e : OpenPartialHomeomorph X ℂ) :
    ((μ.restrict e.source).map e) (e.target ∩ e.symm ⁻¹' S)ᶜ = 0 := by
  rw [map_restrict_source_apply e μ (e.isOpen_inter_preimage_symm hS).measurableSet.compl]
  refine measure_mono_null (t := Sᶜ) (fun x hx hxS ↦ hx.2 ⟨e.map_source hx.1, ?_⟩) h
  rwa [mem_preimage, e.left_inv hx.1]

/-! ### E3'. The bounds of the Laplacian in all charts -/

omit [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The hyperbolic area in coordinates changes like the area under a transition. -/
theorem map_transition_area {S : Set X} {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) (he' : e' ∈ charts X) {τ : OpenPartialHomeomorph ℂ ℂ}
    (hτ : DifferentiableOn ℂ τ τ.source)
    (hsrc : τ.source = e.target ∩ e.symm ⁻¹' S ∩ e.symm ⁻¹' e'.source)
    (htar : τ.target ⊆ e'.target ∩ e'.symm ⁻¹' S) (happ : ∀ z ∈ τ.source, τ z = e' (e.symm z)) :
    (((volume.restrict (e'.target ∩ e'.symm ⁻¹' S)).withDensity
        fun ζ ↦ hypDensity S e' (e'.symm ζ) ^ 2).restrict τ.target).map τ.symm
      = ((volume.restrict (e.target ∩ e.symm ⁻¹' S)).withDensity
        fun ζ ↦ hypDensity S e (e.symm ζ) ^ 2).restrict τ.source := by
  have hsrcΩ : τ.source ⊆ e.target ∩ e.symm ⁻¹' S := hsrc ▸ inter_subset_left
  refine Measure.ext fun s hs ↦ ?_
  have hm : MeasurableSet (τ.target ∩ τ.symm ⁻¹' s) :=
    measurableSet_inter_preimage_of_continuousOn τ.symm.continuousOn τ.open_target.measurableSet hs
  have h1 := map_restrict_source_apply τ.symm
    ((volume.restrict (e'.target ∩ e'.symm ⁻¹' S)).withDensity
      fun ζ ↦ hypDensity S e' (e'.symm ζ) ^ 2) hs
  rw [τ.symm_source] at h1
  have hst : MeasurableSet (s ∩ τ.source) := hs.inter τ.open_source.measurableSet
  have himg : τ.target ∩ τ.symm ⁻¹' s = τ '' (s ∩ τ.source) := by
    ext w
    constructor
    · rintro ⟨hw, hws⟩
      exact ⟨τ.symm w, ⟨hws, τ.map_target hw⟩, τ.right_inv hw⟩
    · rintro ⟨z, ⟨hzs, hz⟩, rfl⟩
      exact ⟨τ.map_source hz, by rwa [mem_preimage, τ.left_inv hz]⟩
  have hd : ∀ z ∈ s ∩ τ.source, HasFDerivWithinAt τ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv τ z)).restrictScalars ℝ) (s ∩ τ.source) z :=
    fun z hz ↦ (((hτ.differentiableAt (τ.open_source.mem_nhds hz.2)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ)).hasFDerivWithinAt
  have hdet : ∀ c : ℂ,
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := fun c ↦ by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hst hd
    (τ.injOn.mono inter_subset_right) (fun w ↦ hypDensity S e' (e'.symm w) ^ 2)
  rw [h1, Measure.restrict_apply hs, withDensity_apply _ hm,
    Measure.restrict_restrict_of_subset (inter_subset_left.trans htar),
    withDensity_apply _ hst,
    Measure.restrict_restrict_of_subset (inter_subset_right.trans hsrcΩ), himg, hcov]
  refine setLIntegral_congr_fun hst fun z hz ↦ ?_
  have hz' := hz.2
  rw [hsrc] at hz'
  have hx : e.symm z ∈ e.source := e.map_target hz'.1.1
  have hx' : e.symm z ∈ e'.source := hz'.2
  have hτz : e'.symm (τ z) = e.symm z := by rw [happ z hz.2, e'.left_inv hx']
  have hder : deriv τ z = deriv (e' ∘ e.symm) (e (e.symm z)) := by
    rw [e.right_inv hz'.1.1]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [τ.open_source.mem_nhds hz.2] with w hw
    exact happ w hw
  rw [hdet, abs_pow, abs_norm, hτz, hypDensity_change he he' hx hx', ← hder,
    ENNReal.ofReal_pow (norm_nonneg _), mul_pow, mul_comm]

/-- **E3'.** The bounds of the Laplacian with respect to the hyperbolic area hold in every chart of
the maximal atlas. -/
theorem HasBoundedLaplacian.of_mem_maximalAtlas {S : Set X} (hS : IsOpen S) {φ : X → ℝ}
    {μ : Measure X} (h : IsWeight S φ μ) (hb : HasBoundedLaplacian S μ) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ e ∈ charts X,
      let A := (volume.restrict (e.target ∩ e.symm ⁻¹' S)).withDensity
        fun ζ ↦ hypDensity S e (e.symm ζ) ^ 2
      c • A ≤ (μ.restrict e.source).map e ∧ (μ.restrict e.source).map e ≤ C • A := by
  obtain ⟨c, C, hc, hcC⟩ := hb
  refine ⟨c, C, hc, fun e he ↦ ?_⟩
  intro A
  set Ω := e.target ∩ e.symm ⁻¹' S
  have hΩo : IsOpen Ω := e.isOpen_inter_preimage_symm hS
  have hloc : ∀ ζ ∈ Ω, ∃ U, IsOpen U ∧ ζ ∈ U ∧
      (c • A).restrict U ≤ ((μ.restrict e.source).map e).restrict U ∧
      ((μ.restrict e.source).map e).restrict U ≤ (C • A).restrict U := by
    intro ζ hζ
    set e' := chartAt ℂ (e.symm ζ)
    have hm' : e' ∈ charts X := IsManifold.chart_mem_maximalAtlas _
    obtain ⟨τ, hτ, -, hsrc, htar, happ, hmeas⟩ := exists_transition hS he hm'
    have hA := map_transition_area he hm' hτ hsrc htar happ
    obtain ⟨hlo, hup⟩ := hcC e' (chart_mem_atlas ℂ _)
    have hζsrc : ζ ∈ τ.source := by
      rw [hsrc]
      exact ⟨hζ, mem_chart_source ℂ _⟩
    have haem : AEMeasurable τ.symm (volume.restrict τ.target) :=
      τ.symm.continuousOn.aemeasurable τ.open_target.measurableSet
    have hmono : ∀ ν₁ ν₂ : Measure ℂ, ν₁ ≤ ν₂ → ν₂ ≪ volume →
        (ν₁.restrict τ.target).map τ.symm ≤ (ν₂.restrict τ.target).map τ.symm := by
      intro ν₁ ν₂ h12 hac
      have hac2 : ν₂.restrict τ.target ≪ volume.restrict τ.target := hac.restrict _
      have h2 : AEMeasurable τ.symm (ν₂.restrict τ.target) := haem.mono_ac hac2
      have h1 : AEMeasurable τ.symm (ν₁.restrict τ.target) :=
        h2.mono_measure (Measure.restrict_mono subset_rfl h12)
      refine Measure.le_iff.2 fun s hs ↦ ?_
      rw [Measure.map_apply_of_aemeasurable h1 hs, Measure.map_apply_of_aemeasurable h2 hs]
      exact Measure.restrict_mono subset_rfl h12 _
    set A' := (volume.restrict (e'.target ∩ e'.symm ⁻¹' S)).withDensity
      fun w ↦ hypDensity S e' (e'.symm w) ^ 2
    have hacA : A' ≪ volume :=
      (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
    have hacsmul : ∀ k : ℝ≥0, k • A' ≪ volume := fun k ↦
      (Measure.smul_absolutelyContinuous (c := (k : ℝ≥0∞))).trans hacA
    have hacμ : (μ.restrict e'.source).map e' ≪ volume :=
      (Measure.absolutelyContinuous_of_le hup).trans (hacsmul C)
    have hsm : ∀ k : ℝ≥0, ((k • A').restrict τ.target).map τ.symm = (k • A).restrict τ.source := by
      intro k
      rw [Measure.restrict_smul, Measure.map_smul _ (haem.mono_ac (hacA.restrict _)), hA,
        Measure.restrict_smul]
    refine ⟨τ.source, τ.open_source, hζsrc, ?_, ?_⟩
    · rw [← hmeas μ, ← hsm c]
      exact hmono _ _ hlo hacμ
    · rw [← hmeas μ, ← hsm C]
      exact hmono _ _ hup (hacsmul C)
  choose! U hUo hmem hlo hup using hloc
  have : Nonempty ℂ := ⟨0⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun ζ : Ω ↦ U ζ)
    fun ζ ↦ hUo ζ ζ.property
  have hcover : Ω ⊆ ⋃ ζ ∈ T, U ζ := fun ζ hζ ↦ by
    rw [hTU]
    exact mem_iUnion.2 ⟨⟨ζ, hζ⟩, hmem ζ hζ⟩
  obtain ⟨V, hVo, hVlo, hVup, hVc⟩ : ∃ V : ℕ → Set ℂ, (∀ n, MeasurableSet (V n)) ∧
      (∀ n, (c • A).restrict (V n) ≤ ((μ.restrict e.source).map e).restrict (V n)) ∧
      (∀ n, ((μ.restrict e.source).map e).restrict (V n) ≤ (C • A).restrict (V n)) ∧
      Ω ⊆ ⋃ n, V n := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · refine ⟨fun _ ↦ ∅, fun _ ↦ .empty, fun _ ↦ by simp, fun _ ↦ by simp, ?_⟩
      intro ζ hζ
      simpa [hT] using hcover hζ
    · obtain ⟨g, hg⟩ := hTc.exists_eq_range hT
      refine ⟨fun n ↦ U (g n), fun n ↦ (hUo _ (g n).property).measurableSet,
        fun n ↦ hlo _ (g n).property, fun n ↦ hup _ (g n).property, ?_⟩
      intro ζ hζ
      obtain ⟨w, hw, hζw⟩ := mem_iUnion₂.1 (hcover hζ)
      rw [hg] at hw
      obtain ⟨n, rfl⟩ := hw
      exact mem_iUnion.2 ⟨n, hζw⟩
  have hAc : A Ωᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply hΩo.measurableSet.compl, compl_inter_self, measure_empty])
  have hμc := map_chart_compl hS h.1 e
  refine ⟨?_, ?_⟩
  · refine measure_le_of_restrict_le hVo (measure_mono_null (compl_subset_compl.2 hVc) ?_) hVlo
    rw [smul_apply, hAc, smul_zero]
  · exact measure_le_of_restrict_le hVo (measure_mono_null (compl_subset_compl.2 hVc) hμc) hVup

end FRS
