module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Adjoint
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Estimate
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Open-Domain Weighted `L²` Spaces, Orthogonal Projection, and Friedrichs Mollification

Localizes the weighted `L²(expWeightMeasure (μ.restrict D) (D.indicator φ))` Hilbert-space bridge,
the closed `∂̄`-subspace orthogonal projection, and the Friedrichs mollifier commutator estimate
(`Complex.cutoff_friedrichs_weighted_l2_estimate_on`) from `Set.univ` to an arbitrary open set
`D ⊆ ι → ℂ`.

## Main declarations

* `Complex.measurable_indicator_of_continuousOn`, `Complex.memLp_two_expWeightMeasure_restrict_iff`,
  `Complex.norm_toLp_expWeightMeasure_restrict_sq`, `Complex.inner_toLp_expWeightMeasure_restrict`,
  `Complex.locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg`,
  `Complex.memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset`,
  `Complex.memLp_restrict_of_memLp_expWeightMeasure_restrict`,
  `Complex.memLp_mul_compact_of_memLp_restrict`: weighted `L²` API on an open subset `D`.
* `Complex.weakDelBarClosedSubspaceOn`, `Complex.isClosed_weakDelBarClosedSubspaceOn`,
  `Complex.exists_memLp_isWeakDelBarClosedOn_div_eq_on`: closed distributional `∂̄`-subspace on `D`
  and orthogonal projection of compactly supported `C²` `(0, 1)`-forms.
* `Complex.cutoff_friedrichs_weighted_l2_estimate_on_local`,
  `Complex.cutoff_friedrichs_weighted_l2_estimate_on`: open-domain Hörmander–Friedrichs commutator
  estimates for compactly supported smooth cutoffs `χ` with `tsupport χ ⊆ D`.
-/

public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Pointwise Topology

namespace Complex

/-! ### Open-Domain Weighted `L²` Bridge -/

section OpenDomainWeightedSpace

variable {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The indicator of a function continuous on an open set `D` is measurable. -/
theorem measurable_indicator_of_continuousOn {D : Set E} (hD : IsOpen D) {φ : E → ℝ}
    (hφ : ContinuousOn φ D) : Measurable (D.indicator φ) := by
  refine measurable_of_isOpen fun s hs ↦ ?_
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : D.indicator φ ⁻¹' s = (D ∩ φ ⁻¹' s) ∪ Dᶜ := by
      ext z
      by_cases hz : z ∈ D <;> simp [hz, h0]
    rw [hpre]
    exact (hφ.isOpen_inter_preimage hD hs).measurableSet.union hD.measurableSet.compl
  · have hpre : D.indicator φ ⁻¹' s = D ∩ φ ⁻¹' s := by
      ext z
      by_cases hz : z ∈ D <;> simp [hz, h0]
    rw [hpre]
    exact (hφ.isOpen_inter_preimage hD hs).measurableSet

variable [NormedAddCommGroup F] {μ : Measure E}

/-- Membership in `L²(expWeightMeasure (μ.restrict D) (D.indicator φ))` for open `D` and
`ContinuousOn φ D`. -/
theorem memLp_two_expWeightMeasure_restrict_iff [NormedSpace ℝ F] {D : Set E} (hD : IsOpen D)
    {φ : E → ℝ} (hφ : ContinuousOn φ D) {g : E → F} :
    MemLp g 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)) ↔
      AEStronglyMeasurable g (μ.restrict D) ∧
        IntegrableOn (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) D μ := by
  rw [memLp_two_expWeightMeasure_iff (measurable_indicator_of_continuousOn hD hφ)]
  refine and_congr_right fun _ ↦ integrable_congr ?_
  filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
  simp [indicator_of_mem hz]

/-- Squared `L²` norm on `expWeightMeasure (μ.restrict D) (D.indicator φ)`. -/
theorem norm_toLp_expWeightMeasure_restrict_sq {D : Set E} (hD : IsOpen D) {φ : E → ℝ}
    (hφ : ContinuousOn φ D) {g : E → F}
    (hg : MemLp g 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))) :
    ‖hg.toLp g‖ ^ 2 = ∫ z in D, ‖g z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  rw [norm_toLp_expWeightMeasure_sq (measurable_indicator_of_continuousOn hD hφ) hg]
  refine setIntegral_congr_fun hD.measurableSet fun z hz ↦ ?_
  simp [indicator_of_mem hz]

/-- Inner product on `L²(expWeightMeasure (μ.restrict D) (D.indicator φ))`. -/
theorem inner_toLp_expWeightMeasure_restrict {D : Set E} (hD : IsOpen D) {φ : E → ℝ}
    (hφ : ContinuousOn φ D) {g₁ g₂ : E → ℂ}
    (hg₁ : MemLp g₁ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)))
    (hg₂ : MemLp g₂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))) :
    ⟪hg₁.toLp g₁, hg₂.toLp g₂⟫_ℂ = ∫ z in D, conj (g₁ z) * g₂ z * Real.exp (-φ z) ∂μ := by
  rw [inner_toLp_expWeightMeasure (measurable_indicator_of_continuousOn hD hφ) hg₁ hg₂]
  refine setIntegral_congr_fun hD.measurableSet fun z hz ↦ ?_
  simp [indicator_of_mem hz]

/-- Weighted `L²` integrability on an open set `D` implies `LocallyIntegrableOn g D μ`. -/
theorem locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg [IsLocallyFiniteMeasure μ]
    {D : Set E} (hD : IsOpen D) {φ : E → ℝ} (hφ : ContinuousOn φ D) {g : E → F}
    (hg_meas : AEStronglyMeasurable g (μ.restrict D))
    (hg_l2 : IntegrableOn (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) D μ) :
    LocallyIntegrableOn g D μ := fun x hx ↦ by
  obtain ⟨U, ⟨hxU, hUo⟩, hU_lt⟩ := (μ.finiteAt_nhds x).exists_mem_basis (nhds_basis_opens x)
  have hVo : IsOpen {z ∈ D | φ z < φ x + 1} := hφ.isOpen_inter_preimage hD isOpen_Iio
  let W : Set E := U ∩ {z ∈ D | φ z < φ x + 1}
  have hWo : IsOpen W := hUo.inter hVo
  have hxW : x ∈ W := ⟨hxU, hx, lt_add_one (φ x)⟩
  have hWD : W ⊆ D := fun _ hz ↦ hz.2.1
  have hW_lt : μ W < ⊤ := (measure_mono inter_subset_left).trans_lt hU_lt
  refine ⟨W, nhdsWithin_le_nhds (hWo.mem_nhds hxW),
    ((integrableOn_const (C := (1 : ℝ)) hW_lt.ne (by simp)).add
      ((hg_l2.mono_set hWD).const_mul (Real.exp (φ x + 1)))).mono'
      (hg_meas.mono_measure (Measure.restrict_mono hWD le_rfl)) ?_⟩
  filter_upwards [ae_restrict_mem hWo.measurableSet] with z hz
  have hexp : 1 ≤ Real.exp (φ x + 1) * Real.exp (-φ z) :=
    Real.exp_add (φ x + 1) (-φ z) ▸ Real.one_le_exp (by linarith [hz.2.2])
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖g z‖ - 1), sq_nonneg ‖g z‖]

/-- Compactly supported functions continuous on `D` with `tsupport g ⊆ D` lie in
`L²(expWeightMeasure (μ.restrict D) (D.indicator φ))`. -/
theorem memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset
    [T2Space E] [NormedSpace ℝ F] [SecondCountableTopologyEither E F]
    [IsFiniteMeasureOnCompacts μ] {D : Set E} (hD : IsOpen D) {φ : E → ℝ} (hφ : ContinuousOn φ D)
    {g : E → F} (hg : ContinuousOn g D) (hgc : HasCompactSupport g) (hgD : tsupport g ⊆ D) :
    MemLp g 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)) := by
  rw [memLp_two_expWeightMeasure_restrict_iff hD hφ]
  refine ⟨hg.aestronglyMeasurable hD.measurableSet, ?_⟩
  let K := tsupport g
  have hK_cpt : IsCompact K := hgc
  obtain ⟨Mg, hMg⟩ := hK_cpt.exists_bound_of_continuousOn (hg.mono hgD)
  obtain ⟨Mφ, hMφ⟩ := hK_cpt.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp_continuousOn hφ.neg).mono hgD)
  have hmeas_int : AEStronglyMeasurable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) (μ.restrict D) :=
    ((hg.aestronglyMeasurable hD.measurableSet).norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn hφ.neg).aestronglyMeasurable hD.measurableSet)
  have hdom : Integrable (K.indicator fun _ : E ↦ (max 0 Mg) ^ 2 * max 0 Mφ) μ :=
    (integrable_indicator_iff hK_cpt.measurableSet).2
      (integrableOn_const hK_cpt.measure_lt_top.ne eNorm_ne_top)
  refine hdom.integrableOn.mono' hmeas_int ?_
  filter_upwards [ae_restrict_mem hD.measurableSet] with z _
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have h1 : ‖g z‖ ≤ max 0 Mg := (hMg z hzK).trans (le_max_right _ _)
    have h2 : Real.exp (-φ z) ≤ max 0 Mφ := by
      have hb := hMφ z hzK
      dsimp only [Function.comp_apply, Pi.neg_apply] at hb
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hb
      exact hb.trans (le_max_right _ _)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (Real.exp_nonneg _) (by positivity)
  · have hg0 : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    rw [indicator_of_notMem hzK, hg0]
    simp

/-- Weighted `L²(expWeightMeasure (μ.restrict D) (D.indicator φ))` membership restricts to
unweighted `L²(μ.restrict K)` on any compact `K ⊆ D`. -/
theorem memLp_restrict_of_memLp_expWeightMeasure_restrict [T2Space E] [NormedSpace ℝ F]
    {D K : Set E} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D) {φ : E → ℝ}
    (hφ : ContinuousOn φ D) {g : E → F}
    (hg : MemLp g 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))) :
    MemLp g 2 (μ.restrict K) := by
  obtain ⟨hmeas, hint⟩ := (memLp_two_expWeightMeasure_restrict_iff hD hφ).1 hg
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hφ.mono hKD)
  have hmeasK : AEStronglyMeasurable g (μ.restrict K) :=
    hmeas.mono_measure (Measure.restrict_mono hKD le_rfl)
  refine (memLp_two_iff_integrable_sq_norm hmeasK).2 ?_
  refine ((hint.mono_set hKD).const_mul (Real.exp M)).mono' (hmeasK.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm (Real.exp M), mul_assoc, ← Real.exp_add]
  have hle : φ z ≤ M := (le_abs_self _).trans (by simpa using hM z hz)
  nlinarith [sq_nonneg ‖g z‖, Real.one_le_exp (by linarith : 0 ≤ -φ z + M)]

/-- Multiplying a `μ.restrict K`-`L²` function on compact `K` by a continuous function vanishing
outside `K` yields a `μ`-`L²` function with topological support contained in `K`. -/
theorem memLp_mul_compact_of_memLp_restrict [T2Space E] {K : Set E} (hK : IsCompact K)
    {p a : E → ℂ} (hp : MemLp p 2 (μ.restrict K)) (ha : Continuous a)
    (ha0 : ∀ z, z ∉ K → a z = 0) :
    MemLp (fun z ↦ a z * p z) 2 μ ∧ tsupport (fun z ↦ a z * p z) ⊆ K := by
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hmeas : AEStronglyMeasurable (fun z ↦ a z * p z) μ := by
    have hind : (fun z ↦ a z * p z) = K.indicator (fun z ↦ a z * p z) := by
      ext z; by_cases hz : z ∈ K
      · simp [indicator_of_mem hz]
      · simp [indicator_of_notMem hz, ha0 z hz]
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff hK.measurableSet).2
      (ha.aestronglyMeasurable.restrict.mul hp.aestronglyMeasurable)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 ?_,
    closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (by simp [ha0 z hz0])) hK.isClosed⟩
  have hp_int : Integrable (K.indicator fun z ↦ ‖p z‖ ^ 2) μ :=
    (integrable_indicator_iff hK.measurableSet).2 (hp.integrable_norm_pow two_ne_zero)
  refine (hp_int.const_mul (Ma ^ 2)).mono' (hmeas.norm.pow 2) (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, indicator_of_mem hz]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMa z hz) 2) (sq_nonneg _)
  · simp [ha0 z hz, indicator_of_notMem hz]

end OpenDomainWeightedSpace

/-! ### Open-Domain Closed `∂̄`-Subspace and Orthogonal Projection -/

section OpenDomainSubspace

variable {ι : Type*} [Fintype ι]

private lemma hasCompactSupport_dbar {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g) (v : ι → ℂ) :
    HasCompactSupport fun z ↦ conjWirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change conjWirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]
    simp

private lemma tsupport_dbar_subset {g : (ι → ℂ) → ℂ} (v : ι → ℂ) :
    tsupport (fun z ↦ conjWirtingerDeriv g z v) ⊆ tsupport g :=
  closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change conjWirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]
    simp) (isClosed_tsupport g)

private lemma hasCompactSupport_wderiv {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g) (v : ι → ℂ) :
    HasCompactSupport fun z ↦ wirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change wirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).wirtingerDeriv_eq, wirtingerDeriv_apply]
    simp

private lemma tsupport_wderiv_subset {g : (ι → ℂ) → ℂ} (v : ι → ℂ) :
    tsupport (fun z ↦ wirtingerDeriv g z v) ⊆ tsupport g :=
  closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change wirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).wirtingerDeriv_eq, wirtingerDeriv_apply]
    simp) (isClosed_tsupport g)

variable [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

private abbrev SmoothCompactTestOn (D : Set (ι → ℂ)) :=
  {η : (ι → ℂ) → ℂ // ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ D}

private lemma memLp_testDualFunOn (μ : Measure (ι → ℂ)) [IsFiniteMeasureOnCompacts μ]
    {D : Set (ι → ℂ)} (hD : IsOpen D) {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ D)
    (η : SmoothCompactTestOn D) (j : ι) :
    MemLp (fun z ↦ (Real.exp (D.indicator φ z) : ℂ) *
        conj (conjWirtingerDeriv η.val z (Pi.single j 1))) 2
      (expWeightMeasure (μ.restrict D) (D.indicator φ)) := by
  refine memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset hD hφ ?_ ?_ ?_
  · refine ((continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hφ)).congr
        fun z hz ↦ by simp [indicator_of_mem hz]).mul
      (continuous_conj.comp
        ((η.property.1.of_le (by simp)).continuous_conjWirtingerDeriv_apply _)).continuousOn
  · exact ((hasCompactSupport_dbar η.property.2.1 (Pi.single j 1)).comp_left (map_zero _)).mul_left
  · refine (tsupport_mul_subset_right.trans
      (tsupport_comp_subset (map_zero _) _)).trans ((tsupport_dbar_subset _).trans η.property.2.2)

private noncomputable def curlPairCLMOn (μ : Measure (ι → ℂ)) [IsFiniteMeasureOnCompacts μ]
    {D : Set (ι → ℂ)} (hD : IsOpen D) {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ D)
    (η : SmoothCompactTestOn D) (j k : ι) :
    PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))) →L[ℂ] ℂ :=
  (innerSL ℂ ((memLp_testDualFunOn μ hD hφ η j).toLp _)).comp
    (PiLp.proj 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))) k) -
    (innerSL ℂ ((memLp_testDualFunOn μ hD hφ η k).toLp _)).comp
      (PiLp.proj 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))) j)

/-- Subspace of `L²(expWeightMeasure (μ.restrict D) (D.indicator φ))` `(0, 1)`-forms
distributionally `∂̄`-closed on an open set `D`. -/
@[expose] noncomputable def weakDelBarClosedSubspaceOn (μ : Measure (ι → ℂ)) {D : Set (ι → ℂ)}
    (hD : IsOpen D) {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ D) :
    Submodule ℂ
      (PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)))) where
  carrier := {G | IsWeakDelBarClosedOn μ D fun j ↦ (G j : (ι → ℂ) → ℂ)}
  zero_mem' := (isWeakDelBarClosedOn_zero μ D).congr_ae hD fun _ ↦
    EventuallyEq.symm ((ae_expWeightMeasure_iff (measurable_indicator_of_continuousOn hD hφ)).1
      (Lp.coeFn_zero _ _ _))
  add_mem' := fun {G₁ G₂} h₁ h₂ ↦ (h₁.add h₂).congr_ae hD fun j ↦
    EventuallyEq.symm ((ae_expWeightMeasure_iff (measurable_indicator_of_continuousOn hD hφ)).1
      (Lp.coeFn_add (G₁ j) (G₂ j)))
  smul_mem' := fun c {G} h ↦ (h.const_smul c).congr_ae hD fun j ↦
    EventuallyEq.symm ((ae_expWeightMeasure_iff (measurable_indicator_of_continuousOn hD hφ)).1
      (Lp.coeFn_smul c (G j)))

private lemma inner_testDualFunOn_eq_integral {μ : Measure (ι → ℂ)} [IsFiniteMeasureOnCompacts μ]
    {D : Set (ι → ℂ)} (hD : IsOpen D) {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ D)
    (η : SmoothCompactTestOn D) (j : ι)
    (v : Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))) :
    ⟪(memLp_testDualFunOn μ hD hφ η j).toLp _, v⟫_ℂ =
      ∫ z, (v : (ι → ℂ) → ℂ) z * conjWirtingerDeriv η.val z (Pi.single j 1) ∂μ := by
  have hv : MemLp (v : (ι → ℂ) → ℂ) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)) :=
    Lp.memLp v
  conv_lhs => rw [show v = hv.toLp (v : (ι → ℂ) → ℂ) from Lp.ext hv.coeFn_toLp.symm]
  rw [inner_toLp_expWeightMeasure_restrict hD hφ]
  have heq : ∫ z in D, conj ((Real.exp (D.indicator φ z) : ℂ) *
        conj (conjWirtingerDeriv η.val z (Pi.single j 1))) *
        (v : (ι → ℂ) → ℂ) z * Real.exp (-φ z) ∂μ =
      ∫ z in D, (v : (ι → ℂ) → ℂ) z * conjWirtingerDeriv η.val z (Pi.single j 1) ∂μ := by
    refine setIntegral_congr_fun hD.measurableSet fun z hz ↦ ?_
    simp only [indicator_of_mem hz, map_mul, conj_ofReal, conj_conj]
    have hexp : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    linear_combination (v : (ι → ℂ) → ℂ) z * conjWirtingerDeriv η.val z (Pi.single j 1) * hexp
  rw [heq]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    have hnot : z ∉ tsupport (fun t ↦ conjWirtingerDeriv η.val t (Pi.single j 1)) := fun hm ↦
      hz (η.property.2.2 (tsupport_dbar_subset _ hm))
    simp [image_eq_zero_of_notMem_tsupport hnot]

/-- `Complex.weakDelBarClosedSubspaceOn μ hD hφ` is closed in weighted `L²`. -/
theorem isClosed_weakDelBarClosedSubspaceOn (μ : Measure (ι → ℂ)) [IsFiniteMeasureOnCompacts μ]
    {D : Set (ι → ℂ)} (hD : IsOpen D) {φ : (ι → ℂ) → ℝ} (hφ : ContinuousOn φ D) :
    IsClosed (weakDelBarClosedSubspaceOn μ hD hφ :
      Set (PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))))) := by
  have hker : weakDelBarClosedSubspaceOn μ hD hφ =
      ⨅ (η : SmoothCompactTestOn D) (j : ι) (k : ι), (curlPairCLMOn μ hD hφ η j k).ker := by
    ext G
    change IsWeakDelBarClosedOn μ D (fun j ↦ (G j : (ι → ℂ) → ℂ)) ↔ _
    rw [isWeakDelBarClosedOn_iff]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, coe_coe, curlPairCLMOn, sub_apply,
      comp_apply, PiLp.proj_apply, innerSL_apply_apply, sub_eq_zero,
      inner_testDualFunOn_eq_integral hD hφ]
    exact ⟨fun ⟨_, h⟩ ⟨η, hη, hηc, hηD⟩ ↦ h η hη hηc hηD,
      fun h ↦ ⟨fun j ↦ by
        obtain ⟨hm, hl2⟩ := (memLp_two_expWeightMeasure_restrict_iff hD hφ).1 (Lp.memLp (G j))
        exact locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg hD hφ hm hl2,
        fun η hη hηc hηD ↦ h ⟨η, hη, hηc, hηD⟩⟩⟩
  rw [hker]
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun η ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
    (curlPairCLMOn μ hD hφ η j k).isClosed_ker

/-- Orthogonal projection of a `C²_c(D)` `(0, 1)`-form `ψ` onto
`weakDelBarClosedSubspaceOn μ hD hφ`, preserving pairing with `∂̄`-closed `f` and weak
`ϑ_φ`-divergence `weightedDelBarAdjOne φ ψ` on `D`. -/
theorem exists_memLp_isWeakDelBarClosedOn_div_eq_on {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {D : Set (ι → ℂ)} (hD : IsOpen D) {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ D)
    {f : ι → (ι → ℂ) → ℂ}
    (hf_mem : ∀ j, MemLp (f j) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)))
    (hf_closed : IsWeakDelBarClosedOn μ D f)
    {ψ : ι → (ι → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ 2 (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ D) :
    ∃ g : ι → (ι → ℂ) → ℂ,
      (∀ j, MemLp (g j) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))) ∧
      (∑ j : ι, ∫ z in D, conj (f j z) * ψ j z * Real.exp (-φ z) ∂μ =
        ∑ j : ι, ∫ z in D, conj (f j z) * g j z * Real.exp (-φ z) ∂μ) ∧
      IsWeakDelBarClosedOn μ D g ∧
      (∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ D →
        ∑ j : ι, ∫ z in D, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
            Real.exp (-φ z) ∂μ =
          ∫ z in D, conj (w z) * weightedDelBarAdjOne φ ψ z * Real.exp (-φ z) ∂μ) := by
  have hφ_cont : ContinuousOn φ D := hφ.continuousOn
  have hφ_meas : Measurable (D.indicator φ) := measurable_indicator_of_continuousOn hD hφ_cont
  have hψ_mem (j : ι) := memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset (μ := μ)
    hD hφ_cont (hψ j).1.continuous.continuousOn (hψ j).2.1 (hψ j).2.2
  let Z1 := weakDelBarClosedSubspaceOn μ hD hφ_cont
  have : CompleteSpace Z1 := (isClosed_weakDelBarClosedSubspaceOn μ hD hφ_cont).completeSpace_coe
  obtain ⟨G_H1, hG_Z1, R_H1, hR_orth, hΨ_split⟩ :=
    Z1.exists_add_mem_mem_orthogonal (WithLp.toLp 2 fun j ↦ (hψ_mem j).toLp (ψ j))
  let g_fn (j : ι) : (ι → ℂ) → ℂ := (G_H1 j : (ι → ℂ) → ℂ)
  have hg_mem (j : ι) : MemLp (g_fn j) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)) :=
    Lp.memLp (G_H1 j)
  have hpair {p : ι → (ι → ℂ) → ℂ}
      (hp : ∀ j, MemLp (p j) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)))
      (hpZ : (WithLp.toLp 2 fun j ↦ (hp j).toLp (p j)) ∈ Z1) :
      ∑ j : ι, ∫ z in D, conj (p j z) * ψ j z * Real.exp (-φ z) ∂μ =
        ∑ j : ι, ∫ z in D, conj (p j z) * g_fn j z * Real.exp (-φ z) ∂μ := by
    let P_H1 := WithLp.toLp 2 fun j ↦ (hp j).toLp (p j)
    have hinner {q : ι → (ι → ℂ) → ℂ}
        (hq : ∀ j, MemLp (q j) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ))) :
        ⟪P_H1, WithLp.toLp 2 fun j ↦ (hq j).toLp (q j)⟫_ℂ =
          ∑ j : ι, ∫ z in D, conj (p j z) * q j z * Real.exp (-φ z) ∂μ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦
        inner_toLp_expWeightMeasure_restrict hD hφ_cont (hp j) (hq j)
    have hG_eq : G_H1 = WithLp.toLp 2 fun j ↦ (hg_mem j).toLp (g_fn j) := by
      ext1 j
      exact Lp.ext (hg_mem j).coeFn_toLp.symm
    rw [← hinner hψ_mem, hΨ_split, inner_add_right,
      (Submodule.mem_orthogonal Z1 R_H1).1 hR_orth P_H1 hpZ, add_zero, hG_eq, hinner hg_mem]
  have hf_Z1 : (WithLp.toLp 2 fun j ↦ (hf_mem j).toLp (f j)) ∈ Z1 :=
    hf_closed.congr_ae hD fun j ↦
      EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).1 (hf_mem j).coeFn_toLp)
  refine ⟨g_fn, hg_mem, hpair hf_mem hf_Z1, hG_Z1, fun w hw hwc hwD ↦ ?_⟩
  have hdw_mem (j : ι) :
      MemLp (fun z ↦ conjWirtingerDeriv w z (Pi.single j 1)) 2
        (expWeightMeasure (μ.restrict D) (D.indicator φ)) :=
    memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset hD hφ_cont
      ((hw.of_le (by norm_num)).continuous_conjWirtingerDeriv_apply _).continuousOn
      (hasCompactSupport_dbar hwc _) ((tsupport_dbar_subset _).trans hwD)
  have hdw_closed :
      IsWeakDelBarClosedOn μ D (fun j z ↦ conjWirtingerDeriv w z (Pi.single j 1)) := by
    refine ⟨fun j ↦
        ((hw.of_le (by norm_num)).continuous_conjWirtingerDeriv_apply _).locallyIntegrable
          |>.locallyIntegrableOn D,
      fun η hη hηc hηD j k ↦ ?_⟩
    have hhw : HasWeakDelBarOn μ D w (fun j z ↦ conjWirtingerDeriv w z (Pi.single j 1)) :=
      hasWeakDelBarOn_of_contDiffOn (μ := μ) hD (hw.contDiffOn.of_le (by norm_num))
    exact hhw.isWeakDelBarClosedOn.integral_mul_conjWirtingerDeriv_comm hη hηc hηD j k
  have hdw_Z1 : (WithLp.toLp 2 fun j ↦ (hdw_mem j).toLp _) ∈ Z1 :=
    hdw_closed.congr_ae hD fun j ↦
      EventuallyEq.symm ((ae_expWeightMeasure_iff hφ_meas).1 (hdw_mem j).coeFn_toLp)
  rw [← hpair hdw_mem hdw_Z1]
  have hfull := sum_integral_conj_conjWirtingerDeriv_eq_weightedDelBarAdjOne (μ := μ) hD
    (hφ.of_le (by norm_num)) (hw.contDiffOn.of_le (by norm_num))
    (fun j ↦ ((hψ j).1.of_le (by norm_num)).contDiffOn) (Or.inl ⟨hwc, hwD⟩)
  have hLHS_eq : ∑ j : ι, ∫ z in D, conj (conjWirtingerDeriv w z (Pi.single j 1)) * ψ j z *
        Real.exp (-φ z) ∂μ =
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * ψ j z *
        Real.exp (-φ z) ∂μ :=
    Finset.sum_congr rfl fun j _ ↦
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have h0 : ψ j z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz ((hψ j).2.2 hm)
        simp [h0]
  have hRHS_eq : ∫ z in D, conj (w z) * weightedDelBarAdjOne φ ψ z * Real.exp (-φ z) ∂μ =
      ∫ z, conj (w z) * weightedDelBarAdjOne φ ψ z * Real.exp (-φ z) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have h0 : w z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hwD hm)
      simp [h0]
  rw [hLHS_eq, hRHS_eq]
  exact hfull

end OpenDomainSubspace

/-! ### Open-Domain Cutoff Friedrichs Mollifier Estimate -/

section OpenDomainMollifier

variable {ι : Type*}

private lemma tendsto_integral_norm_sq_mul_weight' [MeasurableSpace (ι → ℂ)]
    [OpensMeasurableSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}
    {w : (ι → ℂ) → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) {B : Set (ι → ℂ)} (hB : IsCompact B)
    {qm : ℕ → (ι → ℂ) → ℂ} {q₀ : (ι → ℂ) → ℂ} (hq₀ : MemLp q₀ 2 μ) (hqm : ∀ m, MemLp (qm m) 2 μ)
    (hsupp₀ : ∀ z, z ∉ B → q₀ z = 0) (hsuppm : ∀ m z, z ∉ B → qm m z = 0)
    (hlim : Tendsto (fun m ↦ eLpNorm (qm m - q₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ z, ‖qm m z‖ ^ 2 * w z ∂μ) atTop (𝓝 (∫ z, ‖q₀ z‖ ^ 2 * w z ∂μ)) := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn (Real.continuous_sqrt.comp hw).continuousOn
  let sw : (ι → ℂ) → ℝ := fun z ↦ √(w z)
  have hmul {g : (ι → ℂ) → ℂ} (hg : MemLp g 2 μ) (hg0 : ∀ z, z ∉ B → g z = 0) :
      MemLp (fun z ↦ sw z • g z) 2 μ :=
    MemLp.of_le_mul (c := M) hg
      ((Real.continuous_sqrt.comp hw).aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        by_cases hz : z ∈ B
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
        · simp [hg0 z hz])
  have hM0 : Tendsto (fun m ↦ ‖M‖ₑ * eLpNorm (qm m - q₀) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr eNorm_ne_top)
  have hlim_m :
      Tendsto (fun m ↦ eLpNorm ((fun z ↦ sw z • qm m z) - fun z ↦ sw z • q₀ z) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM0 (fun _ ↦ zero_le) fun m ↦ by
      rw [← eLpNorm_const_smul (c := M) (f := qm m - q₀)]
      refine eLpNorm_mono_ae ((hmul (hqm m) (hsuppm m)).sub (hmul hq₀ hsupp₀)).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · simp only [Pi.sub_apply, Pi.smul_apply, ← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_right ((hM z hz).trans (le_abs_self _)) (norm_nonneg _)
      · simp [hsuppm m z hz, hsupp₀ z hz]
  have hsq (g : (ι → ℂ) → ℂ) (z : ι → ℂ) : ‖sw z • g z‖ ^ 2 = ‖g z‖ ^ 2 * w z := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw0 z),
      mul_comm]
  simpa only [hsq] using tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmul hq₀ hsupp₀)
    (fun m ↦ hmul (hqm m) (hsuppm m)) hlim_m

variable [Fintype ι]

private lemma fderiv_ofReal_sub_apply' {κ : (ι → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ) (x y w : ι → ℂ) :
    fderiv ℝ (fun t ↦ (κ (x - t) : ℂ)) y w = -(fderiv ℝ κ (x - y) w : ℂ) := by
  have hd : HasFDerivAt (fun t ↦ κ (x - t)) (-fderiv ℝ κ (x - y)) y :=
    ((hκ.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).congr_fderiv (by ext; simp)
  exact (DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp y hd).fderiv w).trans (by simp)

variable [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}

private lemma integrable_fderiv_sub_smul' {κ : (ι → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (x w : ι → ℂ) :
    Integrable (fun y ↦ fderiv ℝ κ (x - y) w • F y) μ :=
  hF.integrable_smul_left_of_hasCompactSupport
    (((hκ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id))
    (HasCompactSupport.of_support_subset_isCompact
      ((hκc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)) fun _ hy ↦ by_contra fun hy0 ↦
        hy (by simp [show fderiv ℝ κ (x - _) = 0 from
          (notMem_tsupport_iff_eventuallyEq.1 hy0).self_of_nhds]))

variable [μ.IsAddHaarMeasure]

private noncomputable def mollR (μ : Measure (ι → ℂ)) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (F : (ι → ℂ) → ℂ) : (ι → ℂ) → ℂ :=
  (ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m).normed μ ⋆[lsmul ℝ ℝ, μ] F

private noncomputable def mollKernR (μ : Measure (ι → ℂ)) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (x y : ι → ℂ) : ℂ :=
  ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m).normed μ (x - y) : ℂ)

private lemma contDiff_mollR {δ : ℝ} (hδ : 0 < δ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) : ContDiff ℝ ∞ (mollR μ hδ m F) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ (ρ.contDiff_normed (n := (⊤ : ℕ∞))) hF

omit [BorelSpace (ι → ℂ)] [μ.IsAddHaarMeasure] in
private lemma tsupport_mollR_subset {δ : ℝ} (hδ : 0 < δ) {K : Set (ι → ℂ)} {q : (ι → ℂ) → ℂ}
    (hq : tsupport q ⊆ K) (m : ℕ) : tsupport (mollR μ hδ m q) ⊆ cthickening δ K := fun _ hz ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1
    ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m).tsupport_normed_convolution_subset
      (μ := μ) (g := q) hz)
  rw [mem_closedBall_zero_iff, ContDiffBump.rOut_shrinking] at ha
  refine mem_cthickening_of_dist_le _ b _ _ (hq hb) ?_
  rw [dist_eq_norm, add_sub_cancel_right]
  exact ha.trans (div_le_self hδ.le (by simp))

private lemma tendsto_eLpNorm_mollR_sub {δ : ℝ} (hδ : 0 < δ) {q : (ι → ℂ) → ℂ} (hq : MemLp q 2 μ) :
    Tendsto (fun m ↦ eLpNorm (mollR μ hδ m q - q) 2 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_normed_convolution_sub (mu := μ) (p := 2) (by norm_num)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ι → ℂ)) hδ) hq

private lemma contDiff_hasCompactSupport_mollKernR {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (x : ι → ℂ) :
    ContDiff ℝ ∞ (mollKernR μ hδ m x) ∧ HasCompactSupport (mollKernR μ hδ m x) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m
  ⟨ofRealCLM.contDiff.comp
      ((ρ.contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)),
    (ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)).comp_left ofReal_zero⟩

private lemma mollR_eq_integral {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (F : (ι → ℂ) → ℂ) (x : ι → ℂ) :
    mollR μ hδ m F x = ∫ y, F y * mollKernR μ hδ m x y ∂μ := by
  rw [mollR, ← convolution_flip, convolution_def]
  exact integral_congr_ae (.of_forall fun y ↦ by
    simp only [mollKernR, flip_apply, lsmul_apply, real_smul]; ring)

private lemma fderiv_combo_mollR {δ : ℝ} (hδ : 0 < δ) {F : (ι → ℂ) → ℂ}
    (hF : LocallyIntegrable F μ) (s : ℂ) (m : ℕ) (x v : ι → ℂ) :
    (2 : ℂ)⁻¹ • (fderiv ℝ (mollR μ hδ m F) x v + s • fderiv ℝ (mollR μ hδ m F) x (I • v)) =
      -∫ y, F y * ((2 : ℂ)⁻¹ • (fderiv ℝ (mollKernR μ hδ m x) y v +
        s • fderiv ℝ (mollKernR μ hδ m x) y (I • v))) ∂μ := by
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m
  let κ := ρ.normed μ
  have hκc : HasCompactSupport κ := ρ.hasCompactSupport_normed
  have hκ : ContDiff ℝ ∞ κ := ρ.contDiff_normed (n := (⊤ : ℕ∞))
  have hfd (w : ι → ℂ) : fderiv ℝ (mollR μ hδ m F) x w = ∫ y, fderiv ℝ κ (x - y) w • F y ∂μ := by
    rw [mollR, ← convolution_flip,
      (hκc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hF (hκ.of_le (by simp)) x).fderiv,
      convolution_precompR_apply (lsmul ℝ ℝ).flip hF (hκc.fderiv ℝ)
        (hκ.continuous_fderiv (by simp)) x w]
    rfl
  have hi := integrable_fderiv_sub_smul' (μ := μ) hκ hκc hF x
  rw [hfd v, hfd (I • v), ← integral_smul s,
    ← integral_add (hi v) (show Integrable (fun y ↦ s • (fderiv ℝ κ (x - y) (I • v) • F y)) μ
      from (hi (I • v)).smul s), ← integral_smul (2 : ℂ)⁻¹, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  rw [show mollKernR μ hδ m x = fun t ↦ (κ (x - t) : ℂ) from rfl]
  simp only [fderiv_ofReal_sub_apply' hκ x y, real_smul, smul_eq_mul]
  ring

private lemma tendsto_integral_norm_sq_mul_mollR {δ : ℝ} (hδ : 0 < δ) {w : (ι → ℂ) → ℝ}
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) {K : Set (ι → ℂ)} (hK : IsCompact K)
    {q : (ι → ℂ) → ℂ} (hq_l2 : MemLp q 2 μ) (hq_supp : tsupport q ⊆ K) :
    Tendsto (fun m ↦ ∫ z, ‖mollR μ hδ m q z‖ ^ 2 * w z ∂μ) atTop (𝓝 (∫ z, ‖q z‖ ^ 2 * w z ∂μ)) := by
  have hB1_cpt : IsCompact (cthickening δ K) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hconv_B (m : ℕ) (z : ι → ℂ) (hz : z ∉ cthickening δ K) : mollR μ hδ m q z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_mollR_subset hδ hq_supp m hm)
  exact tendsto_integral_norm_sq_mul_weight' hw hw0 hB1_cpt hq_l2
    (fun m ↦ (contDiff_mollR hδ (hq_l2.locallyIntegrable (by norm_num)) m).continuous
      |>.memLp_of_hasCompactSupport (HasCompactSupport.intro hB1_cpt (hconv_B m)))
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      hz (self_subset_cthickening K (hq_supp hm)))
    hconv_B (tendsto_eLpNorm_mollR_sub hδ hq_l2)

variable [DecidableEq ι]

private noncomputable def dbarC (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) : ℂ :=
  conjWirtingerDeriv u z (Pi.single j 1)

private noncomputable def wderivC (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) : ℂ :=
  wirtingerDeriv u z (Pi.single j 1)

private lemma dbarC_mollR_eq {δ : ℝ} (hδ : 0 < δ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) (j : ι) (x : ι → ℂ) :
    dbarC (mollR μ hδ m F) j x = -∫ y, F y * dbarC (mollKernR μ hδ m x) j y ∂μ := by
  simpa only [dbarC, conjWirtingerDeriv_apply] using fderiv_combo_mollR hδ hF I m x (Pi.single j 1)

private lemma wderivC_mollR_eq {δ : ℝ} (hδ : 0 < δ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) (j : ι) (x : ι → ℂ) :
    wderivC (mollR μ hδ m F) j x = -∫ y, F y * wderivC (mollKernR μ hδ m x) j y ∂μ := by
  simpa only [wderivC, wirtingerDeriv_apply, sub_eq_add_neg, neg_smul] using
    fderiv_combo_mollR hδ hF (-I) m x (Pi.single j 1)

/-- **Localized open-domain cutoff Friedrichs mollifier weighted `L²` inequality**: for an open
set `D`, `C²` weight `φ` on `D` with Levi lower bound `c`, smooth cutoff `χ` compactly supported
in `D`, `(0, 1)`-form `g` locally `L²` on `tsupport χ` and distributionally `∂̄`-closed on `D`, and
weak `ϑ_φ`-divergence `θ` with `χ • θ ∈ L²(μ)`, `χ • g` satisfies the Hörmander–Friedrichs
commutator estimate on `D`. -/
theorem cutoff_friedrichs_weighted_l2_estimate_on_local {D : Set (ι → ℂ)} (hD : IsOpen D)
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ D) (hc : ContinuousOn c D)
    (hc_pos : ∀ z ∈ D, 0 < c z)
    (hlevi : ∀ z ∈ D, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ D)
    (hg_mem : ∀ j, MemLp (g j) 2 (μ.restrict (tsupport χ)))
    (hg_closed : IsWeakDelBarClosedOn μ D g)
    (hχθ_mem : MemLp (fun z ↦ (χ z : ℂ) * θ z) 2 μ)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ D →
      ∑ j : ι, ∫ z in D, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-φ z) ∂μ =
        ∫ z in D, conj (w z) * θ z * Real.exp (-φ z) ∂μ) :
    IntegrableOn (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z)) D μ ∧
      ∫ z in D, c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z in D, ‖conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g k z -
                conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
              Real.exp (-φ z) ∂μ +
          ∫ z in D, ‖(χ z : ℂ) * θ z -
              ∑ j : ι, wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ := by
  let K0 : Set (ι → ℂ) := tsupport χ
  have hK0_cpt : IsCompact K0 := hχ_cpt
  obtain ⟨r, hr, hrD⟩ := hK0_cpt.exists_cthickening_subset_open hD hχ_sub
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  let K1 : Set (ι → ℂ) := cthickening δ K0
  have hK1_cpt : IsCompact K1 :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK0_cpt.isBounded.cthickening
  have hK1_sub : K1 ⊆ D := (cthickening_mono (by dsimp [δ]; linarith : δ ≤ r) K0).trans hrD
  have hK0_sub_K1 : K0 ⊆ K1 := self_subset_cthickening K0
  obtain ⟨ζ, hζ_sm, hζ_range, hζ_one, hζ_cpt, hζ_sub⟩ := hK1_cpt.exists_contDiff_cutoff hD hK1_sub
  have hζ_01 (z : ι → ℂ) : 0 ≤ ζ z ∧ ζ z ≤ 1 := hζ_range (mem_range_self z)
  let φg : (ι → ℂ) → ℝ := fun z ↦ ζ z * φ z
  have hφg_sm : ContDiff ℝ 2 φg :=
    hφ.contDiff_smul_of_tsupport_subset hD (hζ_sm.of_le (by simp)).contDiffOn hζ_sub
  have hφg_ev {z : ι → ℂ} (hz : z ∈ K1) : φg =ᶠ[𝓝 z] φ :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds (hζ_one hz)) fun y hy ↦ by
      have hy1 : ζ y = 1 := interior_subset hy
      simp [φg, hy1]
  have hφg_eq {z : ι → ℂ} (hz : z ∈ K1) : φg z = φ z := (hφg_ev hz).self_of_nhds
  let cg : (ι → ℂ) → ℝ := D.indicator fun z ↦ ζ z * c z
  have hcg_cont : Continuous cg := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : z ∈ D
    · have hev : cg =ᶠ[𝓝 z] fun y ↦ ζ y * c y :=
        Filter.mem_of_superset (hD.mem_nhds hz) fun y hy ↦ indicator_of_mem hy _
      exact (hζ_sm.continuous.continuousAt.mul
        (hc.continuousAt (hD.mem_nhds hz))).congr hev.symm
    · have hnot : z ∉ tsupport ζ := fun hm ↦ hz (hζ_sub hm)
      have hev : cg =ᶠ[𝓝 z] 0 := Filter.mem_of_superset (notMem_tsupport_iff_eventuallyEq.1 hnot)
        fun y hy ↦ by
          change D.indicator (fun t ↦ ζ t * c t) y = 0
          by_cases hyD : y ∈ D
          · have hy0 : ζ y = 0 := hy
            rw [indicator_of_mem hyD, hy0, zero_mul]
          · exact indicator_of_notMem hyD _
      exact continuousAt_const.congr hev.symm
  have hcg_nn (z : ι → ℂ) : 0 ≤ cg z := by
    dsimp only [cg]
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]; exact mul_nonneg (hζ_01 z).1 (hc_pos z hz).le
    · rw [indicator_of_notMem hz]
  have hcg_eq {z : ι → ℂ} (hz : z ∈ K1) : cg z = c z := by
    have h1 : ζ z = 1 := interior_subset (hζ_one hz)
    simp [cg, indicator_of_mem (hK1_sub hz), h1]
  have hexp_cont : Continuous fun z ↦ Real.exp (-φg z) :=
    Real.continuous_exp.comp hφg_sm.continuous.neg
  let χC : (ι → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := ofRealCLM.contDiff.comp hχ_sm
  have hχC_zero {z : ι → ℂ} (hz : z ∉ K0) : χC z = 0 := by
    simp [χC, image_eq_zero_of_notMem_tsupport hz]
  have hsub {p a : (ι → ℂ) → ℂ} (hp : MemLp p 2 (μ.restrict K0))
      (ha : Continuous a) (ha0 : ∀ z, z ∉ K0 → a z = 0) :=
    memLp_mul_compact_of_memLp_restrict hK0_cpt hp ha ha0
  let h (j : ι) (z : ι → ℂ) : ℂ := χC z * g j z
  have hh_prop (j : ι) := hsub (hg_mem j) hχC_sm.continuous fun _ ↦ hχC_zero
  have hh_loc (j : ι) : LocallyIntegrable (h j) μ := (hh_prop j).1.locallyIntegrable (by norm_num)
  have hdχ_zero (j : ι) {z : ι → ℂ} (hz : z ∉ K0) : dbarC χC j z = 0 ∧ wderivC χC j z = 0 := by
    have hev : χC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦
      hz (tsupport_comp_subset ofReal_zero χ hm)
    exact ⟨by rw [dbarC, hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp,
      by rw [wderivC, hev.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp⟩
  have hsub_sum {F : ι → (ι → ℂ) → ℂ} (hF : ∀ j, MemLp (F j) 2 μ ∧ tsupport (F j) ⊆ K0) :
      MemLp (fun z ↦ ∑ j : ι, F j z) 2 μ ∧ tsupport (fun z ↦ ∑ j : ι, F j z) ⊆ K0 :=
    ⟨memLp_finsetSum Finset.univ fun j _ ↦ (hF j).1,
      closure_minimal (fun _ hz ↦ by_contra fun hz0 ↦ hz (Finset.sum_eq_zero fun j _ ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz0 ((hF j).2 hm))) hK0_cpt.isClosed⟩
  have hsub_diff {p q : (ι → ℂ) → ℂ} (hp : MemLp p 2 μ ∧ tsupport p ⊆ K0)
      (hq : MemLp q 2 μ ∧ tsupport q ⊆ K0) :
      MemLp (fun z ↦ p z - q z) 2 μ ∧ tsupport (fun z ↦ p z - q z) ⊆ K0 :=
    ⟨hp.1.sub hq.1, (tsupport_sub p q).trans (union_subset hp.2 hq.2)⟩
  let curlTerm (j k : ι) (z : ι → ℂ) : ℂ := dbarC χC j z * g k z - dbarC χC k z * g j z
  let divTerm (z : ι → ℂ) : ℂ := χC z * θ z - ∑ j : ι, wderivC χC j z * g j z
  have hcurl_prop (j k : ι) : MemLp (curlTerm j k) 2 μ ∧ tsupport (curlTerm j k) ⊆ K0 :=
    hsub_diff
      (hsub (hg_mem k) ((hχC_sm.of_le (by simp)).continuous_conjWirtingerDeriv_apply _)
        fun _ hz ↦ (hdχ_zero j hz).1)
      (hsub (hg_mem j) ((hχC_sm.of_le (by simp)).continuous_conjWirtingerDeriv_apply _)
        fun _ hz ↦ (hdχ_zero k hz).1)
  have hχθ_ts : tsupport (fun z ↦ χC z * θ z) ⊆ K0 :=
    closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (by simp [hχC_zero hz0])) hK0_cpt.isClosed
  have hdivTerm_prop : MemLp divTerm 2 μ ∧ tsupport divTerm ⊆ K0 :=
    hsub_diff ⟨hχθ_mem, hχθ_ts⟩
      (hsub_sum fun j ↦
        hsub (hg_mem j) ((hχC_sm.of_le (by simp)).continuous_wirtingerDeriv_apply _)
          fun _ hz ↦ (hdχ_zero j hz).2)
  let dφg (j : ι) (z : ι → ℂ) : ℂ := wderivC (fun y ↦ (φg y : ℂ)) j z
  have hdφg_cont (j : ι) : Continuous (dφg j) :=
    (ofRealCLM.contDiff.comp (hφg_sm.of_le (by norm_num))).continuous_wirtingerDeriv_apply _
  let rawDiv (z : ι → ℂ) : ℂ := divTerm z - ∑ j : ι, dφg j z * h j z
  have hrawDiv_prop : MemLp rawDiv 2 μ ∧ tsupport rawDiv ⊆ K0 :=
    hsub_diff hdivTerm_prop (hsub_sum fun j ↦ by
      simpa only [show (fun z ↦ (dφg j * χC) z * g j z) = fun z ↦ dφg j z * h j z by
        ext; dsimp [h]; ring] using hsub (hg_mem j) ((hdφg_cont j).mul hχC_sm.continuous)
          fun _ hz ↦ by simp [hχC_zero hz])
  have hhm_sm (m : ℕ) (j : ι) : ContDiff ℝ ∞ (mollR μ hδ m (h j)) := contDiff_mollR hδ (hh_loc j) m
  have hhm_ts (m : ℕ) (j : ι) : tsupport (mollR μ hδ m (h j)) ⊆ K1 :=
    tsupport_mollR_subset hδ (hh_prop j).2 m
  have hcurl_moll (m : ℕ) (j k : ι) (x : ι → ℂ) :
      dbarC (mollR μ hδ m (h k)) j x - dbarC (mollR μ hδ m (h j)) k x =
        mollR μ hδ m (curlTerm j k) x := by
    let η := mollKernR μ hδ m x
    obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKernR (μ := μ) hδ m x
    have htest := hg_closed.integral_mul_conjWirtingerDeriv_comm (ψ := fun t ↦ χC t * η t)
      (hχC_sm.mul hη_sm) hη_cpt.mul_left
      ((tsupport_mul_subset_left.trans (tsupport_comp_subset ofReal_zero χ)).trans hχ_sub) j k
    have hleib (i : ι) (y : ι → ℂ) :
        conjWirtingerDeriv (fun t ↦ χC t * η t) y (Pi.single i 1) =
          χC y * dbarC η i y + dbarC χC i y * η y := by
      have hm_eq := DFunLike.congr_fun
        (conjWirtingerDeriv_fun_mul (hχC_sm.differentiable (by simp) y)
          (hη_sm.differentiable (by simp) y)) (Pi.single i 1)
      rw [hm_eq]
      simp only [dbarC, add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hleib, mul_add] at htest
    have hi1 (a b : ι) : Integrable (fun y ↦ h a y * dbarC η b y) μ :=
      (hh_loc a).integrable_smul_right_of_hasCompactSupport
        ((hη_sm.of_le (by simp)).continuous_conjWirtingerDeriv_apply _)
        (hasCompactSupport_dbar hη_cpt _)
    have hi2 (a b : ι) : Integrable (fun y ↦ (dbarC χC b y * g a y) * η y) μ := by
      have hloc_db : LocallyIntegrable (fun y ↦ dbarC χC b y * g a y) μ :=
        (hsub (hg_mem a) ((hχC_sm.of_le (by simp)).continuous_conjWirtingerDeriv_apply _)
          fun _ hz ↦ (hdχ_zero b hz).1).1.locallyIntegrable (by norm_num)
      exact hloc_db.integrable_smul_right_of_hasCompactSupport hη_sm.continuous hη_cpt
    have hsplit (a b : ι) :
        ∫ y, g a y * (χC y * dbarC η b y) + g a y * (dbarC χC b y * η y) ∂μ =
          ∫ y, h a y * dbarC η b y ∂μ + ∫ y, (dbarC χC b y * g a y) * η y ∂μ :=
      (integral_congr_ae (.of_forall fun _ ↦ by dsimp [h]; ring)).trans
        (integral_add (hi1 a b) (hi2 a b))
    rw [hsplit k j, hsplit j k] at htest
    rw [dbarC_mollR_eq hδ (hh_loc k) m j x, dbarC_mollR_eq hδ (hh_loc j) m k x,
      mollR_eq_integral hδ,
      show (fun y ↦ curlTerm j k y * mollKernR μ hδ m x y) =
          fun y ↦ (dbarC χC j y * g k y) * η y - (dbarC χC k y * g j y) * η y by
        ext y; simp [curlTerm, η, sub_mul], integral_sub (hi2 k j) (hi2 j k)]
    dsimp only [η] at htest ⊢
    linear_combination -htest
  have hadj_moll (m : ℕ) (x : ι → ℂ) :
      weightedDelBarAdjOne φg (fun j ↦ mollR μ hδ m (h j)) x =
        mollR μ hδ m rawDiv x + ∑ j : ι, dφg j x * mollR μ hδ m (h j) x := by
    let η := mollKernR μ hδ m x
    obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKernR (μ := μ) hδ m x
    let u_re : (ι → ℂ) → ℝ := fun y ↦
      Real.exp (φg y) * (χ y * (ContDiffBump.shrinking (c := (0 : ι → ℂ)) hδ m).normed μ (x - y))
    let w_test : (ι → ℂ) → ℂ := fun y ↦ (u_re y : ℂ)
    have hw_eq : w_test = fun t ↦ (Real.exp (φg t) : ℂ) * (χC * η) t := by
      ext; simp [w_test, u_re, χC, η, mollKernR]
    have hw_sm : ContDiff ℝ 2 w_test :=
      hw_eq ▸ ((ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφg_sm)).mul
        ((hχC_sm.mul hη_sm).of_le (by simp)))
    have hw_cpt : HasCompactSupport w_test := hw_eq ▸ (hη_cpt.mul_left.mul_left)
    have hw_sub : tsupport w_test ⊆ K0 := by
      rw [hw_eq]
      exact (tsupport_mul_subset_right.trans tsupport_mul_subset_left).trans
        (tsupport_comp_subset ofReal_zero χ)
    have htest := hg_div w_test hw_sm hw_cpt (hw_sub.trans hχ_sub)
    have htest_L : ∑ j : ι, ∫ y in D, conj (conjWirtingerDeriv w_test y (Pi.single j 1)) * g j y *
          Real.exp (-φ y) ∂μ =
        ∑ j : ι, ∫ y, conj (conjWirtingerDeriv w_test y (Pi.single j 1)) * g j y *
          Real.exp (-φg y) ∂μ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_]
        · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            have hnot : y ∉ tsupport (fun t ↦ conjWirtingerDeriv w_test t (Pi.single j 1)) :=
              fun hm ↦ hy (hχ_sub (hw_sub (tsupport_dbar_subset _ hm)))
            simp [image_eq_zero_of_notMem_tsupport hnot]
        · by_cases hy : y ∈ K0
          · rw [hφg_eq (hK0_sub_K1 hy)]
          · have hnot : y ∉ tsupport (fun t ↦ conjWirtingerDeriv w_test t (Pi.single j 1)) :=
              fun hm ↦ hy (hw_sub (tsupport_dbar_subset _ hm))
            simp [image_eq_zero_of_notMem_tsupport hnot]
    have htest_R : ∫ y in D, conj (w_test y) * θ y * Real.exp (-φ y) ∂μ =
        ∫ y, conj (w_test y) * θ y * Real.exp (-φg y) ∂μ := by
      rw [setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_]
      · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          have h0 : w_test y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hχ_sub (hw_sub hm))
          simp [h0]
      · by_cases hy : y ∈ K0
        · rw [hφg_eq (hK0_sub_K1 hy)]
        · have h0 : w_test y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hw_sub hm)
          simp [h0]
    rw [htest_L, htest_R] at htest
    have hd_w_pt (j : ι) (y : ι → ℂ) :
        conj (conjWirtingerDeriv w_test y (Pi.single j 1)) * g j y * Real.exp (-φg y) =
          (dφg j y * h j y + wderivC χC j y * g j y) * η y + h j y * wderivC η j y := by
      have hconj : conj (conjWirtingerDeriv w_test y (Pi.single j 1)) =
          wirtingerDeriv w_test y (Pi.single j 1) := by
        simpa only [conj_conj] using
          congrArg conj (conjWirtingerDeriv_ofReal_comp_apply u_re y (Pi.single j 1))
      have htw := exp_mul_wirtingerDeriv_exp_neg_mul (φ := -φg) (w := χC * η)
        (hφg_sm.differentiable (by norm_num) y).neg
        ((hχC_sm.differentiable (by simp) y).mul (hη_sm.differentiable (by simp) y)) j
      simp only [Pi.neg_apply, neg_neg] at htw
      have hleib := wirtingerDeriv_smul_apply
        (hχC_sm.differentiable (by simp) y) (hη_sm.differentiable (by simp) y) (Pi.single j 1)
      simp only [smul_eq_mul] at hleib
      have hd_negφ : wirtingerDeriv (fun t ↦ ((-φg t : ℝ) : ℂ)) y (Pi.single j 1) = -dφg j y := by
        dsimp only [dφg, wderivC]
        rw [show (fun t ↦ ((-φg t : ℝ) : ℂ)) = -(fun t ↦ (φg t : ℂ)) by ext; simp,
          wirtingerDeriv_apply, fderiv_neg, wirtingerDeriv_apply]
        simp only [neg_apply, smul_eq_mul]
        ring
      rw [hconj, hw_eq, show wirtingerDeriv (fun t ↦ (Real.exp (φg t) : ℂ) * (χC * η) t) y
            (Pi.single j 1) * g j y * (Real.exp (-φg y) : ℂ) =
          ((Real.exp (-φg y) : ℂ) * wirtingerDeriv (fun t ↦ (Real.exp (φg t) : ℂ) * (χC * η) t) y
            (Pi.single j 1)) * g j y by ring,
        htw, twistedWirtingerDeriv_def, show χC * η = fun t ↦ χC t * η t from rfl, hleib]
      dsimp only [Pi.neg_apply, wderivC, h]
      rw [hd_negφ]
      ring
    have hw_rhs (y : ι → ℂ) : conj (w_test y) * θ y * Real.exp (-φg y) = (χC y * θ y) * η y := by
      rw [show conj (w_test y) = (Real.exp (φg y) : ℂ) * (χC y * η y) by
        dsimp only [w_test]; rw [conj_ofReal]; simp [u_re, χC, η, mollKernR]]
      have hexp : (Real.exp (φg y) : ℂ) * (Real.exp (-φg y) : ℂ) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
      linear_combination (χC y * η y * θ y) * hexp
    have hi_12 (j : ι) :
        Integrable (fun y ↦ (dφg j y * h j y + wderivC χC j y * g j y) * η y) μ := by
      have hloc_wd : LocallyIntegrable (fun y ↦ wderivC χC j y * g j y) μ :=
        (hsub (hg_mem j) ((hχC_sm.of_le (by simp)).continuous_wirtingerDeriv_apply _)
          fun _ hz ↦ (hdχ_zero j hz).2).1.locallyIntegrable (by norm_num)
      exact (((hh_loc j).integrable_smul_left_of_hasCompactSupport
          ((hdφg_cont j).mul hη_sm.continuous) hη_cpt.mul_left).add
        (hloc_wd.integrable_smul_right_of_hasCompactSupport hη_sm.continuous hη_cpt)).congr
        (.of_forall fun _ ↦ by
          simp only [Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring)
    have hi_3 (j : ι) : Integrable (fun y ↦ h j y * wderivC η j y) μ :=
      (hh_loc j).integrable_smul_right_of_hasCompactSupport
        ((hη_sm.of_le (by simp)).continuous_wirtingerDeriv_apply _)
        (hasCompactSupport_wderiv hη_cpt _)
    have hi_θ : Integrable (fun y ↦ (χC y * θ y) * η y) μ :=
      (hχθ_mem.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
        hη_sm.continuous hη_cpt
    simp_rw [hd_w_pt, hw_rhs, integral_add (hi_12 _) (hi_3 _), sum_add_distrib,
      ← integral_finsetSum Finset.univ fun j _ ↦ hi_12 j] at htest
    have hconv_raw :
        mollR μ hδ m rawDiv x =
          ∫ y, (χC y * θ y) * η y ∂μ -
            ∫ y, ∑ j : ι, (dφg j y * h j y + wderivC χC j y * g j y) * η y ∂μ := by
      rw [mollR_eq_integral hδ,
        ← integral_sub hi_θ (integrable_finsetSum Finset.univ fun j _ ↦ hi_12 j)]
      exact integral_congr_ae (.of_forall fun y ↦ by
        simp only [rawDiv, divTerm, η, sub_mul, sum_mul, add_mul, sum_add_distrib]; ring)
    rw [weightedDelBarAdjOne_def, ← sum_neg_distrib, Finset.sum_congr rfl fun j _ ↦ show
        -twistedWirtingerDeriv φg j (mollR μ hδ m (h j)) x =
          ∫ y, h j y * wderivC η j y ∂μ + dφg j x * mollR μ hδ m (h j) x by
        rw [twistedWirtingerDeriv_def, ← wderivC, wderivC_mollR_eq hδ (hh_loc j) m j x]
        dsimp only [dφg, wderivC, η]; ring,
      sum_add_distrib, hconv_raw]
    linear_combination htest
  have hlim_adj :
      Tendsto (fun m ↦ ∫ z, ‖weightedDelBarAdjOne φg (fun j ↦ mollR μ hδ m (h j)) z‖ ^ 2 *
        Real.exp (-φg z) ∂μ) atTop (𝓝 (∫ z, ‖divTerm z‖ ^ 2 * Real.exp (-φg z) ∂μ)) := by
    choose Md hMd using fun j ↦ hK1_cpt.exists_bound_of_continuousOn (hdφg_cont j).continuousOn
    have hAm_supp (m : ℕ) (z : ι → ℂ) (hz : z ∉ K1) :
        weightedDelBarAdjOne φg (fun j ↦ mollR μ hδ m (h j)) z = 0 := by
      rw [weightedDelBarAdjOne_def, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hhm_ts m j hm)
      rw [twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds, wirtingerDeriv_apply]
      simp
    have hAm_mem (m : ℕ) : MemLp (weightedDelBarAdjOne φg (fun j ↦ mollR μ hδ m (h j))) 2 μ :=
      (Continuous.neg (continuous_finsetSum Finset.univ fun j _ ↦
        (((hhm_sm m j).of_le (by simp)).continuous_wirtingerDeriv_apply _).sub
          ((hdφg_cont j).mul (hhm_sm m j).continuous))).memLp_of_hasCompactSupport
        (HasCompactSupport.intro hK1_cpt (hAm_supp m))
    have hconv_K1 {q : (ι → ℂ) → ℂ} (hq_ts : tsupport q ⊆ K0) (m : ℕ) {z : ι → ℂ} (hz : z ∉ K1) :
        mollR μ hδ m q z - q z = 0 := by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_mollR_subset hδ hq_ts m hm),
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK0_sub_K1 (hq_ts hm))]
    let err (m : ℕ) : ℝ≥0∞ := eLpNorm (mollR μ hδ m rawDiv - rawDiv) 2 μ +
      ∑ j : ι, ‖(Md j : ℝ)‖ₑ * eLpNorm (mollR μ hδ m (h j) - h j) 2 μ
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      simpa only [err, add_zero, sum_const_zero, mul_zero] using
        (tendsto_eLpNorm_mollR_sub hδ hrawDiv_prop.1).add
          (tendsto_finsetSum Finset.univ fun j _ ↦
            ENNReal.Tendsto.const_mul (tendsto_eLpNorm_mollR_sub hδ (hh_prop j).1)
              (Or.inr eNorm_ne_top))
    have hAm_le (m : ℕ) :
        eLpNorm (weightedDelBarAdjOne φg (fun j ↦ mollR μ hδ m (h j)) - divTerm) 2 μ ≤ err m := by
      let r0 := mollR μ hδ m rawDiv - rawDiv
      let r1 (j : ι) := mollR μ hδ m (h j) - h j
      let dom : (ι → ℂ) → ℝ := (fun z ↦ ‖r0 z‖) + ∑ j ∈ Finset.univ, fun z ↦ ‖Md j‖ * ‖r1 j z‖
      refine (eLpNorm_mono_ae (g := dom) ((hAm_mem m).sub hdivTerm_prop.1).aestronglyMeasurable
        (.of_forall fun z ↦ (?_ : _ ≤ dom z).trans (le_abs_self (dom z)))).trans ?_
      · have hpt_diff : weightedDelBarAdjOne φg (fun j ↦ mollR μ hδ m (h j)) z - divTerm z =
            r0 z + ∑ j : ι, dφg j z * r1 j z := by
          rw [hadj_moll m z, show divTerm z = rawDiv z + ∑ j : ι, dφg j z * h j z by
            simp [rawDiv]]
          simp only [r0, r1, Pi.sub_apply, mul_sub, sum_sub_distrib]
          ring
        simp only [dom, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, hpt_diff]
        by_cases hz : z ∈ K1
        · exact (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le.trans
              (mul_le_mul_of_nonneg_right ((hMd j z hz).trans (le_abs_self _)) (norm_nonneg _)))) _)
        · have hr0 : r0 z = 0 := hconv_K1 hrawDiv_prop.2 m hz
          have hr1 (j : ι) : r1 j z = 0 := hconv_K1 (hh_prop j).2 m hz
          simp [hr0, hr1]
      · refine (eLpNorm_add_le (by norm_num)).trans ?_
        rw [eLpNorm_norm r0 (((contDiff_mollR hδ (hrawDiv_prop.1.locallyIntegrable (by norm_num))
          m).continuous.aestronglyMeasurable).sub hrawDiv_prop.1.aestronglyMeasurable)]
        refine add_le_add_right ((eLpNorm_sum_le (by norm_num)).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)) _
        rw [show (fun z ↦ ‖Md j‖ * ‖r1 j z‖) = ‖Md j‖ • fun z ↦ ‖r1 j z‖ from rfl,
          eLpNorm_const_smul,
          eLpNorm_norm (r1 j) ((hhm_sm m j).continuous.aestronglyMeasurable.sub
            (hh_prop j).1.aestronglyMeasurable), eNorm_norm]
    exact tendsto_integral_norm_sq_mul_weight' hexp_cont (fun _ ↦ Real.exp_nonneg _) hK1_cpt
      hdivTerm_prop.1 hAm_mem
      (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK0_sub_K1 (hdivTerm_prop.2 hm)))
      hAm_supp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_lim
        (fun _ ↦ zero_le) hAm_le)
  have hapriori (m : ℕ) :
      ∑ j : ι, ∫ z, ‖mollR μ hδ m (h j) z‖ ^ 2 * (cg z * Real.exp (-φg z)) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z, ‖mollR μ hδ m (curlTerm j k) z‖ ^ 2 * Real.exp (-φg z) ∂μ +
          ∫ z, ‖weightedDelBarAdjOne φg (fun j ↦ mollR μ hδ m (h j)) z‖ ^ 2 *
            Real.exp (-φg z) ∂μ := by
    have hm_ineq := hormander_apriori_l2_one (μ := μ) hD hφ hc hlevi
      (fun j ↦ (hhm_sm m j).of_le (by simp))
      (fun j ↦ HasCompactSupport.of_support_subset_isCompact hK1_cpt
        ((subset_tsupport _).trans (hhm_ts m j)))
      (fun j ↦ (hhm_ts m j).trans hK1_sub)
    have hLHS_eq :
        ∑ j : ι, ∫ z, ‖mollR μ hδ m (h j) z‖ ^ 2 * (cg z * Real.exp (-φg z)) ∂μ =
          ∫ z, c z * (∑ j : ι, ‖mollR μ hδ m (h j) z‖ ^ 2) * Real.exp (-φ z) ∂μ := by
      rw [← integral_finsetSum Finset.univ
        (f := fun j z ↦ ‖mollR μ hδ m (h j) z‖ ^ 2 * (cg z * Real.exp (-φg z))) fun j _ ↦
          (((hhm_sm m j).continuous.norm.pow 2).mul
            (hcg_cont.mul hexp_cont)).integrable_of_hasCompactSupport
            (.of_support_subset_isCompact hK1_cpt fun _ hz ↦ by_contra fun hz0 ↦
              hz (by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz0 (hhm_ts m j hm)]))]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ K1
      · rw [hcg_eq hz, hφg_eq hz]
        simp only [mul_sum, sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · have h0 (j : ι) : mollR μ hδ m (h j) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hhm_ts m j hm)
        simp [h0]
    have hRHS1_eq (j k : ι) :
        ∫ z, ‖conjWirtingerDeriv (mollR μ hδ m (h k)) z (Pi.single j 1) -
            conjWirtingerDeriv (mollR μ hδ m (h j)) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ z) ∂μ =
          ∫ z, ‖mollR μ hδ m (curlTerm j k) z‖ ^ 2 * Real.exp (-φg z) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        change ‖dbarC (mollR μ hδ m (h k)) j z - dbarC (mollR μ hδ m (h j)) k z‖ ^ 2 *
          Real.exp (-φ z) = ‖mollR μ hδ m (curlTerm j k) z‖ ^ 2 * Real.exp (-φg z)
        rw [hcurl_moll m j k z]
        by_cases hz : z ∈ K1
        · rw [hφg_eq hz]
        · have h0 : mollR μ hδ m (curlTerm j k) z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hz (tsupport_mollR_subset hδ (hcurl_prop j k).2 m hm)
          simp [h0])
    have hRHS2_eq :
        ∫ z, ‖weightedDelBarAdjOne φ (fun j ↦ mollR μ hδ m (h j)) z‖ ^ 2 * Real.exp (-φ z) ∂μ =
          ∫ z, ‖weightedDelBarAdjOne φg (fun j ↦ mollR μ hδ m (h j)) z‖ ^ 2 *
            Real.exp (-φg z) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only
        by_cases hz : z ∈ K1
        · have hadj_eq : weightedDelBarAdjOne φ (fun j ↦ mollR μ hδ m (h j)) z =
              weightedDelBarAdjOne φg (fun j ↦ mollR μ hδ m (h j)) z := by
            rw [weightedDelBarAdjOne_def, weightedDelBarAdjOne_def]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [twistedWirtingerDeriv_def, twistedWirtingerDeriv_def]
            have hof : (fun y ↦ (φg y : ℂ)) =ᶠ[𝓝 z] (fun y ↦ (φ y : ℂ)) :=
              (hφg_ev hz).mono fun y hy ↦ by simp [hy]
            rw [hof.wirtingerDeriv_eq]
          rw [hadj_eq, hφg_eq hz]
        · have h0 (φ' : (ι → ℂ) → ℝ) :
              weightedDelBarAdjOne φ' (fun j ↦ mollR μ hδ m (h j)) z = 0 := by
            rw [weightedDelBarAdjOne_def, neg_eq_zero]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hhm_ts m j hm)
            rw [twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds,
              wirtingerDeriv_apply]
            simp
          simp [h0 φ, h0 φg])
    rw [hLHS_eq]
    simpa only [hRHS1_eq, hRHS2_eq] using hm_ineq
  have hineq_lim := le_of_tendsto_of_tendsto
    (tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_integral_norm_sq_mul_mollR hδ (hcg_cont.mul hexp_cont)
        (fun z ↦ mul_nonneg (hcg_nn z) (Real.exp_nonneg _)) hK0_cpt (hh_prop j).1 (hh_prop j).2)
    (((tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_integral_norm_sq_mul_mollR hδ hexp_cont (fun _ ↦ Real.exp_nonneg _) hK0_cpt
        (hcurl_prop j k).1 (hcurl_prop j k).2).const_mul (2 : ℝ)⁻¹).add hlim_adj)
    (.of_forall hapriori)
  obtain ⟨Mc, hMc⟩ := hK0_cpt.exists_bound_of_continuousOn (hcg_cont.mul hexp_cont).continuousOn
  have hint_j (j : ι) :
      Integrable (fun z ↦ ‖h j z‖ ^ 2 * (cg z * Real.exp (-φg z))) μ :=
    (((hh_prop j).1.integrable_norm_pow two_ne_zero).const_mul Mc).mono'
      (((hh_prop j).1.aestronglyMeasurable.norm.pow 2).mul
        (hcg_cont.mul hexp_cont).aestronglyMeasurable) (.of_forall fun z ↦ by
        by_cases hz : z ∈ K0
        · rw [norm_mul, norm_pow, norm_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (hMc z hz) (sq_nonneg _)
        · simp [h, hχC_zero hz])
  have hLHS_global :
      ∫ z in D, c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z) ∂μ =
        ∑ j : ι, ∫ z, ‖h j z‖ ^ 2 * (cg z * Real.exp (-φg z)) ∂μ := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j,
      setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_]
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hnot : z ∉ K0 := fun hm ↦ hz (hχ_sub hm)
        exact Finset.sum_eq_zero fun j _ ↦ by simp [h, hχC_zero hnot]
    · by_cases hz : z ∈ K0
      · rw [hcg_eq (hK0_sub_K1 hz), hφg_eq (hK0_sub_K1 hz)]
        have hh_eq (j : ι) : h j z = χ z • g j z := by simp [h, χC, real_smul]
        simp only [hh_eq, mul_sum, sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [h, χC, hχ0]
  have hLHS_int :
      IntegrableOn (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z)) D μ := by
    refine (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).integrableOn.congr_fun ?_
      hD.measurableSet
    intro z _
    dsimp only
    by_cases hz : z ∈ K0
    · rw [hcg_eq (hK0_sub_K1 hz), hφg_eq (hK0_sub_K1 hz)]
      have hh_eq (j : ι) : h j z = χ z • g j z := by simp [h, χC, real_smul]
      simp only [hh_eq, mul_sum, sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [h, χC, hχ0]
  have hcurl_global (j k : ι) :
      ∫ z, ‖curlTerm j k z‖ ^ 2 * Real.exp (-φg z) ∂μ =
        ∫ z in D, ‖curlTerm j k z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun z hz ↦ by
      have h0 : curlTerm j k z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hχ_sub ((hcurl_prop j k).2 hm))
      simp [h0]]
    refine setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_
    by_cases hz : z ∈ K0
    · rw [hφg_eq (hK0_sub_K1 hz)]
    · have h0 : curlTerm j k z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz ((hcurl_prop j k).2 hm)
      simp [h0]
  have hdiv_global :
      ∫ z, ‖divTerm z‖ ^ 2 * Real.exp (-φg z) ∂μ =
        ∫ z in D, ‖divTerm z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun z hz ↦ by
      have h0 : divTerm z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hχ_sub (hdivTerm_prop.2 hm))
      simp [h0]]
    refine setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_
    by_cases hz : z ∈ K0
    · rw [hφg_eq (hK0_sub_K1 hz)]
    · have h0 : divTerm z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hdivTerm_prop.2 hm)
      simp [h0]
  refine ⟨hLHS_int, ?_⟩
  rw [hLHS_global]
  simp_rw [hcurl_global, hdiv_global] at hineq_lim
  simpa only [curlTerm, divTerm, h, χC, dbarC, wderivC, Pi.mul_apply] using hineq_lim

/-- **Open-domain cutoff Friedrichs mollifier weighted `L²` inequality**: for an open set `D`,
`C²` weight `φ` on `D` with Levi lower bound `c`, distributionally `∂̄`-closed weighted `L²`
`(0, 1)`-form `g` on `D`, smooth cutoff `χ` compactly supported in `D`, and weak `ϑ_φ`-divergence
`θ` with `χ • θ ∈ L²(μ)`, `χ • g` satisfies the Hörmander–Friedrichs commutator estimate on `D`. -/
theorem cutoff_friedrichs_weighted_l2_estimate_on {D : Set (ι → ℂ)} (hD : IsOpen D)
    {φ c : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ D) (hc : ContinuousOn c D)
    (hc_pos : ∀ z ∈ D, 0 < c z)
    (hlevi : ∀ z ∈ D, ∀ v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    (hg_mem : ∀ j, MemLp (g j) 2 (expWeightMeasure (μ.restrict D) (D.indicator φ)))
    (hg_closed : IsWeakDelBarClosedOn μ D g)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ D)
    (hχθ_mem : MemLp (fun z ↦ (χ z : ℂ) * θ z) 2 μ)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ D →
      ∑ j : ι, ∫ z in D, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-φ z) ∂μ =
        ∫ z in D, conj (w z) * θ z * Real.exp (-φ z) ∂μ) :
    IntegrableOn (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z)) D μ ∧
      ∫ z in D, c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z in D, ‖conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g k z -
                conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
              Real.exp (-φ z) ∂μ +
          ∫ z in D, ‖(χ z : ℂ) * θ z -
              ∑ j : ι, wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ :=
  cutoff_friedrichs_weighted_l2_estimate_on_local hD hφ hc hc_pos hlevi hχ_sm hχ_cpt hχ_sub
    (fun j ↦ memLp_restrict_of_memLp_expWeightMeasure_restrict hD hχ_cpt hχ_sub hφ.continuousOn
      (hg_mem j))
    hg_closed hχθ_mem hg_div

end OpenDomainMollifier

end Complex
