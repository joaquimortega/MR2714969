module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted `L²(expWeightMeasure μ φ)` API and Closed `∂̄`-Subspace

Weighted `L²(expWeightMeasure μ φ)` norm, inner-product, compactness, and local-integrability
bridges, together with the closed Hilbert subspace `Complex.weakDelBarClosedSubspace` of
distributionally `∂̄`-closed `(0, 1)`-forms and its nontriviality witnesses on `Fin 2 → ℂ`.

## Main declarations

* `Complex.norm_toLp_expWeightMeasure_sq`, `Complex.inner_toLp_expWeightMeasure`,
  `Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport`,
  `Complex.locallyIntegrable_of_integrable_norm_sq_exp_neg`,
  `Complex.locallyIntegrable_of_memLp_expWeightMeasure`,
  `Complex.integrable_sum_norm_sq_div_mul_exp_neg`,
  `Complex.memLp_conjWirtingerDeriv_expWeightMeasure`: weighted `L²(expWeightMeasure μ φ)` API.
* `Complex.weakDelBarClosedSubspace`, `Complex.weakDelBarClosedSubspace_def`,
  `Complex.isClosed_weakDelBarClosedSubspace`, `Complex.mem_weakDelBarClosedSubspace_iff`,
  `Complex.mem_weakDelBarClosedSubspace_iff_integral`,
  `Complex.conjWirtingerDeriv_mem_weakDelBarClosedSubspace`,
  `Complex.exists_mem_weakDelBarClosedSubspace_ne_zero_fin_two`,
  `Complex.exists_notMem_weakDelBarClosedSubspace_fin_two`: closed `∂̄`-subspace and witnesses.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

section MeasurableWeight
variable {E F : Type*} [MeasurableSpace E] {μ : Measure E} {φ : E → ℝ}

/-- Squared `L²` norm of `hg.toLp g` with respect to `Complex.expWeightMeasure μ φ`. -/
theorem norm_toLp_expWeightMeasure_sq [NormedAddCommGroup F] (hφ : Measurable φ) {g : E → F}
    (hg : MemLp g 2 (expWeightMeasure μ φ)) :
    ‖hg.toLp g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  rw [MemLp.norm_toLp_sq hg, integral_expWeightMeasure hφ]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

/-- `L²` inner product of `hg₁.toLp g₁` and `hg₂.toLp g₂` on `Complex.expWeightMeasure μ φ`. -/
theorem inner_toLp_expWeightMeasure (hφ : Measurable φ) {g₁ g₂ : E → ℂ}
    (hg₁ : MemLp g₁ 2 (expWeightMeasure μ φ)) (hg₂ : MemLp g₂ 2 (expWeightMeasure μ φ)) :
    ⟪hg₁.toLp g₁, hg₂.toLp g₂⟫_ℂ = ∫ z, conj (g₁ z) * g₂ z * Real.exp (-φ z) ∂μ := by
  rw [L2.inner_def, integral_congr_ae ((hg₁.coeFn_toLp.and hg₂.coeFn_toLp).mono fun z ⟨h₁, h₂⟩ ↦ by
    rw [h₁, h₂, RCLike.inner_apply, starRingEnd_apply, mul_comm]), integral_expWeightMeasure hφ]
  exact integral_congr_ae (.of_forall fun z ↦ by
    change (Real.exp (-φ z) : ℝ) • (conj (g₁ z) * g₂ z) = _; rw [real_smul]; ring)

end MeasurableWeight

section TopologicalWeight
variable {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [NormedAddCommGroup F] {φ : E → ℝ}

/-- Continuous compactly supported maps lie in `L²(expWeightMeasure μ φ)`. -/
theorem memLp_two_expWeightMeasure_of_continuous_hasCompactSupport [IsFiniteMeasureOnCompacts μ]
    (hφ : Continuous φ) {g : E → F} (hg : Continuous g) (hgc : HasCompactSupport g) :
    MemLp g 2 (expWeightMeasure μ φ) := by
  have := isFiniteMeasureOnCompacts_expWeightMeasure μ hφ
  exact hg.memLp_of_hasCompactSupport hgc

/-- Weighted `L²` integrability `∫ ‖g z‖² e^{-φ(z)} dμ(z) < ∞` implies `LocallyIntegrable g μ`. -/
theorem locallyIntegrable_of_integrable_norm_sq_exp_neg [IsLocallyFiniteMeasure μ]
    (hφ : Continuous φ) {g : E → F} (hg_meas : AEStronglyMeasurable g μ)
    (hg_l2 : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) μ) :
    LocallyIntegrable g μ := fun x ↦ by
  obtain ⟨U, ⟨hxU, hUo⟩, hU_lt⟩ := (μ.finiteAt_nhds x).exists_mem_basis (nhds_basis_opens x)
  have hVo : IsOpen {z | φ z < φ x + 1} := isOpen_lt hφ continuous_const
  have hW_lt : μ (U ∩ {z | φ z < φ x + 1}) < ⊤ := (measure_mono inter_subset_left).trans_lt hU_lt
  refine ⟨U ∩ {z | φ z < φ x + 1}, (hUo.inter hVo).mem_nhds ⟨hxU, lt_add_one (φ x)⟩,
    ((integrableOn_const (C := (1 : ℝ)) hW_lt.ne (by simp)).add
      (hg_l2.const_mul (Real.exp (φ x + 1))).integrableOn).mono' hg_meas.restrict ?_⟩
  filter_upwards [ae_restrict_mem (hUo.inter hVo).measurableSet] with z hz
  have hexp : 1 ≤ Real.exp (φ x + 1) * Real.exp (-φ z) :=
    Real.exp_add (φ x + 1) (-φ z) ▸ Real.one_le_exp (by linarith [show φ z < φ x + 1 from hz.2])
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖g z‖ - 1), sq_nonneg ‖g z‖]

/-- Membership in `L²(expWeightMeasure μ φ)` for continuous `φ` implies `LocallyIntegrable g μ`. -/
theorem locallyIntegrable_of_memLp_expWeightMeasure [IsLocallyFiniteMeasure μ]
    [NormedSpace ℝ F] (hφ : Continuous φ) {g : E → F} (hg : MemLp g 2 (expWeightMeasure μ φ)) :
    LocallyIntegrable g μ :=
  let ⟨hm, hl2⟩ := (memLp_two_expWeightMeasure_iff hφ.measurable).1 hg
  locallyIntegrable_of_integrable_norm_sq_exp_neg hφ hm hl2

end TopologicalWeight

/-- Integrability and `c₀⁻¹` bound for `(∑ j, ‖f j z‖²) / c z * e^{-φ(z)}` when `c ≥ c₀ > 0`. -/
theorem integrable_sum_norm_sq_div_mul_exp_neg {ι E F : Type*} [Fintype ι] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] {μ : Measure E}
    {φ c : E → ℝ} (hφ : Continuous φ) (hc : Continuous c) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc_ge : ∀ z, c₀ ≤ c z) {f : ι → E → F} (hf_meas : ∀ j, AEStronglyMeasurable (f j) μ)
    (hf_l2 : ∀ j, Integrable (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ z)) μ) :
    Integrable (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) μ ∧
      ∫ z, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ ≤
        c₀⁻¹ * ∑ j : ι, ∫ z, ‖f j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  have hsum_int := (integrable_finsetSum Finset.univ fun j _ ↦ hf_l2 j).const_mul c₀⁻¹
  have hpt_le (z : E) :
      (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ≤
        c₀⁻¹ * ∑ j : ι, ‖f j z‖ ^ 2 * Real.exp (-φ z) := by
    rw [div_eq_mul_inv, mul_comm _ (c z)⁻¹, mul_assoc, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hc_ge z))
      (mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _))
  have hvar_int : Integrable (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) μ :=
    hsum_int.mono' (((Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hf_meas j).norm.pow 2).div₀ hc.aestronglyMeasurable).mul
      (Real.continuous_exp.comp hφ.neg).aestronglyMeasurable) (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
          (hc₀.trans_le (hc_ge z)).le) (Real.exp_nonneg _))]
        exact hpt_le z)
  exact ⟨hvar_int, (integral_mono hvar_int hsum_int hpt_le).trans_eq
    (by rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hf_l2 j])⟩

section FiniteCoordHelpers
variable {ι : Type*} [Fintype ι]

private lemma continuous_conjWirtingerDeriv_of_contDiff {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (v : ι → ℂ) : Continuous fun z ↦ conjWirtingerDeriv g z v := by
  have d := hg.continuous_fderiv one_ne_zero
  simp only [conjWirtingerDeriv_apply]
  exact (((d.clm_apply continuous_const).add
    ((d.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)

private lemma hasCompactSupport_conjWirtingerDeriv {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g)
    (v : ι → ℂ) : HasCompactSupport fun z ↦ conjWirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change conjWirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]
    simp

/-- Directional `∂̄`-derivatives of compactly supported `C¹` maps lie in `L²(expWeightMeasure μ φ)`.
-/
theorem memLp_conjWirtingerDeriv_expWeightMeasure [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [IsFiniteMeasureOnCompacts μ] {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ)
    {w : (ι → ℂ) → ℂ} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (v : ι → ℂ) :
    MemLp (fun z ↦ conjWirtingerDeriv w z v) 2 (expWeightMeasure μ φ) :=
  memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ
    (continuous_conjWirtingerDeriv_of_contDiff hw v) (hasCompactSupport_conjWirtingerDeriv hwc v)

variable [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

private abbrev SmoothCompactTest := {η : (ι → ℂ) → ℂ // ContDiff ℝ ∞ η ∧ HasCompactSupport η}

private lemma memLp_testDualFun (μ : Measure (ι → ℂ)) [IsFiniteMeasureOnCompacts μ]
    {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ) (η : SmoothCompactTest (ι := ι)) (j : ι) :
    MemLp (fun z ↦ (Real.exp (φ z) : ℂ) * conj (conjWirtingerDeriv η.val z (Pi.single j 1))) 2
      (expWeightMeasure μ φ) :=
  memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ
    ((continuous_ofReal.comp (Real.continuous_exp.comp hφ)).mul (continuous_conj.comp
      (continuous_conjWirtingerDeriv_of_contDiff (η.property.1.of_le (by simp)) _)))
    (((hasCompactSupport_conjWirtingerDeriv η.property.2 (Pi.single j 1)).comp_left
        (map_zero _)).mul_left)

private noncomputable def curlPairCLM (μ : Measure (ι → ℂ)) [IsFiniteMeasureOnCompacts μ]
    {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ) (η : SmoothCompactTest (ι := ι)) (j k : ι) :
    PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure μ φ)) →L[ℂ] ℂ :=
  (innerSL ℂ ((memLp_testDualFun μ hφ η j).toLp _)).comp
    (PiLp.proj 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure μ φ)) k) -
    (innerSL ℂ ((memLp_testDualFun μ hφ η k).toLp _)).comp
      (PiLp.proj 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure μ φ)) j)

/-- Subspace of `L²(expWeightMeasure μ φ)` `(0, 1)`-forms distributionally `∂̄`-closed on `univ`. -/
noncomputable def weakDelBarClosedSubspace (μ : Measure (ι → ℂ)) {φ : (ι → ℂ) → ℝ}
    (hφ : Continuous φ) : Submodule ℂ (PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure μ φ))) where
  carrier := {G | IsWeakDelBarClosedOn μ univ fun j ↦ (G j : (ι → ℂ) → ℂ)}
  zero_mem' := (isWeakDelBarClosedOn_zero μ univ).congr_ae isOpen_univ fun j ↦ by
    rw [Measure.restrict_univ]
    exact EventuallyEq.symm ((ae_expWeightMeasure_iff hφ.measurable).1 (Lp.coeFn_zero _ _ _))
  add_mem' := fun {G₁ G₂} h₁ h₂ ↦ (h₁.add h₂).congr_ae isOpen_univ fun j ↦ by
    rw [Measure.restrict_univ]
    exact EventuallyEq.symm
      ((ae_expWeightMeasure_iff hφ.measurable).1 (Lp.coeFn_add (G₁ j) (G₂ j)))
  smul_mem' := fun c {G} h ↦ (h.const_smul c).congr_ae isOpen_univ fun j ↦ by
    rw [Measure.restrict_univ]
    exact EventuallyEq.symm ((ae_expWeightMeasure_iff hφ.measurable).1 (Lp.coeFn_smul c (G j)))

/-- Explicit carrier formula for `Complex.weakDelBarClosedSubspace`. -/
theorem weakDelBarClosedSubspace_def (μ : Measure (ι → ℂ)) {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ)
    (G : PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure μ φ))) :
    (G ∈ weakDelBarClosedSubspace μ hφ) =
      IsWeakDelBarClosedOn μ univ (fun j ↦ (G j : (ι → ℂ) → ℂ)) := rfl

private lemma inner_testDualFun_eq_integral {μ : Measure (ι → ℂ)} [IsFiniteMeasureOnCompacts μ]
    {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ) (η : SmoothCompactTest (ι := ι)) (j : ι)
    (v : Lp ℂ 2 (expWeightMeasure μ φ)) :
    ⟪(memLp_testDualFun μ hφ η j).toLp _, v⟫_ℂ =
      ∫ z, (v : (ι → ℂ) → ℂ) z * conjWirtingerDeriv η.val z (Pi.single j 1) ∂μ := by
  have hv : MemLp (v : (ι → ℂ) → ℂ) 2 (expWeightMeasure μ φ) := Lp.memLp v
  conv_lhs => rw [show v = hv.toLp (v : (ι → ℂ) → ℂ) from Lp.ext hv.coeFn_toLp.symm]
  rw [inner_toLp_expWeightMeasure hφ.measurable]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [map_mul, conj_ofReal, conj_conj]
  have hexp : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  linear_combination (v : (ι → ℂ) → ℂ) z * conjWirtingerDeriv η.val z (Pi.single j 1) * hexp

/-- `Complex.weakDelBarClosedSubspace μ hφ` is closed in weighted `L²`. -/
theorem isClosed_weakDelBarClosedSubspace (μ : Measure (ι → ℂ)) [IsFiniteMeasureOnCompacts μ]
    {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ) :
    IsClosed (weakDelBarClosedSubspace μ hφ :
      Set (PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure μ φ)))) := by
  have hker : weakDelBarClosedSubspace μ hφ =
      ⨅ (η : SmoothCompactTest (ι := ι)) (j : ι) (k : ι), (curlPairCLM μ hφ η j k).ker := by
    ext G
    rw [weakDelBarClosedSubspace_def, isWeakDelBarClosedOn_iff]
    simp only [locallyIntegrableOn_univ, Submodule.mem_iInf, LinearMap.mem_ker, coe_coe,
      curlPairCLM, sub_apply, comp_apply, PiLp.proj_apply, innerSL_apply_apply, sub_eq_zero,
      inner_testDualFun_eq_integral hφ]
    exact ⟨fun ⟨_, h⟩ ⟨η, hη, hηc⟩ ↦ h η hη hηc (subset_univ _),
      fun h ↦ ⟨fun j ↦ locallyIntegrable_of_memLp_expWeightMeasure hφ (Lp.memLp (G j)),
        fun η hη hηc _ ↦ h ⟨η, hη, hηc⟩⟩⟩
  rw [hker]
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun η ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
    (curlPairCLM μ hφ η j k).isClosed_ker

/-- `G ∈ weakDelBarClosedSubspace μ hφ` iff `IsWeakDelBarClosedOn μ univ g` for `G =ᵐ[μ] g`. -/
theorem mem_weakDelBarClosedSubspace_iff {μ : Measure (ι → ℂ)} {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ)
    {G : PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure μ φ))} {g : ι → (ι → ℂ) → ℂ}
    (hg : ∀ j, (G j : (ι → ℂ) → ℂ) =ᵐ[μ] g j) :
    G ∈ weakDelBarClosedSubspace μ hφ ↔ IsWeakDelBarClosedOn μ univ g := by
  have hres : ∀ j, (G j : (ι → ℂ) → ℂ) =ᵐ[μ.restrict univ] g j := fun j ↦ by
    rw [Measure.restrict_univ]; exact hg j
  exact ⟨fun h ↦ h.congr_ae isOpen_univ hres, fun h ↦ h.congr_ae isOpen_univ fun j ↦ (hres j).symm⟩

/-- Smooth compact test-integral characterization of `G ∈ weakDelBarClosedSubspace μ hφ`. -/
theorem mem_weakDelBarClosedSubspace_iff_integral {μ : Measure (ι → ℂ)}
    [IsFiniteMeasureOnCompacts μ] {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ)
    {G : PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure μ φ))} {g : ι → (ι → ℂ) → ℂ}
    (hg : ∀ j, (G j : (ι → ℂ) → ℂ) =ᵐ[μ] g j) :
    G ∈ weakDelBarClosedSubspace μ hφ ↔
      ∀ η : (ι → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → ∀ j k : ι,
        ∫ z, g k z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ =
          ∫ z, g j z * conjWirtingerDeriv η z (Pi.single k 1) ∂μ := by
  rw [mem_weakDelBarClosedSubspace_iff hφ hg, isWeakDelBarClosedOn_iff]
  exact ⟨fun ⟨_, h⟩ η hη hηc ↦ h η hη hηc (subset_univ _),
    fun h ↦ ⟨fun j ↦ locallyIntegrableOn_univ.2 <|
      (locallyIntegrable_of_memLp_expWeightMeasure hφ (Lp.memLp (G j))).congr (hg j),
      fun η hη hηc _ ↦ h η hη hηc⟩⟩

/-- The `∂̄`-gradient of any compactly supported `C²` function lies in `weakDelBarClosedSubspace μ
hφ`. -/
theorem conjWirtingerDeriv_mem_weakDelBarClosedSubspace {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ) {w : (ι → ℂ) → ℂ} (hw : ContDiff ℝ 2 w)
    (hwc : HasCompactSupport w) :
    WithLp.toLp 2 (fun j ↦ (memLp_conjWirtingerDeriv_expWeightMeasure (μ := μ) hφ
      (hw.of_le (by norm_num)) hwc (Pi.single j 1)).toLp _) ∈ weakDelBarClosedSubspace μ hφ := by
  have hae (j : ι) :
      ((memLp_conjWirtingerDeriv_expWeightMeasure (μ := μ) hφ (hw.of_le (by norm_num)) hwc
        (Pi.single j 1)).toLp _ : (ι → ℂ) → ℂ) =ᵐ[μ]
        fun z ↦ conjWirtingerDeriv w z (Pi.single j 1) :=
    (ae_expWeightMeasure_iff hφ.measurable).1 (MemLp.coeFn_toLp _)
  exact (mem_weakDelBarClosedSubspace_iff hφ hae).2
    (hasWeakDelBarOn_of_contDiffOn (μ := μ) isOpen_univ
      (hw.of_le (by norm_num)).contDiffOn).isWeakDelBarClosedOn

end FiniteCoordHelpers

/-- Non-vacuity witness: `weakDelBarClosedSubspace volume hφ` is nontrivial on `Fin 2 → ℂ`. -/
theorem exists_mem_weakDelBarClosedSubspace_ne_zero_fin_two {φ : (Fin 2 → ℂ) → ℝ}
    (hφ : Continuous φ) :
    ∃ G : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (expWeightMeasure volume φ)),
      G ≠ 0 ∧ G ∈ weakDelBarClosedSubspace volume hφ := by
  obtain ⟨χ, hχ_sm, -, hχ_one, hχ_cpt, -⟩ :=
    (isCompact_singleton (x := (0 : Fin 2 → ℂ))).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_univ (subset_univ _)
  let w : (Fin 2 → ℂ) → ℂ := fun z ↦ (χ z : ℂ) * conj (z 0)
  have hw2 : ContDiff ℝ 2 w :=
    ((ofRealCLM.contDiff.comp hχ_sm).mul
      (conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℂ) 0))).of_le (by simp)
  have hwc : HasCompactSupport w := (hχ_cpt.comp_left ofReal_zero).mul_right
  let hmem (j : Fin 2) := memLp_conjWirtingerDeriv_expWeightMeasure (μ := volume) hφ
    (hw2.of_le (by norm_num)) hwc (Pi.single j 1)
  let G : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (expWeightMeasure volume φ)) :=
    WithLp.toLp 2 fun j ↦ (hmem j).toLp _
  refine ⟨G, fun hG0 ↦ ?_, conjWirtingerDeriv_mem_weakDelBarClosedSubspace hφ hw2 hwc⟩
  have h1 : (G 0 : (Fin 2 → ℂ) → ℂ) =ᵐ[volume] fun z ↦ conjWirtingerDeriv w z (Pi.single 0 1) :=
    (ae_expWeightMeasure_iff hφ.measurable).1 (hmem 0).coeFn_toLp
  have h2 : (G 0 : (Fin 2 → ℂ) → ℂ) =ᵐ[volume] (0 : (Fin 2 → ℂ) → ℂ) := by
    rw [show G 0 = 0 by simpa using congr_arg (fun x ↦ x 0) hG0]
    exact (ae_expWeightMeasure_iff hφ.measurable).1 (Lp.coeFn_zero _ _ _)
  have h0_pt : conjWirtingerDeriv w 0 (Pi.single 0 1) = 0 :=
    congr_fun ((Continuous.ae_eq_iff_eq volume
      (continuous_conjWirtingerDeriv_of_contDiff (hw2.of_le (by norm_num)) _)
      continuous_const).1 (EventuallyEq.trans h1.symm h2)) 0
  have hev : w =ᶠ[𝓝 0] fun z ↦ conj (z 0) :=
    (hχ_one 0 (mem_singleton 0)).mono fun z hz ↦ by simp [w, hz]
  let L : (Fin 2 → ℂ) →L[ℝ] ℂ :=
    conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))
  rw [hev.conjWirtingerDeriv_eq, show (fun z : Fin 2 → ℂ ↦ conj (z 0)) = L from rfl,
    conjWirtingerDeriv_apply, L.fderiv] at h0_pt
  simp [L] at h0_pt

/-- Non-tautology witness: element outside `weakDelBarClosedSubspace volume hφ` on `Fin 2 → ℂ`. -/
theorem exists_notMem_weakDelBarClosedSubspace_fin_two {φ : (Fin 2 → ℂ) → ℝ} (hφ : Continuous φ) :
    ∃ G : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (expWeightMeasure volume φ)),
      G ∉ weakDelBarClosedSubspace volume hφ := by
  obtain ⟨f₀, hf₀_sm, _, hf₀_not⟩ := exists_not_isWeakDelBarClosedOn_fin_two
  by_contra h_all
  push Not at h_all
  refine hf₀_not ⟨fun j ↦ (hf₀_sm j).continuous.continuousOn.locallyIntegrableOn MeasurableSet.univ,
    fun ψ hψ hψc _ j k ↦ ?_⟩
  obtain ⟨χ, hχ_sm, -, hχ_one, hχ_cpt, -⟩ :=
    hψc.isCompact.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  let g : Fin 2 → (Fin 2 → ℂ) → ℂ := fun i z ↦ (χ z : ℂ) * f₀ i z
  have hmem : ∀ i, MemLp (g i) 2 (expWeightMeasure volume φ) := fun i ↦
    memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ
      ((ofRealCLM.contDiff.comp hχ_sm).continuous.mul (hf₀_sm i).continuous)
      ((hχ_cpt.comp_left ofReal_zero).mul_right)
  let G : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (expWeightMeasure volume φ)) :=
    WithLp.toLp 2 fun i ↦ (hmem i).toLp (g i)
  have hae (i : Fin 2) : (G i : (Fin 2 → ℂ) → ℂ) =ᵐ[volume] g i :=
    (ae_expWeightMeasure_iff hφ.measurable).1 (hmem i).coeFn_toLp
  have heq := (mem_weakDelBarClosedSubspace_iff_integral hφ hae).1 (h_all G) ψ hψ hψc j k
  have hside (a b : Fin 2) :
      ∫ z, g a z * conjWirtingerDeriv ψ z (Pi.single b 1) =
        ∫ z, f₀ a z * conjWirtingerDeriv ψ z (Pi.single b 1) :=
    integral_congr_ae (.of_forall fun z ↦ by
      by_cases hz : z ∈ tsupport ψ
      · simp [g, (hχ_one z hz).self_of_nhds]
      · dsimp only
        rw [(notMem_tsupport_iff_eventuallyEq.1 hz).conjWirtingerDeriv_eq,
          conjWirtingerDeriv_apply]
        simp)
  rwa [hside k j, hside j k] at heq

end Complex
