/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Positive functionals on test functions are measures

Let `Ω` be an open subset of a finite-dimensional real vector space `E`.

* `ZB.exists_testFunction_coe_eq`: a function smooth on `Ω` that vanishes off a compact subset of
  `Ω` is a test function.
* `ZB.exists_measure_of_nonneg`: a positive linear functional on `𝓓(Ω, ℂ)` (no continuity is
  assumed) is the integral against a measure that is locally finite on `Ω`.
* `ZB.measure_eq_of_forall_testFunction`: such a measure is determined by the integrals of the test
  functions.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Function
open scoped Topology ContDiff Distributions CompactlySupported ComplexOrder

namespace ZB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- A function that is smooth on `Ω` and vanishes off a compact `K ⊆ Ω` is a test function. -/
theorem exists_testFunction_coe_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (h0 : ∀ z ∉ K, f z = 0) : ∃ φ : 𝓓(Ω, F), ⇑φ = f := by
  have hts : tsupport f ⊆ K :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz (h0 z h)) hK.isClosed
  refine ⟨⟨f, ?_, hK.of_isClosed_subset (isClosed_tsupport f) hts, hts.trans hKΩ⟩, rfl⟩
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : z ∈ Ω
  · exact hf.contDiffAt (Ω.isOpen.mem_nhds hz)
  · have : f =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hKΩ (hts h))
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- Real test functions as complex ones. -/
def ofRealTest (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM φ

@[simp]
theorem ofRealTest_apply (φ : 𝓓(Ω, ℝ)) (z : E) : ofRealTest φ z = φ z := by
  simp [ofRealTest]

variable [FiniteDimensional ℝ E]

/-- Smooth cutoffs: a test function with values in `[0, 1]`, equal to `1` on `K`. -/
theorem exists_testFunction_eq_one {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : 𝓓(Ω, ℝ), (∀ z, 0 ≤ χ z) ∧ (∀ z, χ z ≤ 1) ∧ ∀ z ∈ K, χ z = 1 := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK Ω.isOpen hKΩ
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    (modelWithCornersSelf ℝ E) (n := (⊤ : ℕ∞)) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKL)
  obtain ⟨χ, hχ⟩ := exists_testFunction_coe_eq (Ω := Ω) (f := f) hf1.contDiff.contDiffOn hL hLΩ
    fun z hz ↦ (hf.1 z).1 fun h ↦ hz (interior_subset h)
  rw [← hχ] at hf0 hf
  exact ⟨χ, fun z ↦ (hf0 ⟨z, rfl⟩).1, fun z ↦ (hf0 ⟨z, rfl⟩).2, fun z hz ↦ (hf.2 z).1 hz⟩

/-- Smooth cutoffs with prescribed support: `χ = 1` on the compact set `K` and `χ = 0` off the open
set `U ⊇ K`. -/
theorem exists_testFunction_eq_one_eq_zero {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUΩ : U ⊆ Ω) : ∃ χ : 𝓓(Ω, ℝ),
      (∀ z, 0 ≤ χ z) ∧ (∀ z, χ z ≤ 1) ∧ (∀ z ∈ K, χ z = 1) ∧ ∀ z ∉ U, χ z = 0 := by
  obtain ⟨χ', hχ0, hχ1, hχK⟩ := exists_testFunction_eq_one (Ω := ⟨U, hU⟩) hK hKU
  obtain ⟨χ, hχ⟩ := exists_testFunction_coe_eq (Ω := Ω) (f := χ') χ'.contDiff.contDiffOn
    χ'.hasCompactSupport (χ'.tsupport_subset.trans hUΩ) fun z hz ↦
      image_eq_zero_of_notMem_tsupport hz
  exact ⟨χ, by rwa [hχ], by rwa [hχ], by rwa [hχ], fun z hz ↦ hχ ▸ χ'.zero_on_compl hz⟩

/-- Test functions are integrable with respect to measures that are locally finite on `Ω`. -/
theorem integrable_testFunction [MeasurableSpace E] [BorelSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} (hμ : ∀ K ⊆ (Ω : Set E), IsCompact K → μ K < ⊤) (φ : 𝓓(Ω, F)) :
    Integrable φ μ := by
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1 ?_
  exact IntegrableOn.of_bound (hμ _ φ.tsupport_subset φ.hasCompactSupport)
    φ.continuous.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

section Riesz

variable (L : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) (hL : ∀ φ : 𝓓(Ω, ℂ), (∀ z, 0 ≤ φ z) → 0 ≤ L φ)

include hL in
/-- A positive functional is real on real test functions. -/
theorem im_apply_ofRealTest (φ : 𝓓(Ω, ℝ)) : (L (ofRealTest φ)).im = 0 := by
  obtain ⟨χ, hχ0, -, hχ1⟩ := exists_testFunction_eq_one φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 : 0 ≤ L (ofRealTest (φ + M • χ)) := hL _ fun z ↦ by
    simp only [ofRealTest_apply, Complex.zero_le_real, add_apply, smul_apply, smul_eq_mul]
    by_cases hz : z ∈ tsupport φ
    · rw [hχ1 z hz]
      linarith [neg_abs_le (φ z), hM z, Real.norm_eq_abs (φ z)]
    · rw [image_eq_zero_of_notMem_tsupport hz]
      have := mul_nonneg hM0 (hχ0 z)
      linarith
  have h2 : 0 ≤ L (ofRealTest (M • χ)) := hL _ fun z ↦ by
    rw [ofRealTest_apply, Complex.zero_le_real]
    exact mul_nonneg hM0 (hχ0 z)
  have h3 : ofRealTest φ = ofRealTest (φ + M • χ) - ofRealTest (M • χ) := by
    ext z; simp
  rw [h3, map_sub, Complex.sub_im, ← (Complex.le_def.1 h1).2, ← (Complex.le_def.1 h2).2]
  simp

include hL in
/-- The extension of a positive functional to compactly supported continuous functions. -/
theorem exists_positive_extension :
    ∃ Λ : C_c(Ω, ℝ) →ₗ[ℝ] ℝ, (∀ f : C_c(Ω, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ Λ f) ∧
      ∀ φ : 𝓓(Ω, ℝ), Λ φ.toCompactlySupportedContinuousMap = (L (ofRealTest φ)).re := by
  let R : 𝓓(Ω, ℝ) →ₗ[ℝ] C_c(Ω, ℝ) :=
    { toFun := fun φ ↦ φ.toCompactlySupportedContinuousMap
      map_add' := fun φ ψ ↦ by ext; simp
      map_smul' := fun c φ ↦ by ext; simp }
  have hR : Injective R := fun φ ψ h ↦ by
    ext z
    by_cases hz : z ∈ Ω
    · simpa [R] using DFunLike.congr_fun h ⟨z, hz⟩
    · rw [φ.zero_on_compl hz, ψ.zero_on_compl hz]
  let ℓ : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ (L (ofRealTest φ)).re
      map_add' := fun φ ψ ↦ by
        rw [show ofRealTest (φ + ψ) = ofRealTest φ + ofRealTest ψ by ext; simp]; simp
      map_smul' := fun c φ ↦ by
        rw [show ofRealTest (c • φ) = (c : ℂ) • ofRealTest φ by ext; simp]; simp }
  let e := LinearEquiv.ofInjective R hR
  have he : ∀ φ z, (e φ : C_c(Ω, ℝ)) z = φ z := fun φ z ↦ by
    rw [LinearEquiv.ofInjective_apply]
    simp [R]
  let f : C_c(Ω, ℝ) →ₗ.[ℝ] ℝ := ⟨LinearMap.range R, ℓ ∘ₗ e.symm.toLinearMap⟩
  have hf : ∀ φ, f (e φ) = ℓ φ := fun φ ↦ by
    change ℓ (e.symm (e φ)) = ℓ φ
    rw [e.symm_apply_apply]
  let s : PointedCone ℝ C_c(Ω, ℝ) :=
    { carrier := {f | ∀ x, 0 ≤ f x}
      add_mem' := fun {f g} hf hg x ↦ add_nonneg (hf x) (hg x)
      zero_mem' := fun _ ↦ le_rfl
      smul_mem' := fun c f hf x ↦ mul_nonneg c.property (hf x) }
  have main := riesz_extension s f ?_ ?_
  · obtain ⟨Λ, hΛ, hΛ0⟩ := main
    exact ⟨Λ, fun f hf ↦ hΛ0 f hf, fun φ ↦ (hΛ (e φ)).trans (hf φ)⟩
  · rintro x hx
    obtain ⟨φ, rfl⟩ := e.surjective x
    rw [hf]
    refine (Complex.le_def.1 (hL (ofRealTest φ) fun z ↦ ?_)).1
    rw [ofRealTest_apply, Complex.zero_le_real]
    by_cases hz : z ∈ Ω
    · exact (he φ ⟨z, hz⟩) ▸ hx ⟨z, hz⟩
    · rw [φ.zero_on_compl hz, Pi.zero_apply]
  · intro y
    obtain ⟨χ, hχ0, -, hχ1⟩ := exists_testFunction_eq_one (Ω := Ω)
      (y.hasCompactSupport.isCompact.image continuous_subtypeVal)
      (by rintro _ ⟨z, -, rfl⟩; exact z.property)
    obtain ⟨M', hM'⟩ := y.continuous.bounded_above_of_compact_support y.hasCompactSupport
    obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ x, ‖y x‖ ≤ M :=
      ⟨max M' 0, le_max_right _ _, fun x ↦ (hM' x).trans (le_max_left _ _)⟩
    refine ⟨e (M • χ), fun z ↦ ?_⟩
    rw [CompactlySupportedContinuousMap.add_apply, he, smul_apply, smul_eq_mul]
    by_cases hz : z ∈ tsupport y
    · rw [hχ1 z ⟨z, hz, rfl⟩]
      linarith [neg_abs_le (y z), hM z, Real.norm_eq_abs (y z)]
    · rw [image_eq_zero_of_notMem_tsupport hz]
      have := mul_nonneg hM0 (hχ0 z)
      linarith

variable [MeasurableSpace E] [BorelSpace E]

include hL in
/-- **Positive functionals are measures.** -/
theorem exists_measure_of_nonneg : ∃ μ : Measure E, μ (Ω : Set E)ᶜ = 0 ∧
    (∀ K ⊆ (Ω : Set E), IsCompact K → μ K < ⊤) ∧ ∀ φ : 𝓓(Ω, ℂ), L φ = ∫ z, φ z ∂μ := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_positive_extension L hL
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let Λ' : C_c(Ω, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ fun f hf ↦ hΛ0 f fun x ↦ hf x
  have he : MeasurableEmbedding ((↑) : Ω → E) :=
    MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  let μ := (RealRMK.rieszMeasure Λ').map ((↑) : Ω → E)
  have hμ : ∀ K ⊆ (Ω : Set E), IsCompact K → μ K < ⊤ := fun K hKΩ hK ↦ by
    rw [he.map_apply]
    exact (Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      hK (by simpa using hKΩ)).measure_lt_top
  have hreal : ∀ φ : 𝓓(Ω, ℝ), L (ofRealTest φ) = ((∫ z, φ z ∂μ : ℝ) : ℂ) := fun φ ↦ by
    rw [he.integral_map]
    refine Complex.ext ?_ (im_apply_ofRealTest L hL φ)
    rw [Complex.ofReal_re, ← hΛ]
    have h := RealRMK.integral_rieszMeasure Λ' φ.toCompactlySupportedContinuousMap
    simp only [TestFunction.toCompactlySupportedContinuousMap_apply] at h
    exact h.symm
  refine ⟨μ, ?_, hμ, fun φ ↦ ?_⟩
  · rw [he.map_apply, show ((↑) : Ω → E) ⁻¹' (Ω : Set E)ᶜ = ∅ by ext; simp, measure_empty]
  · let φ₁ : 𝓓(Ω, ℝ) := (φ : 𝓓(Ω, ℂ)).postcompCLM Complex.reCLM
    let φ₂ : 𝓓(Ω, ℝ) := (φ : 𝓓(Ω, ℂ)).postcompCLM Complex.imCLM
    have h : φ = ofRealTest φ₁ + Complex.I • ofRealTest φ₂ := by
      ext z
      simp [φ₁, φ₂, mul_comm Complex.I, Complex.re_add_im]
    have hi := fun ψ : 𝓓(Ω, ℝ) ↦ (integrable_testFunction hμ (ofRealTest ψ))
    conv_lhs => rw [h]
    conv_rhs => rw [h]
    simp only [add_apply, smul_apply]
    rw [integral_add (hi _) (g := fun z ↦ Complex.I • ofRealTest φ₂ z) ((hi _).smul Complex.I),
      integral_smul, map_add, map_smul, hreal, hreal]
    simp [integral_complex_ofReal]

end Riesz

variable [MeasurableSpace E] [BorelSpace E]

/-- Comparison of the masses of a compact set, for measures ordered on test functions. -/
theorem measure_le_of_forall_testFunction {μ ν : Measure E}
    (hμ : ∀ K ⊆ (Ω : Set E), IsCompact K → μ K < ⊤) (hν : ∀ K ⊆ (Ω : Set E), IsCompact K → ν K < ⊤)
    (h : ∀ φ : 𝓓(Ω, ℝ), (∀ z, 0 ≤ φ z) → ∫ z, φ z ∂μ ≤ ∫ z, φ z ∂ν) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : μ K ≤ ν K := by
  obtain ⟨R, hR, hRΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  have hlim := tendsto_measure_cthickening (μ := ν) (s := K)
    ⟨R, hR, (hν _ hRΩ hK.cthickening).ne⟩
  rw [hK.isClosed.closure_eq] at hlim
  refine ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hrΩ : cthickening r K ⊆ Ω := (cthickening_mono hr.2.le K).trans hRΩ
  let U : Opens E := ⟨thickening r K, isOpen_thickening⟩
  obtain ⟨χ', hχ0, hχ1, hχK⟩ :=
    exists_testFunction_eq_one (Ω := U) hK (self_subset_thickening hr.1 K)
  obtain ⟨χ, hχ⟩ := exists_testFunction_coe_eq (Ω := Ω) (f := χ') χ'.contDiff.contDiffOn
    hK.cthickening hrΩ fun z hz ↦ χ'.zero_on_compl
      fun h ↦ hz (thickening_subset_cthickening r K h)
  rw [← hχ] at hχ0 hχ1 hχK
  have hsupp : ∀ z ∉ cthickening r K, χ z = 0 := fun z hz ↦ by
    rw [hχ]
    exact χ'.zero_on_compl fun h ↦ hz (thickening_subset_cthickening r K h)
  have h1 : μ.real K ≤ ∫ z, χ z ∂μ := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const (hμ K hKΩ hK).ne)) (integrable_testFunction hμ χ) fun z ↦ ?_
    by_cases hz : z ∈ K
    · simp [hz, hχK z hz]
    · simpa [hz] using hχ0 z
  have h2 : ∫ z, χ z ∂ν ≤ ν.real (cthickening r K) := by
    rw [← integral_indicator_one isClosed_cthickening.measurableSet]
    refine integral_mono (integrable_testFunction hν χ)
      ((integrable_indicator_iff isClosed_cthickening.measurableSet).2
      (integrableOn_const (hν _ hrΩ hK.cthickening).ne)) fun z ↦ ?_
    by_cases hz : z ∈ cthickening r K
    · simpa [hz] using hχ1 z
    · simp [hz, hsupp z hz]
  exact (ENNReal.toReal_le_toReal (hμ K hKΩ hK).ne (hν _ hrΩ hK.cthickening).ne).1
    (h1.trans ((h χ hχ0).trans h2))

/-- A measure that is locally finite on `Ω` is determined by the integrals of the test
functions. -/
theorem measure_eq_of_forall_testFunction {μ ν : Measure E} (hμ : μ (Ω : Set E)ᶜ = 0)
    (hν : ν (Ω : Set E)ᶜ = 0) (hμ' : ∀ K ⊆ (Ω : Set E), IsCompact K → μ K < ⊤)
    (hν' : ∀ K ⊆ (Ω : Set E), IsCompact K → ν K < ⊤)
    (h : ∀ φ : 𝓓(Ω, ℝ), (∀ z, 0 ≤ φ z) → ∫ z, φ z ∂μ = ∫ z, φ z ∂ν) : μ = ν := by
  have hK : ∀ K, IsCompact K → K ⊆ Ω → μ K = ν K := fun K hK hKΩ ↦
    (measure_le_of_forall_testFunction hμ' hν' (fun φ hφ ↦ (h φ hφ).le) hK hKΩ).antisymm
      (measure_le_of_forall_testFunction hν' hμ' (fun φ hφ ↦ (h φ hφ).ge) hK hKΩ)
  obtain ⟨L, hL, hLΩ⟩ : IsSigmaCompact (Ω : Set E) := by
    have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstanceAs (SigmaCompactSpace Ω))
  have hr : ∀ n, μ.restrict (L n) = ν.restrict (L n) := fun n ↦ by
    have hn : L n ⊆ Ω := hLΩ ▸ subset_iUnion L n
    have : IsFiniteMeasure (μ.restrict (L n)) := ⟨by simpa using hμ' _ hn (hL n)⟩
    refine ext_of_generate_finite {s : Set E | IsClosed s} ?_ isPiSystem_isClosed (fun F hF ↦ ?_)
      (by simpa using hK _ (hL n) hn)
    · rw [← borel_eq_generateFrom_isClosed]
      exact BorelSpace.measurable_eq
    rw [Measure.restrict_apply hF.measurableSet, Measure.restrict_apply hF.measurableSet]
    exact hK _ ((hL n).inter_left hF) (inter_subset_right.trans hn)
  have := Measure.restrict_iUnion_congr.2 hr
  rwa [hLΩ, Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂μ, z ∈ (Ω : Set E) from hμ),
    Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂ν, z ∈ (Ω : Set E) from hν)] at this

end ZB
