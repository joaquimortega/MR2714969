/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.LogModulus.Current
public import ZeroSetsBidisk.LogModulus.Separation

/-!
# The slices of `i∂∂̄ log |h|` (Lelong–Poincaré)

If `κ₁, κ₂` are the slices of a closed positive current `Θ` with `i∂∂̄ log |h| = Θ`, then
`κ₁ z₂ = (π/2) ∑_a ord_a(h(·, z₂)) δ_a` for almost every `z₂ ∈ D`, and symmetrically
(`ZB.ae_slice_eq`).  In particular the function (1) of the paper is `(π/2) n_V` almost everywhere
(`ZB.sliceMass_ae_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace ProbabilityTheory Laplacian
  InnerProductSpace
open scoped ENNReal Topology ComplexConjugate Distributions Real

namespace ZB

/-! ## The measure of zeros of a function of one variable -/

/-- The measure `(π/2) ∑_{a ∈ D} ord_a(g) δ_a`. -/
def zeroMeasure (g : ℂ → ℂ) : Measure ℂ :=
  Measure.sum fun a : disc ↦
    (ENNReal.ofReal (π / 2) * (analyticOrderAt g a : ℝ≥0∞)) • Measure.dirac (a : ℂ)

theorem lintegral_zeroMeasure (g : ℂ → ℂ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂(zeroMeasure g) =
      ENNReal.ofReal (π / 2) * ∑' a : disc, (analyticOrderAt g a : ℝ≥0∞) * f a := by
  rw [zeroMeasure, lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_assoc]

theorem zeroMeasure_apply (g : ℂ → ℂ) {S : Set ℂ} (hS : MeasurableSet S) (hSd : S ⊆ disc) :
    zeroMeasure g S = ENNReal.ofReal (π / 2) * zeroCount g S := by
  rw [← lintegral_indicator_one hS, lintegral_zeroMeasure, zeroCount]
  congr 1
  rw [tsum_subtype disc (fun a ↦ (analyticOrderAt g a : ℝ≥0∞) * S.indicator 1 a),
    tsum_subtype S (fun a ↦ (analyticOrderAt g a : ℝ≥0∞))]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ S
  · simp [ha, hSd ha]
  · by_cases had : a ∈ disc <;> simp [ha, had]

theorem isDiscMeasure_zeroMeasure {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g disc)
    (hne : ∀ z ∈ disc, analyticOrderAt g z ≠ ⊤) : IsDiscMeasure (zeroMeasure g) where
  measure_compl := by
    rw [← lintegral_indicator_one isOpen_disc.measurableSet.compl, lintegral_zeroMeasure]
    simp
  lt_top K hK hKc := by
    rw [← lintegral_indicator_one hKc.measurableSet, lintegral_zeroMeasure]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hfin := (finite_support_order_mul isOpen_disc hg hne hKc hK).preimage
      (Subtype.val_injective.injOn (s := (Subtype.val : disc → ℂ) ⁻¹' _))
    rw [tsum_eq_sum (s := hfin.toFinset) fun a ha ↦ ?_]
    · refine ENNReal.sum_lt_top.2 fun a _ ↦ ENNReal.mul_lt_top ?_ ?_
      · exact ENat.toENNReal_lt_top.2 (lt_top_iff_ne_top.2 (hne a a.property))
      · by_cases haK : (a : ℂ) ∈ K <;> simp [haK]
    · by_cases haK : (a : ℂ) ∈ K
      · have h0 : analyticOrderNatAt g a = 0 := by
          by_contra h
          exact ha (by simpa using ⟨haK, h⟩)
        have h1 : analyticOrderAt g a = 0 := by
          rw [← Nat.cast_analyticOrderNatAt (hne a a.property), h0]; rfl
        simp [h1]
      · simp [haK]

/-- `∫ χ d((π/2) ∑ ord_a(g) δ_a) = ¼ ∫ log |g| Δχ`. -/
theorem integral_zeroMeasure {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g disc)
    (hne : ∀ z ∈ disc, analyticOrderAt g z ≠ ⊤) {χ : ℂ → ℝ} (hχ : IsDiscTest χ) :
    ∫ z, χ z ∂(zeroMeasure g) = ∫ z, Real.log ‖g z‖ * (Δ χ z / 4) := by
  have h1 := integral_log_norm_mul_laplacian_eq isOpen_disc hg hne hχ.contDiff
    hχ.hasCompactSupport hχ.tsupport_subset
  simp_rw [← mul_div_assoc]
  rw [integral_div, h1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hχ.nonneg)
    hχ.contDiff.continuous.aestronglyMeasurable, lintegral_zeroMeasure]
  obtain ⟨S, hS⟩ : ∃ S : Finset ℂ, (S : Set ℂ) =
      {a ∈ tsupport χ | analyticOrderNatAt g a ≠ 0} :=
    ⟨(finite_support_order_mul isOpen_disc hg hne hχ.hasCompactSupport.isCompact
      hχ.tsupport_subset).toFinset, by simp⟩
  have hSd : ∀ a ∈ S, a ∈ disc := fun a ha ↦
    hχ.tsupport_subset ((hS ▸ Finset.mem_coe.2 ha : a ∈ {a ∈ tsupport χ | _}).1)
  have hout : ∀ a ∉ S, (analyticOrderNatAt g a : ℝ) * χ a = 0 := fun a ha ↦ by
    by_contra h
    refine ha (Finset.mem_coe.1 (hS ▸ ⟨subset_tsupport _ (right_ne_zero_of_mul h), ?_⟩))
    exact_mod_cast left_ne_zero_of_mul h
  have hcast : ∀ a ∈ disc, (analyticOrderAt g a : ℝ≥0∞) * ENNReal.ofReal (χ a) =
      ENNReal.ofReal ((analyticOrderNatAt g a : ℝ) * χ a) := fun a ha ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ← Nat.cast_analyticOrderNatAt (hne a ha), ENat.toENNReal_coe]
  have h2 : ∑' a : disc, (analyticOrderAt g a : ℝ≥0∞) * ENNReal.ofReal (χ a) =
      ENNReal.ofReal (∑ a ∈ S, (analyticOrderNatAt g a : ℝ) * χ a) := by
    rw [tsum_subtype disc (fun a ↦ (analyticOrderAt g a : ℝ≥0∞) * ENNReal.ofReal (χ a)),
      tsum_eq_sum (s := S), ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun a ha ↦ by
        rw [indicator_of_mem (hSd a ha), hcast a (hSd a ha)]
    · exact fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (hχ.nonneg a)
    · intro a ha
      by_cases had : a ∈ disc
      · rw [indicator_of_mem had, hcast a had, hout a ha, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem had]
  rw [h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (hχ.nonneg a)),
    finsum_eq_sum_of_support_subset _ fun a ha ↦ by_contra fun h ↦ ha (hout a h)]
  ring

/-! ## The slices in the first variable -/

/-- The tensor product `χ(z₁) ψ(z₂)` of two real test functions of the disc. -/
def tensorTest {χ ψ : ℂ → ℝ} (hχ : IsDiscTest χ) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ disc) : 𝓓(bidisc, ℂ) :=
  prodTest
    ⟨fun z ↦ χ z, Complex.ofRealCLM.contDiff.comp hχ.contDiff,
      hχ.hasCompactSupport.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero χ).trans hχ.tsupport_subset⟩
    ⟨fun z ↦ ψ z, Complex.ofRealCLM.contDiff.comp hψ, hψc.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero ψ).trans hψs⟩

theorem levi_zero_tensorTest {χ ψ : ℂ → ℝ} (hχ : IsDiscTest χ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ disc) (s w : ℂ) :
    levi 0 (tensorTest hχ hψ hψc hψs) (s, w) = ((Δ χ s / 4 * ψ w : ℝ) : ℂ) := by
  have h1 := levi_eq_laplacian_line (contDiff_two (tensorTest hχ hψ hψc hψs)) 0 w s
  simp only [zero_mul, add_zero] at h1
  rw [h1]
  let l : ℝ →L[ℝ] ℂ := (ψ w) • Complex.ofRealCLM
  have h2 : (fun s ↦ tensorTest hχ hψ hψc hψs (s, w)) = l ∘ χ := by
    ext s
    change (χ s : ℂ) * (ψ w : ℂ) = l (χ s)
    simp [l, mul_comm]
  have hχ2 : ContDiff ℝ 2 χ := hχ.contDiff.of_le (by simp)
  rw [h2, hχ2.contDiffAt.laplacian_CLM_comp_left]
  simp [l]
  ring

/-- The two sides of the slice identity are locally integrable: the logarithmic side. -/
theorem locallyIntegrableOn_slice_log {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) {χ : ℂ → ℝ} (hχ : IsDiscTest χ) :
    LocallyIntegrableOn (fun w ↦ ∫ s, Real.log ‖h (s, w)‖ * (Δ χ s / 4)) disc := by
  refine (locallyIntegrableOn_iff isOpen_disc.isLocallyClosed).2 fun K hKd hK ↦ ?_
  have hΔs : Function.support (Δ χ) ⊆ tsupport χ := fun z hz ↦ by
    by_contra hz'
    refine hz ?_
    have : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz'
    rw [(laplacian_congr_nhds this).eq_of_nhds]
    simp
  have hT : IsCompact (tsupport χ) := hχ.hasCompactSupport
  have hΔc : Continuous (Δ χ) := (LineDeriv.laplacianCLM ℝ ℂ 𝓓((⊤ : Opens ℂ), ℝ)
    ⟨χ, hχ.contDiff, hχ.hasCompactSupport, subset_univ _⟩).continuous.congr fun z ↦ by simp
  have h1 : IntegrableOn (fun z : ℂ × ℂ ↦ Real.log ‖h z‖ * (Δ χ z.1 / 4)) (tsupport χ ×ˢ K) :=
    ((locallyIntegrableOn_log_norm_bidisc hh h0).integrableOn_compact_subset
      (prod_mono hχ.tsupport_subset hKd) (hT.prod hK)).mul_continuousOn
      (((hΔc.comp continuous_fst).div_const 4).continuousOn) (hT.prod hK)
  have h2 : IntegrableOn (fun z : ℂ × ℂ ↦ Real.log ‖h z‖ * (Δ χ z.1 / 4)) (univ ×ˢ K) := by
    refine h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod hK.measurableSet) fun z hz ↦ ?_
    have : z.1 ∉ tsupport χ := fun h' ↦ hz.2 ⟨h', hz.1.2⟩
    have h3 : Δ χ z.1 = 0 := by_contra fun h' ↦ this (hΔs h')
    simp [h3]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at h2
  exact h2.integral_prod_right

/-- The two sides of the slice identity are locally integrable: the side of the kernel. -/
theorem locallyIntegrableOn_slice_kernel {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) {χ : ℂ → ℝ}
    (hχ : IsDiscTest χ) : LocallyIntegrableOn (fun w ↦ ∫ s, χ s ∂(κ w)) disc := by
  refine (locallyIntegrableOn_iff isOpen_disc.isLocallyClosed).2 fun K hKd hK ↦ ?_
  have hT : IsCompact (tsupport χ) := hχ.hasCompactSupport
  obtain ⟨C, hC⟩ := hχ.contDiff.continuous.bounded_above_of_compact_support hχ.hasCompactSupport
  have hcont := hχ.contDiff.continuous
  have heq : ∀ w, ∫ s, χ s ∂(κ w) = (∫⁻ s, ENNReal.ofReal (χ s) ∂(κ w)).toReal := fun w ↦
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hχ.nonneg) hcont.aestronglyMeasurable
  have hle : ∀ w, ∫⁻ s, ENNReal.ofReal (χ s) ∂(κ w) ≤
      ENNReal.ofReal C * κ w (K ∪ tsupport χ) := fun w ↦ by
    calc ∫⁻ s, ENNReal.ofReal (χ s) ∂(κ w)
        ≤ ∫⁻ s, (K ∪ tsupport χ).indicator (fun _ ↦ ENNReal.ofReal C) s ∂(κ w) := by
          refine lintegral_mono fun s ↦ ?_
          by_cases hs : s ∈ K ∪ tsupport χ
          · rw [indicator_of_mem hs]
            exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC s))
          · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hs (Or.inr h')]
            simp
      _ = _ := by
          rw [lintegral_indicator (hK.union hT).measurableSet, setLIntegral_const]
  have hmeas : Measurable fun w ↦ ∫⁻ s, ENNReal.ofReal (χ s) ∂(κ w) :=
    hcont.measurable.ennreal_ofReal.lintegral_kernel
  simp_rw [heq]
  refine integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable (ne_of_lt ?_)
  calc ∫⁻ w in K, ∫⁻ s, ENNReal.ofReal (χ s) ∂(κ w)
      ≤ ∫⁻ w in K, ENNReal.ofReal C * κ w (K ∪ tsupport χ) := lintegral_mono fun w ↦ hle w
    _ ≤ ∫⁻ w in K ∪ tsupport χ, ENNReal.ofReal C * κ w (K ∪ tsupport χ) :=
        lintegral_mono_set subset_union_left
    _ = ENNReal.ofReal C * ∫⁻ w in K ∪ tsupport χ, κ w (K ∪ tsupport χ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hκ.lintegral_lt_top _ (union_subset hKd hχ.tsupport_subset) (hK.union hT))

/-- The slice identity against one test function of the first variable. -/
theorem ae_integral_slice_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ)
    (hκφ : ∀ φ : 𝓓(bidisc, ℂ), ∫ z in (bidisc : Set (ℂ × ℂ)),
      (Real.log ‖h z‖ : ℂ) * dz 0 (dzbar 0 φ) z = ∫ w in disc, ∫ s, φ (s, w) ∂(κ w))
    {χ : ℂ → ℝ} (hχ : IsDiscTest χ) :
    ∀ᵐ w ∂(volume.restrict disc),
      ∫ s, χ s ∂(κ w) = ∫ s, Real.log ‖h (s, w)‖ * (Δ χ s / 4) := by
  have hloc := (locallyIntegrableOn_slice_kernel hκ hχ).sub
    (locallyIntegrableOn_slice_log hh h0 hχ)
  have key := isOpen_disc.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [ae_restrict_iff' isOpen_disc.measurableSet]
    filter_upwards [key] with w hw hwd using sub_eq_zero.1 (hw hwd)
  intro ψ hψ hψc hψs
  let Ψ : 𝓓((⟨disc, isOpen_disc⟩ : Opens ℂ), ℝ) := ⟨ψ, hψ, hψc, hψs⟩
  have hi1 : Integrable fun w ↦ ψ w • ∫ s, χ s ∂(κ w) :=
    Ψ.integrable_smul (locallyIntegrableOn_slice_kernel hκ hχ)
  have hi2 : Integrable fun w ↦ ψ w • ∫ s, Real.log ‖h (s, w)‖ * (Δ χ s / 4) :=
    Ψ.integrable_smul (locallyIntegrableOn_slice_log hh h0 hχ)
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub hi1 hi2, sub_eq_zero]
  set φ := tensorTest hχ hψ hψc hψs
  have hR : ∫ w in disc, ∫ s, φ (s, w) ∂(κ w) = ((∫ w, ψ w • ∫ s, χ s ∂(κ w) : ℝ) : ℂ) := by
    have h2 : ∀ w ∉ disc, ψ w • ∫ s, χ s ∂(κ w) = 0 := fun w hw ↦ by
      have h1 : ψ w = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hw (hψs h')
      rw [h1, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2, ← integral_complex_ofReal]
    refine setIntegral_congr_fun isOpen_disc.measurableSet fun w _ ↦ ?_
    have h1 : ψ w • ∫ s, χ s ∂(κ w) = ∫ s, χ s * ψ w ∂(κ w) := by
      rw [integral_mul_const, smul_eq_mul, mul_comm]
    simp only [h1]
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun s ↦ (Complex.ofReal_mul _ _).symm)
  have hlevi : ∀ z, dz 0 (dzbar 0 φ) z = levi 0 φ z := fun z ↦ by simp [levi]
  have hL : ∫ z in (bidisc : Set (ℂ × ℂ)), (Real.log ‖h z‖ : ℂ) * dz 0 (dzbar 0 φ) z =
      ((∫ w, ψ w • ∫ s, Real.log ‖h (s, w)‖ * (Δ χ s / 4) : ℝ) : ℂ) := by
    have hint := integrable_mul_test (locallyIntegrableOn_log_norm_bidisc hh h0) (testLevi 0 φ)
    have h1 := setIntegral_mul_test (fun z ↦ (Real.log ‖h z‖ : ℂ)) (testLevi 0 φ)
    simp only [testLevi_apply] at hint h1
    simp_rw [hlevi]
    rw [h1, integral_eq_integral_line hint 0, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ← integral_const_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [zero_mul, add_zero, φ, levi_zero_tensorTest hχ hψ hψc hψs s w]
    push_cast
    ring
  exact_mod_cast hR.symm.trans ((hκφ φ).symm.trans hL)

/-- The slices of `i∂∂̄ log |h|` in the first variable, for a kernel that disintegrates
`∂₁∂̄₁ log |h|`. -/
theorem ae_slice_eq_zeroMeasure {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ)
    (hκφ : ∀ φ : 𝓓(bidisc, ℂ), ∫ z in (bidisc : Set (ℂ × ℂ)),
      (Real.log ‖h z‖ : ℂ) * dz 0 (dzbar 0 φ) z = ∫ w in disc, ∫ s, φ (s, w) ∂(κ w)) :
    ∀ᵐ w ∂(volume.restrict disc), κ w = zeroMeasure fun s ↦ h (s, w) := by
  obtain ⟨S, hSc, hS, hsep⟩ := exists_countable_separating
  have h1 := (ae_ball_iff hSc).2 fun χ hχ ↦ ae_integral_slice_eq hh h0 hκ hκφ (hS χ hχ)
  filter_upwards [h1, ae_order_fst_ne_top hh h0, ae_restrict_mem isOpen_disc.measurableSet]
    with w hw hne hwd
  refine hsep _ _ ⟨hκ.measure_compl w, hκ.lt_top w⟩
    (isDiscMeasure_zeroMeasure (analyticOnNhd_fst hh hwd) hne) fun χ hχ ↦ ?_
  rw [hw χ hχ, integral_zeroMeasure (analyticOnNhd_fst hh hwd) hne (hS χ hχ)]

/-! ## Exchange of the variables -/

theorem dz_zero_swap (φ : ℂ × ℂ → ℂ) :
    dz 0 (fun y ↦ φ y.swap) = fun z ↦ dz 1 φ z.swap :=
  funext fun z ↦ dz_comp_swap φ z 0

theorem dzbar_zero_swap (φ : ℂ × ℂ → ℂ) :
    dzbar 0 (fun y ↦ φ y.swap) = fun z ↦ dzbar 1 φ z.swap :=
  funext fun z ↦ dzbar_comp_swap φ z 0

theorem differentiableOn_swap {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ h z.swap) bidisc :=
  hh.comp (g := h) (f := fun z : ℂ × ℂ ↦ (z.2, z.1)) (by fun_prop) fun _ hz ↦ hz.symm

theorem setIntegral_swap (F : ℂ × ℂ → ℂ) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), F z.swap = ∫ z in (bidisc : Set (ℂ × ℂ)), F z := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℂ))
    (ν := (volume : Measure ℂ))).setIntegral_preimage_emb
    (MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).measurableEmbedding F bidisc
  have h2 : (Prod.swap ⁻¹' (bidisc : Set (ℂ × ℂ)) : Set (ℂ × ℂ)) = bidisc := by
    ext z; exact and_comm
  rwa [h2] at h

/-! ## The slices of the current -/

/-- **Lelong–Poincaré, slice form.** The slices of `i∂∂̄ log |h|`. -/
theorem ae_slice_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) {Θ : ClosedPositiveCurrent}
    (hΘ : IsSolution Θ fun z ↦ Real.log ‖h z‖) {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : IsSlicing Θ κ₁ κ₂) :
    (∀ᵐ w ∂(volume.restrict disc), κ₁ w = zeroMeasure fun s ↦ h (s, w)) ∧
      ∀ᵐ w ∂(volume.restrict disc), κ₂ w = zeroMeasure fun s ↦ h (w, s) := by
  refine ⟨ae_slice_eq_zeroMeasure hh h0 hκ.left fun φ ↦ ?_, ?_⟩
  · rw [← hΘ.coeff_eq 0 0 φ, hκ.coeff_left]
  · obtain ⟨q, hq, hq0⟩ := h0
    refine ae_slice_eq_zeroMeasure (differentiableOn_swap hh)
      ⟨q.swap, hq.symm, by simpa using hq0⟩ hκ.right fun φ ↦ ?_
    have h1 := (hΘ.coeff_eq 1 1 (swapTest φ)).symm.trans (hκ.coeff_right (swapTest φ))
    refine Eq.trans ?_ h1
    rw [← setIntegral_swap]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have h2 : (φ : ℂ × ℂ → ℂ) = fun y ↦ swapTest φ y.swap := rfl
    rw [h2, dzbar_zero_swap, dz_zero_swap (dzbar 1 (swapTest φ))]
    simp

/-- The function (1) of the paper for `i∂∂̄ log |h|` is `(π/2) n_V` almost everywhere. -/
theorem sliceMass_ae_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc)
    (h0 : ∃ z ∈ bidisc, h z ≠ 0) {Θ : ClosedPositiveCurrent}
    (hΘ : IsSolution Θ fun z ↦ Real.log ‖h z‖) {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : IsSlicing Θ κ₁ κ₂)
    (ε : ℝ) : ∀ᵐ z ∂(volume.restrict (bidisc : Set (ℂ × ℂ))),
      sliceMass κ₁ κ₂ ε z = ENNReal.ofReal (π / 2) * crossCount h ε z := by
  obtain ⟨h1, h2⟩ := ae_slice_eq hh h0 hΘ hκ
  have hms : ∀ z, MeasurableSet (pdisc ε z) := fun z ↦ by
    refine isOpen_disc.measurableSet.inter (measurableSet_lt (α := ℝ) ?_ measurable_const)
    fun_prop
  have h3 : (volume : Measure (ℂ × ℂ)).restrict (bidisc : Set (ℂ × ℂ)) =
      (volume.restrict disc).prod (volume.restrict disc) := (Measure.prod_restrict _ _).symm
  rw [h3]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h1,
    Measure.quasiMeasurePreserving_fst.ae h2] with z hz1 hz2
  rw [sliceMass, crossCount, hz1, hz2, zeroMeasure_apply _ (hms _) fun _ h' ↦ h'.1,
    zeroMeasure_apply _ (hms _) fun _ h' ↦ h'.1, mul_add, add_comm]

end ZB
