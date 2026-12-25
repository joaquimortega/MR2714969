/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Necessity.Cutoff
public import ZeroSetsBidisk.Operators

/-!
# Theorem 2.1, necessity (§2.2)

If `i∂∂̄u = Θ` then the `Lᵖ` norm of the function (1) of the paper is at most a constant times the
`Lᵖ` norm of `u` (`ZB.necessity`). Testing the equation with `χ_{z₁}(ζ₁) ψ(ζ₂)`, where `χ_{z₁}` is
a Möbius invariant cutoff and `ψ` is arbitrary, gives for almost every `z₂`

`θ₁₁(D_{z₁}(ε), z₂) ≤ C (1 - |z₁|²)⁻² ∫_{D_{z₁}(r)} |u(ζ, z₂)| dm(ζ)`,

and these averages are bounded on `Lᵖ`. This replaces the decomposition (2) of the paper.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Function Filter ProbabilityTheory
open scoped Topology ENNReal NNReal ComplexConjugate Distributions
open TauCeti (wirtingerDeriv conjWirtingerDeriv)

namespace ZB

variable {Θ : ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ} {u : ℂ × ℂ → ℝ}

/-! ### Solutions -/

theorem IsSolution.congr_ae (h : IsSolution Θ u) {v : ℂ × ℂ → ℝ}
    (huv : u =ᵐ[volume.restrict bidisc] v) : IsSolution Θ v where
  locallyIntegrableOn := by
    refine (locallyIntegrableOn_iff bidisc.isOpen.isLocallyClosed).2 fun K hK hKc ↦ ?_
    exact (h.locallyIntegrableOn.integrableOn_compact_subset hK hKc).congr
      (ae_restrict_of_ae_restrict_of_subset hK huv)
  coeff_eq j k φ := by
    rw [h.coeff_eq]
    refine integral_congr_ae ?_
    filter_upwards [huv] with z hz
    rw [hz]

theorem IsSolution.swap (h : IsSolution Θ u) : IsSolution Θ.swap fun z ↦ u z.swap := by
  have hmp : MeasurePreserving Prod.swap (volume : Measure (ℂ × ℂ)) volume :=
    Measure.measurePreserving_swap
  have he : MeasurableEmbedding (Prod.swap : ℂ × ℂ → ℂ × ℂ) :=
    (MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).measurableEmbedding
  refine ⟨?_, fun j k φ ↦ ?_⟩
  · refine (locallyIntegrableOn_iff bidisc.isOpen.isLocallyClosed).2 fun K hK hKc ↦ ?_
    have h1 : IntegrableOn u (Prod.swap ⁻¹' K) := by
      refine h.locallyIntegrableOn.integrableOn_compact_subset
        (fun z hz ↦ swap_mem_bidisc.1 (hK hz)) ?_
      exact (Homeomorph.prodComm ℂ ℂ).isCompact_preimage.2 hKc
    exact (hmp.integrableOn_comp_preimage he).2 h1
  · rw [ClosedPositiveCurrent.swap_coeff, h.coeff_eq]
    have h1 : ∀ z, dz (1 - j) (dzbar (1 - k) (swapTest φ)) z = dz j (dzbar k φ) z.swap := fun z ↦ by
      have h2 : dzbar (1 - k) (swapTest φ) = fun w ↦ dzbar k φ w.swap := funext fun w ↦ by
        refine (dzbar_comp_swap φ w (1 - k)).trans ?_
        rw [sub_sub_cancel]
      rw [h2, dz_comp_swap, sub_sub_cancel]
    simp only [h1]
    have h3 := hmp.setIntegral_preimage_emb he
      (fun z ↦ (u z.swap : ℂ) * dz j (dzbar k φ) z) (bidisc : Set (ℂ × ℂ))
    simp only [Prod.swap_swap] at h3
    refine Eq.trans ?_ h3
    congr 2
    ext z
    exact swap_mem_bidisc.symm

theorem dz_dzbar_prodTest_zero (χ ψ : 𝓓(discOpens, ℂ)) (z : ℂ × ℂ) :
    dz 0 (dzbar 0 (prodTest χ ψ)) z = ddbar χ z.1 * ψ z.2 := by
  have hd : ∀ (f : 𝓓(discOpens, ℂ)) ζ, DifferentiableAt ℝ f ζ := fun f ζ ↦
    f.contDiff.contDiffAt.differentiableAt (by simp)
  have h : dzbar 0 (prodTest χ ψ) = fun w ↦ conjWirtingerDeriv χ w.1 1 * ψ w.2 := funext fun w ↦
    dzbar_zero_fst_mul_snd (hd χ _) (hd ψ _)
  rw [h]
  exact dz_zero_fst_mul_snd
    ((contDiff_conjWirtingerDeriv χ.contDiff).contDiffAt.differentiableAt (by simp)) (hd ψ _)

theorem ddbar_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {ζ : ℂ} (h : ζ ∉ tsupport f) :
    ddbar f ζ = 0 := by
  rw [ddbar_congr (g := fun _ ↦ 0) (notMem_tsupport_iff_eventuallyEq.1 h)]
  simp [ddbar]

/-! ### The slices of the equation -/

/-- `u(ζ, w) ∂∂̄χ(ζ)` is integrable on `D × K`, for `K` compact in the disc. -/
theorem IsSolution.integrable_mul_ddbar (h : IsSolution Θ u) (χ : 𝓓(discOpens, ℂ)) {K : Set ℂ}
    (hK : IsCompact K) (hKd : K ⊆ disc) : Integrable
      (fun z : ℂ × ℂ ↦ (u z : ℂ) * ddbar χ z.1)
      ((volume.restrict disc).prod (volume.restrict K)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : Continuous fun z : ℂ × ℂ ↦ ddbar χ z.1 :=
    (continuous_ddbar χ.contDiff).comp continuous_fst
  have hT : IsCompact (tsupport χ ×ˢ K) := χ.hasCompactSupport.isCompact.prod hK
  have h1 : IntegrableOn (fun z : ℂ × ℂ ↦ (u z : ℂ) * ddbar χ z.1) (tsupport χ ×ˢ K) := by
    have h2 : IntegrableOn (fun z ↦ (u z : ℂ)) (tsupport χ ×ˢ K) :=
      (h.locallyIntegrableOn.integrableOn_compact_subset
        (prod_mono χ.tsupport_subset hKd) hT).ofReal
    exact h2.mul_continuousOn hc.continuousOn hT
  refine IntegrableOn.of_forall_sdiff_eq_zero h1 (measurableSet_disc.prod hK.measurableSet) ?_
  rintro z ⟨hz, hz'⟩
  rw [ddbar_eq_zero_of_notMem_tsupport fun h ↦ hz' ⟨h, hz.2⟩, mul_zero]

/-- The left hand side of the sliced equation is locally integrable. -/
theorem IsSliceKernel.locallyIntegrableOn_integral {κ : Kernel ℂ ℂ} (h : IsSliceKernel κ)
    (χ : 𝓓(discOpens, ℂ)) : LocallyIntegrableOn (fun w ↦ ∫ ζ, χ ζ ∂(κ w)) disc := by
  have := h.isSFiniteKernel
  refine (locallyIntegrableOn_iff isOpen_disc.isLocallyClosed).2 fun K hK hKc ↦ ?_
  obtain ⟨M, hM⟩ := χ.continuous.bounded_above_of_compact_support χ.hasCompactSupport
  obtain ⟨m, hm⟩ := exists_subset_discK hKc hK
  obtain ⟨n, hn⟩ := exists_subset_discK χ.hasCompactSupport.isCompact χ.tsupport_subset
  have hmeas : StronglyMeasurable fun w ↦ ∫ ζ, χ ζ ∂(κ w) :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := κ) (f := fun x : ℂ × ℂ ↦ χ x.2)
      (χ.continuous.comp continuous_snd).stronglyMeasurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  let N := max m n
  have hb : ∀ w, ‖∫ ζ, χ ζ ∂(κ w)‖ₑ ≤ ENNReal.ofReal M * κ w (discK N) := fun w ↦ by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_indicator_const (measurableSet_discK N)]
    refine lintegral_mono fun ζ ↦ ?_
    by_cases hζ : ζ ∈ discK N
    · rw [indicator_of_mem hζ, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM ζ)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hζ (discK_mono (le_max_right _ _) (hn h))]
      simp
  calc ∫⁻ w in K, ‖∫ ζ, χ ζ ∂(κ w)‖ₑ ≤ ∫⁻ w in discK N, ENNReal.ofReal M * κ w (discK N) :=
        (lintegral_mono hb).trans
          (lintegral_mono_set (hm.trans (discK_mono (le_max_left _ _))))
    _ = ENNReal.ofReal M * ∫⁻ w in discK N, κ w (discK N) :=
        lintegral_const_mul _ (κ.measurable_coe (measurableSet_discK N))
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (h.lintegral_lt_top _ (discK_subset N) (isCompact_discK N))

/-- The sliced equation, tested against `ψ`. -/
theorem IsSolution.integral_mul_eq (h : IsSolution Θ u) (hκ : IsSlicing Θ κ₁ κ₂)
    (χ ψ : 𝓓(discOpens, ℂ)) : ∫ w in disc, ψ w * ∫ ζ, χ ζ ∂(κ₁ w) =
      ∫ w in disc, ψ w * ∫ ζ in disc, (u (ζ, w) : ℂ) * ddbar χ ζ := by
  have h1 := h.coeff_eq 0 0 (prodTest χ ψ)
  rw [hκ.coeff_left] at h1
  simp only [prodTest_apply, dz_dzbar_prodTest_zero] at h1
  have h2 : Integrable (fun z : ℂ × ℂ ↦ (u z : ℂ) * (ddbar χ z.1 * ψ z.2))
      ((volume.restrict disc).prod (volume.restrict disc)) := by
    have h3 := h.integrable_mul_ddbar χ ψ.hasCompactSupport.isCompact ψ.tsupport_subset
    obtain ⟨M, hM⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
    have h4 := h3.mul_bdd (g := fun z : ℂ × ℂ ↦ ψ z.2) (c := M)
      (ψ.continuous.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall fun z ↦ hM _)
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h4 ⊢
    simp only [mul_assoc] at h4
    refine IntegrableOn.of_forall_sdiff_eq_zero h4 (measurableSet_disc.prod measurableSet_disc) ?_
    rintro z ⟨hz, hz'⟩
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz' ⟨hz.1, h⟩, mul_zero, mul_zero]
  rw [restrict_bidisc, integral_prod_symm _ h2] at h1
  simp only [integral_mul_const] at h1
  calc _ = ∫ w in disc, (∫ ζ, χ ζ ∂(κ₁ w)) * ψ w := by simp only [mul_comm]
    _ = _ := h1
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      beta_reduce
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      beta_reduce
      ring

/-- For each `χ`, and almost every `w`, `∫ χ dθ₁₁(·, w) = ∫ u(ζ, w) ∂∂̄χ(ζ) dm(ζ)`. -/
theorem IsSolution.ae_integral_eq (h : IsSolution Θ u) (hκ : IsSlicing Θ κ₁ κ₂)
    (χ : 𝓓(discOpens, ℂ)) : ∀ᵐ w ∂volume.restrict disc,
      ∫ ζ, χ ζ ∂(κ₁ w) = ∫ ζ in disc, (u (ζ, w) : ℂ) * ddbar χ ζ := by
  have hA := hκ.left.locallyIntegrableOn_integral χ
  have hB : LocallyIntegrableOn (fun w ↦ ∫ ζ in disc, (u (ζ, w) : ℂ) * ddbar χ ζ) disc :=
    (locallyIntegrableOn_iff isOpen_disc.isLocallyClosed).2 fun K hK hKc ↦
      (h.integrable_mul_ddbar χ hKc hK).integral_prod_right
  have h0 := isOpen_disc.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hA.sub hB)
    fun g hg hgc hgs ↦ by
      let ψ : 𝓓(discOpens, ℝ) := ⟨g, hg, hgc, hgs⟩
      have h1 := h.integral_mul_eq hκ χ (ofRealTest ψ)
      have e : ∀ F : ℂ → ℂ, ∫ w in disc, ofRealTest ψ w * F w = ∫ w, ψ w • F w := fun F ↦ by
        have h2 : ∀ w ∉ disc, ψ w • F w = 0 := fun w hw ↦ by
          rw [ψ.zero_on_compl (x := w) hw, Pi.zero_apply, zero_smul]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2]
        simp only [ofRealTest_apply, Complex.real_smul]
      rw [e, e] at h1
      have h2 := integral_sub (TestFunction.integrable_smul (Ω := discOpens) ψ hA)
        (TestFunction.integrable_smul (Ω := discOpens) ψ hB)
      rw [h1, sub_self] at h2
      simp only [← smul_sub] at h2
      exact h2
  filter_upwards [(ae_restrict_iff' measurableSet_disc).2 h0] with w hw
  exact sub_eq_zero.1 hw

/-- The pointwise estimate, for fixed `z₁`. -/
theorem exists_measure_pdisc_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ≥0, ∀ (Θ : ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ),
      IsSlicing Θ κ₁ κ₂ → ∀ u : ℂ × ℂ → ℝ, IsSolution Θ u → ∀ z₁ ∈ disc,
        ∀ᵐ w ∂volume.restrict disc, κ₁ w (pdisc ε z₁) ≤
          C * (ENNReal.ofReal ((rho z₁ ^ 2)⁻¹) * ∫⁻ ζ in pdisc r z₁, ‖u (ζ, w)‖ₑ) := by
  obtain ⟨r, hr0, hr1, C, hC0, hC⟩ := exists_moebiusCutoff hε0 hε1
  refine ⟨r, hr0, hr1, C.toNNReal, fun Θ κ₁ κ₂ hκ u hu z₁ hz₁ ↦ ?_⟩
  obtain ⟨χ, hχ0, hχ1, hχr, hχC⟩ := hC z₁ hz₁
  filter_upwards [hu.ae_integral_eq hκ (ofRealTest χ)] with w hw
  have hi : Integrable χ (κ₁ w) :=
    integrable_testFunction (Ω := discOpens) (fun K hK hKc ↦ hκ.left.lt_top w K hK hKc) χ
  calc κ₁ w (pdisc ε z₁) ≤ ∫⁻ ζ, ENNReal.ofReal (χ ζ) ∂(κ₁ w) := by
        rw [← lintegral_indicator_one (measurableSet_pdisc ε z₁)]
        refine lintegral_mono fun ζ ↦ indicator_le' (g := fun ζ ↦ ENNReal.ofReal (χ ζ))
          (fun ζ hζ ↦ ?_) (fun _ _ ↦ zero_le) ζ
        rw [hχ1 ζ hζ, ENNReal.ofReal_one, Pi.one_apply]
    _ = ‖∫ ζ, ofRealTest χ ζ ∂(κ₁ w)‖ₑ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hχ0)]
        simp only [ofRealTest_apply]
        rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (integral_nonneg hχ0)]
    _ ≤ ∫⁻ ζ in disc, ‖(u (ζ, w) : ℂ) * ddbar (ofRealTest χ) ζ‖ₑ := by
        rw [hw]
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ ζ in disc, (pdisc r z₁).indicator
          (fun ζ ↦ C.toNNReal * ENNReal.ofReal ((rho z₁ ^ 2)⁻¹) * ‖u (ζ, w)‖ₑ) ζ := by
        refine setLIntegral_mono' measurableSet_disc fun ζ hζ ↦ ?_
        by_cases h : ζ ∈ pdisc r z₁
        · rw [indicator_of_mem h, eNorm_mul, mul_comm]
          refine mul_le_mul' ?_ (le_of_eq ?_)
          · rw [← ofReal_norm]
            exact (ENNReal.ofReal_le_ofReal (hχC ζ hζ)).trans_eq (ENNReal.ofReal_mul hC0)
          · rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
        · rw [hχr ζ hζ h, mul_zero]
          simp
    _ = _ := by
        rw [lintegral_indicator (measurableSet_pdisc r z₁),
          Measure.restrict_restrict (measurableSet_pdisc r z₁),
          inter_eq_left.2 (pdisc_subset_disc r z₁), lintegral_const_mul' _ _ (by finiteness),
          mul_assoc]

/-! ### The norm estimates -/

theorem exists_lintegral_left_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ (Θ : ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ), IsSlicing Θ κ₁ κ₂ →
      ∀ u : ℂ × ℂ → ℝ, IsSolution Θ u →
        ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ₁ z.2 (pdisc ε z.1) ^ p ≤
          C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨r, hr0, hr1, A, hA⟩ := exists_measure_pdisc_le hε0 hε1
  obtain ⟨B, hB⟩ := lintegral_average_rpow_le_fst hp hr0 hr1
  refine ⟨A ^ p * B, fun Θ κ₁ κ₂ hκ u hu ↦ ?_⟩
  -- a measurable representative of `u`
  have hum : AEMeasurable u (volume.restrict bidisc) :=
    hu.locallyIntegrableOn.aestronglyMeasurable.aemeasurable
  let v := hum.mk u
  have hv : Measurable v := hum.measurable_mk
  have huv : u =ᵐ[volume.restrict bidisc] v := hum.ae_eq_mk
  have hvs := hu.congr_ae huv
  let G : ℂ × ℂ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((rho z.1 ^ 2)⁻¹) * ∫⁻ ζ in pdisc r z.1, ‖v (ζ, z.2)‖ₑ
  have hG : Measurable G := by
    refine Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp
        ((continuous_rho.measurable.comp measurable_fst).pow_const 2).inv
    · have hm : Measurable fun x : (ℂ × ℂ) × ℂ ↦
          {x : (ℂ × ℂ) × ℂ | x.2 ∈ pdisc r x.1.1}.indicator (fun x ↦ ‖v (x.2, x.1.2)‖ₑ) x :=
        (hv.comp (measurable_snd.prodMk measurable_fst.snd)).eNorm.indicator
          ((measurable_fst.fst.prodMk measurable_snd) (measurableSet_setOf_mem_pdisc r))
      convert hm.lintegral_prod_right' (ν := volume) using 2 with z
      rw [← lintegral_indicator (measurableSet_pdisc r z.1)]
      rfl
  have hae : ∀ᵐ z ∂volume.restrict (bidisc : Set (ℂ × ℂ)), κ₁ z.2 (pdisc ε z.1) ≤ A * G z := by
    rw [restrict_bidisc, Measure.ae_prod_iff_ae_ae
      (measurableSet_le (hκ.left.measurable_pdisc ε) (hG.const_mul _))]
    filter_upwards [ae_restrict_mem measurableSet_disc] with z₁ hz₁
    exact hA Θ κ₁ κ₂ hκ v hvs z₁ hz₁
  calc _ ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (A : ℝ≥0∞) ^ p * G z ^ p := by
        refine lintegral_mono_ae (hae.mono fun z hz ↦ ?_)
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
        exact ENNReal.rpow_le_rpow hz hp0
    _ = (A : ℝ≥0∞) ^ p * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), G z ^ p :=
        lintegral_const_mul _ (hG.pow_const p)
    _ ≤ (A : ℝ≥0∞) ^ p * (B * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖v z‖ₑ ^ p) := by
        gcongr
        exact hB (fun z ↦ ‖v z‖ₑ) hv.eNorm.aemeasurable
    _ = _ := by
        rw [← mul_assoc, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0]
        congr 1
        refine lintegral_congr_ae (huv.mono fun z hz ↦ ?_)
        beta_reduce
        rw [hz]

/-- The estimate for the sum, in terms of integrals. -/
theorem exists_lintegral_sliceMass_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ (Θ : ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ), IsSlicing Θ κ₁ κ₂ →
      ∀ u : ℂ × ℂ → ℝ, IsSolution Θ u →
        ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p ≤
          C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ^ p := by
  obtain ⟨C, hC⟩ := exists_lintegral_left_le hp hε0 hε1
  refine ⟨2 ^ (p - 1) * (C + C), fun Θ κ₁ κ₂ hκ u hu ↦ ?_⟩
  have h1 := hC Θ κ₁ κ₂ hκ u hu
  have h2 := hC Θ.swap κ₂ κ₁ hκ.swap _ hu.swap
  have hsw : ∀ F : ℂ × ℂ → ℝ≥0∞, ∫⁻ z in (bidisc : Set (ℂ × ℂ)), F z.swap =
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), F z := fun F ↦ by
    have hmp : MeasurePreserving Prod.swap (volume : Measure (ℂ × ℂ)) volume :=
      Measure.measurePreserving_swap
    have h3 := hmp.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).measurableEmbedding F
      (bidisc : Set (ℂ × ℂ))
    refine Eq.trans ?_ h3
    congr 2
    ext z
    exact swap_mem_bidisc.symm
  rw [hsw fun z ↦ ‖u z‖ₑ ^ p] at h2
  rw [← hsw fun z ↦ κ₂ z.2 (pdisc ε z.1) ^ p] at h2
  calc _ ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (2 : ℝ≥0∞) ^ (p - 1) *
          (κ₁ z.2 (pdisc ε z.1) ^ p + κ₂ z.1 (pdisc ε z.2) ^ p) :=
        lintegral_mono fun z ↦ ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = 2 ^ (p - 1) * ((∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ₁ z.2 (pdisc ε z.1) ^ p) +
          ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ₂ z.1 (pdisc ε z.2) ^ p) := by
        have hm := (hκ.left.measurable_pdisc ε).pow_const p
        have hm' := ((hκ.right.measurable_pdisc ε).comp measurable_swap).pow_const p
        exact (lintegral_const_mul _ (hm.add hm')).trans (congrArg _ (lintegral_add_left hm _))
    _ ≤ 2 ^ (p - 1) * ((C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ^ p) +
          C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ^ p) := by
        exact mul_le_mul_right (add_le_add h1 h2) _
    _ = _ := by
        rw [← add_mul, ← mul_assoc, ENNReal.coe_mul, ENNReal.coe_add,
          ENNReal.coe_rpow_of_nonneg _ (by linarith : (0 : ℝ) ≤ p - 1), ENNReal.coe_ofNat]

/-- The norm estimate in the necessity part of Theorem 2.1 (§2.2). -/
theorem necessity {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ (Θ : ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ), IsSlicing Θ κ₁ κ₂ →
      ∀ u : ℂ × ℂ → ℝ, IsSolution Θ u →
        eLpNorm (sliceMass κ₁ κ₂ ε) (ENNReal.ofReal p) (volume.restrict bidisc) ≤
          ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) (volume.restrict bidisc) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := exists_lintegral_sliceMass_le hp hε0 hε1
  refine ⟨(C ^ (1 / p) : ℝ≥0), fun Θ κ₁ κ₂ hκ u hu ↦ ?_⟩
  have hp1 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp1 ENNReal.ofReal_ne_top
    (hκ.measurable_sliceMass ε).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp1 ENNReal.ofReal_ne_top
      hu.locallyIntegrableOn.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_rpow_of_nonneg _ (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow (by simpa using hC Θ κ₁ κ₂ hκ u hu) (by positivity)

end ZB
