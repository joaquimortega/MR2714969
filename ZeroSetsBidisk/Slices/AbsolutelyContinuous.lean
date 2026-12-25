/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Slices.Kernel
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-!
# The second marginal of `θ₁₁` is absolutely continuous

If `Θ` is a closed positive `(1,1)`-current on the bidisc then `θ₁₁` does not charge the sets
`ℂ × N` with `|N| = 0` (`ZB.IsDensity.measure_univ_prod_eq_zero`). This is what makes it possible
to slice `θ₁₁` by the lines `z₂ = const`.

The proof uses only the first order equation `∂̄₂ θ₁₁ = ∂̄₁ θ₁₂`. If `g` is a test function of the
disc and `P` is its Cauchy transform, `∂̄P = g`, then for test functions `χ₁`, `χ₂` of the disc with
`χ₂ = 1` on the support of `g`,

`∫ χ₁(ζ₁) g(ζ₂) dθ₁₁ = ∫ ∂̄χ₁(ζ₁) χ₂(ζ₂) P(ζ₂) dθ₁₂ - ∫ χ₁(ζ₁) ∂̄χ₂(ζ₂) P(ζ₂) dθ₁₁`,

and `sup |P|` is at most a constant times `|supp g|^{1/3}` if `|g| ≤ 1`.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Function Filter ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate Distributions
open TauCeti (conjWirtingerDeriv cauchyTransform)

namespace ZB

/-- The sup norm of the Cauchy transform of `g`, `|g| ≤ 1`, is controlled by the size of the
support of `g`. -/
theorem exists_norm_cauchyTransform_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ) (S : Set ℂ),
    Continuous g → (∀ ζ, ‖g ζ‖ ≤ 1) → MeasurableSet S → S ⊆ closedBall 0 1 → (∀ ζ ∉ S, g ζ = 0) →
    ∀ w ∈ closedBall (0 : ℂ) 1, ‖cauchyTransform g w‖ ≤ C * (volume S).toReal ^ (1 / 3 : ℝ) := by
  have hpq : ENNReal.HolderConjugate 3 (3 / 2) := by
    refine ⟨?_⟩
    rw [ENNReal.inv_div (by simp) (by simp), ← ENNReal.toReal_eq_toReal_iff' (by finiteness)
      (by simp), ENNReal.toReal_add (by simp) (by finiteness)]
    norm_num
  have hq : (3 / 2 : ℝ≥0∞) < 2 := by
    rw [ENNReal.div_lt_iff (by simp) (by simp)]
    norm_num
  refine ⟨Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (1 + 1)) (3 / 2) volume).toReal,
    by positivity, fun g S hg hg1 _ hSb hgS w hw ↦ ?_⟩
  have hle : eLpNorm g 3 volume ≤ volume S ^ (1 / 3 : ℝ) := by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := S) hg.aestronglyMeasurable
      (support_subset_iff'.2 hgS)]
    refine (eLpNorm_le_of_ae_bound hg.aestronglyMeasurable (Eventually.of_forall hg1)).trans ?_
    simp
  have hS' : volume S ^ (1 / 3 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ((measure_mono hSb).trans_lt measure_closedBall_lt_top).ne
  have hmem : MemLp g 3 volume :=
    (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (hle.trans_lt hS'.lt_top)
  have h := TauCeti.norm_cauchyTransform_le (p := 3) (q := 3 / 2) hq hmem
    ((support_subset_iff'.2 hgS).trans hSb) hw
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [ENNReal.toReal_rpow]
  exact ENNReal.toReal_mono hS' hle

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

/-- Testing `∂̄₂ θ₁₁ = ∂̄₁ θ₁₂` with `χ₁(ζ₁) χ₂(ζ₂) P(ζ₂)`, where `P` is the Cauchy transform
of `g`. -/
theorem IsDensity.integral_mul_eq_cauchyTransform (h : IsDensity Θ σ H)
    (χ₁ χ₂ g : 𝓓(discOpens, ℂ)) (hg : ∀ ζ, g ζ ≠ 0 → χ₂ ζ = 1) :
    ∫ z, χ₁ z.1 * g z.2 * H 0 0 z ∂σ =
      ∫ z, conjWirtingerDeriv χ₁ z.1 1 * (χ₂ z.2 * cauchyTransform g z.2) * H 0 1 z ∂σ -
      ∫ z, χ₁ z.1 * (conjWirtingerDeriv χ₂ z.2 1 * cauchyTransform g z.2) * H 0 0 z ∂σ := by
  have hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cauchyTransform g) :=
    g.hasCompactSupport.contDiff_cauchyTransform g.contDiff
  have hP' : ∀ w, conjWirtingerDeriv (cauchyTransform g) w 1 = g w :=
    g.hasCompactSupport.conjWirtingerDeriv_cauchyTransform (g.contDiff.of_le (by simp))
  obtain ⟨ψ, hψ⟩ := exists_testFunction_coe_eq (Ω := discOpens)
    (f := fun ζ ↦ χ₂ ζ * cauchyTransform g ζ) (χ₂.contDiff.mul hP).contDiffOn
    χ₂.hasCompactSupport χ₂.tsupport_subset fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hd : ∀ (f : 𝓓(discOpens, ℂ)) ζ, DifferentiableAt ℝ f ζ := fun f ζ ↦
    f.contDiff.contDiffAt.differentiableAt (by simp)
  have hψ' : ∀ w, conjWirtingerDeriv ψ w 1 =
      g w + conjWirtingerDeriv χ₂ w 1 * cauchyTransform g w := fun w ↦ by
    have := TauCeti.conjWirtingerDeriv_smul_apply (hd χ₂ w)
      (hP.contDiffAt.differentiableAt (x := w) (by simp)) 1
    simp only [smul_eq_mul] at this
    rw [hψ, this, hP']
    by_cases hw : g w = 0
    · rw [hw, mul_zero]
    · rw [hg w hw, one_mul]
  have h1 := Θ.closed_dzbar 0 0 1 (prodTest χ₁ ψ)
  rw [h.coeff_eq, h.coeff_eq] at h1
  have e1 : ∀ z, testDzbar 1 (prodTest χ₁ ψ) z =
      χ₁ z.1 * g z.2 + χ₁ z.1 * (conjWirtingerDeriv χ₂ z.2 1 * cauchyTransform g z.2) := fun z ↦ by
    refine (dzbar_one_fst_mul_snd (hd χ₁ _) (hd ψ _)).trans ?_
    rw [hψ', mul_add]
  have e2 : ∀ z, testDzbar 0 (prodTest χ₁ ψ) z =
      conjWirtingerDeriv χ₁ z.1 1 * (χ₂ z.2 * cauchyTransform g z.2) := fun z ↦ by
    refine (dzbar_zero_fst_mul_snd (hd χ₁ _) (hd ψ _)).trans ?_
    rw [hψ]
  have i1 := h.integrable_testFunction (testDzbar 1 (prodTest χ₁ ψ)) 0 0
  have i2 := h.integrable_testFunction (prodTest χ₁ g) 0 0
  simp only [e1, prodTest_apply, add_mul] at i1 i2
  have i3 := i1.sub i2
  simp only [Pi.sub_def, add_sub_cancel_left] at i3
  simp only [e1, e2, add_mul] at h1
  rw [integral_add i2 i3] at h1
  exact eq_sub_of_add_eq h1

/-- `∫ χ₁(ζ₁) g(ζ₂) dθ₁₁` is bounded by the sup norm of the Cauchy transform of `g`. -/
theorem IsDensity.exists_integral_le (h : IsDensity Θ σ H) (χ₁ χ₂ : 𝓓(discOpens, ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : 𝓓(discOpens, ℂ)) (M : ℝ), (∀ ζ, g ζ ≠ 0 → χ₂ ζ = 1) →
      (∀ w ∈ closedBall (0 : ℂ) 1, ‖cauchyTransform g w‖ ≤ M) →
      ‖∫ z, χ₁ z.1 * g z.2 * H 0 0 z ∂σ‖ ≤ A * M := by
  have hd : ∀ (f : 𝓓(discOpens, ℂ)) ζ, DifferentiableAt ℝ f ζ := fun f ζ ↦
    f.contDiff.contDiffAt.differentiableAt (by simp)
  let T₀ := testDzbar 0 (prodTest χ₁ χ₂)
  let T₁ := testDzbar 1 (prodTest χ₁ χ₂)
  have e0 : ∀ z, T₀ z = conjWirtingerDeriv χ₁ z.1 1 * χ₂ z.2 := fun z ↦
    dzbar_zero_fst_mul_snd (hd χ₁ _) (hd χ₂ _)
  have e1 : ∀ z, T₁ z = χ₁ z.1 * conjWirtingerDeriv χ₂ z.2 1 := fun z ↦
    dzbar_one_fst_mul_snd (hd χ₁ _) (hd χ₂ _)
  have i0 := (ZB.integrable_testFunction h.lt_top T₀).norm
  have i1 := (ZB.integrable_testFunction h.lt_top T₁).norm
  refine ⟨∫ z, ‖T₀ z‖ ∂σ + ∫ z, ‖T₁ z‖ ∂σ, by positivity, fun g M hg hM ↦ ?_⟩
  rw [h.integral_mul_eq_cauchyTransform χ₁ χ₂ g hg, add_mul]
  have hM' : ∀ z ∈ bidisc, ‖cauchyTransform g z.2‖ ≤ M := fun z hz ↦
    hM _ (ball_subset_closedBall hz.2)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (i0.mul_const M) ?_
    filter_upwards [h.ae_mem] with z hz
    rw [← mul_assoc, ← e0, norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (h.norm_le_one _ _ _)).trans
      (mul_le_mul_of_nonneg_left (hM' z hz) (norm_nonneg _))
  · rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (i1.mul_const M) ?_
    filter_upwards [h.ae_mem] with z hz
    rw [← mul_assoc, ← e1, norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (h.norm_le_one _ _ _)).trans
      (mul_le_mul_of_nonneg_left (hM' z hz) (norm_nonneg _))

/-- The measure `θ₁₁`. -/
@[expose] def diagMeasure (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (j : Fin 2) :
    Measure (ℂ × ℂ) :=
  σ.withDensity fun z ↦ ‖H j j z‖ₑ

/-- The mass `θ₁₁(K × N)` is at most `∫ χ₁(ζ₁) g(ζ₂) dθ₁₁` if `χ₁ ≥ 1_K` and `g ≥ 1_N`. -/
theorem IsDensity.measure_prod_le (h : IsDensity Θ σ H) {K N : Set ℂ} (hK : MeasurableSet K)
    (hN : MeasurableSet N) (χ₁ g : 𝓓(discOpens, ℝ)) (hχ : ∀ z, 0 ≤ χ₁ z) (hg : ∀ z, 0 ≤ g z)
    (hχK : ∀ z ∈ K, χ₁ z = 1) (hgN : ∀ z ∈ N, g z = 1) :
    diagMeasure σ H 0 (K ×ˢ N) ≤
      ENNReal.ofReal ‖∫ z, ofRealTest χ₁ z.1 * ofRealTest g z.2 * H 0 0 z ∂σ‖ := by
  have hi := h.integrable_testFunction (prodTest (ofRealTest χ₁) (ofRealTest g)) 0 0
  have e : ∀ z, ofRealTest χ₁ z.1 * ofRealTest g z.2 * H 0 0 z =
      ((χ₁ z.1 * g z.2 * ‖H 0 0 z‖ : ℝ) : ℂ) := fun z ↦ by
    conv_lhs => rw [h.diag_eq]
    simp
  have h0 : ∀ z : ℂ × ℂ, 0 ≤ χ₁ z.1 * g z.2 * ‖H 0 0 z‖ := fun z ↦
    mul_nonneg (mul_nonneg (hχ _) (hg _)) (norm_nonneg _)
  simp only [prodTest_apply, e] at hi
  have hi' : Integrable (fun z : ℂ × ℂ ↦ χ₁ z.1 * g z.2 * ‖H 0 0 z‖) σ := by
    simpa using hi.re
  simp only [e]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg h0),
    ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall h0), diagMeasure,
    withDensity_apply _ (hK.prod hN), ← lintegral_indicator (hK.prod hN)]
  refine lintegral_mono fun z ↦ ?_
  refine indicator_le' (g := fun z : ℂ × ℂ ↦ ENNReal.ofReal (χ₁ z.1 * g z.2 * ‖H 0 0 z‖))
    (fun z hz ↦ ?_) (fun _ _ ↦ zero_le) z
  rw [hχK _ hz.1, hgN _ hz.2, one_mul, one_mul, ofReal_norm]

/-- `θ₁₁` does not charge `K × N` if `N` is compact and null. -/
theorem IsDensity.measure_prod_eq_zero_of_isCompact (h : IsDensity Θ σ H) {K N : Set ℂ}
    (hK : IsCompact K) (hKd : K ⊆ disc) (hN : IsCompact N) (hNd : N ⊆ disc) (hN0 : volume N = 0) :
    diagMeasure σ H 0 (K ×ˢ N) = 0 := by
  obtain ⟨C, _, hC⟩ := exists_norm_cauchyTransform_le
  obtain ⟨R, hR, hRd⟩ := hN.exists_cthickening_subset_open (t := disc) isOpen_ball hNd
  obtain ⟨χ₁, hχ0, -, hχK⟩ := exists_testFunction_eq_one (Ω := discOpens) hK hKd
  obtain ⟨χ₂, -, -, hχ₂⟩ := exists_testFunction_eq_one (Ω := discOpens) hN.cthickening hRd
  obtain ⟨A, _, hA⟩ := h.exists_integral_le (ofRealTest χ₁) (ofRealTest χ₂)
  have hlim : Tendsto (fun r ↦ volume (cthickening r N)) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_measure_cthickening (μ := volume) (s := N)
      ⟨R, hR, hN.cthickening.measure_lt_top.ne⟩
    rw [hN.isClosed.closure_eq, hN0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun r ↦ ENNReal.ofReal
      (A * (C * (volume (cthickening r N)).toReal ^ (1 / 3 : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).rpow_const
      (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
    have h2 := ENNReal.tendsto_ofReal ((h1.const_mul C).const_mul A)
    simpa using h2
  refine le_antisymm (ge_of_tendsto hlim' ?_) zero_le
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hrR : cthickening r N ⊆ cthickening R N := cthickening_mono hr.2.le N
  obtain ⟨g, hg0, hg1, hgN, hgS⟩ := exists_testFunction_eq_one_eq_zero (Ω := discOpens) hN
    (isOpen_thickening (δ := r)) (self_subset_thickening hr.1 N)
    ((thickening_subset_cthickening r N).trans (hrR.trans hRd))
  have hgS' : ∀ ζ ∉ cthickening r N, ofRealTest g ζ = 0 := fun ζ hζ ↦ by
    rw [ofRealTest_apply, hgS ζ fun h ↦ hζ (thickening_subset_cthickening r N h),
      Complex.ofReal_zero]
  refine (h.measure_prod_le hK.measurableSet hN.measurableSet χ₁ g hχ0 hg0 hχK hgN).trans
    (ENNReal.ofReal_le_ofReal (hA _ _ (fun ζ hζ ↦ ?_) ?_))
  · rw [ofRealTest_apply, hχ₂ ζ (hrR (by_contra fun h ↦ hζ (hgS' ζ h))), Complex.ofReal_one]
  · refine hC _ _ (ofRealTest g).continuous (fun ζ ↦ ?_) isClosed_cthickening.measurableSet
      (hrR.trans (hRd.trans ball_subset_closedBall)) hgS'
    rw [ofRealTest_apply, Complex.norm_real, Real.norm_of_nonneg (hg0 ζ)]
    exact hg1 ζ

/-- **`θ₁₁` does not charge the sets `ℂ × N` with `|N| = 0`.** -/
theorem IsDensity.measure_univ_prod_eq_zero (h : IsDensity Θ σ H) {N : Set ℂ}
    (hN : MeasurableSet N) (hN0 : volume N = 0) : diagMeasure σ H 0 (univ ×ˢ N) = 0 := by
  -- a finite measure on `ℂ`
  have hν : ∀ n, diagMeasure σ H 0 (discK n ×ˢ (N ∩ discK n)) = 0 := fun n ↦ by
    have hm := measurableSet_discK n
    let ν := ((diagMeasure σ H 0).restrict (discK n ×ˢ discK n)).map Prod.snd
    have hν : ∀ B, MeasurableSet B → ν B = diagMeasure σ H 0 (discK n ×ˢ (B ∩ discK n)) :=
      fun B hB ↦ by
        rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
        congr 1
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_prod]
        tauto
    have hf : IsFiniteMeasure ((diagMeasure σ H 0).restrict (discK n ×ˢ discK n)) := ⟨by
      rw [Measure.restrict_apply_univ, diagMeasure, withDensity_apply _ (hm.prod hm)]
      refine (lintegral_mono (g := 1) fun z ↦ ?_).trans_lt ?_
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 (h.norm_le_one _ _ _)
      · simpa using h.lt_top _ (prod_mono (discK_subset n) (discK_subset n))
          ((isCompact_discK n).prod (isCompact_discK n))⟩
    have hf' : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    rw [← hν N hN, hN.measure_eq_iSup_isCompact]
    simp only [ENNReal.iSup_eq_zero]
    intro B hBN hB
    rw [hν B hB.measurableSet]
    exact h.measure_prod_eq_zero_of_isCompact (isCompact_discK n) (discK_subset n)
      (hB.inter (isCompact_discK n)) (inter_subset_right.trans (discK_subset n))
      (measure_mono_null (inter_subset_left.trans hBN) hN0)
  refine measure_mono_null (t := (⋃ n, discK n ×ˢ (N ∩ discK n)) ∪ (bidisc : Set (ℂ × ℂ))ᶜ)
    (fun z hz ↦ ?_) (measure_union_null (measure_iUnion_null hν)
      (withDensity_absolutelyContinuous _ _ h.measure_compl))
  by_cases hzb : z ∈ (bidisc : Set (ℂ × ℂ))
  · obtain ⟨n, hn⟩ := exists_subset_discK_prod (isCompact_singleton (x := z)) (by simpa using hzb)
    exact Or.inl (mem_iUnion.2 ⟨n, (hn rfl).1, hz.2, (hn rfl).2⟩)
  · exact Or.inr hzb

end ZB
