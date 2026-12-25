/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Currents

/-!
# Slice kernels: measure theory

* `ZB.exists_isSliceKernel`: disintegration of a measure, locally finite on the bidisc, whose
  second marginal is absolutely continuous, by a kernel that is locally finite at every point.
* `ZB.IsSliceKernel.ae_eq_of_compProd_eq`: uniqueness of the disintegration.
* `ZB.IsSliceKernel.compProd_eq_of_forall_testFunction`: a slice kernel is determined by the
  integrals of the test functions.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Function Filter ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate Distributions

namespace ZB

/-- The compact discs `{|ζ| ≤ 1 - 1/(n+1)}`, that exhaust the unit disc. -/
def discK (n : ℕ) : Set ℂ := closedBall 0 (1 - 1 / ((n : ℝ) + 1))

theorem isCompact_discK (n : ℕ) : IsCompact (discK n) := isCompact_closedBall _ _

theorem measurableSet_discK (n : ℕ) : MeasurableSet (discK n) := (isCompact_discK n).measurableSet

theorem discK_subset (n : ℕ) : discK n ⊆ disc :=
  closedBall_subset_ball (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                             linarith)

theorem discK_mono : Monotone discK := fun m n h ↦ closedBall_subset_closedBall (by
  have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
  linarith)

theorem mem_discK_of_mem_disc {ζ : ℂ} (h : ζ ∈ disc) : ∃ n, ζ ∈ discK n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_disc.1 h))
  exact ⟨n, by simp only [discK, mem_closedBall_zero_iff]; linarith⟩

/-- Every compact subset of the disc is contained in some `discK n`. -/
theorem exists_subset_discK {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ disc) :
    ∃ n, K ⊆ discK n := by
  obtain ⟨r, hr, hKr⟩ : ∃ r < 1, K ⊆ closedBall 0 r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, empty_subset _⟩
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x‖, mem_disc.1 (hKd hx), fun y hy ↦ mem_closedBall_zero_iff.2 (hmax hy)⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
  exact ⟨n, hKr.trans (closedBall_subset_closedBall (by linarith))⟩

/-- Every compact subset of the bidisc is contained in some `discK n × discK n`. -/
theorem exists_subset_discK_prod {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKd : K ⊆ (bidisc : Set (ℂ × ℂ))) : ∃ n, K ⊆ discK n ×ˢ discK n := by
  obtain ⟨m, hm⟩ := exists_subset_discK (hK.image continuous_fst)
    (by rintro _ ⟨z, hz, rfl⟩; exact (hKd hz).1)
  obtain ⟨n, hn⟩ := exists_subset_discK (hK.image continuous_snd)
    (by rintro _ ⟨z, hz, rfl⟩; exact (hKd hz).2)
  exact ⟨max m n, fun z hz ↦ ⟨discK_mono (le_max_left _ _) (hm ⟨z, hz, rfl⟩),
    discK_mono (le_max_right _ _) (hn ⟨z, hz, rfl⟩)⟩⟩

section Uniqueness

variable {κ κ' : Kernel ℂ ℂ}

/-- **Uniqueness of the disintegration** for slice kernels. -/
theorem IsSliceKernel.ae_eq_of_compProd_eq (h : IsSliceKernel κ) (h' : IsSliceKernel κ')
    (heq : volume.restrict disc ⊗ₘ κ = volume.restrict disc ⊗ₘ κ') :
    ∀ᵐ w ∂volume.restrict disc, κ w = κ' w := by
  have := h.isSFiniteKernel
  have := h'.isSFiniteKernel
  have : IsFiniteMeasure (volume.restrict disc) := ⟨by simp [disc]⟩
  -- normalized restrictions to `discK n`
  let f : ℕ → ℂ → ℂ → ℝ≥0∞ := fun n w ζ ↦
    (discK n).indicator (fun _ ↦ (1 + κ w (discK n) + κ' w (discK n))⁻¹) ζ
  have hf : ∀ n, Measurable (uncurry (f n)) := fun n ↦ by
    have h1 : Measurable fun w ↦ (1 + κ w (discK n) + κ' w (discK n))⁻¹ :=
      ((measurable_const.add (κ.measurable_coe (measurableSet_discK n))).add
        (κ'.measurable_coe (measurableSet_discK n))).inv
    exact (h1.comp measurable_fst).indicator (measurable_snd (measurableSet_discK n))
  have hfin : ∀ (η : Kernel ℂ ℂ) [IsSFiniteKernel η],
      (∀ n w, η w (discK n) ≤ 1 + κ w (discK n) + κ' w (discK n)) →
      ∀ n, IsFiniteKernel (η.withDensity (f n)) := fun η _ hη n ↦
        ⟨⟨1, ENNReal.one_lt_top, fun w ↦ by
    rw [Kernel.withDensity_apply _ (hf n), withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_indicator_const (measurableSet_discK n), mul_comm,
      ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by simpa using hη n w)⟩⟩
  have h1 := hfin κ fun n w ↦ le_add_right le_add_self
  have h2 := hfin κ' fun n w ↦ le_add_self
  have hae : ∀ᵐ w ∂volume.restrict disc, ∀ n,
      κ.withDensity (f n) w = κ'.withDensity (f n) w := ae_all_iff.2 fun n ↦ by
    refine Kernel.ae_eq_of_compProd_eq ?_
    rw [Measure.compProd_withDensity (hf n), Measure.compProd_withDensity (hf n), heq]
  filter_upwards [hae] with w hw
  have hr : ∀ n, (κ w).restrict (discK n) = (κ' w).restrict (discK n) := fun n ↦ by
    have h3 := hw n
    rw [Kernel.withDensity_apply _ (hf n), Kernel.withDensity_apply _ (hf n),
      withDensity_indicator (measurableSet_discK n), withDensity_indicator (measurableSet_discK n),
      withDensity_const, withDensity_const] at h3
    have ht : 1 + κ w (discK n) + κ' w (discK n) ≠ ∞ := by
      have := (h.lt_top w _ (discK_subset n) (isCompact_discK n)).ne
      have := (h'.lt_top w _ (discK_subset n) (isCompact_discK n)).ne
      finiteness
    have h4 := congrArg (fun μ : Measure ℂ ↦ (1 + κ w (discK n) + κ' w (discK n)) • μ) h3
    simpa only [smul_smul, ENNReal.mul_inv_cancel (by simp : 1 + κ w (discK n) + κ' w (discK n) ≠ 0)
      ht, one_smul] using h4
  have h5 := Measure.restrict_iUnion_congr.2 hr
  have hU : ∀ ζ ∈ disc, ζ ∈ ⋃ n, discK n := fun ζ hζ ↦ mem_iUnion.2 (mem_discK_of_mem_disc hζ)
  rwa [Measure.restrict_eq_self_of_ae_mem, Measure.restrict_eq_self_of_ae_mem] at h5
  · exact (show ∀ᵐ ζ ∂κ' w, ζ ∈ disc from h'.measure_compl w).mono hU
  · exact (show ∀ᵐ ζ ∂κ w, ζ ∈ disc from h.measure_compl w).mono hU

end Uniqueness

/-! ### Existence -/

/-- A positive weight with finite integral, bounded below on compact subsets of the bidisc. -/
theorem exists_weight {μ : Measure (ℂ × ℂ)}
    (hK : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → μ K < ∞) :
    ∃ g : ℂ × ℂ → ℝ≥0∞, Measurable g ∧ ∫⁻ z, g z ∂μ < ∞ ∧ (∀ z, g z < ∞) ∧
      ∀ n, ∃ a : ℝ≥0∞, 0 < a ∧ ∀ z ∈ discK n ×ˢ discK n, a ≤ g z := by
  let a : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹) ^ n * (1 + μ (discK n ×ˢ discK n))⁻¹
  have hμ : ∀ n, μ (discK n ×ˢ discK n) < ∞ := fun n ↦
    hK _ (prod_mono (discK_subset n) (discK_subset n))
      ((isCompact_discK n).prod (isCompact_discK n))
  have hm : ∀ n, MeasurableSet (discK n ×ˢ discK n) := fun n ↦
    (measurableSet_discK n).prod (measurableSet_discK n)
  have hsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n < ∞ := by
    rw [ENNReal.tsum_geometric]
    simp
  refine ⟨fun z ↦ ∑' n, (discK n ×ˢ discK n).indicator (fun _ ↦ a n) z,
    Measurable.tsum fun n ↦ measurable_const.indicator (hm n), ?_, fun z ↦ ?_, fun n ↦ ?_⟩
  · rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hm n)).aemeasurable]
    refine (tsum_le_tsum fun n ↦ ?_).trans_lt hsum
    rw [lintegral_indicator_const (hm n)]
    simp only [a]
    rw [mul_assoc, mul_comm (_⁻¹), ← div_eq_mul_inv]
    exact mul_le_of_le_one_right zero_le (ENNReal.div_le_of_le_mul (by simp))
  · refine (tsum_le_tsum fun n ↦ ?_).trans_lt hsum
    refine (indicator_le_self _ _ _).trans ?_
    exact mul_le_of_le_one_right zero_le (ENNReal.inv_le_one.2 le_self_add)
  · refine ⟨a n, ?_, fun z hz ↦ ?_⟩
    · have := (hμ n).ne
      exact ENNReal.mul_pos (by simp) (by simpa using this)
    · refine le_trans ?_ (le_tsum _ n)
      rw [indicator_of_mem hz]

/-- **Disintegration.** A measure that is locally finite on the bidisc and does not charge the sets
`ℂ × N`, `|N| = 0`, has slices `κ w`, which are locally finite on the disc for *every* `w`. -/
theorem exists_isSliceKernel {μ : Measure (ℂ × ℂ)} (h0 : μ (bidisc : Set (ℂ × ℂ))ᶜ = 0)
    (hK : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → μ K < ∞)
    (hac : ∀ N, MeasurableSet N → volume N = 0 → μ (univ ×ˢ N) = 0) :
    ∃ κ : Kernel ℂ ℂ, IsSliceKernel κ ∧ volume.restrict disc ⊗ₘ κ = μ.map Prod.swap := by
  obtain ⟨g, hg, hgi, hgt, hga⟩ := exists_weight hK
  have hbm : MeasurableSet (bidisc : Set (ℂ × ℂ)) := bidisc.isOpen.measurableSet
  -- the finite measure `g μ`, with the variables exchanged
  let ν : Measure (ℂ × ℂ) := (μ.withDensity g).map Prod.swap
  have hf : IsFiniteMeasure (μ.withDensity g) := isFiniteMeasure_withDensity hgi.ne
  have hν : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hνac : ν.fst ≪ volume.restrict disc := by
    refine Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_
    rw [Measure.restrict_apply hN] at hN0
    rw [Measure.fst_apply hN, Measure.map_apply measurable_swap (measurable_fst hN)]
    refine withDensity_absolutelyContinuous μ g ?_
    refine measure_mono_null (t := univ ×ˢ (N ∩ disc) ∪ (bidisc : Set (ℂ × ℂ))ᶜ) (fun z hz ↦ ?_)
      (measure_union_null (hac _ (hN.inter measurableSet_disc) hN0) h0)
    by_cases h : z ∈ (bidisc : Set (ℂ × ℂ))
    · exact Or.inl ⟨trivial, hz, h.2⟩
    · exact Or.inr h
  let r : ℂ → ℝ≥0∞ := ν.fst.rnDeriv (volume.restrict disc)
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  let S : Set (ℂ × ℂ) := {x | r x.1 ≠ ∞ ∧ x.swap ∈ bidisc}
  have hS : MeasurableSet S :=
    ((hr.comp measurable_fst) (measurableSet_singleton ∞).compl).inter (measurable_swap hbm)
  let f : ℂ → ℂ → ℝ≥0∞ := fun w ζ ↦
    S.indicator (fun x ↦ r x.1 / g x.swap) (w, ζ)
  have hfm : Measurable (uncurry f) :=
    ((hr.comp measurable_fst).div (hg.comp measurable_swap)).indicator hS
  have hgpos : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), g z ≠ 0 := fun z hz ↦ by
    obtain ⟨n, hn⟩ := exists_subset_discK_prod (isCompact_singleton (x := z)) (by simpa using hz)
    obtain ⟨a, ha, hag⟩ := hga n
    exact (ha.trans_le (hag z (hn rfl))).ne'
  have hft : ∀ w ζ, f w ζ ≠ ∞ := fun w ζ ↦ by
    by_cases h : (w, ζ) ∈ S
    · simp only [f, indicator_of_mem h]
      exact ENNReal.div_ne_top h.1 (hgpos _ h.2)
    · simp only [f, indicator_of_notMem h]
      exact ENNReal.zero_ne_top
  let κ : Kernel ℂ ℂ := ν.condKernel.withDensity f
  have hκs : IsSFiniteKernel κ := Kernel.IsSFiniteKernel.withDensity _ hft
  have hcomp : volume.restrict disc ⊗ₘ κ = μ.map Prod.swap := by
    have : IsFiniteMeasure (volume.restrict disc) := ⟨by simp [disc]⟩
    let k : ℂ × ℂ → ℝ≥0∞ := fun x ↦ {x : ℂ × ℂ | x.swap ∈ bidisc}.indicator
      (fun x ↦ (g x.swap)⁻¹) x
    have hk : Measurable k := (hg.comp measurable_swap).inv.indicator (measurable_swap hbm)
    have h1 : (volume.restrict disc ⊗ₘ ν.condKernel).withDensity (fun x ↦ r x.1) = ν := by
      rw [← Measure.withDensity_compProd hr, Measure.withDensity_rnDeriv_eq _ _ hνac]
      exact ν.disintegrate ν.condKernel
    have h2 : volume.restrict disc ⊗ₘ κ = ν.withDensity k := by
      rw [Measure.compProd_withDensity hfm]
      conv_rhs => rw [← h1]
      rw [← withDensity_mul _ (f := fun x : ℂ × ℂ ↦ r x.1) (hr.comp measurable_fst) hk]
      refine withDensity_congr_ae ?_
      have hrt : ∀ᵐ x ∂(volume.restrict disc ⊗ₘ ν.condKernel), r x.1 ≠ ∞ :=
        Measure.ae_compProd_of_ae_fst _ ((measurableSet_singleton ∞).compl.preimage hr)
          (Measure.rnDeriv_ne_top _ _)
      filter_upwards [hrt] with x hx
      by_cases hxb : x.swap ∈ bidisc
      · simp [f, k, S, hx, hxb, div_eq_mul_inv]
      · simp [f, k, S, hxb]
    rw [h2]
    refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ hk hF,
      lintegral_map (hk.mul hF) measurable_swap,
      lintegral_withDensity_eq_lintegral_mul _ hg (g := fun z ↦ (k * F) z.swap)
        ((hk.mul hF).comp measurable_swap),
      lintegral_map hF measurable_swap]
    refine lintegral_congr_ae ?_
    filter_upwards [show ∀ᵐ z ∂μ, z ∈ (bidisc : Set (ℂ × ℂ)) from h0] with z hz
    have hkz : k z.swap = (g z)⁻¹ := indicator_of_mem (s := {x : ℂ × ℂ | x.swap ∈ bidisc}) hz _
    simp only [Pi.mul_apply, hkz]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (hgpos z hz) (hgt z).ne, one_mul]
  refine ⟨κ, ⟨fun w ↦ ?_, fun w K hKd hKc ↦ ?_, fun K hKd hKc ↦ ?_⟩, hcomp⟩
  · rw [Kernel.withDensity_apply _ hfm, withDensity_apply _ measurableSet_disc.compl]
    refine (setLIntegral_congr_fun measurableSet_disc.compl fun ζ hζ ↦ ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h : (w, ζ) ∈ S ↦ hζ h.2.1) _
  · rw [Kernel.withDensity_apply _ hfm, withDensity_apply _ hKc.measurableSet]
    by_cases hw : r w ≠ ∞ ∧ w ∈ disc
    · obtain ⟨n₁, hn₁⟩ := exists_subset_discK hKc hKd
      obtain ⟨n₂, hn₂⟩ := mem_discK_of_mem_disc hw.2
      obtain ⟨a, ha, hag⟩ := hga (max n₁ n₂)
      have hle : ∀ ζ ∈ K, f w ζ ≤ r w / a := fun ζ hζ ↦ by
        refine (indicator_le_self _ _ _).trans ?_
        exact ENNReal.div_le_div_left (hag _ ⟨discK_mono (le_max_left _ _) (hn₁ hζ),
          discK_mono (le_max_right _ _) hn₂⟩) _
      refine (setLIntegral_mono' hKc.measurableSet hle).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.div_lt_top hw.1 ha.ne') (measure_lt_top _ _)
    · refine ((setLIntegral_congr_fun hKc.measurableSet fun ζ _ ↦ ?_).trans
        lintegral_zero).trans_lt ENNReal.zero_lt_top
      exact indicator_of_notMem (fun h : (w, ζ) ∈ S ↦ hw ⟨h.1, h.2.2⟩) _
  · have h1 : ∫⁻ w in K, κ w K = (volume.restrict disc ⊗ₘ κ) (K ×ˢ K) := by
      rw [Measure.compProd_apply_prod hKc.measurableSet hKc.measurableSet,
        Measure.restrict_restrict hKc.measurableSet, inter_eq_left.2 hKd]
    rw [h1, hcomp, Measure.map_apply measurable_swap (hKc.measurableSet.prod hKc.measurableSet),
      preimage_swap_prod]
    exact hK _ (prod_mono hKd hKd) (hKc.prod hKc)

/-! ### Test functions -/

/-- A slice kernel which gives the same integrals of test functions as `μ` disintegrates `μ`. -/
theorem IsSliceKernel.compProd_eq_of_forall_testFunction {κ : Kernel ℂ ℂ} (h : IsSliceKernel κ)
    {μ : Measure (ℂ × ℂ)} (h0 : μ (bidisc : Set (ℂ × ℂ))ᶜ = 0)
    (hK : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → μ K < ∞)
    (hφ : ∀ φ : 𝓓(bidisc, ℂ), ∫ z, φ z ∂μ = ∫ w in disc, ∫ ζ, φ (ζ, w) ∂(κ w)) :
    volume.restrict disc ⊗ₘ κ = μ.map Prod.swap := by
  have := h.isSFiniteKernel
  have hbm : MeasurableSet (bidisc : Set (ℂ × ℂ)) := bidisc.isOpen.measurableSet
  let ν := (volume.restrict disc ⊗ₘ κ).map Prod.swap
  have hν0 : ν (bidisc : Set (ℂ × ℂ))ᶜ = 0 := by
    rw [Measure.map_apply measurable_swap hbm.compl]
    rw [Measure.compProd_apply (measurable_swap hbm.compl)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_disc] with w hw
    exact measure_mono_null (t := discᶜ) (fun ζ hζ hζd ↦ hζ ⟨hζd, hw⟩) (h.measure_compl w)
  have hνK : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → ν K < ∞ := fun K hKb hKc ↦ by
    obtain ⟨n, hn⟩ := exists_subset_discK_prod hKc hKb
    refine (measure_mono hn).trans_lt ?_
    have hm := measurableSet_discK n
    rw [Measure.map_apply measurable_swap (hm.prod hm), preimage_swap_prod,
      Measure.compProd_apply_prod hm hm, Measure.restrict_restrict hm,
      inter_eq_left.2 (discK_subset n)]
    exact h.lintegral_lt_top _ (discK_subset n) (isCompact_discK n)
  have heq : μ = ν := measure_eq_of_forall_testFunction_complex h0 hν0 hK hνK fun φ ↦ by
    have hi : Integrable (fun x : ℂ × ℂ ↦ φ x.swap) (volume.restrict disc ⊗ₘ κ) :=
      ((MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).measurableEmbedding.integrable_map_iff
        (g := φ)).1 (integrable_testFunction hνK φ)
    rw [hφ]
    refine (Measure.integral_compProd hi).symm.trans ?_
    exact ((MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).measurableEmbedding.integral_map
      (μ := volume.restrict disc ⊗ₘ κ) φ).symm
  rw [heq, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

end ZB
