/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Translations.LaplaceAux

/-!
# M05 Weak-Limit & Arzelà–Ascoli Helpers (`BeurlingDensity.Translations.WeakLimitAux`)

Nonnegative smooth `L^1` approximation, Riesz measure construction, and Arzelà–Ascoli extraction.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Approximation by smooth compactly supported functions -/

/-- An integrable nonnegative `f` is `L¹`-approximated by a continuous compactly supported
nonnegative function. -/
lemma exists_continuous_compact_nonneg_L1_close {f : ℂ → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ z, 0 ≤ f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ z, 0 ≤ g z) ∧ ∫ z, |f z - g z| ≤ ε := by
  have hε2 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨g, hgc, hg_norm, hg_cont, _⟩ :=
    (memLp_one_iff_integrable.mpr hf).exists_hasCompactSupport_eLpNorm_sub_le
      (by simp : (1 : ℝ≥0∞) ≠ ∞) hε2
  have hfg_int : Integrable (fun z ↦ f z - g z) volume :=
    hf.sub (hg_cont.integrable_of_hasCompactSupport hgc)
  have hfg_le : ∫ z, |f z - g z| ≤ ε := by
    have h_en : ENNReal.ofReal (∫ z, |f z - g z|) ≤ ENNReal.ofReal ε := by
      calc ENNReal.ofReal (∫ z, |f z - g z|)
          = ∫⁻ z, ENNReal.ofReal |f z - g z| :=
            ofReal_integral_eq_lintegral_ofReal hfg_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        _ = ∫⁻ z, ‖f z - g z‖ₑ := by
            refine lintegral_congr fun z ↦ (Real.eNorm_eq_ofReal_abs _).symm
        _ = eLpNorm (f - g) 1 volume :=
            (eLpNorm_one_eq_lintegral_eNorm hfg_int.aestronglyMeasurable).symm
        _ ≤ ENNReal.ofReal ε := hg_norm
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp h_en
  have hgp_cont : Continuous fun z ↦ max (g z) 0 := hg_cont.max continuous_const
  have hgp_cs : HasCompactSupport fun z ↦ max (g z) 0 := by
    refine HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun z hz ↦ ?_
    by_contra hnt
    have hgz : g z = 0 := image_eq_zero_of_notMem_tsupport hnt
    exact hz (by simp [hgz])
  refine ⟨fun z ↦ max (g z) 0, hgp_cont, hgp_cs, fun z ↦ le_max_right _ _, ?_⟩
  refine (integral_mono (hf.sub (hgp_cont.integrable_of_hasCompactSupport hgp_cs)).abs
    hfg_int.abs fun z ↦ ?_).trans hfg_le
  change |f z - max (g z) 0| ≤ |f z - g z|
  by_cases hgz : 0 ≤ g z
  · simp [max_eq_left hgz]
  · push Not at hgz
    simp only [max_eq_right hgz.le, sub_zero, abs_of_nonneg (hf0 z)]
    rw [abs_of_nonneg (by linarith [hf0 z])]
    linarith

/-- A smooth compactly supported nonnegative mollifier of integral one vanishing outside
`B(0, δ)`. -/
lemma exists_mollifier {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ (∀ u, 0 ≤ η u) ∧
      ∫ u, η u = 1 ∧ ∀ u, δ ≤ ‖u‖ → η u = 0 := by
  have ha : 0 < (δ / 2) ^ 2 := by positivity
  have hab : (δ / 2) ^ 2 < δ ^ 2 := by nlinarith
  exact ⟨BOC.kernel ((δ / 2) ^ 2) (δ ^ 2), BOC.contDiff_kernel _ _, hasCompactSupport_kernel hab,
    BOC.kernel_nonneg ha hab, BOC.integral_kernel ha hab,
    fun u hu ↦ BOC.kernel_eq_zero hab (by gcongr)⟩

/-- Mollification error: if `g` oscillates by at most `τ` at scale `δ`, then
`|g z - ∫ g(w) η(z - w) dw| ≤ τ`. -/
lemma abs_sub_integral_mul_le {g η : ℂ → ℝ} (hg : Continuous g) (hη : Continuous η)
    (hη_cs : HasCompactSupport η) (hη_nn : ∀ u, 0 ≤ η u) (hη_int : ∫ u, η u = 1) {δ τ : ℝ}
    (hηδ : ∀ u, δ ≤ ‖u‖ → η u = 0) (hgτ : ∀ z w, dist z w < δ → |g z - g w| ≤ τ) (z : ℂ) :
    |g z - ∫ w, g w * η (z - w)| ≤ τ := by
  have hη_int_z : ∫ w, η (z - w) = 1 := by rw [integral_sub_left_eq_self η volume z, hη_int]
  have hcs : HasCompactSupport fun w ↦ η (z - w) := hasCompactSupport_sub_left hη_cs z
  have hη_cont : Continuous fun w ↦ η (z - w) := hη.comp (continuous_const.sub continuous_id)
  have h_int_p : Integrable (fun w ↦ g w * η (z - w)) volume :=
    (hg.mul hη_cont).integrable_of_hasCompactSupport hcs.mul_left
  have h_int_c : Integrable (fun w ↦ g z * η (z - w)) volume :=
    (continuous_const.mul hη_cont).integrable_of_hasCompactSupport hcs.mul_left
  have hτ_int : Integrable (fun w ↦ τ * η (z - w)) volume :=
    (continuous_const.mul hη_cont).integrable_of_hasCompactSupport hcs.mul_left
  have hdiff : g z - ∫ w, g w * η (z - w) = ∫ w, (g z - g w) * η (z - w) := by
    conv_lhs => rw [← mul_one (g z), ← hη_int_z, ← integral_const_mul]
    rw [← integral_sub h_int_c h_int_p]
    congr 1; ext w; ring
  rw [hdiff]
  calc |∫ w, (g z - g w) * η (z - w)|
      ≤ ∫ w, |(g z - g w) * η (z - w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, τ * η (z - w) := by
        refine integral_mono (by simpa [sub_mul] using (h_int_c.sub h_int_p).abs) hτ_int fun w ↦ ?_
        rw [abs_mul, abs_of_nonneg (hη_nn _)]
        by_cases hw : dist z w < δ
        · exact mul_le_mul_of_nonneg_right (hgτ z w hw) (hη_nn _)
        · rw [not_lt, dist_eq_norm] at hw
          simp [hηδ _ hw]
    _ = τ := by rw [integral_const_mul, hη_int_z, mul_one]

/-- The mollification of `g` vanishes at distance `≥ 1` from the support of `g`. -/
lemma integral_mul_eq_zero_of_far {g η : ℂ → ℝ} {R δ : ℝ} (hδ : δ ≤ 1)
    (hgR : ∀ w, g w ≠ 0 → ‖w‖ ≤ R) (hηδ : ∀ u, δ ≤ ‖u‖ → η u = 0) {z : ℂ} (hz : R + 1 ≤ ‖z‖) :
    ∫ w, g w * η (z - w) = 0 := by
  have hzw : ∀ w, g w * η (z - w) = 0 := fun w ↦ by
    by_cases hw : g w = 0
    · simp [hw]
    · have hnorm : δ ≤ ‖z - w‖ := by
        have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := norm_le_norm_sub_add z w
        linarith [hgR w hw]
      simp [hηδ _ hnorm]
  simp [hzw]

/-- A continuous compactly supported nonnegative function is `L¹`-approximated by a smooth
compactly supported nonnegative function (mollification). -/
lemma exists_smooth_compact_nonneg_close_of_continuous {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ z, 0 ≤ χ z) ∧
      ∫ z, |g z - χ z| < ε := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 0
  have hgR : ∀ w, g w ≠ 0 → ‖w‖ ≤ R' := fun w hw ↦ by
    have := mem_closedBall_zero_iff.mp (hR (subset_tsupport g (Function.mem_support.mpr hw)))
    exact this.trans (le_max_left R 0)
  have hM_vol : 0 < Real.pi * (R' + 1) ^ 2 + 1 := by positivity
  set τ : ℝ := (ε / 2) / (Real.pi * (R' + 1) ^ 2 + 1)
  have hτ : 0 < τ := div_pos (by linarith) hM_vol
  obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hg) τ hτ
  obtain ⟨η, hη_cd, hη_cs, hη_nn, hη_int1, hηδ⟩ :=
    exists_mollifier (lt_min one_pos (half_pos hδ₀))
  have hδ1 : min 1 (δ₀ / 2) ≤ 1 := min_le_left _ _
  have hδ_lt : min 1 (δ₀ / 2) < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have hpt : ∀ z, |g z - ∫ w, g w * η (z - w)| ≤ τ := fun z ↦
    abs_sub_integral_mul_le hg hη_cd.continuous hη_cs hη_nn hη_int1 hηδ
      (fun z w hzw ↦ by simpa [Real.dist_eq] using (hδ₀_uc (hzw.trans hδ_lt)).le) z
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) fun z ↦ ∫ w, g w * η (z - w) := by
    have : (fun z ↦ ∫ w, g w * η (z - w)) =
        MeasureTheory.convolution g η (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      ext z; simp [MeasureTheory.convolution]
    rw [this]
    exact hη_cs.contDiff_convolution_right (n := (⊤ : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
      hg.locallyIntegrable hη_cd
  have hχ_zero : ∀ z, z ∉ ball (0 : ℂ) (R' + 1) → ∫ w, g w * η (z - w) = 0 := fun z hz ↦
    integral_mul_eq_zero_of_far hδ1 hgR hηδ (by simpa [mem_ball, dist_zero_right] using hz)
  have hχ_cs : HasCompactSupport fun z ↦ ∫ w, g w * η (z - w) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R' + 1))
      fun z hz ↦ by
        by_contra hnb
        exact hz (hχ_zero z fun hb ↦ hnb (ball_subset_closedBall hb))
  refine ⟨_, hχ_cd, hχ_cs, fun z ↦
    integral_nonneg fun w ↦ mul_nonneg (hg0 w) (hη_nn _), ?_⟩
  have h_pt : ∀ z, |g z - ∫ w, g w * η (z - w)| ≤
      (ball (0 : ℂ) (R' + 1)).indicator (fun _ ↦ τ) z := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) (R' + 1)
    · rw [indicator_of_mem hz]; exact hpt z
    · have hgz : g z = 0 := by
        by_contra hne
        exact hz (mem_ball_zero_iff.mpr ((hgR z hne).trans_lt (by linarith)))
      rw [indicator_of_notMem hz, hgz, hχ_zero z hz, sub_self, abs_zero]
  have hgχ_int : Integrable (fun z ↦ |g z - ∫ w, g w * η (z - w)|) volume :=
    ((hg.sub hχ_cd.continuous).integrable_of_hasCompactSupport (hgc.sub hχ_cs)).abs
  have hind_int : Integrable ((ball (0 : ℂ) (R' + 1)).indicator (fun _ ↦ τ)) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  calc ∫ z, |g z - ∫ w, g w * η (z - w)|
      ≤ ∫ z, (ball (0 : ℂ) (R' + 1)).indicator (fun _ ↦ τ) z := integral_mono hgχ_int hind_int h_pt
    _ = Real.pi * (R' + 1) ^ 2 * τ := by
        rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real,
          BOC.volume_ball_complex (0 : ℂ) (by positivity), ENNReal.toReal_ofReal (by positivity)]
    _ < (Real.pi * (R' + 1) ^ 2 + 1) * τ := by nlinarith [hτ]
    _ = ε / 2 := by dsimp only [τ]; field_simp [hM_vol.ne']
    _ < ε := by linarith

lemma exists_smooth_compact_nonneg_L1_close {f : ℂ → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ z, 0 ≤ f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ z, 0 ≤ χ z) ∧
      ∫ z, |f z - χ z| < ε := by
  obtain ⟨gp, hgp_cont, hgp_cs, hgp_nn, hfgp_le⟩ :=
    exists_continuous_compact_nonneg_L1_close hf hf0 (half_pos hε)
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_nn, hgpχ_lt⟩ :=
    exists_smooth_compact_nonneg_close_of_continuous hgp_cont hgp_cs hgp_nn (half_pos hε)
  refine ⟨χ, hχ_cd, hχ_cs, hχ_nn, ?_⟩
  have hfgp_int : Integrable (fun z ↦ |f z - gp z|) volume :=
    (hf.sub (hgp_cont.integrable_of_hasCompactSupport hgp_cs)).abs
  have hgpχ_int : Integrable (fun z ↦ |gp z - χ z|) volume :=
    ((hgp_cont.sub hχ_cd.continuous).integrable_of_hasCompactSupport (hgp_cs.sub hχ_cs)).abs
  have hfχ_int : Integrable (fun z ↦ |f z - χ z|) volume :=
    (hf.sub (hχ_cd.continuous.integrable_of_hasCompactSupport hχ_cs)).abs
  calc ∫ z, |f z - χ z|
      ≤ ∫ z, (|f z - gp z| + |gp z - χ z|) := by
        refine integral_mono hfχ_int (hfgp_int.add hgpχ_int) fun z ↦ ?_
        calc |f z - χ z| = |(f z - gp z) + (gp z - χ z)| := by ring_nf
          _ ≤ |f z - gp z| + |gp z - χ z| := abs_add_le _ _
    _ = (∫ z, |f z - gp z|) + ∫ z, |gp z - χ z| := integral_add hfgp_int hgpχ_int
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

lemma exists_smooth_compact_L1_close {f : ℂ → ℝ} (hf : Integrable f volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ ∫ z, |f z - χ z| < ε := by
  let fp : ℂ → ℝ := fun z ↦ max (f z) 0
  let fm : ℂ → ℝ := fun z ↦ max (-f z) 0
  have hfp_int : Integrable fp volume := hf.pos_part
  have hfm_int : Integrable fm volume := hf.neg_part
  obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, _, hχ₁_lt⟩ := exists_smooth_compact_nonneg_L1_close hfp_int
    (fun z ↦ le_max_right _ _) (half_pos hε)
  obtain ⟨χ₂, hχ₂_cd, hχ₂_cs, _, hχ₂_lt⟩ := exists_smooth_compact_nonneg_L1_close hfm_int
    (fun z ↦ le_max_right _ _) (half_pos hε)
  refine ⟨χ₁ - χ₂, hχ₁_cd.sub hχ₂_cd, hχ₁_cs.sub hχ₂_cs, ?_⟩
  have h_sub_int : Integrable (fun z ↦ |f z - (χ₁ z - χ₂ z)|) volume :=
    (hf.sub ((hχ₁_cd.continuous.sub hχ₂_cd.continuous).integrable_of_hasCompactSupport
      (hχ₁_cs.sub hχ₂_cs))).abs
  have h1_int : Integrable (fun z ↦ |fp z - χ₁ z|) volume :=
    (hfp_int.sub (hχ₁_cd.continuous.integrable_of_hasCompactSupport hχ₁_cs)).abs
  have h2_int : Integrable (fun z ↦ |fm z - χ₂ z|) volume :=
    (hfm_int.sub (hχ₂_cd.continuous.integrable_of_hasCompactSupport hχ₂_cs)).abs
  calc ∫ z, |f z - (χ₁ - χ₂) z|
      ≤ ∫ z, (|fp z - χ₁ z| + |fm z - χ₂ z|) := by
        refine integral_mono h_sub_int (h1_int.add h2_int) fun z ↦ ?_
        have hfpm : f z = fp z - fm z := by
          dsimp [fp, fm]
          rcases le_total 0 (f z) with h | h <;> simp [h]
        have heq : f z - (χ₁ - χ₂) z = (fp z - χ₁ z) - (fm z - χ₂ z) := by
          simp only [Pi.sub_apply]; linarith
        rw [heq]
        exact abs_sub _ _
    _ = (∫ z, |fp z - χ₁ z|) + ∫ z, |fm z - χ₂ z| := integral_add h1_int h2_int
    _ < ε / 2 + ε / 2 := add_lt_add hχ₁_lt hχ₂_lt
    _ = ε := add_halves ε

lemma phiTrans_isBoundedLapWeight_aux {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (ζ : ℂ) :
    IsBoundedLapWeight (phiTrans μ ζ) (translateMeasure μ ζ) m M := by
  refine ⟨⟨continuous_phiTrans hφ ζ, isLocallyFiniteMeasure_translateMeasure hφ ζ, ?_⟩,
    hφ.hm, hφ.hmM, fun E hE ↦ le_translateMeasure hφ ζ hE, fun E hE ↦ translateMeasure_le hφ ζ hE⟩
  intro χ hχ hχc
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hχlap_cont : Continuous (paperLap χ) := continuous_paperLap hχ2
  have hχlap_csupp : HasCompactSupport (paperLap χ) := hasCompactSupport_paperLap hχc
  have hχlap_int : Integrable (paperLap χ) volume :=
    hχlap_cont.integrable_of_hasCompactSupport hχlap_csupp
  obtain ⟨R, hR⟩ := hχlap_csupp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hM : 0 ≤ M := (hφ.hm.trans_le hφ.hmM).le
  let A₀ : ℝ := max 1 (max R 0)
  let B₀ : ℝ := M * (500 * Real.pi * A₀ ^ 2 * (1 + Real.log A₀))
  have hB₀_nonneg : 0 ≤ B₀ := by
    dsimp only [B₀, A₀]
    have hA1 : 1 ≤ max 1 (max R 0) := le_max_left 1 _
    have hAl : 0 ≤ Real.log (max 1 (max R 0)) := Real.log_nonneg hA1
    positivity
  have hB₀ : ∀ z ∈ closedBall (0 : ℂ) R,
      ∫⁻ w, ENNReal.ofReal |phiKernel z w| ∂(translateMeasure μ ζ) ≤ ENNReal.ofReal B₀ := by
    intro z hz
    refine (lintegral_abs_phiKernel_translateMeasure_le hφ ζ z).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mem_closedBall, dist_zero_right] at hz
    have hzR : ‖z‖ ≤ max R 0 := hz.trans (le_max_left R 0)
    have hAz : max 1 ‖z‖ ≤ A₀ := max_le_max_left 1 hzR
    have h1 : 1 ≤ max 1 ‖z‖ := le_max_left 1 ‖z‖
    have hl : 0 ≤ Real.log (max 1 ‖z‖) := Real.log_nonneg h1
    dsimp only [B₀]
    gcongr
  have hloc := isLocallyFiniteMeasure_translateMeasure hφ ζ
  have h_prod_meas : AEStronglyMeasurable (Function.uncurry fun z w ↦ phiKernel z w * paperLap χ z)
      (volume.prod (translateMeasure μ ζ)) :=
    (measurable_phiKernel_uncurry.mul
      (hχlap_cont.measurable.comp measurable_fst)).aestronglyMeasurable
  have hprod_int : Integrable (Function.uncurry fun z w ↦ phiKernel z w * paperLap χ z)
      (volume.prod (translateMeasure μ ζ)) := by
    rw [integrable_prod_iff h_prod_meas]
    refine ⟨Filter.Eventually.of_forall fun z ↦
      (integrable_phiKernel_translateMeasure hφ ζ z).mul_const (paperLap χ z), ?_⟩
    have h_dom : Integrable (fun z : ℂ ↦ B₀ * |paperLap χ z|) volume :=
      hχlap_int.abs.const_mul B₀
    refine h_dom.mono h_prod_meas.norm.integral_prod_right' (Filter.Eventually.of_forall fun z ↦ ?_)
    have hnn : 0 ≤ ∫ w, ‖phiKernel z w * paperLap χ z‖ ∂(translateMeasure μ ζ) :=
      integral_nonneg fun _ ↦ norm_nonneg _
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hB₀_nonneg (abs_nonneg _))]
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · have h_en : ENNReal.ofReal (∫ w, ‖phiKernel z w * paperLap χ z‖ ∂(translateMeasure μ ζ)) ≤
          ENNReal.ofReal (B₀ * |paperLap χ z|) := by
        calc ENNReal.ofReal (∫ w, ‖phiKernel z w * paperLap χ z‖ ∂(translateMeasure μ ζ))
            = ∫⁻ w, ENNReal.ofReal ‖phiKernel z w * paperLap χ z‖ ∂(translateMeasure μ ζ) := by
              have hi :=
                ((integrable_phiKernel_translateMeasure hφ ζ z).mul_const (paperLap χ z)).norm
              rw [← ofReal_integral_eq_lintegral_ofReal hi
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
          _ = ENNReal.ofReal |paperLap χ z| *
                ∫⁻ w, ENNReal.ofReal |phiKernel z w| ∂(translateMeasure μ ζ) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun w ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
          _ ≤ ENNReal.ofReal |paperLap χ z| * ENNReal.ofReal B₀ := by gcongr; exact hB₀ z hz
          _ = ENNReal.ofReal (B₀ * |paperLap χ z|) := by
              rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB₀_nonneg (abs_nonneg _))).mp h_en
    · have hz0 : paperLap χ z = 0 := by
        by_contra hne
        exact hz (hR (subset_tsupport _ hne))
      simp [hz0]
  have hswap := integral_integral_swap hprod_int
  calc ∫ z, phiTrans μ ζ z * paperLap χ z
      = (2 / Real.pi) * ∫ z, ∫ w, phiKernel z w * paperLap χ z ∂(translateMeasure μ ζ) := by
        unfold phiTrans
        rw [← integral_const_mul]
        congr 1; ext z
        rw [mul_assoc, ← integral_mul_const]
    _ = (2 / Real.pi) * ∫ w, (∫ z, phiKernel z w * paperLap χ z) ∂(translateMeasure μ ζ) := by
        exact congrArg (2 / Real.pi * ·) hswap
    _ = ∫ w, ((2 / Real.pi) * ∫ z, phiKernel z w * paperLap χ z) ∂(translateMeasure μ ζ) := by
        rw [← integral_const_mul]
    _ = ∫ w, χ w ∂(translateMeasure μ ζ) := by
        refine integral_congr_ae ?_
        have hne0 : ({(0 : ℂ)} : Set ℂ)ᶜ ∈ ae (translateMeasure μ ζ) := by
          rw [mem_ae_iff, compl_compl]; exact translateMeasure_singleton hφ ζ 0
        filter_upwards [hne0] with w hw
        exact integral_phiKernel_mul_lap (fun h ↦ hw (mem_singleton_iff.mpr h)) hχ hχc

lemma exists_subseq_phiTrans_closedBall {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (N : ℕ) (b : ℕ → ℂ) :
    ∃ (τ : ℕ → ℕ) (g : C(closedBall (0 : ℂ) (N + 1), ℝ)), StrictMono τ ∧
      Tendsto (fun j ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun z : closedBall (0 : ℂ) (N + 1) ↦ phiTrans μ (b (τ j)) z.1,
          (continuous_phiTrans hφ (b (τ j))).comp continuous_subtype_val⟩)
        atTop (𝓝 (BoundedContinuousFunction.mkOfCompact g)) := by
  let K : Set ℂ := closedBall (0 : ℂ) (N + 1 : ℝ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 (N + 1 : ℝ))
  obtain ⟨C, hC_pos, hC⟩ := phiTrans_growth_aux hφ
  obtain ⟨L, hL_pos, hL⟩ := phiTrans_equicontinuous_aux hφ (by positivity : (0 : ℝ) < N + 1)
  let B : ℝ := C * M * (1 + (N + 1 : ℝ) ^ 2 * Real.log (max 1 (N + 1 : ℝ)))
  have h_bd : ∀ j (z : K), |phiTrans μ (b j) z.1| ≤ B := fun j z ↦ by
    have hzK : ‖z.1‖ ≤ N + 1 := mem_closedBall_zero_iff.mp z.2
    have h1 : 1 ≤ max 1 ‖z.1‖ := le_max_left 1 _
    have h2 : max 1 ‖z.1‖ ≤ max 1 (N + 1 : ℝ) := max_le_max_left 1 hzK
    have hl : 0 ≤ Real.log (max 1 ‖z.1‖) := Real.log_nonneg h1
    have hM0 : 0 ≤ M := (hφ.hm.trans_le hφ.hmM).le
    refine (hC (b j) z.1).trans ?_
    dsimp [B]
    gcongr
  let F : ℕ → BoundedContinuousFunction K ℝ := fun j ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun z : K ↦ phiTrans μ (b j) z.1, (continuous_phiTrans hφ (b j)).comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction K ℝ) := Set.range F
  have h_in_s : ∀ (f : BoundedContinuousFunction K ℝ) (x : K), f ∈ A → f x ∈ Icc (-B) B := by
    rintro _ x ⟨j, rfl⟩
    exact abs_le.mp (h_bd j x)
  have h_eq : Equicontinuous ((↑) : A → K → ℝ) := by
    refine (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_).equicontinuous
    refine ⟨ε / L, div_pos hε hL_pos, fun x y hxy f ↦ ?_⟩
    obtain ⟨j, hj⟩ := f.2
    rw [← hj]
    have hdist : dist (F j x) (F j y) ≤ L * dist x.1 y.1 := hL (b j) x.1 y.1 x.2 y.2
    have hxy' : dist x.1 y.1 < ε / L := hxy
    calc dist (F j x) (F j y) ≤ L * dist x.1 y.1 := hdist
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hxy' hL_pos
      _ = ε := mul_div_cancel₀ _ hL_pos.ne'
  have h_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A h_in_s h_eq
  obtain ⟨g, _, τ, hτ, hlim⟩ := h_comp.isSeqCompact fun j ↦ subset_closure ⟨j, rfl⟩
  let g_cont : C(K, ℝ) := g.toContinuousMap
  refine ⟨τ, g_cont, hτ, ?_⟩
  have h_eq_g : BoundedContinuousFunction.mkOfCompact g_cont = g := by
    ext x; rfl
  rwa [h_eq_g]

/-- Internal helper definition. -/
noncomputable def phiTransClosedBallStep {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (N : ℕ) (b : ℕ → ℂ) :
    Σ' (τ : ℕ → ℕ) (g : C(closedBall (0 : ℂ) (N + 1), ℝ)),
      StrictMono τ ∧ Tendsto (fun j ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun z : closedBall (0 : ℂ) (N + 1) ↦ phiTrans μ (b (τ j)) z.1,
          (continuous_phiTrans hφ (b (τ j))).comp continuous_subtype_val⟩)
        atTop (𝓝 (BoundedContinuousFunction.mkOfCompact g)) :=
  ⟨Classical.choose (exists_subseq_phiTrans_closedBall hφ N b),
    Classical.choose (Classical.choose_spec (exists_subseq_phiTrans_closedBall hφ N b)),
    Classical.choose_spec (Classical.choose_spec (exists_subseq_phiTrans_closedBall hφ N b))⟩

/-- Internal helper definition. -/
noncomputable def phiTransDiagBuild {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (a : ℕ → ℂ) :
    ∀ N : ℕ, Σ' (σ : ℕ → ℕ) (g : C(closedBall (0 : ℂ) (N + 1), ℝ)),
      StrictMono σ ∧ Tendsto (fun j ↦ BoundedContinuousFunction.mkOfCompact
        ⟨fun z : closedBall (0 : ℂ) (N + 1) ↦ phiTrans μ (a (σ j)) z.1,
          (continuous_phiTrans hφ (a (σ j))).comp continuous_subtype_val⟩)
        atTop (𝓝 (BoundedContinuousFunction.mkOfCompact g))
  | 0 => phiTransClosedBallStep hφ 0 a
  | N + 1 =>
      let prev := phiTransDiagBuild hφ a N
      let next := phiTransClosedBallStep hφ (N + 1) (fun j ↦ a (prev.1 j))
      ⟨prev.1 ∘ next.1, next.2.1, prev.2.2.1.comp next.2.2.1, next.2.2.2⟩

/-- Internal helper definition. -/
noncomputable def phiTransTailMap {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (a : ℕ → ℂ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | d + 1 => phiTransTailMap hφ a N d ∘
      (phiTransClosedBallStep hφ (N + d + 1) (fun j ↦ a ((phiTransDiagBuild hφ a (N + d)).1 j))).1


/-- Gluing: if `F k → g N` uniformly on `closedBall 0 (N + 1)` for every `N`, then `F k` converges
locally uniformly to a function `ψ`. -/
lemma exists_tendstoLocallyUniformly_of_closedBall {F g : ℕ → ℂ → ℝ}
    (hg : ∀ N : ℕ, TendstoUniformlyOn (fun k ↦ F k) (g N) atTop (closedBall (0 : ℂ) (N + 1))) :
    ∃ ψ : ℂ → ℝ, TendstoLocallyUniformly (fun k ↦ F k) ψ atTop := by
  have hmem : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) (Nat.floor ‖z‖ + 1) := fun z ↦ by
    rw [mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖z‖).le
  have ht : ∀ (N : ℕ) (z : ℂ), z ∈ closedBall (0 : ℂ) (N + 1) →
      Tendsto (fun k ↦ F k z) atTop (𝓝 (g N z)) := by
    intro N z hz
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hg N) ε hε)
    exact ⟨M₀, fun k hk ↦ by simpa [dist_comm] using hM₀ k hk z hz⟩
  have hagree : ∀ (N : ℕ) (z : ℂ), z ∈ closedBall (0 : ℂ) (N + 1) →
      g (Nat.floor ‖z‖) z = g N z := fun N z hz ↦
    tendsto_nhds_unique (ht _ z (hmem z)) (ht N z hz)
  refine ⟨fun z ↦ g (Nat.floor ‖z‖) z, fun u hu x ↦ ?_⟩
  have hx_ball : x ∈ ball (0 : ℂ) (Nat.floor ‖x‖ + 1) := by
    rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖
  refine ⟨closedBall (0 : ℂ) (Nat.floor ‖x‖ + 1),
    mem_of_superset (isOpen_ball.mem_nhds hx_ball) ball_subset_closedBall, ?_⟩
  refine (hg (Nat.floor ‖x‖) u hu).mono fun k hk y hy ↦ ?_
  simpa only [hagree _ y hy] using hk y hy

end BD
