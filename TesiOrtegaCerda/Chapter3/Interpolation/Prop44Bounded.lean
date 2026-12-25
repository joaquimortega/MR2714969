/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.Prop44Canonical

/-!
# The `L^∞` estimate for bounded data with compact support (for Proposition 4.4)

Theorem F (`BOC.theoremF_holds`) is applied without poles to mollifications of the datum.
-/

open MeasureTheory Metric Set Filter Topology BOC Complex
open scoped ENNReal NNReal Convolution

noncomputable section

namespace Tesi.Interpolation

variable {ψ : ℂ → ℝ} {f u : ℂ → ℂ}

/-- The mollifiers of radius `1 / (n + 1)`. -/
def bumpN (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 / (n + 1) / 2, 1 / (n + 1), by positivity, half_lt_self (by positivity)⟩

/-- The mollification of `f`. -/
def molli (f : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  (bumpN n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

lemma tendsto_rOut_bumpN : Tendsto (fun n ↦ (bumpN n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma bumpN_rOut_le_one (n : ℕ) : (bumpN n).rOut ≤ 1 := by
  change (1 : ℝ) / (n + 1) ≤ 1
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- A bound for the mollification at a point, from a bound of `f` near that point. -/
lemma norm_molli_le (n : ℕ) (z : ℂ) {M : ℝ}
    (h : ∀ᵐ t, t ∈ ball (0 : ℂ) (bumpN n).rOut → ‖f (z - t)‖ ≤ M) : ‖molli f n z‖ ≤ M := by
  set φ := (bumpN n).normed volume
  have hφ : Integrable fun t ↦ φ t * M := (bumpN n).integrable_normed.mul_const M
  refine (norm_integral_le_of_norm_le hφ ?_).trans_eq ?_
  · filter_upwards [h] with t ht
    rw [ContinuousLinearMap.lsmul_apply, norm_smul,
      Real.norm_of_nonneg ((bumpN n).nonneg_normed t)]
    by_cases hts : t ∈ ball (0 : ℂ) (bumpN n).rOut
    · exact mul_le_mul_of_nonneg_left (ht hts) ((bumpN n).nonneg_normed t)
    · have h0 : φ t = 0 := by
        rw [← (bumpN n).support_normed_eq (μ := volume)] at hts
        exact Function.notMem_support.1 hts
      change φ t * _ ≤ φ t * _
      simp [h0]
  · rw [integral_mul_const, (bumpN n).integral_normed, one_mul]

/-- The mollification vanishes far from the support. -/
lemma molli_eq_zero {R : ℝ} (hf : ∀ z, R ≤ ‖z‖ → f z = 0) (n : ℕ) {z : ℂ} (hz : R + 1 ≤ ‖z‖) :
    molli f n z = 0 := by
  refine norm_le_zero_iff.1 (norm_molli_le n z (.of_forall fun t ht ↦ ?_))
  rw [mem_ball_zero_iff] at ht
  have h1 := ht.trans_le (bumpN_rOut_le_one n)
  have h2 := norm_sub_norm_le z t
  rw [hf (z - t) (by linarith), norm_zero]

/-- A measurable function with compact support which is bounded a.e. is integrable. -/
lemma integrable_of_bounded_support (hm : AEStronglyMeasurable f volume) {R M : ℝ}
    (hf : ∀ z, R ≤ ‖z‖ → f z = 0) (hM : ∀ᵐ z, ‖f z‖ ≤ M) : Integrable f := by
  have h1 : IntegrableOn f (closedBall 0 R) :=
    IntegrableOn.of_bound (measure_closedBall_lt_top) hm.restrict M (ae_restrict_of_ae hM)
  refine h1.integrable_of_forall_notMem_eq_zero fun z hz ↦ hf z ?_
  rw [mem_closedBall_zero_iff] at hz
  exact (not_le.1 hz).le

/-- The mollifications of a datum bounded by `B e^{ψ/2}` satisfy almost the same bound. -/
lemma eventually_norm_molli_le (hψ : Continuous ψ) {R B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, R ≤ ‖z‖ → f z = 0) (hfB : ∀ᵐ z, ‖f z‖ * Real.exp (-ψ z / 2) ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, ‖molli f n z‖ * Real.exp (-ψ z / 2) ≤ B * Real.exp (ε / 2) := by
  have hK : IsCompact (closedBall (0 : ℂ) (R + 2)) := isCompact_closedBall _ _
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hψ.continuousOn) ε hε
  filter_upwards [tendsto_rOut_bumpN.eventually_lt_const hd] with n hn z
  by_cases hz : R + 1 ≤ ‖z‖
  · rw [molli_eq_zero hf n hz, norm_zero, zero_mul]
    positivity
  have hbound : ‖molli f n z‖ ≤ B * Real.exp ((ψ z + ε) / 2) := by
    refine norm_molli_le n z ?_
    have hae := (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hfB
    filter_upwards [hae] with t ht hts
    rw [mem_ball_zero_iff] at hts
    have ht1 := hts.trans_le (bumpN_rOut_le_one n)
    have h1 : z ∈ closedBall (0 : ℂ) (R + 2) := by
      rw [mem_closedBall_zero_iff]; linarith
    have h2 : z - t ∈ closedBall (0 : ℂ) (R + 2) := by
      rw [mem_closedBall_zero_iff]
      have := norm_sub_le z t
      linarith
    have h3 := hu (z - t) h2 z h1 (by simpa [dist_eq_norm] using hts.trans hn)
    rw [Real.dist_eq] at h3
    have h4 : ψ (z - t) ≤ ψ z + ε := by linarith [(abs_lt.1 h3).2]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hB)
  refine (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The mollifications converge to the datum in `L²(e^{-ψ})`. -/
lemma tendsto_wsq_molli (hψ : Continuous ψ) (hm : AEStronglyMeasurable f volume) {R M : ℝ}
    (hf : ∀ z, R ≤ ‖z‖ → f z = 0) (hM : ∀ᵐ z, ‖f z‖ ≤ M) :
    Tendsto (fun n ↦ wsq ψ (fun z ↦ molli f n z - f z)) atTop (𝓝 0) := by
  have hint := integrable_of_bounded_support hm hf hM
  have : 0 ≤ M := by
    obtain ⟨z, hz⟩ := hM.exists
    exact (norm_nonneg _).trans hz
  have hmol : ∀ n z, ‖molli f n z‖ ≤ M := fun n z ↦ by
    refine norm_molli_le n z ?_
    have hae := (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hM
    filter_upwards [hae] with t ht _ using ht
  have hmc : ∀ n, Continuous (molli f n) := fun n ↦
    (bumpN n).hasCompactSupport_normed.continuous_convolution_left _ (bumpN n).continuous_normed
      hint.locallyIntegrable
  set bound : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) (R + 1)).indicator
    fun z ↦ ENNReal.ofReal ((2 * M) ^ 2 * Real.exp (-ψ z))
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : ℂ, 0 := by simp
  unfold wsq
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence' bound (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_
  · exact ((((hmc n).aestronglyMeasurable.sub hm).norm.aemeasurable.pow_const 2).mul
      hψ.neg.rexp.aemeasurable).ennreal_ofReal
  · filter_upwards [hM] with z hz
    by_cases hzK : z ∈ closedBall (0 : ℂ) (R + 1)
    · simp only [bound, indicator_of_mem hzK]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      linarith [hmol n z]
    · rw [mem_closedBall_zero_iff, not_le] at hzK
      rw [molli_eq_zero hf n hzK.le, hf z (by linarith)]
      simp
  · simp only [bound]
    rw [lintegral_indicator measurableSet_closedBall]
    refine (IntegrableOn.setLIntegral_lt_top ?_).ne
    exact (continuous_const.mul hψ.neg.rexp).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  · have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) (g := f) (φ := bumpN) (l := atTop) (K := 2) tendsto_rOut_bumpN
      (.of_forall fun n ↦ by
        change (1 : ℝ) / (n + 1) ≤ 2 * (1 / (n + 1) / 2)
        linarith) hint.locallyIntegrable
    filter_upwards [hae] with z hz
    have h1 : Tendsto (fun n ↦ ‖molli f n z - f z‖ ^ 2 * Real.exp (-ψ z)) atTop (𝓝 0) := by
      have h2 := ((tendsto_iff_norm_sub_tendsto_zero.1 hz).pow 2).mul_const (Real.exp (-ψ z))
      simpa [molli] using h2
    simpa using ENNReal.tendsto_ofReal h1

/-- **The `L^∞` estimate.** For a bounded datum with compact support, the canonical solution
satisfies the bound of Theorem F. -/
lemma exists_sup_estimate {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : ℂ → ℝ,
    ContDiff ℝ 2 ψ → (∀ z, δ ≤ lap ψ z) → ∀ (f u : ℂ → ℂ) (R B : ℝ), 0 ≤ B →
      AEStronglyMeasurable f volume → (∀ z, R ≤ ‖z‖ → f z = 0) →
      (∀ᵐ z, ‖f z‖ * Real.exp (-ψ z / 2) ≤ B) → IsCanonicalSol univ ψ u f →
      ∀ᵐ z, ‖u z‖ * Real.exp (-supBall ψ 1 z / 2) ≤ C * B := by
  obtain ⟨C₀, hC₀⟩ := theoremF_holds δ hδ
  refine ⟨max C₀ 0, le_max_right _ _, fun ψ hψ hlap f u R B hB hm hf hfB hu ↦ ?_⟩
  have hψc := hψ.continuous
  obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hψc.continuousOn
  have hM : ∀ᵐ z, ‖f z‖ ≤ B * Real.exp (Mψ / 2) := by
    filter_upwards [hfB] with z hz
    by_cases hzR : R ≤ ‖z‖
    · rw [hf z hzR, norm_zero]; positivity
    have h1 : ψ z ≤ Mψ :=
      hMψ (mem_image_of_mem ψ (mem_closedBall_zero_iff.2 (not_le.1 hzR).le))
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hB)
  have hint := integrable_of_bounded_support hm hf hM
  -- choose a subsequence of the mollifications
  have hsel : ∀ k : ℕ, ∃ n, (∀ z, ‖molli f n z‖ * Real.exp (-ψ z / 2) ≤
        B * Real.exp (1 / (k + 1) / 2)) ∧
      wsq ψ (fun z ↦ molli f n z - f z) ≤ 2⁻¹ ^ k := fun k ↦
    ((eventually_norm_molli_le hψc hB hf hfB (ε := 1 / (k + 1)) (by positivity)).and
      ((tendsto_wsq_molli hψc hm hf hM).eventually_le_const
        (ENNReal.pow_pos (by simp) k))).exists
  choose n hn hn' using hsel
  have hmc : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (molli f (n k)) := fun k ↦
    (bumpN (n k)).hasCompactSupport_normed.contDiff_convolution_left _
      (bumpN (n k)).contDiff_normed hint.locallyIntegrable
  have hmcs : ∀ k, HasCompactSupport (molli f (n k)) := fun k ↦
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (R + 1)) fun z hz ↦ by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact molli_eq_zero hf _ hz.le
  have hwm : ∀ k, wsq ψ (molli f (n k)) < ∞ := fun k ↦
    wsq_lt_top_of_memLp ((continuous_expw hψc).mul (hmc k).continuous
      |>.memLp_of_hasCompactSupport (hmcs k).mul_left)
  choose v hv _ using fun k ↦ exists_canonical hψ hδ hlap
    (hmc k).continuous.aestronglyMeasurable (hwm k)
  have hpole : logPoleWeight ψ ∅ = ψ := by
    funext z; simp [logPoleWeight]
  have hbound : ∀ᵐ z, ∀ k, ‖v k z‖ * Real.exp (-supBall ψ 1 z / 2) ≤
      max C₀ 0 * (B * Real.exp (1 / (k + 1) / 2)) := by
    rw [ae_all_iff]
    intro k
    have h := hC₀ ψ ∅ hψ hlap (molli f (n k)) (v k) (B * Real.exp (1 / (k + 1) / 2)) (hmc k)
      (hmcs k) (by rw [hpole]; exact hn k) (by rw [hpole]; exact hv k)
    rw [hpole] at h
    filter_upwards [h] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- the solutions converge a.e.
  have hdiff : ∀ k, wsq ψ (fun z ↦ v k z - u z) ≤ ENNReal.ofReal δ⁻¹ * 2⁻¹ ^ k := fun k ↦ by
    have hm' := (hmc k).continuous.aestronglyMeasurable (μ := volume) |>.sub hm
    have h1 : wsq ψ (fun z ↦ molli f (n k) z - f z) < ∞ :=
      (hn' k).trans_lt (ENNReal.pow_lt_top (by simp))
    exact (wsq_le_of_canonical hψ hδ hlap hm' h1 (IsCanonical.sub hψc (hv k) hu)).trans
      (mul_le_mul_right (hn' k) _)
  have hmeas : ∀ k, AEMeasurable
      (fun z ↦ ENNReal.ofReal (‖v k z - u z‖ ^ 2 * Real.exp (-ψ z))) volume := fun k ↦
    ((((IsCanonical.aesm (hv k)).sub (IsCanonical.aesm hu)).norm.aemeasurable.pow_const 2).mul
      hψc.neg.rexp.aemeasurable).ennreal_ofReal
  have hsum : ∫⁻ z, ∑' k, ENNReal.ofReal (‖v k z - u z‖ ^ 2 * Real.exp (-ψ z)) ≠ ∞ := by
    rw [lintegral_tsum hmeas]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hdiff)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top
  have hae := ae_lt_top' (AEMeasurable.tsum hmeas) hsum
  filter_upwards [hae, hbound] with z hz hb
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
  have h2 : Tendsto (fun k ↦ ‖v k z - u z‖ ^ 2 * Real.exp (-ψ z)) atTop (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine h3.congr fun k ↦ ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have h4 : Tendsto (fun k ↦ v k z) atTop (𝓝 (u z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h5 := (h2.div_const (Real.exp (-ψ z))).sqrt
    rw [zero_div, Real.sqrt_zero] at h5
    refine h5.congr fun k ↦ ?_
    rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne', Real.sqrt_sq (norm_nonneg _)]
  have h6 : Tendsto (fun k : ℕ ↦ max C₀ 0 * (B * Real.exp (1 / (k + 1) / 2))) atTop
      (𝓝 (max C₀ 0 * (B * Real.exp (0 / 2)))) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2).rexp.const_mul B).const_mul _
  rw [zero_div, Real.exp_zero, mul_one] at h6
  exact le_of_tendsto_of_tendsto' (h4.norm.mul_const _) h6 hb

end Tesi.Interpolation
