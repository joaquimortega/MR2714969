/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Translations.KernelAux

/-!
# M05 Distributional Laplacian & Weyl Helpers (`BeurlingDensity.Translations.LaplaceAux`)

Fundamental solution identity for `phiKernel`, Weyl radial mollification,
and quadratic normalization.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Distributional Laplacian of `phiTrans` -/

lemma paperLap_eq_zero_of_notMem_tsupport {χ : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport χ) :
    paperLap χ z = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hz
  have h0 : paperLap (fun _ ↦ (0 : ℝ)) z = 0 := by
    simpa [paperLap_eq_boc_lap] using BOC.lap_const_mul_normSq 0 z
  exact (BOC.lap_congr hz).trans h0

lemma paperLap_re_holo {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    ContDiff ℝ 2 (fun z ↦ (H z).re) ∧ ∀ z : ℂ, BOC.lap (fun z ↦ (H z).re) z = 0 := by
  have hHC : ContDiff ℝ 2 H := (hH.contDiff (n := 2)).restrict_scalars ℝ
  have hre : ContDiff ℝ 2 (fun z ↦ (H z).re) := Complex.reCLM.contDiff.comp hHC
  refine ⟨hre, fun z ↦ ?_⟩
  apply Complex.ofReal_injective
  rw [← BOC.dz_dbar_cplx hre.contDiffAt]
  have hcplx : BOC.cplx (fun w ↦ (H w).re) = fun w ↦ (1 / 2 : ℂ) * (H w + conj (H w)) := by
    ext w; simp only [BOC.cplx]
    apply Complex.ext
    · simp; field_simp; ring
    · simp
  have hdbar : BOC.dbar (BOC.cplx (fun w ↦ (H w).re)) =
      fun w ↦ (1 / 2 : ℂ) * conj (deriv H w) := by
    ext w
    rw [hcplx]
    have hHw : DifferentiableAt ℝ H w := (hH w).restrictScalars ℝ
    have hcHw : DifferentiableAt ℝ (fun u ↦ conj (H u)) w := BOC.differentiableAt_conj hHw
    have hsum : DifferentiableAt ℝ (fun u ↦ H u + conj (H u)) w := hHw.add hcHw
    change BOC.dbar (fun w ↦ (1 / 2 : ℂ) * (fun u ↦ H u + conj (H u)) w) w = _
    rw [BOC.dbar_const_mul (1 / 2 : ℂ) hsum, BOC.dbar_add hHw hcHw,
      BOC.dbar_eq_zero_of_differentiableAt (hH w), BOC.dbar_conj hHw, BOC.dz_eq_deriv (hH w),
      zero_add]
  have hH' : Differentiable ℂ (deriv H) := fun w ↦ (hH.analyticAt w).deriv.differentiableAt
  rw [hdbar, BOC.dz_const_mul _ (BOC.differentiableAt_conj ((hH' z).restrictScalars ℝ)),
    BOC.dz_conj ((hH' z).restrictScalars ℝ), BOC.dbar_eq_zero_of_differentiableAt (hH' z)]
  simp

lemma integrable_log_norm_sub_mul_compact (w : ℂ) {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Integrable (fun z ↦ Real.log ‖z - w‖ * g z) volume := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R' : ℝ := max 1 (max R 0 + ‖w‖ + 1)
  have hR' : 1 ≤ R' := le_max_left 1 _
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuousOn
  have hKbd : ∀ z, |g z| ≤ max K 0 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · have hKz : |g z| ≤ K := by simpa [Real.norm_eq_abs] using hK z hz
      exact hKz.trans (le_max_left K 0)
    · have hnt : z ∉ tsupport g := fun h ↦ hz (hR h)
      rw [image_eq_zero_of_notMem_tsupport hnt, abs_zero]; exact le_max_right K 0
  have hsub : closedBall (0 : ℂ) R ⊆ ball w R' := fun z hz ↦ by
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_eq_norm]
    have hle : max R 0 + ‖w‖ + 1 ≤ R' := le_max_right 1 _
    calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
      _ ≤ max R 0 + ‖w‖ := by linarith [le_max_left R 0]
      _ < R' := by linarith
  have hlog_int : IntegrableOn (fun z : ℂ ↦ |Real.log ‖z - w‖|) (closedBall (0 : ℂ) R) volume := by
    refine IntegrableOn.mono_set ?_ hsub
    refine ⟨((continuous_abs (G := ℝ)).measurable.comp (Real.measurable_log.comp
      (continuous_norm.measurable.comp (measurable_id.sub_const w)))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc ∫⁻ z in ball w R', ENNReal.ofReal ‖|Real.log ‖z - w‖|‖
        = ∫⁻ z in ball w R', ENNReal.ofReal |Real.log ‖z - w‖| := by
          simp only [Real.norm_eq_abs, abs_abs]
      _ ≤ ENNReal.ofReal (2 * Real.pi + Real.pi * R' ^ 2 * Real.log R') :=
          lintegral_ball_abs_log_norm_sub_le w hR'
      _ < ∞ := ENNReal.ofReal_lt_top
  have hdom : Integrable (fun z ↦ (closedBall (0 : ℂ) R).indicator
      (fun u ↦ max K 0 * |Real.log ‖u - w‖|) z) volume :=
    IntegrableOn.integrable_indicator (hlog_int.const_mul (max K 0)) measurableSet_closedBall
  refine hdom.mono ((Real.measurable_log.comp
      (continuous_norm.measurable.comp (measurable_id.sub_const w))).mul
        hg.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  by_cases hz : z ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_mem hz, abs_of_nonneg (mul_nonneg (le_max_right K 0) (abs_nonneg _)),
      mul_comm (max K 0)]
    exact mul_le_mul_of_nonneg_left (hKbd z) (abs_nonneg _)
  · have hnt : z ∉ tsupport g := fun h ↦ hz (hR h)
    rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hnt, abs_zero, mul_zero]

/-- The regularized logarithm `½ log (‖z - w‖² + ε²)`. -/
def regLog (w : ℂ) (ε : ℝ) (z : ℂ) : ℝ := (1 / 2 : ℝ) * Real.log (‖z - w‖ ^ 2 + ε ^ 2)

/-- The rescaled Poisson-type kernel `1 / (2 (‖u‖² + 1)²)`. -/
def bumpKernel (u : ℂ) : ℝ := 1 / (2 * (‖u‖ ^ 2 + 1) ^ 2)

lemma contDiff_regLog (w : ℂ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (regLog w ε) := by
  have hn : ContDiff ℝ 2 (fun z : ℂ ↦ ‖z - w‖ ^ 2 + ε ^ 2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  exact contDiff_const.mul (hn.log fun z ↦ (by positivity : 0 < ‖z - w‖ ^ 2 + ε ^ 2).ne')

lemma lap_regLog (w : ℂ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    BOC.lap (regLog w ε) z = ε ^ 2 / (2 * (‖z - w‖ ^ 2 + ε ^ 2) ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log (t + ε ^ 2)
  have hne : ‖z - w‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hF_diff : ContDiffAt ℝ 2 F (‖z - w‖ ^ 2) :=
    contDiffAt_const.mul ((contDiffAt_id.add contDiffAt_const).log hne)
  have hLeq : regLog w ε = fun u ↦ F (‖u - w‖ ^ 2) := rfl
  rw [hLeq, BOC.lap_comp_sub (fun u ↦ F (‖u‖ ^ 2)) w z, BOC.lap_comp_normSq hF_diff]
  have hd1 : ∀ t, 0 < t + ε ^ 2 → HasDerivAt F ((1 / 2 : ℝ) * (t + ε ^ 2)⁻¹) t := fun t ht ↦ by
    have h := ((hasDerivAt_id' t).add_const (ε ^ 2)).log ht.ne'
    convert h.const_mul (1 / 2 : ℝ) using 1
    ring
  have hd2 : HasDerivAt (deriv F) (-(1 / (2 * (‖z - w‖ ^ 2 + ε ^ 2) ^ 2))) (‖z - w‖ ^ 2) := by
    have hev : deriv F =ᶠ[𝓝 (‖z - w‖ ^ 2)] fun t ↦ (1 / 2 : ℝ) * (t + ε ^ 2)⁻¹ := by
      have hopen : IsOpen {t : ℝ | 0 < t + ε ^ 2} :=
        isOpen_lt continuous_const (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds (by positivity : 0 < ‖z - w‖ ^ 2 + ε ^ 2)] with t ht
      exact (hd1 t ht).deriv
    have hd_inv : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t + ε ^ 2)⁻¹)
        (-(1 / (2 * (‖z - w‖ ^ 2 + ε ^ 2) ^ 2))) (‖z - w‖ ^ 2) := by
      have h := (((hasDerivAt_id' (‖z - w‖ ^ 2)).add_const (ε ^ 2)).inv hne).const_mul (1 / 2 : ℝ)
      convert h using 1; field_simp
    exact hd_inv.congr_of_eventuallyEq hev
  rw [(hd1 (‖z - w‖ ^ 2) (by positivity)).deriv, hd2.deriv]; field_simp; ring

/-- `∫ regLog_ε(z) Δχ(z) dz = ∫ χ(w + ε u) K(u) du`. -/
lemma integral_regLog_mul_lap (w : ℂ) {χ : ℂ → ℝ} (hχ2 : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, regLog w ε z * paperLap χ z = ∫ u : ℂ, χ (w + ε • u) * bumpKernel u := by
  have heq1 : ∫ z, regLog w ε z * paperLap χ z = ∫ z, χ z * BOC.lap (regLog w ε) z := by
    simpa only [paperLap_eq_boc_lap, mul_comm (regLog w ε _)] using
      (BOC.integral_mul_lap hχ2 hχc (contDiff_regLog w hε)).symm
  rw [heq1]
  simp_rw [lap_regLog w hε]
  rw [← integral_add_right_eq_self (fun z ↦ χ z * (ε ^ 2 / (2 * (‖z - w‖ ^ 2 + ε ^ 2) ^ 2))) w]
  simp_rw [add_sub_cancel_right]
  have hsmul := Measure.integral_comp_smul_of_nonneg volume
    (fun z : ℂ ↦ χ (z + w) * (ε ^ 2 / (2 * (‖z‖ ^ 2 + ε ^ 2) ^ 2))) ε (hR := hε.le)
  rw [Complex.finrank_real_complex, smul_eq_mul] at hsmul
  have hinv := congrArg (ε ^ 2 * ·) hsmul.symm
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hinv
  rw [hinv, ← integral_const_mul]
  congr 1; ext u
  rw [add_comm (ε • u) w, norm_smul, Real.norm_of_nonneg hε.le, mul_pow, bumpKernel]
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp [hε0]

/-- The antiderivative `-1/(2(t+1))` of `1/(2(t+1)²)`. -/
def negInvSucc (t : ℝ) : ℝ := -(1 / (2 * (t + 1)))

lemma hasDerivAt_negInvSucc {t : ℝ} (ht : 0 < t) :
    HasDerivAt negInvSucc (1 / (2 * (t + 1) ^ 2)) t := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have h := (((hasDerivAt_id' t).add_const 1).const_mul 2).inv (by positivity)
  convert h.neg using 1
  · ext s; simp [negInvSucc, one_div]
  · field_simp

lemma continuousWithinAt_negInvSucc : ContinuousWithinAt negInvSucc (Ici 0) 0 := by
  refine ContinuousAt.continuousWithinAt ?_
  unfold negInvSucc
  fun_prop (disch := norm_num)

lemma tendsto_negInvSucc : Tendsto negInvSucc atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 2 * (t + 1)) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two (tendsto_id.atTop_add tendsto_const_nhds)
  have h2 := h1.inv_tendsto_atTop.neg
  rw [neg_zero] at h2
  refine h2.congr fun t ↦ ?_
  simp [negInvSucc, one_div]

lemma integral_Ioi_inv_sq_succ : ∫ t in Ioi (0 : ℝ), 1 / (2 * (t + 1) ^ 2) = 1 / 2 := by
  simpa [negInvSucc] using integral_Ioi_of_hasDerivAt_of_nonneg continuousWithinAt_negInvSucc
    (fun t ht ↦ hasDerivAt_negInvSucc ht) (fun t _ ↦ by positivity) tendsto_negInvSucc

lemma integrableOn_Ioi_inv_sq_succ : IntegrableOn (fun t : ℝ ↦ 1 / (2 * (t + 1) ^ 2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg continuousWithinAt_negInvSucc
    (fun t ht ↦ hasDerivAt_negInvSucc ht) (fun t _ ↦ by positivity) tendsto_negInvSucc

lemma integrable_bumpKernel : Integrable bumpKernel volume := by
  change Integrable (fun u : ℂ ↦ 1 / (2 * (‖u‖ ^ 2 + 1) ^ 2)) volume
  simpa only [sub_zero] using BOC.integrable_comp_normSq_sub (0 : ℂ) integrableOn_Ioi_inv_sq_succ

lemma integral_bumpKernel : ∫ u : ℂ, bumpKernel u = Real.pi / 2 := by
  have h := BOC.integral_comp_normSq_sub (0 : ℂ) integrableOn_Ioi_inv_sq_succ
  simp only [sub_zero] at h
  rw [show bumpKernel = fun u : ℂ ↦ 1 / (2 * (‖u‖ ^ 2 + 1) ^ 2) from rfl, h,
    integral_Ioi_inv_sq_succ]
  ring

lemma bumpKernel_pos (u : ℂ) : 0 < bumpKernel u := by unfold bumpKernel; positivity

/-- Pointwise bound for the regularized logarithm on `‖z - w‖ ≤ R'`. -/
lemma abs_regLog_le {w z : ℂ} {ε R' : ℝ} (hzw : z ≠ w) (hz : ‖z - w‖ ≤ R')
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |regLog w ε z| ≤ |Real.log ‖z - w‖| + (1 / 2 : ℝ) * Real.log (R' ^ 2 + 1) := by
  have hzw_norm : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  have hlow : Real.log ‖z - w‖ ≤ regLog w ε z := by
    have : Real.log ‖z - w‖ = (1 / 2 : ℝ) * Real.log (‖z - w‖ ^ 2) := by
      rw [Real.log_pow, Nat.cast_ofNat]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (sq_pos_of_pos hzw_norm) (by linarith [sq_nonneg ε])) (by positivity)
  have hhigh : regLog w ε z ≤ (1 / 2 : ℝ) * Real.log (R' ^ 2 + 1) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    have h1 : ‖z - w‖ ^ 2 ≤ R' ^ 2 := by gcongr
    have h2 : ε ^ 2 ≤ 1 ^ 2 := by gcongr
    linarith
  have hlogpos : 0 ≤ (1 / 2 : ℝ) * Real.log (R' ^ 2 + 1) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg R']))
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log ‖z - w‖), abs_nonneg (Real.log ‖z - w‖)]

lemma tendsto_regLog {w z : ℂ} (hzw : z ≠ w) :
    Tendsto (fun ε : ℝ ↦ regLog w ε z) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log ‖z - w‖)) := by
  have hzw_norm : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  have ht1 : Tendsto (fun ε : ℝ ↦ ‖z - w‖ ^ 2 + ε ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (‖z - w‖ ^ 2 + 0 ^ 2)) :=
    (continuous_const.add (continuous_id.pow 2)).continuousWithinAt
  rw [zero_pow two_ne_zero, add_zero] at ht1
  have hlim := ((Real.continuousAt_log (sq_pos_of_pos hzw_norm).ne').tendsto.comp ht1).const_mul
    (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) * Real.log (‖z - w‖ ^ 2) = Real.log ‖z - w‖ := by
    rw [Real.log_pow, Nat.cast_ofNat]; ring
  rwa [heq] at hlim

/-- `∫ regLog_ε g → ∫ log ‖· - w‖ g` as `ε → 0⁺`, for `g` continuous with compact support. -/
lemma tendsto_integral_regLog_mul (w : ℂ) {g : ℂ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun ε : ℝ ↦ ∫ z, regLog w ε z * g z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, Real.log ‖z - w‖ * g z)) := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R' : ℝ := max 1 (max R 0 + ‖w‖ + 1)
  set c : ℝ := (1 / 2 : ℝ) * Real.log (R' ^ 2 + 1)
  have hboundL_int : Integrable (fun z ↦ |Real.log ‖z - w‖ * g z| + c * |g z|) volume :=
    (integrable_log_norm_sub_mul_compact w hg hgc).abs.add
      ((hg.integrable_of_hasCompactSupport hgc).abs.const_mul c)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hboundL_int ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ((contDiff_regLog w hε).continuous.mul hg).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with ε ⟨hε0, hε1⟩
    have hne_w : ({w} : Set ℂ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton w
    filter_upwards [hne_w] with z hzw
    have hzw_ne : z ≠ w := fun h ↦ hzw (mem_singleton_iff.mpr h)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hz : z ∈ tsupport g
    · have hz' := mem_closedBall_zero_iff.mp (hR hz)
      have hzR' : ‖z - w‖ ≤ R' := by
        calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
          _ ≤ max R 0 + ‖w‖ := by linarith [le_max_left R 0]
          _ ≤ R' := by linarith [le_max_right 1 (max R 0 + ‖w‖ + 1)]
      calc |regLog w ε z| * |g z|
          ≤ (|Real.log ‖z - w‖| + c) * |g z| :=
            mul_le_mul_of_nonneg_right (abs_regLog_le hzw_ne hzR' hε0 hε1.le) (abs_nonneg _)
        _ = |Real.log ‖z - w‖| * |g z| + c * |g z| := by ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · have hne_w : ({w} : Set ℂ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton w
    filter_upwards [hne_w] with z hzw
    exact (tendsto_regLog fun h ↦ hzw (mem_singleton_iff.mpr h)).mul_const (g z)

/-- `∫ χ(w + ε u) K(u) du → χ(w) ∫ K` as `ε → 0⁺`. -/
lemma tendsto_integral_comp_bumpKernel (w : ℂ) {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) :
    Tendsto (fun ε : ℝ ↦ ∫ u : ℂ, χ (w + ε • u) * bumpKernel u) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : ℂ, χ w * bumpKernel u)) := by
  obtain ⟨Kχ, hKχ⟩ := hχ.bounded_above_of_compact_support hχc
  refine tendsto_integral_filter_of_dominated_convergence (fun u : ℂ ↦ Kχ * bumpKernel u) ?_ ?_
    (integrable_bumpKernel.const_mul _) ?_
  · filter_upwards with ε
    exact ((hχ.comp (continuous_const.add (continuous_id.const_smul ε))).mul
      (by unfold bumpKernel; fun_prop (disch := intros; positivity))).aestronglyMeasurable
  · filter_upwards with ε; filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bumpKernel_pos u)]
    exact mul_le_mul_of_nonneg_right (by simpa using hKχ _) (bumpKernel_pos u).le
  · filter_upwards with u
    have ht : Tendsto (fun ε : ℝ ↦ w + ε • u) (𝓝[>] (0 : ℝ)) (𝓝 (w + (0 : ℝ) • u)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
    rw [zero_smul, add_zero] at ht
    exact (hχ.continuousAt.tendsto.comp ht).mul_const _

lemma integral_log_norm_sub_mul_lap (w : ℂ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) :
    (2 / Real.pi) * ∫ z, Real.log ‖z - w‖ * paperLap χ z = χ w := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hL_tendsto := tendsto_integral_regLog_mul w (continuous_paperLap hχ2)
    (hasCompactSupport_paperLap hχc)
  have hR_tendsto := tendsto_integral_comp_bumpKernel w hχ.continuous hχc
  have heq_fn : (fun ε : ℝ ↦ ∫ z, regLog w ε z * paperLap χ z) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ∫ u : ℂ, χ (w + ε • u) * bumpKernel u) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_regLog_mul_lap w hχ2 hχc hε
  have hRHS_val : ∫ u : ℂ, χ w * bumpKernel u = (Real.pi / 2) * χ w := by
    rw [integral_const_mul, integral_bumpKernel, mul_comm]
  rw [hRHS_val] at hR_tendsto
  have hlim_eq := tendsto_nhds_unique (hL_tendsto.congr' heq_fn) hR_tendsto
  rw [hlim_eq]; field_simp [Real.pi_pos.ne']

lemma integral_phiKernel_mul_lap {w : ℂ} (hw : w ≠ 0) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    (2 / Real.pi) * ∫ z, phiKernel z w * paperLap χ z = χ w := by
  let H : ℂ → ℂ := fun z ↦
    (-Real.log ‖w‖ : ℂ) + if 1 ≤ ‖w‖ then z / w + (1 / 2 : ℂ) * (z / w) ^ 2 else 0
  have hH : Differentiable ℂ H := by
    refine (differentiable_const _).add ?_
    split_ifs
    · exact (differentiable_id.div_const w).add
        (((differentiable_id.div_const w).pow 2).const_mul _)
    · exact differentiable_const 0
  obtain ⟨hH_smooth, hH_lap⟩ := paperLap_re_holo hH
  have hH_re : ∀ z : ℂ, (H z).re =
      -Real.log ‖w‖ + if 1 ≤ ‖w‖ then (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re else 0 := fun z ↦ by
    simp only [H, Complex.add_re]
    split_ifs <;> simp
  have hsplit : ∀ᵐ z ∂volume, phiKernel z w = Real.log ‖z - w‖ + (H z).re := by
    have hne_w : ({w} : Set ℂ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton w
    filter_upwards [hne_w] with z hzw
    have hzw_ne : z ≠ w := fun h ↦ hzw (mem_singleton_iff.mpr h)
    unfold phiKernel
    rw [hH_re]
    have h1 : 1 - z / w = -(z - w) / w := by field_simp [hw]; ring
    have hnz : ‖z - w‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hzw_ne)).ne'
    have hnw : ‖w‖ ≠ 0 := (norm_pos_iff.mpr hw).ne'
    rw [h1, norm_div, norm_neg, Real.log_div hnz hnw]
    ring
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hχlap_cont : Continuous (paperLap χ) := continuous_paperLap hχ2
  have hχlap_csupp : HasCompactSupport (paperLap χ) := hasCompactSupport_paperLap hχc
  have hH_int : ∫ z, (H z).re * paperLap χ z = 0 := by
    have h := BOC.integral_mul_lap hχ2 hχc hH_smooth
    have h1 : ∫ z, (H z).re * paperLap χ z = ∫ z, χ z * BOC.lap (fun u ↦ (H u).re) z := by
      simpa only [paperLap_eq_boc_lap, mul_comm] using h.symm
    rw [h1]; simp [hH_lap]
  have hlog_int : Integrable (fun z ↦ Real.log ‖z - w‖ * paperLap χ z) volume :=
    integrable_log_norm_sub_mul_compact w hχlap_cont hχlap_csupp
  have hH_mul_int : Integrable (fun z ↦ (H z).re * paperLap χ z) volume :=
    (hH_smooth.continuous.mul hχlap_cont).integrable_of_hasCompactSupport hχlap_csupp.mul_left
  have hcongr : ∫ z, phiKernel z w * paperLap χ z =
      ∫ z, (Real.log ‖z - w‖ + (H z).re) * paperLap χ z := by
    refine integral_congr_ae ?_
    filter_upwards [hsplit] with z hz
    rw [hz]
  rw [hcongr]
  simp_rw [add_mul]
  rw [integral_add hlog_int hH_mul_int, hH_int, add_zero]
  exact integral_log_norm_sub_mul_lap w hχ hχc

/-! ### Weyl's lemma for weakly harmonic functions & `exists_translation_holo` -/

lemma contDiff_and_lap_conv_eq_zero {u G : ℂ → ℝ} (hu : Continuous u)
    (hu_harm : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ z, u z * paperLap χ z = 0)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) (hrad : ∀ x, G (-x) = G x) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∫ w, u w * G (x - w)) ∧
      ∀ z : ℂ, paperLap (fun x ↦ ∫ w, u w * G (x - w)) z = 0 := by
  set v : ℂ → ℝ := fun x ↦ ∫ w, u w * G (x - w)
  have hG2 : ContDiff ℝ 2 G := hG.of_le (by simp)
  have heq : v = MeasureTheory.convolution u G (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext x; simp [v, MeasureTheory.convolution]
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := by
    rw [heq]
    exact hc.contDiff_convolution_right (n := (⊤ : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
      hu.locallyIntegrable hG
  have hv2 : ContDiff ℝ 2 v := hv_cd.of_le (by simp)
  refine ⟨hv_cd, fun z ↦ ?_⟩
  have hG1 : ∀ e : ℂ, ContDiff ℝ 1 (fun w ↦ fderiv ℝ G w e) := fun e ↦
    (hG2.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hGc1 : ∀ e : ℂ, HasCompactSupport (fun w ↦ fderiv ℝ G w e) := fun e ↦
    hc.fderiv_apply (𝕜 := ℝ) e
  have hfd_v : ∀ e : ℂ, (fun x ↦ fderiv ℝ v x e) = fun x ↦ ∫ w, u w * fderiv ℝ G (x - w) e :=
    fun e ↦ funext fun x ↦ fderiv_conv_apply hu (hG2.of_le (by norm_num)) hc x e
  have hv_da := BOC.differentiableAt_fderiv_of_contDiffAt (hv2.contDiffAt (x := z))
  have hG_da : ∀ w, DifferentiableAt ℝ (fderiv ℝ G) (z - w) := fun w ↦
    BOC.differentiableAt_fderiv_of_contDiffAt hG2.contDiffAt
  have hlap_v : paperLap v z = ∫ w, u w * paperLap G (z - w) := by
    rw [paperLap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← BOC.fderiv_fderiv_apply_const hv_da 1 1, ← BOC.fderiv_fderiv_apply_const hv_da I I,
      hfd_v 1, hfd_v I,
      fderiv_conv_apply hu (hG1 1) (hGc1 1) z 1,
      fderiv_conv_apply hu (hG1 I) (hGc1 I) z I]
    have hi : ∀ e : ℂ,
        Integrable (fun w ↦ u w * fderiv ℝ (fun y ↦ fderiv ℝ G y e) (z - w) e) := fun e ↦
      (hu.mul ((hG1 e).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
        |>.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((hasCompactSupport_sub_left ((hGc1 e).fderiv_apply (𝕜 := ℝ) e) z).mul_left)
    rw [← integral_add (hi 1) (hi I), ← integral_const_mul]
    congr 1; ext w
    rw [paperLap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← BOC.fderiv_fderiv_apply_const (hG_da w) 1 1,
      ← BOC.fderiv_fderiv_apply_const (hG_da w) I I]
    ring
  have heq1 : (fun w ↦ u w * paperLap G (z - w)) =
      fun w ↦ u w * paperLap (fun y ↦ G (y - z)) w := by
    ext w
    rw [paperLap_eq_boc_lap (fun y ↦ G (y - z)) w, BOC.lap_comp_sub,
      ← paperLap_eq_boc_lap, ← neg_sub z w, paperLap_even hG2 hrad]
  rw [hlap_v, heq1]
  exact hu_harm (fun w ↦ G (w - z)) (hG.comp (contDiff_id.sub contDiff_const))
    (hc.comp_homeomorph (Homeomorph.subRight z))

lemma smooth_harmonic_eq_re_holo {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v)
    (hlap : ∀ z : ℂ, paperLap v z = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ z : ℂ, (Q z).re = v z := by
  let g : ℂ → ℂ := fun z ↦ 2 * BOC.dz (BOC.cplx v) z
  have hdz_cd : ContDiff ℝ 1 (BOC.dz (BOC.cplx v)) := BOC.contDiff_dz (BOC.contDiff_cplx hv)
  have hg_R : Differentiable ℝ g := (hdz_cd.differentiable one_ne_zero).const_mul 2
  have hg_C : Differentiable ℂ g := fun z ↦ by
    rw [BOC.differentiableAt_iff_dbar_eq_zero (hg_R z)]
    change BOC.dbar (fun w ↦ 2 * BOC.dz (BOC.cplx v) w) z = 0
    rw [BOC.dbar_const_mul 2 (hdz_cd.differentiable one_ne_zero z),
      BOC.dbar_dz_cplx hv.contDiffAt, ← paperLap_eq_boc_lap, hlap z, Complex.ofReal_zero, mul_zero]
  obtain ⟨Q, hQ0, hQ_deriv⟩ := hg_C.isExactOn_univ.with_val_at 0 (v 0 : ℂ)
  have hQ_C : Differentiable ℂ Q := fun z ↦ (hQ_deriv z (mem_univ z)).differentiableAt
  refine ⟨Q, hQ_C, fun z ↦ ?_⟩
  let h : ℂ → ℝ := fun x ↦ (Q x).re - v x
  have hh_diff : Differentiable ℝ h :=
    (Complex.reCLM.differentiable.comp (hQ_C.restrictScalars ℝ)).sub
      (hv.differentiable (by norm_num))
  have hh_fderiv : ∀ x, fderiv ℝ h x = 0 := fun x ↦ by
    ext w
    have hdQ := Complex.reCLM.hasFDerivAt.comp x
      ((hQ_deriv x (mem_univ x)).hasFDerivAt.restrictScalars ℝ)
    have hdv : HasFDerivAt v (fderiv ℝ v x) x := (hv.differentiable (by norm_num) x).hasFDerivAt
    have hfd := (hdQ.sub hdv).fderiv
    change fderiv ℝ h x = _ at hfd
    rw [hfd, sub_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      BOC.fderiv_real_eq_two_re_dz v x w, zero_apply]
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, g]
    rw [mul_comm w, show (2 : ℂ) * BOC.dz (BOC.cplx v) x * w =
      ((2 : ℝ) : ℂ) * (BOC.dz (BOC.cplx v) x * w) by push_cast; ring,
      Complex.re_ofReal_mul, sub_self]
  have hconst := is_const_of_fderiv_eq_zero hh_diff hh_fderiv z 0
  have h0 : h 0 = 0 := by simp [h, hQ0]
  have hz : h z = 0 := hconst.trans h0
  exact sub_eq_zero.mp hz

lemma conv_kernel_eq_of_weakly_harmonic {u : ℂ → ℝ} (hu : Continuous u)
    (hu_harm : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∫ z, u z * paperLap χ z = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
      ∀ z : ℂ, (Q z).re = ∫ w, u w * BOC.kernel ((δ / 2) ^ 2) (δ ^ 2) (z - w) := by
  have ha : 0 < (δ / 2) ^ 2 := by positivity
  have hab : (δ / 2) ^ 2 < δ ^ 2 := by nlinarith
  have hcd := BOC.contDiff_kernel ((δ / 2) ^ 2) (δ ^ 2)
  have hcs := hasCompactSupport_kernel hab
  have hrad : ∀ x, BOC.kernel ((δ / 2) ^ 2) (δ ^ 2) (-x) =
      BOC.kernel ((δ / 2) ^ 2) (δ ^ 2) x := fun x ↦ by simp [BOC.kernel]
  obtain ⟨hv_cd, hv_lap⟩ := contDiff_and_lap_conv_eq_zero hu hu_harm hcd hcs hrad
  exact smooth_harmonic_eq_re_holo (hv_cd.of_le (by simp)) hv_lap

lemma conv_kernel_reproducing {v : ℂ → ℝ} {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hvQ : ∀ z, (Q z).re = v z) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ∫ w, v w * BOC.kernel ((δ / 2) ^ 2) (δ ^ 2) (z - w) = v z := by
  have ha : 0 < (δ / 2) ^ 2 := by positivity
  have hab : (δ / 2) ^ 2 < δ ^ 2 := by nlinarith
  set η : ℂ → ℝ := BOC.kernel ((δ / 2) ^ 2) (δ ^ 2)
  have hη_cont : Continuous η := (BOC.contDiff_kernel _ _).continuous
  have hη_cs : HasCompactSupport η := hasCompactSupport_kernel hab
  have hv_cont : Continuous v := by
    have : v = fun x ↦ (Q x).re := funext fun x ↦ (hvQ x).symm
    rw [this]; exact Complex.continuous_re.comp hQ.continuous
  have h_int1 : Integrable (fun w ↦ v w * η (z - w)) volume :=
    (hv_cont.mul (hη_cont.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_sub_left hη_cs z).mul_left
  have h_int2 : Integrable (fun w ↦ v z * η (z - w)) volume :=
    (continuous_const.mul (hη_cont.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_sub_left hη_cs z).mul_left
  have havg_v : ∀ r : ℝ, Real.circleAverage v z r = v z := fun r ↦ by
    have hci : CircleIntegrable Q z r := hQ.continuous.continuousOn.circleIntegrable'
    have h1 : Real.circleAverage v z r = Real.circleAverage (Complex.reCLM ∘ Q) z r := by
      refine Real.circleAverage_congr_sphere fun w _ ↦ ?_
      simp [hvQ w]
    rw [h1, Complex.reCLM.circleAverage_comp_comm hci,
      hQ.differentiableOn.diffContOnCl.circleAverage]
    simp [hvQ z]
  have havg_eq : ∀ r : ℝ, Real.circleAverage (fun w ↦ v w * η (z - w)) z r =
      Real.circleAverage (fun w ↦ v z * η (z - w)) z r := fun r ↦ by
    let c : ℝ := BOC.planeProfile ((δ / 2) ^ 2) (δ ^ 2) (r ^ 2) / Real.pi
    have hcongr1 : Real.circleAverage (fun w ↦ v w * η (z - w)) z r =
        Real.circleAverage (fun w ↦ c * v w) z r := by
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      rw [mem_sphere, dist_eq_norm] at hw
      have hn : ‖z - w‖ ^ 2 = r ^ 2 := by
        rw [norm_sub_rev, hw, sq_abs]
      simp [η, BOC.kernel, hn, c, mul_comm]
    have hcongr2 : Real.circleAverage (fun w ↦ v z * η (z - w)) z r =
        Real.circleAverage (fun _ ↦ c * v z) z r := by
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      rw [mem_sphere, dist_eq_norm] at hw
      have hn : ‖z - w‖ ^ 2 = r ^ 2 := by
        rw [norm_sub_rev, hw, sq_abs]
      simp [η, BOC.kernel, hn, c, mul_comm]
    rw [hcongr1, hcongr2, Real.circleAverage_const,
      show (fun w ↦ c * v w) = (fun w ↦ c • v w) from rfl,
      Real.circleAverage_fun_smul, smul_eq_mul, havg_v r]
  have hη_int1 : ∫ w, η (z - w) = 1 := by
    have heq : (fun w ↦ η (z - w)) = fun w ↦ η (w - z) := by
      ext w; simp [η, BOC.kernel, norm_sub_rev]
    rw [heq, integral_sub_right_eq_self η z, BOC.integral_kernel ha hab]
  rw [BOC.integral_eq_integral_circleAverage z h_int1]
  have h2 := BOC.integral_eq_integral_circleAverage z h_int2
  have h_eq_int : (∫ s in Ioi (0 : ℝ), (2 * Real.pi * s) •
      Real.circleAverage (fun w ↦ v w * η (z - w)) z s) =
      ∫ s in Ioi (0 : ℝ), (2 * Real.pi * s) •
        Real.circleAverage (fun w ↦ v z * η (z - w)) z s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [havg_eq s]
  rw [h_eq_int, ← h2, integral_const_mul, hη_int1, mul_one]

lemma conv_kernel_prod_integrable {u η₁ η₂ : ℂ → ℝ}
    (hu : Continuous u) (hη₁_cont : Continuous η₁) (hη₂_cont : Continuous η₂)
    {δ₁ δ₂ : ℝ} (hη₁_supp : ∀ w, δ₁ ≤ ‖w‖ → η₁ w = 0)
    (hη₂_supp : ∀ w, δ₂ ≤ ‖w‖ → η₂ w = 0) (z : ℂ) :
    Integrable (Function.uncurry fun y w ↦ u w * η₁ (y - w) * η₂ (z - y))
      (volume.prod volume) := by
  have hF_cont : Continuous (fun p : ℂ × ℂ ↦ u p.2 * η₁ (p.1 - p.2) * η₂ (z - p.1)) :=
    ((hu.comp continuous_snd).mul (hη₁_cont.comp (continuous_fst.sub continuous_snd))).mul
      (hη₂_cont.comp (continuous_const.sub continuous_fst))
  have hF_cs : HasCompactSupport (fun p : ℂ × ℂ ↦ u p.2 * η₁ (p.1 - p.2) * η₂ (z - p.1)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall z δ₂).prod (isCompact_closedBall z (δ₂ + δ₁))) fun p hp ↦ ?_
    by_contra hnp
    apply hp
    rw [mem_prod, not_and_or] at hnp
    rcases hnp with hp1 | hp2
    · rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hp1
      simp [hη₂_supp (z - p.1) hp1.le]
    · by_cases hp1 : p.1 ∈ closedBall z δ₂
      · rw [mem_closedBall, dist_eq_norm] at hp1
        rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hp2
        have hnorm : δ₁ ≤ ‖p.1 - p.2‖ := by
          have htri : ‖z - p.2‖ ≤ ‖z - p.1‖ + ‖p.1 - p.2‖ := by
            simpa [dist_eq_norm] using dist_triangle z p.1 p.2
          rw [norm_sub_rev z p.1] at htri
          linarith
        simp [hη₁_supp (p.1 - p.2) hnorm]
      · rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hp1
        simp [hη₂_supp (z - p.1) hp1.le]
  exact hF_cont.integrable_of_hasCompactSupport hF_cs

lemma conv_kernel_comm_gen {u η₁ η₂ : ℂ → ℝ}
    (hu : Continuous u) (hη₁_cont : Continuous η₁) (hη₂_cont : Continuous η₂)
    {δ₁ δ₂ : ℝ} (hη₁_supp : ∀ w, δ₁ ≤ ‖w‖ → η₁ w = 0)
    (hη₂_supp : ∀ w, δ₂ ≤ ‖w‖ → η₂ w = 0) (z : ℂ) :
    ∫ y, (∫ w, u w * η₁ (y - w)) * η₂ (z - y) =
      ∫ y, (∫ w, u w * η₂ (y - w)) * η₁ (z - y) := by
  have h_prod_int :=
    conv_kernel_prod_integrable hu hη₁_cont hη₂_cont hη₁_supp hη₂_supp z
  have h_prod_int' :=
    conv_kernel_prod_integrable hu hη₂_cont hη₁_cont hη₂_supp hη₁_supp z
  have hη_swap : ∀ w : ℂ, ∫ y, η₁ (y - w) * η₂ (z - y) = ∫ y, η₂ (y - w) * η₁ (z - y) := by
    intro w
    rw [← integral_add_right_eq_self (fun y ↦ η₁ (y - w) * η₂ (z - y)) (z + w),
      ← integral_neg_eq_self]
    congr 1; ext y
    have ha1 : -y + (z + w) - w = z - y := by ring
    have ha2 : z - (-y + (z + w)) = y - w := by ring
    rw [ha1, ha2, mul_comm]
  have h1_eq : (fun y ↦ (∫ w, u w * η₁ (y - w)) * η₂ (z - y)) =
      fun y ↦ ∫ w, u w * η₁ (y - w) * η₂ (z - y) := by
    ext y; rw [← integral_mul_const]
  have h2_eq : (fun y ↦ (∫ w, u w * η₂ (y - w)) * η₁ (z - y)) =
      fun y ↦ ∫ w, u w * η₂ (y - w) * η₁ (z - y) := by
    ext y; rw [← integral_mul_const]
  rw [h1_eq, h2_eq, integral_integral_swap h_prod_int, integral_integral_swap h_prod_int']
  congr 1; ext w
  have h_in1 : (fun y ↦ u w * η₁ (y - w) * η₂ (z - y)) =
      fun y ↦ u w * (η₁ (y - w) * η₂ (z - y)) := funext fun y ↦ by ring
  have h_in2 : (fun y ↦ u w * η₂ (y - w) * η₁ (z - y)) =
      fun y ↦ u w * (η₂ (y - w) * η₁ (z - y)) := funext fun y ↦ by ring
  rw [h_in1, h_in2, integral_const_mul, integral_const_mul, hη_swap w]

lemma conv_kernel_comm {u : ℂ → ℝ} (hu : Continuous u) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (z : ℂ) :
    ∫ y, (∫ w, u w * BOC.kernel ((δ₁ / 2) ^ 2) (δ₁ ^ 2) (y - w)) *
        BOC.kernel ((δ₂ / 2) ^ 2) (δ₂ ^ 2) (z - y) =
      ∫ y, (∫ w, u w * BOC.kernel ((δ₂ / 2) ^ 2) (δ₂ ^ 2) (y - w)) *
        BOC.kernel ((δ₁ / 2) ^ 2) (δ₁ ^ 2) (z - y) := by
  have h1 : (δ₁ / 2) ^ 2 < δ₁ ^ 2 := by nlinarith
  have h2 : (δ₂ / 2) ^ 2 < δ₂ ^ 2 := by nlinarith
  exact conv_kernel_comm_gen hu (BOC.contDiff_kernel _ _).continuous
    (BOC.contDiff_kernel _ _).continuous
    (fun w hw ↦ BOC.kernel_eq_zero h1 (pow_le_pow_left₀ hδ₁.le hw 2))
    (fun w hw ↦ BOC.kernel_eq_zero h2 (pow_le_pow_left₀ hδ₂.le hw 2)) z

/-! ### Quadratic normalization & weak-limit helpers -/

/-- On the circle of radius `r`, `phiKernel z` is a logarithm plus a harmonic polynomial part. -/
lemma phiKernel_eventuallyEq_log_add_poly {z : ℂ} {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in codiscreteWithin (sphere (0 : ℂ) |r|),
      phiKernel z w = (Real.log ‖w - z‖ - Real.log r) +
        (if 1 ≤ r then (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re else 0) := by
  have h_cod : {w : ℂ | w ≠ z} ∈ codiscreteWithin (sphere (0 : ℂ) |r|) := by
    rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
    intro w _
    refine ⟨Set.univ, univ_mem, (Set.finite_singleton z).subset ?_⟩
    intro y hy
    exact not_not.mp hy.2.2
  filter_upwards [h_cod, self_mem_codiscreteWithin (sphere (0 : ℂ) |r|)] with w hwz hw_sph
  rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hw_sph
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
  unfold phiKernel
  rw [hw_sph]
  have h1 : 1 - z / w = (w - z) / w := by field_simp [hw0]
  rw [h1, norm_div, hw_sph, Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hwz)).ne' hr.ne']

/-- The circle average of the real part of the polynomial part vanishes. -/
lemma circleAverage_re_poly {z : ℂ} {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun w ↦ (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re) 0 r = 0 := by
  let P : ℂ → ℂ := fun w ↦
    conj (z / (r ^ 2 : ℂ)) * w + (1 / 2 : ℂ) * (conj (z / (r ^ 2 : ℂ)) * w) ^ 2
  have hP : Differentiable ℂ P :=
    ((differentiable_const _).mul differentiable_id).add
      ((((differentiable_const _).mul differentiable_id).pow 2).const_mul _)
  have hP_re : EqOn (fun w ↦ (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re)
      (fun w ↦ (P w).re) (sphere 0 |r|) := by
    intro w hw
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hw
    have hw_conj : w * conj w = (r ^ 2 : ℂ) := by
      rw [Complex.mul_conj', hw]
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hconj0 : conj w ≠ 0 := by
      intro h; apply hw0; simpa using congrArg conj h
    have hzw : z / w = (z / (r ^ 2 : ℂ)) * conj w := by
      rw [← hw_conj]
      field_simp [hw0, hconj0]
    have hP_conj : (P w).re = (conj (P w)).re := (Complex.conj_re _).symm
    dsimp only
    rw [hP_conj]
    congr 1
    simp only [P, map_add, map_mul, map_pow, conj_conj, hzw]
    have hhalf : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      apply Complex.ext <;> simp
    rw [hhalf]
  rw [Real.circleAverage_congr_sphere hP_re]
  have hci_P : CircleIntegrable P 0 r := hP.continuous.continuousOn.circleIntegrable'
  have h1 : Real.circleAverage (fun w ↦ (P w).re) 0 r =
      Complex.reCLM (Real.circleAverage P 0 r) := by
    change Real.circleAverage (Complex.reCLM ∘ P) 0 r = _
    exact Complex.reCLM.circleAverage_comp_comm hci_P
  rw [h1, hP.differentiableOn.diffContOnCl.circleAverage]
  simp [P]

lemma circleIntegrable_ite_poly (z : ℂ) {r : ℝ} (hr : 0 < r) :
    CircleIntegrable (fun w ↦ if 1 ≤ r then (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re else 0) 0 r := by
  split_ifs
  · refine ContinuousOn.circleIntegrable hr.le fun w hw ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    exact (Complex.continuous_re.continuousAt.comp
      (((continuousAt_const.div continuousAt_id hw0).add
        (continuousAt_const.mul
          ((continuousAt_const.div continuousAt_id hw0).pow 2))))).continuousWithinAt
  · exact circleIntegrable_const 0 0 r

/-- Circle averages of `phiKernel z`: `Φ(z, ·)` averages to `log⁺ (|z| / r)` on `|w| = r`. -/
lemma circleAverage_phiKernel (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (phiKernel z) 0 r = Real.posLog (r⁻¹ * ‖z‖) := by
  have hci_log : CircleIntegrable (fun w ↦ Real.log ‖w - z‖ - Real.log r) 0 r :=
    (MeromorphicOn.circleIntegrable_log_norm
      (fun _ _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)).sub
      (circleIntegrable_const _ 0 r)
  have hpoly_if : Real.circleAverage
      (fun w ↦ if 1 ≤ r then (z / w + (1 / 2 : ℂ) * (z / w) ^ 2).re else 0) 0 r = 0 := by
    split_ifs
    · exact circleAverage_re_poly hr
    · exact Real.circleAverage_const 0 0 r
  rw [Real.circleAverage_congr_codiscreteWithin (phiKernel_eventuallyEq_log_add_poly hr) hr.ne',
    Real.circleAverage_fun_add hci_log (circleIntegrable_ite_poly z hr),
    Real.circleAverage_fun_sub
      (MeromorphicOn.circleIntegrable_log_norm (f := fun w : ℂ ↦ w - z)
        fun _ _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)
      (circleIntegrable_const _ 0 r),
    Real.circleAverage_const, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
    hpoly_if, add_zero, add_sub_cancel_left]
  simp

/-- The antiderivative of `2π r log (a / r)`. -/
def radialF (a r : ℝ) : ℝ := 2 * Real.pi * ((r ^ 2 / 2) * Real.log (a / r) + r ^ 2 / 4)

lemma hasDerivAt_radialF {a : ℝ} (ha : 0 < a) {r : ℝ} (hr0 : 0 < r) :
    HasDerivAt (radialF a) (2 * Real.pi * r * Real.log (a / r)) r := by
  change HasDerivAt (fun r ↦ 2 * Real.pi * ((r ^ 2 / 2) * Real.log (a / r) + r ^ 2 / 4)) _ r
  have hlog : HasDerivAt (fun x ↦ Real.log (a / x)) (-r⁻¹) r := by
    have hdiv : HasDerivAt (fun x : ℝ ↦ a / x) (-a / r ^ 2) r := by
      convert (hasDerivAt_inv hr0.ne').const_mul a using 1
      · ext x; simp [div_eq_mul_inv]
      · field_simp
    convert hdiv.log (div_pos ha hr0).ne' using 1
    field_simp [ha.ne', hr0.ne']
  have hr2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := by
    convert (hasDerivAt_pow 2 r).div_const 2 using 1; ring
  have h1 := hr2.mul hlog
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (r / 2) r := by
    convert (hasDerivAt_pow 2 r).div_const 4 using 1; ring
  convert (h1.add h2).const_mul (2 * Real.pi) using 1
  field_simp [hr0.ne']
  ring

lemma tendsto_radialF_zero {a : ℝ} (ha : 0 < a) : Tendsto (radialF a) (𝓝[>] 0) (𝓝 0) := by
  have hlog_sub : ∀ᶠ r in 𝓝[>] (0 : ℝ), radialF a r =
      2 * Real.pi *
        ((r ^ 2 / 2) * Real.log a - (1 / 2 : ℝ) * (Real.log r * r ^ 2) + r ^ 2 / 4) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [radialF]
    rw [Real.log_div ha.ne' hr.ne']
    ring
  have hlim_log : Tendsto (fun r : ℝ ↦ Real.log r * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_two] using tendsto_log_mul_rpow_nhdsGT_zero two_pos
  have hlim0 : Tendsto (fun r : ℝ ↦ 2 * Real.pi *
      ((r ^ 2 / 2) * Real.log a - (1 / 2 : ℝ) * (Real.log r * r ^ 2) + r ^ 2 / 4))
      (𝓝[>] 0) (𝓝 (2 * Real.pi * ((0 ^ 2 / 2) * Real.log a - (1 / 2 : ℝ) * 0 + 0 ^ 2 / 4))) := by
    refine Tendsto.const_mul _ (((((tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.pow 2).div_const 2).continuousAt).mul_const _).sub
      (hlim_log.const_mul _)).add
      (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.pow 2).div_const 4).continuousAt)))
  simp only [zero_pow two_ne_zero, zero_div, zero_mul, mul_zero, sub_zero, add_zero] at hlim0
  exact hlim0.congr' (hlog_sub.mono fun _ hr ↦ hr.symm)

lemma tendsto_radialF_self {a : ℝ} (ha : 0 < a) :
    Tendsto (radialF a) (𝓝[<] a) (𝓝 (2 * Real.pi * (a ^ 2 / 4))) := by
  have hcont : ContinuousAt (radialF a) a := by
    refine ContinuousAt.mul continuousAt_const
      (ContinuousAt.add ?_ ((continuous_id.pow 2).div_const 4).continuousAt)
    refine ContinuousAt.mul ((continuous_id.pow 2).div_const 2).continuousAt ?_
    exact (Real.continuousAt_log (div_pos ha ha).ne').comp
      (continuousAt_const.div continuousAt_id ha.ne')
  have hval : radialF a a = 2 * Real.pi * (a ^ 2 / 4) := by simp [radialF, div_self ha.ne']
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

lemma intervalIntegrable_radial {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun r : ℝ ↦ 2 * Real.pi * r * Real.log (a / r)) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ 2 * Real.pi * r * Real.log (a / r))
      (volume.restrict (Ioo 0 a)) :=
    ((continuous_const.mul continuous_id).measurable.mul
      (Real.measurable_log.comp (measurable_const.div measurable_id))).aestronglyMeasurable
  have hfin : volume (Ioo (0 : ℝ) a) ≠ ⊤ := by simp [Real.volume_Ioo]
  refine Integrable.mono' (integrableOn_const (hs := hfin) (C := 2 * Real.pi * a)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 : 0 < r := hr.1
  have h1ar : 1 ≤ a / r := (one_le_div hr0).mpr hr.2.le
  have hlog_nn : 0 ≤ Real.log (a / r) := Real.log_nonneg h1ar
  have hlog_le : Real.log (a / r) ≤ a / r - 1 := Real.log_le_sub_one_of_pos (div_pos ha hr0)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg Real.two_pi_pos.le hr0.le) hlog_nn)]
  have hr_le : r * Real.log (a / r) ≤ a := by
    calc r * Real.log (a / r) ≤ r * (a / r - 1) := by gcongr
      _ = a - r := by field_simp [hr0.ne']
      _ ≤ a := by linarith
  calc 2 * Real.pi * r * Real.log (a / r)
      = 2 * Real.pi * (r * Real.log (a / r)) := by ring
    _ ≤ 2 * Real.pi * a := by gcongr

lemma integral_radial_log {a : ℝ} (ha : 0 < a) :
    ∫ r in (0 : ℝ)..a, 2 * Real.pi * r * Real.log (a / r) = 2 * Real.pi * (a ^ 2 / 4) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha
    (fun r hr ↦ hasDerivAt_radialF ha hr.1) (intervalIntegrable_radial ha)
    (tendsto_radialF_zero ha) (tendsto_radialF_self ha), sub_zero]

lemma phiTrans_volume_zero (z : ℂ) : (2 / Real.pi) * ∫ w, phiKernel z w = ‖z‖ ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp [phiKernel]
  set a : ℝ := ‖z‖
  have ha : 0 < a := norm_pos_iff.mpr hz
  have havg : ∀ r : ℝ, 0 < r → Real.circleAverage (phiKernel z) 0 r = Real.posLog (r⁻¹ * a) :=
    fun r hr ↦ circleAverage_phiKernel z hr
  rw [BOC.integral_eq_integral_circleAverage (0 : ℂ) (integrable_phiKernel_volume z)]
  have hcongr : EqOn (fun r ↦ (2 * Real.pi * r) • Real.circleAverage (phiKernel z) 0 r)
      (fun r ↦ (Ioo 0 a).indicator (fun r ↦ 2 * Real.pi * r * Real.log (a / r)) r) (Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    dsimp only
    rw [smul_eq_mul, havg r hr0]
    by_cases hra : r < a
    · rw [indicator_of_mem (⟨hr0, hra⟩ : r ∈ Ioo 0 a), Real.posLog_eq_log]
      · congr 1; rw [inv_mul_eq_div]
      · rw [abs_of_nonneg (by positivity), inv_mul_eq_div, one_le_div hr0]; exact hra.le
    · push Not at hra
      rw [indicator_of_notMem (fun (h : r ∈ Ioo 0 a) ↦ not_le_of_gt h.2 hra),
        (Real.posLog_eq_zero_iff _).mpr, mul_zero]
      rw [abs_mul, abs_inv, abs_of_pos hr0, abs_of_nonneg (norm_nonneg z)]
      exact inv_mul_le_one_of_le₀ hra hr0.le
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    integral_radial_log ha]
  have ha2 : a ^ 2 = ‖z‖ ^ 2 := rfl
  rw [ha2]
  field_simp [Real.pi_pos.ne']
  ring


end BD
