/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Kernel
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.Conformal.Laplacian
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log
public import AnalysisToolkit.Complex.Polar
public import AnalysisToolkit.Weights.Averages
public import AnalysisToolkit.Weights.LocalApprox

/-!
# Jensen formulas for weights and functions (blueprint M13, part B)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex InnerProductSpace AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate Laplacian Real

namespace FRS.Disc

/-- The integral over a subset of the disc for `areaDisc`, as a Lebesgue integral. -/
private theorem setIntegral_areaDisc {s : Set ℂ} (hs : MeasurableSet s) (hs1 : s ⊆ 𝔻)
    (f : ℂ → ℝ) :
    ∫ w in s, f w ∂areaDisc = ∫ w in s, 4 * (1 - ‖w‖ ^ 2)⁻¹ ^ 2 * f w := by
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by fun_prop
  rw [areaDisc, Measure.restrict_smul, integral_smul_nnreal_measure, hyperbolicArea,
    restrict_withDensity hs, Measure.restrict_restrict_of_subset hs1,
    integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), NNReal.smul_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg (1 - ‖w‖ ^ 2)⁻¹), smul_eq_mul]
  push_cast
  ring

/-- On a smaller disc a measure with `μ ≤ C • areaDisc` is bounded by a multiple of the
Lebesgue measure. -/
theorem restrict_le_volume {C : ℝ≥0} {μ : Measure ℂ} (hC : μ ≤ C • areaDisc) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ M : ℝ≥0, μ.restrict (ball 0 t) ≤ M • volume := by
  refine ⟨C * 4 * ((1 - t ^ 2)⁻¹ ^ 2).toNNReal, ?_⟩
  have hsub : ball (0 : ℂ) t ⊆ ball 0 1 := ball_subset_ball ht.2.le
  have h1 : hyperbolicArea.restrict (ball 0 t) ≤
      ENNReal.ofReal ((1 - t ^ 2)⁻¹ ^ 2) • volume := by
    rw [hyperbolicArea, restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict_of_subset hsub]
    refine (withDensity_mono (g := fun _ ↦ ENNReal.ofReal ((1 - t ^ 2)⁻¹ ^ 2))
      ((ae_restrict_mem measurableSet_ball).mono fun w hw ↦ ?_)).trans ?_
    · have hw' := mem_ball_zero_iff.1 hw
      have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h2 : ‖w‖ ^ 2 ≤ t ^ 2 := by gcongr
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) ?_ 2)
      exact inv_anti₀ h0 (by linarith)
    · rw [withDensity_const]
      exact Measure.le_iff'.2 fun s ↦ mul_le_mul_right (Measure.restrict_le_self s) _
  refine Measure.le_iff.2 fun s _ ↦ ?_
  have h2 : μ.restrict (ball 0 t) s ≤ (C • areaDisc).restrict (ball 0 t) s :=
    Measure.restrict_mono subset_rfl hC s
  refine h2.trans ?_
  rw [Measure.restrict_smul, areaDisc, Measure.restrict_smul]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine (mul_le_mul_right (mul_le_mul_right (h1 s) _) _).trans_eq ?_
  simp only [smul_apply, smul_eq_mul, ENNReal.coe_mul, ENNReal.ofReal]
  ring

/-- The logarithmic kernel is integrable for a measure with bounded density on a disc. -/
theorem integrable_log_norm_sub {M : ℝ≥0} {ν : Measure ℂ} {t : ℝ}
    (hM : ν ≤ M • volume) (hν : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) t) (z : ℂ) :
    Integrable (fun w ↦ Real.log ‖z - w‖) ν := by
  have h : IntegrableOn (fun w ↦ Real.log ‖z - w‖) (closedBall 0 t) :=
    (TauCeti.locallyIntegrable_log_norm_sub z).integrableOn_isCompact (isCompact_closedBall _ _)
  have h2 : ν ≤ M • volume.restrict (closedBall 0 t) := by
    have h3 : ν.restrict (closedBall 0 t) = ν :=
      Measure.restrict_eq_self_of_ae_mem (hν.mono fun w hw ↦ ball_subset_closedBall hw)
    conv_lhs => rw [← h3]
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono subset_rfl hM
  exact h.of_measure_le_smul (c := (M : ℝ≥0∞)) ENNReal.coe_ne_top h2

/-- The logarithmic potential of a measure with bounded density on a disc is continuous. -/
private theorem continuous_logPotential {M : ℝ≥0} {ν : Measure ℂ} [IsFiniteMeasure ν] {t : ℝ}
    (hM : ν ≤ M • volume) (hν : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) t) :
    Continuous fun z ↦ ∫ w, Real.log ‖z - w‖ ∂ν := by
  set δ : ℕ → ℝ := fun n ↦ 1 / (n + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ1 : ∀ n, δ n ≤ 1 := fun n ↦ by
    rw [hδ]
    exact div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  set P : ℕ → ℂ → ℝ := fun n z ↦ ∫ w, Real.log (max ‖z - w‖ (δ n)) ∂ν with hP
  set e : ℕ → ℂ → ℝ := fun n u ↦ Real.log (max ‖u‖ (δ n)) - Real.log ‖u‖ with he
  have hbound : ∀ n (z0 : ℂ), ∀ z ∈ ball z0 1, ∀ w ∈ ball (0 : ℂ) t,
      ‖Real.log (max ‖z - w‖ (δ n))‖ ≤
        |Real.log (δ n)| + |Real.log (‖z0‖ + 1 + t + 1)| := by
    intro n z0 z hz w hw
    have h1 : max ‖z - w‖ (δ n) ≤ ‖z0‖ + 1 + t + 1 := by
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hw
      have h2 := norm_le_norm_add_norm_sub' z z0
      have h3 := norm_sub_le z w
      have h4 := hδ1 n
      have h5 := norm_nonneg z0
      have h6 := norm_nonneg w
      exact max_le (by linarith) (by linarith)
    have h7 := Real.log_le_log (hδ0 n) (le_max_right ‖z - w‖ (δ n))
    have h8 := Real.log_le_log (lt_max_of_lt_right (hδ0 n)) h1
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (δ n)), abs_nonneg (Real.log (‖z0‖ + 1 + t + 1))]
    · linarith [le_abs_self (Real.log (‖z0‖ + 1 + t + 1)), abs_nonneg (Real.log (δ n))]
  have hmeas : ∀ n (z : ℂ), AEStronglyMeasurable (fun w ↦ Real.log (max ‖z - w‖ (δ n))) ν :=
    fun n z ↦ (by fun_prop : Measurable _).aestronglyMeasurable
  have hPi : ∀ n z, Integrable (fun w ↦ Real.log (max ‖z - w‖ (δ n))) ν := fun n z ↦
    .of_bound (hmeas n z) _ (hν.mono fun w hw ↦ hbound n z z (mem_ball_self one_pos) w hw)
  have hPc : ∀ n, Continuous (P n) := by
    intro n
    refine continuous_iff_continuousAt.2 fun z0 ↦ ?_
    refine continuousAt_of_dominated
      (bound := fun _ ↦ |Real.log (δ n)| + |Real.log (‖z0‖ + 1 + t + 1)|)
      (.of_forall fun z ↦ hmeas n z) ?_ (integrable_const _) (.of_forall fun w ↦ ?_)
    · filter_upwards [ball_mem_nhds z0 one_pos] with z hz
      exact hν.mono fun w hw ↦ hbound n z0 z hz w hw
    · have hc : Continuous fun z : ℂ ↦ max ‖z - w‖ (δ n) := by fun_prop
      exact (hc.log fun z ↦ (lt_max_of_lt_right (hδ0 n)).ne').continuousAt
  -- the error of the truncation
  set g : ℂ → ℝ := (ball (0 : ℂ) 1).indicator fun u ↦ |Real.log ‖u‖| with hg
  have hgi : Integrable g := by
    refine (integrable_indicator_iff measurableSet_ball).2 ?_
    have : IntegrableOn (fun u : ℂ ↦ Real.log ‖u‖) (closedBall 0 1) :=
      TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall _ _)
    exact (this.mono_set ball_subset_closedBall).norm
  have heg : ∀ n u, u ≠ 0 → ‖e n u‖ ≤ g u := by
    intro n u hu0
    by_cases h : δ n ≤ ‖u‖
    · simp only [he, max_eq_left h, sub_self, norm_zero, hg]
      exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) u
    have h' : ‖u‖ < δ n := not_le.1 h
    have hu : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (h'.trans_le (hδ1 n))
    rw [hg, indicator_of_mem hu]
    simp only [he, max_eq_right h'.le, Real.norm_eq_abs]
    have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have h1 := Real.log_le_log h0 h'.le
    have h2 := Real.log_nonpos (hδ0 n).le (hδ1 n)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  have hei : ∀ n, Integrable (e n) := fun n ↦
    hgi.mono' (by fun_prop : Measurable (e n)).aestronglyMeasurable
      ((volume.ae_ne (0 : ℂ)).mono (heg n))
  have hE : Tendsto (fun n ↦ ∫ u, ‖e n u‖) atTop (𝓝 0) := by
    rw [← integral_zero ℂ ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence g
      (fun n ↦ (hei n).norm.aestronglyMeasurable) hgi
      (fun n ↦ (volume.ae_ne (0 : ℂ)).mono fun u hu ↦ by rw [norm_norm]; exact heg n u hu) ?_
    filter_upwards [volume.ae_ne (0 : ℂ)] with u hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (norm_pos_iff.2 hu))] with n hn
    simp only [he, max_eq_left (show δ n ≤ ‖u‖ from hn.le), sub_self, norm_zero]
  have hunif : TendstoUniformly P (fun z ↦ ∫ w, Real.log ‖z - w‖ ∂ν) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    have hME : Tendsto (fun n ↦ (M : ℝ) * ∫ u, ‖e n u‖) atTop (𝓝 0) := by
      simpa using hE.const_mul (M : ℝ)
    filter_upwards [hME.eventually (gt_mem_nhds hε)] with n hn z
    have hi := integrable_log_norm_sub hM hν z
    have hvol : Integrable (fun w ↦ ‖e n (z - w)‖) volume := (hei n).norm.comp_sub_left z
    rw [dist_comm, dist_eq_norm, hP, ← integral_sub (hPi n z) hi]
    refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans ?_) hn
    have hsm : Integrable (fun w ↦ ‖e n (z - w)‖) (M • volume) := by
      rw [← Measure.coe_nnreal_smul] at *
      exact hvol.smul_measure ENNReal.coe_ne_top
    refine (integral_mono_measure hM (.of_forall fun _ ↦ norm_nonneg _) hsm).trans_eq ?_
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      integral_sub_left_eq_self (fun u ↦ ‖e n u‖)]
  exact hunif.continuous (Frequently.of_forall hPc)

/-- The Green function of `ball 0 t` is symmetric. -/
private theorem Gt_comm (t : ℝ) (z w : ℂ) : Gt t z w = Gt t w z := by
  have h : ‖(t : ℂ) ^ 2 - conj w * z‖ = ‖(t : ℂ) ^ 2 - conj z * w‖ := by
    rw [← Complex.norm_conj]
    simp [mul_comm]
  rw [Gt, Gt, h, norm_sub_rev z w]

/-- The numerator of the Green function does not vanish inside the disc. -/
theorem sq_sub_conj_mul_ne_zero {t : ℝ} {z w : ℂ} (hz : ‖z‖ < t) (hw : ‖w‖ ≤ t) :
    (t : ℂ) ^ 2 - conj w * z ≠ 0 := by
  have ht : 0 < t := (norm_nonneg z).trans_lt hz
  intro h
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_pow, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg ht.le] at h1
  have h2 : ‖w‖ * ‖z‖ ≤ t * ‖z‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg z)
  have h3 : t * ‖z‖ < t * t := mul_lt_mul_of_pos_left hz ht
  nlinarith

/-- The Green function split into its three logarithms, away from the pole. -/
theorem Gt_eq {t : ℝ} {z w : ℂ} (hz : ‖z‖ < t) (hw : ‖w‖ ≤ t) (h : z ≠ w) :
    Gt t z w = Real.log ‖(t : ℂ) ^ 2 - conj w * z‖ - Real.log t - Real.log ‖z - w‖ := by
  have ht : 0 < t := (norm_nonneg z).trans_lt hz
  have h1 : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  rw [Gt, Real.log_div (norm_ne_zero_iff.2 (sq_sub_conj_mul_ne_zero hz hw))
    (mul_ne_zero ht.ne' h1), Real.log_mul ht.ne' h1]
  ring

/-- The Green function of `ball 0 t` is nonnegative. -/
theorem Gt_nonneg {t : ℝ} {z w : ℂ} (hz : ‖z‖ < t) (hw : ‖w‖ < t) : 0 ≤ Gt t z w := by
  have ht : 0 < t := (norm_nonneg z).trans_lt hz
  rcases eq_or_ne z w with rfl | h
  · simp [Gt]
  have h1 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  refine Real.log_nonneg ((one_le_div (mul_pos ht h1)).2 ?_)
  refine (sq_le_sq₀ (mul_nonneg ht.le h1.le) (norm_nonneg _)).1 ?_
  have key : ‖(t : ℂ) ^ 2 - conj w * z‖ ^ 2 - (t * ‖z - w‖) ^ 2 =
      (t ^ 2 - ‖z‖ ^ 2) * (t ^ 2 - ‖w‖ ^ 2) := by
    rw [mul_pow]
    simp only [Complex.sq_norm]
    simp only [Complex.normSq_apply, pow_two, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : 0 ≤ t ^ 2 - ‖z‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg z) hz.le 2
    linarith
  have h3 : 0 ≤ t ^ 2 - ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg w) hw.le 2
    linarith
  have := mul_nonneg h2 h3
  linarith

/-- The average over a circle of `log ‖· - w‖`. -/
theorem circleAverage_log_norm_sub {s : ℝ} (hs : 0 < s) (w : ℂ) :
    Real.circleAverage (fun z ↦ Real.log ‖z - w‖) 0 s = Real.log (max s ‖w‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hs.ne', zero_sub, norm_neg,
    Real.posLog_eq_log_max_one (by positivity),
    ← Real.log_mul hs.ne' (lt_max_of_lt_left one_pos).ne', mul_max_of_nonneg _ _ hs.le, mul_one,
    mul_inv_cancel_left₀ hs.ne']

/-- The average over a circle of the Green function with a pole inside `ball 0 t`. -/
theorem circleAverage_Gt {t s : ℝ} (hs : 0 < s) (hst : s < t) {w : ℂ} (hw : ‖w‖ < t) :
    CircleIntegrable (fun z ↦ Gt t z w) 0 s ∧
      Real.circleAverage (fun z ↦ Gt t z w) 0 s = Real.log t - Real.log (max s ‖w‖) := by
  have ht : 0 < t := hs.trans hst
  set g : ℂ → ℝ := fun z ↦ Real.log ‖(t : ℂ) ^ 2 - conj w * z‖ with hg
  set k : ℂ → ℝ := fun z ↦ Real.log ‖z - w‖ with hk
  have han : ∀ z ∈ closedBall (0 : ℂ) |s|, HarmonicAt g z := by
    intro z hz
    rw [abs_of_pos hs, mem_closedBall_zero_iff] at hz
    exact AnalyticAt.harmonicAt_log_norm (by fun_prop)
      (sq_sub_conj_mul_ne_zero (hz.trans_lt hst) hw.le)
  have hgi : CircleIntegrable g 0 s := by
    refine ContinuousOn.circleIntegrable' fun z hz ↦ ?_
    exact (han z (sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  have hki : CircleIntegrable k 0 s :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun z ↦ z - w) fun z _ ↦ by fun_prop
  have hci : CircleIntegrable (fun _ : ℂ ↦ Real.log t) 0 s := circleIntegrable_const _ _ _
  have hae : ∀ᵐ θ : ℝ, circleMap 0 s θ ≠ w := by
    have := ((countable_singleton w).preimage_circleMap 0 hs.ne').ae_notMem volume
    filter_upwards [this] with θ hθ using hθ
  have heq : ∀ᵐ θ : ℝ, Gt t (circleMap 0 s θ) w =
      ((g - fun _ : ℂ ↦ Real.log t) - k : ℂ → ℝ) (circleMap 0 s θ) := by
    filter_upwards [hae] with θ hθ
    have h1 : ‖circleMap 0 s θ‖ < t := by
      rw [norm_circleMap_zero, abs_of_pos hs]; exact hst
    exact Gt_eq h1 hw.le hθ
  have hi := (hgi.sub hci).sub hki
  refine ⟨?_, ?_⟩
  · refine IntervalIntegrable.congr_ae hi (ae_restrict_of_ae ?_)
    filter_upwards [heq] with θ hθ using hθ.symm
  have h1 : Real.circleAverage (fun z ↦ Gt t z w) 0 s =
      Real.circleAverage ((g - fun _ : ℂ ↦ Real.log t) - k) 0 s := by
    rw [Real.circleAverage, Real.circleAverage]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [heq] with θ hθ _ using hθ
  have hg0 : Real.circleAverage g 0 s = 2 * Real.log t := by
    rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq han]
    simp [hg, Real.norm_of_nonneg ht.le, Real.log_pow]
  rw [h1, Real.circleAverage_sub (hgi.sub hci) hki, Real.circleAverage_sub hgi hci, hg0,
    Real.circleAverage_const, hk, circleAverage_log_norm_sub hs]
  ring

/-- For `w` in the closed disc of radius `t`, the point `conj w * z / t²` has modulus at most
`‖z‖ / t`. -/
private theorem norm_conj_mul_div_sq_le {t : ℝ} (ht : 0 < t) (z : ℂ) {w : ℂ} (hw : ‖w‖ ≤ t) :
    ‖conj w * z / (t : ℂ) ^ 2‖ ≤ ‖z‖ / t := by
  rw [norm_div, norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht.le, div_le_div_iff₀ (pow_pos ht 2) ht]
  have := mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg z) ht.le)
  nlinarith

/-- The argument of the logarithm of the holomorphic potential avoids the branch cut. -/
private theorem one_sub_conj_mul_mem_slitPlane {t : ℝ} {z w : ℂ} (hz : ‖z‖ < t) (hw : ‖w‖ ≤ t) :
    1 - conj w * z / (t : ℂ) ^ 2 ∈ slitPlane := by
  have ht : 0 < t := (norm_nonneg z).trans_lt hz
  have h1 : ‖conj w * z / (t : ℂ) ^ 2‖ < 1 :=
    (norm_conj_mul_div_sq_le ht z hw).trans_lt ((div_lt_one ht).2 hz)
  refine Or.inl ?_
  rw [sub_re, one_re]
  linarith [re_le_norm (conj w * z / (t : ℂ) ^ 2)]

/-- The logarithm of the holomorphic potential is integrable for a finite measure on
`ball 0 t`. -/
private theorem integrable_log_one_sub_conj_mul {t : ℝ} {ν : Measure ℂ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) t) {z : ℂ} (hz : ‖z‖ < t) :
    Integrable (fun w ↦ Complex.log (1 - conj w * z / (t : ℂ) ^ 2)) ν := by
  have hres : ν.restrict (closedBall 0 t) = ν :=
    Measure.restrict_eq_self_of_ae_mem (hν.mono fun w hw ↦ ball_subset_closedBall hw)
  have hc : ContinuousOn (fun w ↦ Complex.log (1 - conj w * z / (t : ℂ) ^ 2)) (closedBall 0 t) :=
    ContinuousOn.clog (by fun_prop) fun w hw ↦
      one_sub_conj_mul_mem_slitPlane hz (mem_closedBall_zero_iff.1 hw)
  have := hc.integrableOn_compact (μ := ν) (isCompact_closedBall _ _)
  rwa [IntegrableOn, hres] at this

/-- The logarithmic potential of the factors `1 - conj w * z / t²` is holomorphic in
`ball 0 t`. -/
private theorem differentiableOn_integral_log_one_sub_conj_mul {t : ℝ} (ht0 : 0 < t)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) t) :
    DifferentiableOn ℂ (fun z ↦ ∫ w, Complex.log (1 - conj w * z / (t : ℂ) ^ 2) ∂ν)
      (ball 0 t) := by
  intro z0 hz0
  have hz0' := mem_ball_zero_iff.1 hz0
  obtain ⟨r, hr0, hrt⟩ := exists_between hz0'
  set L : ℂ → ℂ → ℂ := fun z w ↦ Complex.log (1 - conj w * z / (t : ℂ) ^ 2)
  set L' : ℂ → ℂ → ℂ := fun z w ↦ -(conj w / (t : ℂ) ^ 2) / (1 - conj w * z / (t : ℂ) ^ 2)
    with hL'
  have hball : ∀ z ∈ ball z0 (r - ‖z0‖), ‖z‖ < r := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    linarith [norm_le_norm_add_norm_sub' z z0]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := L) (F' := L')
    (x₀ := z0) (s := ball z0 (r - ‖z0‖)) (bound := fun _ ↦ t / t ^ 2 / (1 - r / t))
    (ball_mem_nhds z0 (sub_pos.2 hr0)) ?_ (integrable_log_one_sub_conj_mul hν hz0') ?_ ?_
    (integrable_const _) ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · exact .of_forall fun z ↦ (by fun_prop : Measurable (L z)).aestronglyMeasurable
  · exact (by fun_prop : Measurable (L' z0)).aestronglyMeasurable
  · filter_upwards [hν] with w hw z hz
    have hw' := (mem_ball_zero_iff.1 hw).le
    have h1 : 0 < 1 - r / t := sub_pos.2 ((div_lt_one ht0).2 hrt)
    have h2 : 1 - r / t ≤ ‖1 - conj w * z / (t : ℂ) ^ 2‖ := by
      have h3 := (norm_conj_mul_div_sq_le ht0 z hw').trans
        (div_le_div_of_nonneg_right (hball z hz).le ht0.le)
      have h4 := norm_sub_norm_le (1 : ℂ) (conj w * z / (t : ℂ) ^ 2)
      rw [norm_one] at h4
      linarith
    rw [hL']
    simp only
    rw [norm_div, norm_neg, norm_div, Complex.norm_conj, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
    exact div_le_div₀ (by positivity)
      (div_le_div_of_nonneg_right hw' (by positivity)) h1 h2
  · filter_upwards [hν] with w hw z hz
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 - conj w * z / (t : ℂ) ^ 2)
        (-(conj w / (t : ℂ) ^ 2)) z := by
      simpa using (((hasDerivAt_id z).const_mul (conj w)).div_const ((t : ℂ) ^ 2)).const_sub 1
    exact h1.clog (one_sub_conj_mul_mem_slitPlane ((hball z hz).trans hrt)
      (mem_ball_zero_iff.1 hw).le)

/-- The potential of the numerators of the Green function is, up to a constant, the real part of
the holomorphic potential. -/
private theorem integral_log_norm_sq_sub_conj_mul {t : ℝ} (ht0 : 0 < t) {ν : Measure ℂ}
    [IsFiniteMeasure ν] (hν : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) t) {z : ℂ} (hz : ‖z‖ < t) :
    Integrable (fun w ↦ Real.log ‖(t : ℂ) ^ 2 - conj w * z‖) ν ∧
      ∫ w, Real.log ‖(t : ℂ) ^ 2 - conj w * z‖ ∂ν =
        (∫ w, Complex.log (1 - conj w * z / (t : ℂ) ^ 2) ∂ν).re +
          Real.log (t ^ 2) * ν.real univ := by
  have htC : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 ht0.ne')
  have hL := integrable_log_one_sub_conj_mul hν hz
  have hre : Integrable (fun w ↦ (Complex.log (1 - conj w * z / (t : ℂ) ^ 2)).re) ν := hL.re
  have heq : ∀ᵐ w ∂ν, Real.log ‖(t : ℂ) ^ 2 - conj w * z‖ =
      (Complex.log (1 - conj w * z / (t : ℂ) ^ 2)).re + Real.log (t ^ 2) := by
    filter_upwards [hν] with w hw
    have hw' := (mem_ball_zero_iff.1 hw).le
    have h1 : 1 - conj w * z / (t : ℂ) ^ 2 ≠ 0 :=
      slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane hz hw')
    have h2 : (t : ℂ) ^ 2 - conj w * z = (t : ℂ) ^ 2 * (1 - conj w * z / (t : ℂ) ^ 2) := by
      field_simp
    rw [h2, norm_mul, Real.log_mul (norm_ne_zero_iff.2 htC) (norm_ne_zero_iff.2 h1),
      log_re, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, add_comm]
  refine ⟨(hre.add (integrable_const _)).congr (heq.mono fun w hw ↦ hw.symm), ?_⟩
  rw [integral_congr_ae heq, integral_add hre (integrable_const _), integral_const]
  have h3 := integral_re hL
  simp only [RCLike.re_to_complex] at h3
  rw [h3, smul_eq_mul, mul_comm (ν.real univ)]

/-- B1: on a smaller disc a weight plus the Green potential of its measure is the real part of a
holomorphic function. -/
theorem greenRep {C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : AnalysisToolkit.IsSubharmonicWeight 𝔻 φ μ) (hC : μ ≤ C • areaDisc) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 t) ∧ ∀ z ∈ ball (0 : ℂ) t,
      (H z).re = φ z + (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) t, Gt t z w ∂μ := by
  have hsub : ball (0 : ℂ) t ⊆ 𝔻 := ball_subset_ball ht.2.le
  have hμ : μ (ball 0 t) ≠ ∞ :=
    ((measure_mono ball_subset_closedBall).trans_lt (h.measure_lt_top _
      (closedBall_subset_ball ht.2) (isCompact_closedBall _ _))).ne
  set ν := μ.restrict (ball 0 t)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hμ
  have hν : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) t := ae_restrict_mem measurableSet_ball
  obtain ⟨M, hM⟩ := restrict_le_volume hC ht
  have hne : ∀ z : ℂ, ∀ᵐ w ∂ν, z ≠ w := by
    intro z
    have h0 : ν {z} = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
      (h.measure_singleton isOpen_ball z)) zero_le
    filter_upwards [compl_mem_ae_iff.2 h0] with w hw using fun e ↦ hw e.symm
  obtain ⟨H₀, hH₀, hae⟩ := h.exists_harmonicOnNhd_sub_ae_eq hsub hμ
  obtain ⟨H₁, hH₁, hH₁re⟩ := hH₀.exists_analyticOnNhd_ball_re_eq
  have ht0 := ht.1
  -- the two potentials
  set F : ℂ → ℂ := fun z ↦ ∫ w, Complex.log (1 - conj w * z / (t : ℂ) ^ 2) ∂ν
  have hFd : DifferentiableOn ℂ F (ball 0 t) :=
    differentiableOn_integral_log_one_sub_conj_mul ht0 hν
  set P : ℂ → ℝ := fun z ↦ ∫ w, Real.log ‖z - w‖ ∂ν
  set Q : ℂ → ℝ := fun z ↦ (F z).re + Real.log (t ^ 2) * ν.real univ with hQ
  have hQi : ∀ z ∈ ball (0 : ℂ) t,
      Integrable (fun w ↦ Real.log ‖(t : ℂ) ^ 2 - conj w * z‖) ν ∧
        ∫ w, Real.log ‖(t : ℂ) ^ 2 - conj w * z‖ ∂ν = Q z := fun z hz ↦
    integral_log_norm_sq_sub_conj_mul ht0 hν (mem_ball_zero_iff.1 hz)
  have hPi : ∀ z, Integrable (fun w ↦ Real.log ‖z - w‖) ν := integrable_log_norm_sub hM hν
  have hG : ∀ z ∈ ball (0 : ℂ) t,
      ∫ w, Gt t z w ∂ν = Q z - Real.log t * ν.real univ - P z := by
    intro z hz
    have heq : ∀ᵐ w ∂ν, Gt t z w =
        Real.log ‖(t : ℂ) ^ 2 - conj w * z‖ - Real.log t - Real.log ‖z - w‖ := by
      filter_upwards [hν, hne z] with w hw hw'
      exact Gt_eq (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hw).le hw'
    have hi : Integrable
        (fun w ↦ Real.log ‖(t : ℂ) ^ 2 - conj w * z‖ - Real.log t) ν :=
      (hQi z hz).1.sub (integrable_const _)
    rw [integral_congr_ae heq, integral_sub hi (hPi z),
      integral_sub (hQi z hz).1 (integrable_const _), integral_const, (hQi z hz).2,
      smul_eq_mul, mul_comm]
  set H : ℂ → ℂ := fun z ↦
    H₁ z + ((2 * π)⁻¹ : ℝ) * (F z - (Real.log 2 * ν.real univ : ℝ)) with hH
  have hHd : DifferentiableOn ℂ H (ball 0 t) :=
    hH₁.differentiableOn.add ((hFd.sub_const _).const_mul _)
  have hHre : ∀ z ∈ ball (0 : ℂ) t,
      (H z).re = H₀ z + (2 * π)⁻¹ * ((F z).re - Real.log 2 * ν.real univ) := by
    intro z hz
    have : (H₁ z).re = H₀ z := hH₁re hz
    rw [hH]
    simp only [add_re, re_ofReal_mul, sub_re, ofReal_re, this]
  refine ⟨H, hHd, fun z hz ↦ ?_⟩
  -- equality almost everywhere, then everywhere by continuity
  have hcontR : ContinuousOn (fun z ↦ (H z).re) (ball 0 t) :=
    continuous_re.comp_continuousOn hHd.continuousOn
  have hcontL : ContinuousOn (fun z ↦ φ z + (2 * π)⁻¹ *
      (Q z - Real.log t * ν.real univ - P z)) (ball 0 t) := by
    have hQc : ContinuousOn Q (ball 0 t) :=
      (continuous_re.comp_continuousOn hFd.continuousOn).add continuousOn_const
    exact (h.continuousOn.mono hsub).add (continuousOn_const.mul
      ((hQc.sub continuousOn_const).sub (continuous_logPotential hM hν).continuousOn))
  have haeq : (fun z ↦ (H z).re) =ᵐ[volume.restrict (ball 0 t)]
      fun z ↦ φ z + (2 * π)⁻¹ * (Q z - Real.log t * ν.real univ - P z) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with y hy hyD
    have h1 : ∫ w, Real.log (‖y - w‖ / (2 * t)) ∂ν =
        P y - Real.log (2 * t) * ν.real univ := by
      have heq : ∀ᵐ w ∂ν, Real.log (‖y - w‖ / (2 * t)) =
          Real.log ‖y - w‖ - Real.log (2 * t) := by
        filter_upwards [hne y] with w hw
        rw [Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hw)) (by positivity)]
      rw [integral_congr_ae heq, integral_sub (hPi y) (integrable_const _), integral_const,
        smul_eq_mul, mul_comm (ν.real univ)]
    rw [h1] at hy
    rw [hHre y hyD]
    have h2 : (F y).re = Q y - Real.log (t ^ 2) * ν.real univ := by rw [hQ]; ring
    rw [h2, Real.log_pow]
    rw [Real.log_mul two_ne_zero ht0.ne'] at hy
    push_cast
    linear_combination -hy
  have := Measure.eqOn_open_of_ae_eq haeq isOpen_ball hcontR hcontL hz
  simp only at this
  rw [this, hG z hz]

/-- By Fubini, the average over a circle of the Green potential of a measure in `ball 0 t` is the
integral of the averages of the Green function. -/
private theorem circleAverage_integral_Gt {t s : ℝ} (hs0 : 0 < s) (hst : s < t) {ν : Measure ℂ}
    [IsFiniteMeasure ν] (hν : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) t) :
    Integrable (fun w ↦ Real.log t - Real.log (max s ‖w‖)) ν ∧
      Real.circleAverage (fun z ↦ ∫ w, Gt t z w ∂ν) 0 s =
        ∫ w, (Real.log t - Real.log (max s ‖w‖)) ∂ν := by
  set a : ℂ → ℝ := fun w ↦ Real.log t - Real.log (max s ‖w‖) with ha
  have ha0 : ∀ w ∈ ball (0 : ℂ) t, ‖a w‖ ≤ Real.log t - Real.log s := by
    intro w hw
    have h1 := Real.log_le_log (lt_max_of_lt_left hs0)
      (max_le hst.le (mem_ball_zero_iff.1 hw).le)
    have h2 := Real.log_le_log hs0 (le_max_left s ‖w‖)
    rw [ha, Real.norm_of_nonneg (by linarith)]
    linarith
  have hai : Integrable a ν :=
    .of_bound (by fun_prop : Measurable a).aestronglyMeasurable _ (hν.mono ha0)
  have hGm : Measurable (Function.uncurry fun (θ : ℝ) (w : ℂ) ↦ Gt t (circleMap 0 s θ) w) := by
    unfold Function.uncurry Gt
    fun_prop
  have hprod : Integrable (Function.uncurry fun (θ : ℝ) (w : ℂ) ↦ Gt t (circleMap 0 s θ) w)
      ((volume.restrict (uIoc 0 (2 * π))).prod ν) := by
    refine (integrable_prod_iff' hGm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hν] with w hw
      exact intervalIntegrable_iff.1
        (circleAverage_Gt hs0 hst (mem_ball_zero_iff.1 hw)).1
    have heq : ∀ᵐ w ∂ν, ∫ θ in uIoc 0 (2 * π), ‖Gt t (circleMap 0 s θ) w‖ = 2 * π * a w := by
      filter_upwards [hν] with w hw
      have h1 := (circleAverage_Gt hs0 hst (mem_ball_zero_iff.1 hw)).2
      rw [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at h1
      rw [uIoc_of_le Real.two_pi_pos.le, ha]
      refine (integral_congr_ae (.of_forall fun θ ↦ Real.norm_of_nonneg ?_)).trans h1
      refine Gt_nonneg ?_ (mem_ball_zero_iff.1 hw)
      rwa [norm_circleMap_zero, abs_of_pos hs0]
    exact (hai.const_mul _).congr (heq.mono fun w hw ↦ hw.symm)
  refine ⟨hai, ?_⟩
  have h1 : ∫ θ in (0 : ℝ)..(2 * π), ∫ w, Gt t (circleMap 0 s θ) w ∂ν =
      ∫ w, (∫ θ in (0 : ℝ)..(2 * π), Gt t (circleMap 0 s θ) w) ∂ν :=
    intervalIntegral_integral_swap hprod
  have h2 : ∀ᵐ w ∂ν, ∫ θ in (0 : ℝ)..(2 * π), Gt t (circleMap 0 s θ) w = 2 * π * a w := by
    filter_upwards [hν] with w hw
    have h3 := (circleAverage_Gt hs0 hst (mem_ball_zero_iff.1 hw)).2
    rwa [Real.circleAverage, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at h3
  rw [Real.circleAverage, h1, integral_congr_ae h2, integral_const_mul, smul_eq_mul,
    inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- B2: Jensen's formula for a weight. -/
theorem jensen_weight {C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : AnalysisToolkit.IsSubharmonicWeight 𝔻 φ μ) (hC : μ ≤ C • areaDisc) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    Real.circleAverage φ 0 s - φ 0 =
      (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ := by
  obtain ⟨t, hst, ht1⟩ := exists_between hs.2
  have hs0 := hs.1
  have ht0 : 0 < t := hs0.trans hst
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  obtain ⟨H, hH, hHφ⟩ := greenRep h hC ht
  have hμ : μ (ball 0 t) ≠ ∞ :=
    ((measure_mono ball_subset_closedBall).trans_lt (h.measure_lt_top _
      (closedBall_subset_ball ht.2) (isCompact_closedBall _ _))).ne
  set ν := μ.restrict (ball 0 t)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hμ
  have hν : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) t := ae_restrict_mem measurableSet_ball
  obtain ⟨M, hM⟩ := restrict_le_volume hC ht
  have hne0 : ∀ᵐ w ∂ν, w ≠ (0 : ℂ) := by
    have h0 : ν {0} = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
      (h.measure_singleton isOpen_ball 0)) zero_le
    filter_upwards [compl_mem_ae_iff.2 h0] with w hw using hw
  set U : ℂ → ℝ := fun z ↦ ∫ w, Gt t z w ∂ν with hU
  have hsph : sphere (0 : ℂ) |s| ⊆ ball 0 t := by
    rw [abs_of_pos hs0]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball hst)
  have hharm : ∀ z ∈ closedBall (0 : ℂ) |s|, HarmonicAt (fun z ↦ (H z).re) z := by
    intro z hz
    rw [abs_of_pos hs0] at hz
    exact (hH.analyticAt (isOpen_ball.mem_nhds (closedBall_subset_ball hst hz))).harmonicAt_re
  have hφi : CircleIntegrable φ 0 s :=
    ContinuousOn.circleIntegrable' (h.continuousOn.mono (hsph.trans (ball_subset_ball ht1.le)))
  have hUi : CircleIntegrable ((2 * π)⁻¹ • U) 0 s := by
    have hc : ContinuousOn (fun z ↦ (H z).re - φ z) (sphere 0 |s|) := fun z hz ↦
      (((hharm z (sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt).sub
        (h.continuousOn.mono (hsph.trans (ball_subset_ball ht1.le)) z hz))
    refine ContinuousOn.circleIntegrable' (hc.congr fun z hz ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, hU]
    rw [hHφ z (hsph hz), add_sub_cancel_left]
  -- the average of the potential, by Fubini
  set a : ℂ → ℝ := fun w ↦ Real.log t - Real.log (max s ‖w‖) with ha
  obtain ⟨hai, havg⟩ : Integrable a ν ∧ Real.circleAverage U 0 s = ∫ w, a w ∂ν :=
    circleAverage_integral_Gt hs0 hst hν
  have hlog : Integrable (fun w : ℂ ↦ Real.log ‖w‖) ν := by
    simpa using integrable_log_norm_sub hM hν 0
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) t := mem_ball_self ht0
  have hU0 : U 0 = ∫ w, (Real.log t - Real.log ‖w‖) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hν, hne0] with w hw hw0
    rw [Gt_eq (by simpa using ht0) (mem_ball_zero_iff.1 hw).le hw0.symm]
    simp [Real.norm_of_nonneg ht0.le, Real.log_pow]
    ring
  have hmean : Real.circleAverage φ 0 s + (2 * π)⁻¹ * Real.circleAverage U 0 s =
      φ 0 + (2 * π)⁻¹ * U 0 := by
    have h1 : Real.circleAverage (fun z ↦ (H z).re) 0 s =
        Real.circleAverage (φ + (2 * π)⁻¹ • U) 0 s := by
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hHφ z (hsph hz)
    rw [Real.circleAverage_add hφi hUi, Real.circleAverage_smul, smul_eq_mul,
      InnerProductSpace.HarmonicOnNhd.circleAverage_eq hharm] at h1
    rw [← h1]
    exact hHφ 0 h0D
  have hfinal : U 0 - Real.circleAverage U 0 s = ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ := by
    have h1 : Integrable (fun w : ℂ ↦ Real.log t - Real.log ‖w‖) ν :=
      (integrable_const _).sub hlog
    rw [hU0, havg, ← integral_sub h1 hai]
    have h2 : μ.restrict (ball 0 s) = ν.restrict (ball 0 s) :=
      (Measure.restrict_restrict_of_subset (ball_subset_ball hst.le)).symm
    conv_rhs => rw [h2, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [hne0] with w hw0
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
    by_cases hw : w ∈ ball (0 : ℂ) s
    · rw [indicator_of_mem hw, ha, Real.log_div hs0.ne' hw'.ne']
      simp only [max_eq_left (mem_ball_zero_iff.1 hw).le]
      ring
    · rw [indicator_of_notMem hw, ha]
      simp only [max_eq_right (not_lt.1 (mt mem_ball_zero_iff.2 hw))]
      ring
  rw [← hfinal]
  linear_combination hmean

/-- A function with the circle averages of `Gt (tR R) · ζ` in the disc of radius `tR R`: a
difference of two truncated Green functions with pole at the origin. It is supported in that disc
and its integral is explicit. -/
private theorem exists_radial_Gt {R : ℝ} (hR : 0 < R) {ζ : ℂ} (hζ : ‖ζ‖ < tR R) :
    ∃ g : ℂ → ℝ, Integrable g areaDisc ∧
      ∫ w, g w ∂areaDisc =
        4 * π * Real.log (Real.cosh (R / 2) / Real.cosh (dd 0 ζ / 2)) ∧
      (∀ w : ℂ, ‖w‖ < tR R → 0 < ‖w‖ → g w = Real.log (tR R) - Real.log (max ‖w‖ ‖ζ‖)) ∧
      ∫ w in ball (0 : ℂ) (tR R), g w ∂areaDisc = ∫ w, g w ∂areaDisc := by
  have ht1 : tR R < 1 := Real.tanh_lt_one _
  have ht0 : 0 < tR R := (norm_nonneg ζ).trans_lt hζ
  have hζ1 : ‖ζ‖ < 1 := hζ.trans ht1
  set t := tR R
  set d := dd 0 ζ with hd
  have htd : Real.tanh (d / 2) = ‖ζ‖ := tanh_dd_zero_div_two hζ1
  have h0𝔻 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hpos : ∀ {r : ℝ}, 0 < r → Integrable (fun w ↦ gR r (dd 0 w)) areaDisc ∧
      ∫ w, gR r (dd 0 w) ∂areaDisc = 4 * π * Real.log (Real.cosh (r / 2)) := fun hr ↦
    ⟨integrable_gR hr h0𝔻, integral_gR hr h0𝔻⟩
  set k : ℂ → ℝ := fun w ↦ if ζ = 0 then 0 else gR d (dd 0 w) with hk
  have hkI : Integrable k areaDisc ∧
      ∫ w, k w ∂areaDisc = 4 * π * Real.log (Real.cosh (d / 2)) := by
    by_cases h : ζ = 0
    · have : d = 0 := by rw [hd, dd_zero_left, h, norm_zero, Real.artanh_zero, mul_zero]
      simp [hk, h, this]
    · have : 0 < d := by
        have := Real.artanh_pos ⟨norm_pos_iff.2 h, hζ1⟩
        rw [hd, dd_zero_left]
        linarith
      simp only [hk, ite_eq_right h]
      exact hpos this
  set g : ℂ → ℝ := fun w ↦ gR R (dd 0 w) - k w with hg
  have hval : ∀ w : ℂ, ‖w‖ < 1 → gR R (dd 0 w) = max 0 (Real.log t - Real.log ‖w‖) :=
    fun w hw ↦ gR_dd_zero_of_norm_lt R hw
  have hkval : ∀ w : ℂ, ‖w‖ < 1 → ζ ≠ 0 →
      k w = max 0 (Real.log ‖ζ‖ - Real.log ‖w‖) := fun w hw hz ↦ by
    simp only [hk, ite_eq_right hz]
    rw [gR_dd_zero_of_norm_lt d hw, tR, htd]
  refine ⟨g, (hpos hR).1.sub hkI.1, ?_, fun w hw hw0 ↦ ?_, ?_⟩
  · simp only [hg]
    rw [integral_sub (hpos hR).1 hkI.1, (hpos hR).2, hkI.2,
      Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
    ring
  · have hw1 := hw.trans ht1
    simp only [hg, hval w hw1]
    rw [max_eq_right (sub_nonneg.2 (Real.log_le_log hw0 hw.le))]
    by_cases hz : ζ = 0
    · simp [hk, hz]
    rw [hkval w hw1 hz]
    have hz0 : 0 < ‖ζ‖ := norm_pos_iff.2 hz
    rcases le_total ‖ζ‖ ‖w‖ with h2 | h2
    · rw [max_eq_left (sub_nonpos.2 (Real.log_le_log hz0 h2)), max_eq_left h2, sub_zero]
    · rw [max_eq_right (sub_nonneg.2 (Real.log_le_log hw0 h2)), max_eq_right h2]
      ring
  · refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_mem_areaDisc] with w hw hwt
    have hw1 := mem_ball_zero_iff.1 hw
    have h1 : t ≤ ‖w‖ := not_lt.1 (mt mem_ball_zero_iff.2 hwt)
    have : 0 < ‖w‖ := ht0.trans_le h1
    have h2 : Real.log t ≤ Real.log ‖w‖ := Real.log_le_log ht0 h1
    have h3 : k w = 0 := by
      by_cases hz : ζ = 0
      · simp [hk, hz]
      rw [hkval w hw1 hz]
      exact max_eq_left (sub_nonpos.2 (Real.log_le_log (norm_pos_iff.2 hz)
        (hζ.le.trans h1)))
    simp only [hg, h3, sub_zero, hval w hw1]
    exact max_eq_left (sub_nonpos.2 h2)

/-- The Green function of `ball 0 t` with a given pole is integrable on the disc of radius
`t`. -/
private theorem integrableOn_Gt {t : ℝ} (ht1 : t < 1) {ζ : ℂ} (hζ : ‖ζ‖ < t) :
    IntegrableOn (fun w ↦ Gt t w ζ) (ball 0 t) areaDisc := by
  have ht0 : 0 < t := (norm_nonneg ζ).trans_lt hζ
  obtain ⟨M, hM⟩ := restrict_le_volume (C := 1) (μ := areaDisc) (by rw [one_smul])
    (t := t) ⟨ht0, ht1⟩
  have hfin : IsFiniteMeasure (areaDisc.restrict (ball 0 t)) := by
    refine ⟨?_⟩
    have := hM (ball 0 t)
    rw [Measure.restrict_apply_self] at this
    rw [Measure.restrict_apply_univ]
    exact this.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top)
  have hmem : ∀ᵐ w ∂areaDisc.restrict (ball 0 t), w ∈ ball (0 : ℂ) t :=
    ae_restrict_mem measurableSet_ball
  have h1 : IntegrableOn (fun w ↦ Real.log ‖(t : ℂ) ^ 2 - conj ζ * w‖) (ball 0 t)
      areaDisc := by
    have hc : ContinuousOn (fun w ↦ Real.log ‖(t : ℂ) ^ 2 - conj ζ * w‖) (closedBall 0 t) := by
      refine ContinuousOn.log (by fun_prop) fun w hw ↦ norm_ne_zero_iff.2 fun h ↦ ?_
      refine sq_sub_conj_mul_ne_zero hζ (mem_closedBall_zero_iff.1 hw) ?_
      simpa [mul_comm] using congrArg conj h
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) t).exists_bound_of_continuousOn hc
    exact Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) B
      (hmem.mono fun w hw ↦ hB w (ball_subset_closedBall hw))
  have h2 := integrable_log_norm_sub hM hmem ζ
  refine Integrable.congr ((h1.sub (integrable_const (Real.log t))).sub h2) ?_
  have h3 : ∀ᵐ w ∂areaDisc.restrict (ball 0 t), w ≠ ζ := by
    have hac : areaDisc.restrict (ball 0 t) ≪ volume :=
      (Measure.absolutelyContinuous_of_le hM).trans Measure.smul_absolutelyContinuous
    exact hac.ae_le (volume.ae_ne ζ)
  filter_upwards [hmem, h3] with w hw hwz
  rw [Gt_comm, Gt_eq hζ (mem_ball_zero_iff.1 hw).le hwz.symm, Pi.sub_apply, Pi.sub_apply,
    norm_sub_rev ζ w]
  congr 3
  rw [← Complex.norm_conj]
  simp [mul_comm]

/-- Polar coordinates for the integral for `areaDisc` over a disc centred at the origin. -/
private theorem setIntegral_ball_areaDisc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {f : ℂ → ℝ}
    (hf : IntegrableOn f (ball 0 t) areaDisc) :
    ∫ w in ball (0 : ℂ) t, f w ∂areaDisc = ∫ r in (0 : ℝ)..t, (2 * π * r) •
      Real.circleAverage (fun w ↦ 4 * (1 - ‖w‖ ^ 2)⁻¹ ^ 2 * f w) 0 r := by
  have hsub : ball (0 : ℂ) t ⊆ 𝔻 := ball_subset_ball ht1
  rw [setIntegral_areaDisc measurableSet_ball hsub]
  refine setIntegral_ball_eq_intervalIntegral_circleAverage 0 ht0 ?_
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by fun_prop
  rw [IntegrableOn, areaDisc, Measure.restrict_smul, hyperbolicArea,
    restrict_withDensity measurableSet_ball, Measure.restrict_restrict_of_subset hsub] at hf
  have h1 := (hf.smul_measure_nnreal (c := (4 : ℝ≥0)⁻¹))
  rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
    integrable_withDensity_iff_integrable_smul' hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  refine IntegrableOn.congr_fun (Integrable.const_mul h1 4) (fun w _ ↦ ?_) measurableSet_ball
  simp only [ENNReal.toReal_ofReal (sq_nonneg (1 - ‖w‖ ^ 2)⁻¹), smul_eq_mul]
  ring

/-- B3: the integral of the Green function of `ball 0 (tR R)` for the area of the disc. -/
theorem torsion {R : ℝ} (hR : 0 < R) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (tR R)) :
    ∫ w in ball (0 : ℂ) (tR R), Gt (tR R) ζ w ∂areaDisc =
        4 * Real.pi * Real.log (Real.cosh (R / 2) / Real.cosh (dd 0 ζ / 2)) ∧
      ∫ w in ball (0 : ℂ) (tR R), Gt (tR R) ζ w ∂areaDisc ≤ 2 * Real.pi * (R - dd 0 ζ) := by
  have hζ' : ‖ζ‖ < tR R := mem_ball_zero_iff.1 hζ
  have ht1 : tR R < 1 := Real.tanh_lt_one _
  have ht0 : 0 < tR R := (norm_nonneg ζ).trans_lt hζ'
  obtain ⟨g, hgi, hgint, hrad, hgsupp⟩ := exists_radial_Gt hR hζ'
  set t := tR R
  set d := dd 0 ζ with hd
  have key : ∫ w in ball (0 : ℂ) t, Gt t ζ w ∂areaDisc =
      4 * π * Real.log (Real.cosh (R / 2) / Real.cosh (d / 2)) := by
    have hsymm : ∫ w in ball (0 : ℂ) t, Gt t ζ w ∂areaDisc =
        ∫ w in ball (0 : ℂ) t, Gt t w ζ ∂areaDisc := by
      simp only [Gt_comm t ζ]
    have hcirc : ∫ w in ball (0 : ℂ) t, Gt t w ζ ∂areaDisc =
        ∫ w in ball (0 : ℂ) t, g w ∂areaDisc := by
      rw [setIntegral_ball_areaDisc ht0.le ht1.le (integrableOn_Gt ht1 hζ'),
        setIntegral_ball_areaDisc ht0.le ht1.le hgi.integrableOn]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne t] with r hrt hr
      rw [uIoc_of_le ht0.le] at hr
      have hr0 : 0 < r := hr.1
      have hrt' : r < t := lt_of_le_of_ne hr.2 hrt
      have hnorm : ∀ w ∈ sphere (0 : ℂ) |r|, ‖w‖ = r := fun w hw ↦ by
        rwa [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hw
      congr 1
      have h1 : Real.circleAverage (fun w ↦ 4 * (1 - ‖w‖ ^ 2)⁻¹ ^ 2 * Gt t w ζ) 0 r =
          4 * (1 - r ^ 2)⁻¹ ^ 2 * (Real.log t - Real.log (max r ‖ζ‖)) := by
        rw [← (circleAverage_Gt hr0 hrt' hζ').2, ← smul_eq_mul, ← Real.circleAverage_fun_smul]
        refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
        simp only [hnorm w hw, smul_eq_mul]
      rw [h1]
      symm
      refine Real.circleAverage_const_on_circle fun w hw ↦ ?_
      have hw' := hnorm w hw
      rw [hrad w (hw'.trans_lt hrt') (hw' ▸ hr0), hw']
    rw [hsymm, hcirc, hgsupp, hgint]
  refine ⟨key, key.trans_le ?_⟩
  have hdR : d < R := by
    have h1 : Real.tanh (d / 2) < Real.tanh (R / 2) := by
      rw [hd, tanh_dd_zero_div_two (hζ'.trans ht1)]
      exact hζ'
    linarith [Real.tanh_strictMono.lt_iff_lt.1 h1]
  have h5 : Real.log (Real.cosh (R / 2) / Real.cosh (d / 2)) ≤ (R - d) / 2 := by
    have h := log_cosh_add_le (d / 2) (show 0 ≤ (R - d) / 2 by linarith)
    rw [show d / 2 + (R - d) / 2 = R / 2 by ring] at h
    rw [Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 * π by positivity)
  linarith

/-- B4: Jensen's inequality for a holomorphic function with prescribed zeros. -/
theorem jensen_fun {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 s))
    (h0 : f 0 ≠ 0) (Z : Finset ℂ) (hZ : ∀ a ∈ Z, a ∈ ball (0 : ℂ) s ∧ f a = 0) :
    Real.log ‖f 0‖ + ∑ a ∈ Z, Real.log (s / ‖a‖) ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 s := by
  have habs : |s| = s := abs_of_pos hs
  have hf' : AnalyticOnNhd ℂ f (closedBall 0 |s|) := by rwa [habs]
  rw [hf'.circleAverage_log_norm h0, add_comm]
  refine add_le_add ?_ le_rfl
  set D := MeromorphicOn.divisor f (closedBall 0 |s|) with hD
  set F : ℂ → ℝ := fun u ↦ (D u : ℝ) * Real.log (s * ‖0 - u‖⁻¹) with hF
  have hD0 : ∀ u, 0 ≤ D u := fun u ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf' u
  have hF0 : ∀ u, 0 ≤ F u := by
    intro u
    by_cases hu : u ∈ closedBall (0 : ℂ) |s|
    swap
    · simp [hF, D.apply_eq_zero_of_notMem hu]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [hF]
    refine mul_nonneg (by exact_mod_cast hD0 u) (Real.log_nonneg ?_)
    rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
    rwa [habs, mem_closedBall_zero_iff] at hu
  have hfin : F.support.Finite := by
    refine (D.finiteSupport (isCompact_closedBall _ _)).subset fun u hu h ↦ hu ?_
    simp [hF, h]
  have hZF : ∀ a ∈ Z, Real.log (s / ‖a‖) ≤ F a := by
    intro a ha
    obtain ⟨has, hfa⟩ := hZ a ha
    have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ hfa)
    have haK : a ∈ closedBall (0 : ℂ) |s| := by rw [habs]; exact ball_subset_closedBall has
    have hD1 : 1 ≤ D a := by
      have hne : D a ≠ 0 := by
        rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hf' haK]
        intro h
        have h0K : (0 : ℂ) ∈ closedBall (0 : ℂ) |s| := mem_closedBall_self (abs_nonneg s)
        have htop : analyticOrderAt f a ≠ ⊤ := by
          refine hf'.analyticOrderAt_ne_top_of_isPreconnected
            (convex_closedBall _ _).isPreconnected h0K haK ?_
          rw [(hf' 0 h0K).analyticOrderAt_eq_zero.2 h0]
          exact ENat.zero_ne_top
        have h1 : analyticOrderAt f a ≠ 0 := fun h' ↦
          (hf' a haK).analyticOrderAt_eq_zero.1 h' hfa
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
        rw [← hn] at h h1
        simp only [ENat.map_natCast, WithTop.untop₀_coe, Nat.cast_eq_zero] at h
        exact h1 (by rw [h]; rfl)
      have := hD0 a
      lia
    have h1 : 0 ≤ Real.log (s / ‖a‖) := by
      refine Real.log_nonneg ((one_le_div (norm_pos_iff.2 ha0)).2 ?_)
      exact (mem_ball_zero_iff.1 has).le
    rw [hF]
    simp only [zero_sub, norm_neg, ← div_eq_mul_inv]
    exact le_mul_of_one_le_left h1 (by exact_mod_cast hD1)
  calc ∑ a ∈ Z, Real.log (s / ‖a‖) ≤ ∑ a ∈ Z, F a := Finset.sum_le_sum hZF
    _ ≤ ∑ a ∈ Z ∪ hfin.toFinset, F a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun u _ _ ↦ hF0 u
    _ = ∑ᶠ u, F u := by
      refine (finsum_eq_sum_of_support_subset _ fun u hu ↦ ?_).symm
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inr hu

/-- N2: the class `IsDW c C` is invariant under the automorphisms `discInvolution a`. -/
theorem isDW_comp {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {a : ℂ}
    (ha : a ∈ 𝔻) :
    IsDW c C (φ ∘ AnalysisToolkit.discInvolution a)
      ((μ.restrict 𝔻).map (AnalysisToolkit.discInvolution a)) := by
  have ha1 := mem_ball_zero_iff.1 ha
  set ψ := discInvolution a with hψ
  have hψm : Measurable ψ := by
    rw [hψ]; unfold discInvolution; fun_prop
  have hmaps : MapsTo ψ 𝔻 𝔻 := mapsTo_discInvolution ha1
  have hinv : ∀ z ∈ 𝔻, ψ (ψ z) = z := fun z hz ↦
    discInvolution_discInvolution ha1 (mem_ball_zero_iff.1 hz).le
  have hψc : ContinuousOn ψ 𝔻 := (differentiableOn_discInvolution ha1).continuousOn
  have hres : areaDisc.restrict 𝔻 = areaDisc :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_areaDisc
  have hmap : ∀ k : ℝ≥0, ((k • areaDisc).restrict 𝔻).map ψ = k • areaDisc := by
    intro k
    rw [Measure.restrict_smul, hres, Measure.map_smul, areaDisc, Measure.map_smul,
      (measurePreserving_discInvolution ha1).map_eq]
    all_goals exact hψm.aemeasurable
  refine ⟨⟨h.weight.continuousOn.comp hψc hmaps, fun K hK hKc ↦ ?_, ?_,
    fun χ hχ hc hs ↦ ?_⟩, ?_, ?_⟩
  rotate_right 2
  · rw [← hmap c]
    exact Measure.map_mono (Measure.restrict_mono subset_rfl h.lower) hψm
  · rw [← hmap C]
    exact Measure.map_mono (Measure.restrict_mono subset_rfl h.upper) hψm
  · rw [Measure.map_apply hψm hKc.measurableSet,
      Measure.restrict_apply (hψm hKc.measurableSet)]
    have hcpt : IsCompact (ψ '' K) := hKc.image_of_continuousOn (hψc.mono hK)
    refine (measure_mono ?_).trans_lt
      (h.weight.measure_lt_top _ (image_subset_iff.2 fun z hz ↦ hmaps (hK hz)) hcpt)
    exact fun w hw ↦ ⟨ψ w, hw.1, hinv w hw.2⟩
  · have hm : MeasurableSet (𝔻ᶜ : Set ℂ) := measurableSet_ball.compl
    rw [Measure.map_apply hψm hm, Measure.restrict_apply (hψm hm)]
    have : ψ ⁻¹' 𝔻ᶜ ∩ 𝔻 = ∅ :=
      eq_empty_of_forall_notMem fun w hw ↦ hw.1 (hmaps hw.2)
    rw [this, measure_empty]
  set χ' : ℂ → ℝ := 𝔻.indicator (χ ∘ ψ) with hχ'
  have hKc : IsCompact (ψ '' tsupport χ) := hc.isCompact.image_of_continuousOn (hψc.mono hs)
  have hK𝔻 : ψ '' tsupport χ ⊆ 𝔻 := image_subset_iff.2 fun z hz ↦ hmaps (hs hz)
  have hzero : ∀ w ∉ ψ '' tsupport χ, χ' w = 0 := by
    intro w hw
    refine indicator_apply_eq_zero.2 fun hw𝔻 ↦ show χ (ψ w) = 0 from
      image_eq_zero_of_notMem_tsupport fun h' ↦ hw ?_
    exact ⟨ψ w, h', hinv w hw𝔻⟩
  have hsupp : tsupport χ' ⊆ ψ '' tsupport χ :=
    closure_minimal (fun w hw ↦ by_contra fun h' ↦ hw (hzero w h')) hKc.isClosed
  have heq : ∀ w ∈ 𝔻, χ' =ᶠ[𝓝 w] χ ∘ ψ := fun w hw ↦
    eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy ↦ indicator_of_mem hy _
  have han : ∀ w ∈ 𝔻, AnalyticAt ℂ ψ w := fun w hw ↦
    (differentiableOn_discInvolution ha1).analyticAt (isOpen_ball.mem_nhds hw)
  have hχ's : ContDiff ℝ (⊤ : ℕ∞) χ' := by
    refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
    by_cases hw : w ∈ 𝔻
    · exact (hχ.contDiffAt.comp w ((han w hw).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
        (heq w hw)
    · have : χ' =ᶠ[𝓝 w] fun _ ↦ 0 :=
        eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds fun h' ↦ hw (hK𝔻 h')) hzero
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hχ'c : HasCompactSupport χ' := hKc.of_isClosed_subset (isClosed_tsupport _) hsupp
  have h1 := h.weight.integral_mul_laplacian χ' hχ's hχ'c (hsupp.trans hK𝔻)
  have hR : ∫ z, χ z ∂((μ.restrict 𝔻).map ψ) = ∫ z, χ' z ∂μ := by
    rw [integral_map hψm.aemeasurable hχ.continuous.aestronglyMeasurable, hχ',
      integral_indicator measurableSet_ball]
    rfl
  rw [hR, ← h1]
  have hout : ∀ z ∉ 𝔻, (φ ∘ ψ) z * Δ χ z = 0 := fun z hz ↦ by
    rw [TauCeti.laplacian_of_notMem_tsupport fun h' ↦ hz (hs h'), mul_zero]
  have hout' : ∀ z ∉ 𝔻, φ z * Δ χ' z = 0 := fun z hz ↦ by
    rw [TauCeti.laplacian_of_notMem_tsupport fun h' ↦ hz (hK𝔻 (hsupp h')), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout']
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume (s := 𝔻)
    (f := ψ) (f' := fun w ↦ (ContinuousLinearMap.toSpanSingleton ℂ (deriv ψ w)).restrictScalars ℝ)
    measurableSet_ball
    (fun w hw ↦ ((han w hw).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt)
    (bijOn_discInvolution ha1).injOn (fun z ↦ (φ ∘ ψ) z * Δ χ z)
  rw [(bijOn_discInvolution ha1).image_eq] at hcv
  refine hcv.trans (setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_)
  have hdet : ∀ c : ℂ,
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := fun c ↦ by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  have hΔ : Δ χ' w = ‖deriv ψ w‖ ^ 2 • Δ χ (ψ w) := by
    rw [(laplacian_congr_nhds (heq w hw)).self_of_nhds]
    exact TauCeti.laplacian_comp_eq_norm_deriv_sq_smul
      (hχ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (han w hw).contDiffAt
  simp only [hdet, abs_pow, abs_norm, smul_eq_mul, Function.comp_apply, hinv w hw, hΔ]
  ring

end FRS.Disc
