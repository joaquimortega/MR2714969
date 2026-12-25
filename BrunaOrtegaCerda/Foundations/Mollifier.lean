/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Foundations.Radial

/-!
# Radial mollifiers on `E` (M01)

See `blueprint/M01_Fundamental.md` §3.

Mathlib's `ContDiffBump` is built from `someContDiffBumpBase E`, a `Nonempty.some`, so it is *not*
provably radial.  We use an explicit radial profile in the variable `t = ‖x‖²`:

* `radialCut t = 1 − smoothTransition((4t − 1)/3)`: smooth, antitone, `= 1` for `t ≤ 1/4`,
  `= 0` for `t ≥ 1`, positive for `t < 1`;
* `mollifier R x = η_R(x) = c_E R^{−n} radialCut(‖x‖²/R²)` with `c_E = 1 / ∫ radialCut(‖x‖²) dx`:
  smooth, radial, nonnegative, supported in `closedBall 0 R`, `∫ η_R = 1`,
  `η_R ≤ c_E R^{−n}` with equality on `closedBall 0 (R/2)`;
* `mollify R u x = (u * η_R)(x) = ∫ η_R(x − y) u(y) dy`.

Main facts: Lebesgue differentiation `u * η_r → u` a.e. on `Ω` for `u ∈ L¹_loc(Ω)`, convergence at
continuity points, the bound `|u * η_R(x)| ≤ c_E R^{−n} ∫_{B(x,R)} |u|`, smoothness of `u * η_R`
and `Δ(u * η_R) = u * Δη_R` where `B(x, R) ⊆ Ω`, and `u * η_R(x) → 0` as `R → ∞` for `u ∈ L^p`,
`p < ∞`.

## Implementation notes

* Added helpers: `integral_mollifier_sub`, `kernel_integral_eq_convolution`,
  `integrable_kernel_mul`,
  `exists_localization` (shared by `contDiffAt_mollify` and `laplacian_mollify`),
  `lintegral_mollifier_rpow_le`, `enorm_mollify_le_eLpNorm` (Hölder step of
  `tendsto_mollify_atTop_of_memLp`; the case `p = 1` uses `enorm_mollify_le`).
* `tendsto_mollify_of_continuousAt` is proved directly (not via `convolution_tendsto_right`).
* The unused instance `[Nontrivial E]` of `mollifier_le_div_volume` was dropped (approved change,
  NOTEBOOK I-05), and with it that of `ae_tendsto_mollify_of_locallyIntegrable` and
  `ae_tendsto_mollify` (NOTEBOOK I-07).
-/

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

/-! ## The radial cut-off profile -/

/-- The profile `radialCut t = 1 − smoothTransition((4t − 1)/3)` (`t` plays the role of `‖x‖²`). -/
def radialCut (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((4 * t - 1) / 3)

theorem contDiff_radialCut : ContDiff ℝ (⊤ : ℕ∞) radialCut := by
  unfold radialCut
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem radialCut_of_le {t : ℝ} (ht : t ≤ 1 / 4) : radialCut t = 1 := by
  unfold radialCut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem radialCut_of_ge {t : ℝ} (ht : 1 ≤ t) : radialCut t = 0 := by
  unfold radialCut
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem radialCut_nonneg (t : ℝ) : 0 ≤ radialCut t := by
  unfold radialCut
  linarith [Real.smoothTransition.le_one ((4 * t - 1) / 3)]

theorem radialCut_le_one (t : ℝ) : radialCut t ≤ 1 := by
  unfold radialCut
  linarith [Real.smoothTransition.nonneg ((4 * t - 1) / 3)]

theorem radialCut_pos {t : ℝ} (ht : t < 1) : 0 < radialCut t := by
  unfold radialCut
  linarith [Real.smoothTransition.lt_one_of_lt_one (x := (4 * t - 1) / 3) (by linarith)]

theorem antitone_radialCut : Antitone radialCut := by
  intro a b hab
  unfold radialCut
  have := Real.smoothTransition.monotone (show (4 * a - 1) / 3 ≤ (4 * b - 1) / 3 by linarith)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The mollifier `η_R` -/

variable (E) in
/-- The mass `∫ radialCut(‖x‖²) dx` (so that `c_E = (mollifierMass E)⁻¹`). -/
def mollifierMass : ℝ :=
  ∫ x : E, radialCut (‖x‖ ^ 2)

variable (E) in
/-- The profile of `η_R` in the variable `t = ‖x‖²`: `c_E R^{−n} radialCut(t/R²)`. -/
def mollifierProfile (R t : ℝ) : ℝ :=
  (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ * radialCut (t / R ^ 2)

/-- The radial mollifier `η_R(x) = c_E R^{−n} radialCut(‖x‖²/R²)`. -/
def mollifier (R : ℝ) (x : E) : ℝ :=
  mollifierProfile E R (‖x‖ ^ 2)

/-- The mollification `(u * η_R)(x) = ∫ η_R(x − y) u(y) dy`. -/
def mollify (R : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ∫ y, mollifier R (x - y) * u y

theorem mollifierMass_pos : 0 < mollifierMass E := by
  have hc : Continuous fun x : E => radialCut (‖x‖ ^ 2) :=
    contDiff_radialCut.continuous.comp (by fun_prop)
  have hsupp : Function.support (fun x : E => radialCut (‖x‖ ^ 2)) ⊆ closedBall 0 1 := by
    intro x hx
    by_contra h
    rw [mem_closedBall, dist_zero_right, not_le] at h
    exact hx (radialCut_of_ge (by nlinarith))
  have hint : Integrable fun x : E => radialCut (‖x‖ ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport hc ?_
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hsupp
  unfold mollifierMass
  rw [integral_pos_iff_support_of_nonneg (fun x => radialCut_nonneg _) hint]
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) one_pos) (measure_mono ?_)
  intro x hx
  rw [mem_ball, dist_zero_right] at hx
  exact (radialCut_pos (by nlinarith [norm_nonneg x])).ne'

theorem contDiff_mollifierProfile (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifierProfile E R) := by
  unfold mollifierProfile
  exact contDiff_const.mul (contDiff_radialCut.comp (contDiff_id.div_const _))

theorem mollifierProfile_nonneg {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : 0 ≤ mollifierProfile E R t := by
  have := mollifierMass_pos (E := E)
  unfold mollifierProfile
  have := radialCut_nonneg (t / R ^ 2)
  positivity

theorem mollifierProfile_eq_zero {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : R ^ 2 ≤ t) :
    mollifierProfile E R t = 0 := by
  unfold mollifierProfile
  rw [radialCut_of_ge ((one_le_div (by positivity)).2 ht), mul_zero]

theorem contDiff_mollifier (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifier (E := E) R) := by
  unfold mollifier
  exact (contDiff_mollifierProfile R).comp (contDiff_norm_sq ℝ)

theorem mollifier_nonneg {R : ℝ} (hR : 0 ≤ R) (x : E) : 0 ≤ mollifier R x := by
  exact mollifierProfile_nonneg hR _

theorem mollifier_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : R ≤ ‖x‖) : mollifier R x = 0 := by
  exact mollifierProfile_eq_zero hR (by nlinarith [norm_nonneg x])

theorem mollifier_pos {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R) : 0 < mollifier R x := by
  have := mollifierMass_pos (E := E)
  unfold mollifier mollifierProfile
  have h1 : ‖x‖ ^ 2 / R ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [norm_nonneg x]
  have := radialCut_pos h1
  positivity

theorem support_mollifier_subset {R : ℝ} (hR : 0 < R) :
    Function.support (mollifier (E := E) R) ⊆ ball 0 R := by
  intro x hx
  by_contra h
  rw [mem_ball, dist_zero_right, not_lt] at h
  exact hx (mollifier_eq_zero hR h)

theorem tsupport_mollifier_subset {R : ℝ} (hR : 0 < R) :
    tsupport (mollifier (E := E) R) ⊆ closedBall 0 R := by
  exact closure_minimal ((support_mollifier_subset hR).trans ball_subset_closedBall)
    isClosed_closedBall

theorem hasCompactSupport_mollifier {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (mollifier (E := E) R) := by
  exact HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => by
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    exact mollifier_eq_zero hR hx.le

theorem mollifier_neg (R : ℝ) (x : E) : mollifier R (-x) = mollifier R x := by
  simp [mollifier]

theorem mollifier_sub_comm (R : ℝ) (x y : E) : mollifier R (x - y) = mollifier R (y - x) := by
  rw [← mollifier_neg, neg_sub]

/-- Scaling: `η_R(x) = R^{−n} η_1(x/R)`. -/
theorem mollifier_eq_smul {R : ℝ} (hR : 0 < R) (x : E) :
    mollifier R x = (R ^ finrank ℝ E)⁻¹ * mollifier 1 (R⁻¹ • x) := by
  unfold mollifier mollifierProfile
  have h1 : ‖R⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / R ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    field_simp
  rw [h1]
  simp only [one_pow, div_one]
  ring

/-- `∫ η_R = 1`. -/
theorem integral_mollifier {R : ℝ} (hR : 0 < R) : ∫ x : E, mollifier R x = 1 := by
  have h1 : ∫ x : E, mollifier R x = (R ^ finrank ℝ E)⁻¹ * ∫ x : E, mollifier 1 (R⁻¹ • x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mollifier_eq_smul hR x)
  rw [h1, Measure.integral_comp_inv_smul (μ := volume) (mollifier 1) R,
    abs_of_pos (by positivity)]
  have h2 : ∫ x : E, mollifier 1 x = (mollifierMass E)⁻¹ * mollifierMass E := by
    unfold mollifier mollifierProfile mollifierMass
    simp only [one_pow, div_one, inv_one, mul_one]
    rw [integral_const_mul]
  rw [h2, inv_mul_cancel₀ mollifierMass_pos.ne', smul_eq_mul, mul_one,
    inv_mul_cancel₀ (by positivity)]

theorem integral_mollifier_sub {R : ℝ} (hR : 0 < R) (x : E) :
    ∫ y : E, mollifier R (x - y) = 1 := by
  rw [integral_sub_left_eq_self (mollifier R) volume x]
  exact integral_mollifier hR

theorem mollifier_le {R : ℝ} (hR : 0 < R) (x : E) :
    mollifier R x ≤ (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ := by
  have := mollifierMass_pos (E := E)
  unfold mollifier mollifierProfile
  have h := radialCut_le_one (‖x‖ ^ 2 / R ^ 2)
  calc _ ≤ (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

/-- `η_R` is maximal, `= c_E R^{−n}`, on `closedBall 0 (R/2)`. -/
theorem mollifier_eq_max {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R / 2) :
    mollifier R x = (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ := by
  unfold mollifier mollifierProfile
  rw [radialCut_of_le, mul_one]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg x]

/-- The bound used for the Lebesgue differentiation theorem:
`η_R ≤ K / vol(B̄(0, R))` with `K = c_E vol(B(0,1))`. -/
theorem mollifier_le_div_volume {R : ℝ} (hR : 0 < R) (x : E) :
    mollifier R x ≤
      (mollifierMass E)⁻¹ * volume.real (ball (0 : E) 1) / volume.real (closedBall (0 : E) R) := by
  have h1 : volume.real (closedBall (0 : E) R) =
      R ^ finrank ℝ E * volume.real (ball (0 : E) 1) := by
    rw [Measure.real, Measure.real, Measure.addHaar_closedBall volume (0 : E) hR.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hb : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have : (mollifierMass E)⁻¹ * volume.real (ball (0 : E) 1) / volume.real (closedBall (0 : E) R)
      = (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ := by
    rw [h1]
    field_simp
  rw [this]
  exact mollifier_le hR x

/-! ## Mollification -/

theorem integrable_mollifier_mul {R : ℝ} (hR : 0 < R) {u : E → ℝ} {x : E}
    (hu : IntegrableOn u (closedBall x R)) : Integrable fun y ↦ mollifier R (x - y) * u y := by
  have hcont : Continuous fun y => mollifier R (x - y) :=
    (contDiff_mollifier R).continuous.comp (continuous_const.sub continuous_id)
  have hI : Integrable ((closedBall x R).indicator u) :=
    (integrable_indicator_iff measurableSet_closedBall).2 hu
  have hb : ∀ᵐ y ∂volume, ‖mollifier R (x - y)‖ ≤ (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹ := by
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mollifier_nonneg hR.le _)]
    exact mollifier_le hR _
  refine (hI.bdd_mul (c := (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹)
    hcont.aestronglyMeasurable hb).congr (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ closedBall x R
  · simp [indicator_of_mem hy]
  · have : mollifier R (x - y) = 0 := by
      refine mollifier_eq_zero hR ?_
      rw [mem_closedBall, dist_eq_norm, not_le, norm_sub_rev] at hy
      exact hy.le
    simp [indicator_of_notMem hy, this]

/-- `u * η_R(x)` only depends on `u` a.e. on `B̄(x, R)`. -/
theorem mollify_congr_ae {R : ℝ} (hR : 0 < R) {u v : E → ℝ} {x : E}
    (h : u =ᵐ[volume.restrict (closedBall x R)] v) : mollify R u x = mollify R v x := by
  unfold mollify
  refine integral_congr_ae ?_
  have h' := (ae_restrict_iff' measurableSet_closedBall).1 h
  filter_upwards [h'] with y hy
  by_cases hyb : y ∈ closedBall x R
  · rw [hy hyb]
  · have : mollifier R (x - y) = 0 := by
      refine mollifier_eq_zero hR ?_
      rw [mem_closedBall, dist_eq_norm, not_le, norm_sub_rev] at hyb
      exact hyb.le
    simp [this]

/-- `|u * η_R(x)| ≤ c_E R^{−n} ∫_{B(x,R)} |u|` (no integrability needed in the `ℝ≥0∞` form). -/
theorem enorm_mollify_le {R : ℝ} (hR : 0 < R) (u : E → ℝ) (x : E) :
    ‖mollify R u x‖ₑ ≤
      ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) * ∫⁻ y in ball x R, ‖u y‖ₑ := by
  by_cases hint : Integrable fun y ↦ mollifier R (x - y) * u y
  swap
  · unfold mollify
    rw [integral_undef hint]
    simp
  unfold mollify
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hc : ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ ball x R
  · rw [indicator_of_mem hy, eNorm_mul]
    gcongr
    rw [Real.eNorm_eq_ofReal (mollifier_nonneg hR.le _)]
    exact ENNReal.ofReal_le_ofReal (mollifier_le hR _)
  · have : mollifier R (x - y) = 0 := by
      refine mollifier_eq_zero hR ?_
      rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
      exact hy
    simp [this]

/-- The mollification as a Mathlib convolution `u ⋆ η_R` (with the bilinear map `(a, b) ↦ a b`). -/
theorem mollify_eq_convolution (R : ℝ) (u : E → ℝ) :
    mollify R u = convolution u (mollifier R) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext x
  rw [convolution_def]
  unfold mollify
  simp only [ContinuousLinearMap.mul_apply', mul_comm]

/-! ### Convolution with a compactly supported kernel: smoothness, derivatives, Laplacian -/

/-- The kernel integral as a Mathlib convolution. -/
theorem kernel_integral_eq_convolution (φ u : E → ℝ) :
    (fun x ↦ ∫ y, φ (x - y) * u y) = convolution u φ (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext x
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply', mul_comm]

/-- Continuous compactly supported kernel against a locally integrable function. -/
theorem integrable_kernel_mul {φ u : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hu : LocallyIntegrable u) (x : E) : Integrable fun y ↦ φ (x - y) * u y := by
  have := hφc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hu hφ x
  have h2 : Integrable fun t ↦ u t * φ (x - t) := this
  exact h2.congr (Eventually.of_forall fun y => mul_comm _ _)

/-- `x ↦ ∫ φ(x − y) u(y) dy` is `C^k` for `u ∈ L¹_loc(E)` and `φ ∈ C^k_c`. -/
theorem contDiff_integral_kernel_mul {φ u : E → ℝ} {k : ℕ∞} (hφ : ContDiff ℝ k φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u) :
    ContDiff ℝ k (fun x ↦ ∫ y, φ (x - y) * u y) := by
  have := HasCompactSupport.contDiff_convolution_right (L := ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) hφc hu hφ
  convert this using 2 with x
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply', mul_comm]

/-- `∂_v ∫ φ(x − y) u(y) dy = ∫ ∂_vφ(x − y) u(y) dy` for `u ∈ L¹_loc(E)` and `φ ∈ C¹_c`. -/
theorem fderiv_integral_kernel_mul_apply {φ u : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u) (x v : E) :
    fderiv ℝ (fun x ↦ ∫ y, φ (x - y) * u y) x v = ∫ y, fderiv ℝ φ (x - y) v * u y := by
  have h := hφc.hasFDerivAt_convolution_right (L := ContinuousLinearMap.mul ℝ ℝ) hu hφ x
  rw [← kernel_integral_eq_convolution] at h
  rw [h.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hu (hφc.fderiv ℝ)
    (hφ.continuous_fderiv one_ne_zero) x v, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', mul_comm]

/-- `Δ ∫ φ(x − y) u(y) dy = ∫ Δφ(x − y) u(y) dy` for `u ∈ L¹_loc(E)` and `φ ∈ C²_c`. -/
theorem laplacian_integral_kernel_mul {φ u : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u) (x : E) :
    Δ (fun x ↦ ∫ y, φ (x - y) * u y) x = ∫ y, Δ φ (x - y) * u y := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  set b := stdOrthonormalBasis ℝ E
  have hF : ContDiff ℝ 2 (fun x ↦ ∫ y, φ (x - y) * u y) :=
    contDiff_integral_kernel_mul hφ hφc hu
  have hψ : ∀ i, ContDiff ℝ 1 (fun a ↦ fderiv ℝ φ a (b i)) := fun i =>
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hψc : ∀ i, HasCompactSupport (fun a ↦ fderiv ℝ φ a (b i)) := fun i =>
    (hφc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (b i)) (by simp)
  have hstep : ∀ i, (fun y ↦ fderiv ℝ (fun x ↦ ∫ z, φ (x - z) * u z) y (b i)) =
      fun y ↦ ∫ z, fderiv ℝ φ (y - z) (b i) * u z := fun i => by
    ext y
    exact fderiv_integral_kernel_mul_apply hφ1 hφc hu y (b i)
  rw [laplacian_eq_sum_fderiv_fderiv b (hF.contDiffAt)]
  simp_rw [hstep]
  have hi : ∀ i, fderiv ℝ (fun y ↦ ∫ z, fderiv ℝ φ (y - z) (b i) * u z) x (b i) =
      ∫ y, fderiv ℝ (fun a ↦ fderiv ℝ φ a (b i)) (x - y) (b i) * u y := fun i =>
    fderiv_integral_kernel_mul_apply (φ := fun a ↦ fderiv ℝ φ a (b i)) (hψ i) (hψc i) hu x (b i)
  simp_rw [hi]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [laplacian_eq_sum_fderiv_fderiv b (hφ.contDiffAt), Finset.sum_mul]
  · intro i _
    have hcont : Continuous fun a ↦ fderiv ℝ (fun a ↦ fderiv ℝ φ a (b i)) a (b i) :=
      ((hψ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport fun a ↦ fderiv ℝ (fun a ↦ fderiv ℝ φ a (b i)) a (b i) :=
      ((hψc i).fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (b i)) (by simp)
    exact integrable_kernel_mul hcont hcs hu x

/-- **Lebesgue differentiation** for `L¹_loc(E)`: `u * η_r(x) → u(x)` as `r → 0⁺` for a.e. `x`. -/
theorem ae_tendsto_mollify_of_locallyIntegrable {u : E → ℝ}
    (hu : LocallyIntegrable u) :
    ∀ᵐ x, Tendsto (fun r ↦ mollify r u x) (𝓝[>] 0) (𝓝 (u x)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure E)).ae_tendsto_average_norm_sub hu]
    with x h₀
  have hlim := h₀.comp (Besicovitch.tendsto_filterAt volume x)
  have := tendsto_integral_smul_of_tendsto_average_norm_sub (μ := volume)
    (a := fun r ↦ closedBall x r) (g := fun r y ↦ mollifier r (x - y)) (f := u)
    ((mollifierMass E)⁻¹ * volume.real (ball (0 : E) 1)) hlim
    (Eventually.of_forall fun r ↦ hu.integrableOn_isCompact (isCompact_closedBall _ _)) ?_ ?_ ?_
  · simpa [smul_eq_mul, mollify] using this
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    exact (integral_mollifier_sub hr' x).symm
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    intro y hy
    by_contra hcon
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hcon
    exact hy (mollifier_eq_zero hr' hcon.le)
  · filter_upwards [self_mem_nhdsWithin] with r hr y
    have hr' : (0 : ℝ) < r := hr
    rw [abs_of_nonneg (mollifier_nonneg hr'.le _)]
    have h1 : volume.real (closedBall x r) = volume.real (closedBall (0 : E) r) := by
      simp [Measure.real, Measure.addHaar_closedBall_center]
    rw [h1]
    exact mollifier_le_div_volume hr' _

/-- **Lebesgue differentiation** for `L¹_loc(Ω)`, `Ω` open: `u * η_r(x) → u(x)` as `r → 0⁺` for
a.e. `x ∈ Ω`. -/
theorem ae_tendsto_mollify {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω) :
    ∀ᵐ x, x ∈ Ω → Tendsto (fun r ↦ mollify r u x) (𝓝[>] 0) (𝓝 (u x)) := by
  obtain ⟨T, hTc, hTo, hTcov, hTint⟩ := hu.exists_countable_integrableOn
  have hloc : ∀ U ∈ T, LocallyIntegrable ((U ∩ Ω).indicator u) := fun U hU =>
    ((integrable_indicator_iff ((hTo U hU).inter hΩ).measurableSet).2
      (hTint U hU)).locallyIntegrable
  have hae : ∀ᵐ x, ∀ U ∈ T, Tendsto (fun r ↦ mollify r ((U ∩ Ω).indicator u) x) (𝓝[>] 0)
      (𝓝 ((U ∩ Ω).indicator u x)) :=
    (ae_ball_iff hTc).2 fun U hU => ae_tendsto_mollify_of_locallyIntegrable (hloc U hU)
  filter_upwards [hae] with x hx hxΩ
  obtain ⟨U, hUT, hxU⟩ := by simpa using hTcov hxΩ
  have hopen : IsOpen (U ∩ Ω) := (hTo U hUT).inter hΩ
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 hopen x ⟨hxU, hxΩ⟩
  have h := hx U hUT
  rw [indicator_of_mem (show x ∈ U ∩ Ω from ⟨hxU, hxΩ⟩)] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with r hr
  refine mollify_congr_ae hr.1 ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_closedBall]
  refine Eventually.of_forall fun y hy => ?_
  have : y ∈ U ∩ Ω := hρs (by
    rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith [hr.2])
  rw [indicator_of_mem this]

/-- At a point of continuity, `u * η_r(x) → u(x)` as `r → 0⁺`. -/
theorem tendsto_mollify_of_continuousAt {u : E → ℝ} {x : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hu : IntegrableOn u (closedBall x ρ)) (hc : ContinuousAt u x) :
    Tendsto (fun r ↦ mollify r u x) (𝓝[>] 0) (𝓝 (u x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (half_pos hε)
  refine ⟨min δ ρ, lt_min hδ hρ, fun r hr hrd => ?_⟩
  have hr0 : (0 : ℝ) < r := hr
  rw [Real.dist_eq, sub_zero] at hrd
  rw [abs_of_pos hr0] at hrd
  have hrδ : r < δ := hrd.trans_le (min_le_left _ _)
  have hrρ : r < ρ := hrd.trans_le (min_le_right _ _)
  have hint : Integrable fun y ↦ mollifier r (x - y) * u y :=
    integrable_mollifier_mul hr0 (hu.mono_set (closedBall_subset_closedBall hrρ.le))
  have hk : Integrable fun y ↦ mollifier r (x - y) :=
    ((contDiff_mollifier (E := E) r).continuous.comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      ((hasCompactSupport_mollifier hr0).comp_homeomorph ((Homeomorph.subLeft x)))
  have h1 : ∫ y, mollifier r (x - y) = 1 := integral_mollifier_sub hr0 x
  have h2 : mollify r u x - u x = ∫ y, mollifier r (x - y) * (u y - u x) := by
    have : ∫ y, mollifier r (x - y) * (u y - u x) =
        (∫ y, mollifier r (x - y) * u y) - u x * ∫ y, mollifier r (x - y) := by
      simp_rw [mul_sub]
      rw [integral_sub hint (hk.mul_const _), integral_mul_const]
      ring
    rw [this, h1, mul_one]
    rfl
  rw [Real.dist_eq, h2]
  calc |∫ y, mollifier r (x - y) * (u y - u x)|
      = ‖∫ y, mollifier r (x - y) * (u y - u x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, mollifier r (x - y) * (ε / 2) := by
        refine norm_integral_le_of_norm_le (hk.mul_const _) (Eventually.of_forall fun y => ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mollifier_nonneg hr0.le _)]
        by_cases hy : y ∈ ball x r
        · have : dist y x < δ := by
            rw [mem_ball] at hy; linarith
          have := hδu this
          rw [Real.dist_eq] at this
          exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact this.le)
            (mollifier_nonneg hr0.le _)
        · have : mollifier r (x - y) = 0 := by
            refine mollifier_eq_zero hr0 ?_
            rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
            exact hy
          simp [this]
    _ = ε / 2 := by rw [integral_mul_const, h1, one_mul]
    _ < ε := half_lt_self hε

/-- `u * η_R` is smooth for `u ∈ L¹_loc(E)`. -/
theorem contDiff_mollify {u : E → ℝ} (hu : LocallyIntegrable u) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify R u) := by
  rw [mollify_eq_convolution]
  have := contDiff_integral_kernel_mul (contDiff_mollifier (E := E) R)
    (hasCompactSupport_mollifier hR) hu
  convert this using 2 with x
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply', mul_comm]

/-- `Δ(u * η_R) = u * Δη_R` for `u ∈ L¹_loc(E)`. -/
theorem laplacian_mollify_of_locallyIntegrable {u : E → ℝ} (hu : LocallyIntegrable u) {R : ℝ}
    (hR : 0 < R) (x : E) : Δ (mollify R u) x = ∫ y, Δ (mollifier (E := E) R) (x - y) * u y := by
  have h := laplacian_integral_kernel_mul
    ((contDiff_mollifier (E := E) R).of_le (WithTop.coe_le_coe.2 le_top))
    (hasCompactSupport_mollifier hR) hu x
  have e : mollify R u = fun x ↦ ∫ y, mollifier R (x - y) * u y := rfl
  rw [e]
  exact h

/-- Localisation: near `x`, `mollify R u` agrees with `mollify R u'` for a globally locally
integrable `u'` that agrees with `u` on `B̄(x, R)`. -/
theorem exists_localization {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω) {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    ∃ u' : E → ℝ, LocallyIntegrable u' ∧ mollify R u =ᶠ[𝓝 x] mollify R u' ∧
      ∀ y ∈ closedBall x R, u' y = u y := by
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_closedBall x R).exists_cthickening_subset_open hΩ hx
  rw [cthickening_closedBall hδ.le hR.le] at hδΩ
  have hK : IntegrableOn u (closedBall x (δ + R)) :=
    hu.integrableOn_compact_subset hδΩ (isCompact_closedBall _ _)
  have hI : Integrable ((closedBall x (δ + R)).indicator u) :=
    (integrable_indicator_iff measurableSet_closedBall).2 hK
  refine ⟨_, hI.locallyIntegrable, ?_, fun y hy => indicator_of_mem
    (closedBall_subset_closedBall (by linarith) hy) u⟩
  filter_upwards [ball_mem_nhds x hδ] with x' hx'
  refine mollify_congr_ae hR ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_closedBall]
  refine Eventually.of_forall fun y hy => ?_
  have : y ∈ closedBall x (δ + R) := by
    rw [mem_closedBall] at hy ⊢
    rw [mem_ball] at hx'
    linarith [dist_triangle y x' x]
  rw [indicator_of_mem this]

/-- `u * η_R` is smooth near `x` when `B̄(x, R) ⊆ Ω` and `u ∈ L¹_loc(Ω)`, `Ω` open. -/
theorem contDiffAt_mollify {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mollify R u) x := by
  obtain ⟨u', hu', hev, -⟩ := exists_localization hΩ hu hR hx
  exact (contDiff_mollify hu' hR).contDiffAt.congr_of_eventuallyEq hev

/-- `Δ(u * η_R)(x) = ∫ Δη_R(x − y) u(y) dy` when `B̄(x, R) ⊆ Ω` and `u ∈ L¹_loc(Ω)`, `Ω` open. -/
theorem laplacian_mollify {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω)
    {R : ℝ} (hR : 0 < R) {x : E} (hx : closedBall x R ⊆ Ω) :
    Δ (mollify R u) x = ∫ y, Δ (mollifier (E := E) R) (x - y) * u y := by
  obtain ⟨u', hu', hev, hagree⟩ := exists_localization hΩ hu hR hx
  rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
    laplacian_mollify_of_locallyIntegrable hu' hR]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ closedBall x R
  · simp only [hagree y hy]
  · have hz : Δ (mollifier (E := E) R) (x - y) = 0 := by
      refine laplacian_eq_zero_of_notMem_tsupport fun h => hy ?_
      have := tsupport_mollifier_subset hR h
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm] at this
      rwa [mem_closedBall, dist_comm]
    simp [hz]

/-- `∫⁻ η_R(x − y)^q ≤ (c_E R^{−n})^{q−1}` for `q ≥ 1`. -/
theorem lintegral_mollifier_rpow_le {R : ℝ} (hR : 0 < R) (x : E) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ y, ENNReal.ofReal (mollifier R (x - y)) ^ q ≤
      ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) ^ (q - 1) := by
  have hk : Integrable fun y ↦ mollifier R (x - y) :=
    ((contDiff_mollifier (E := E) R).continuous.comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      ((hasCompactSupport_mollifier hR).comp_homeomorph ((Homeomorph.subLeft x)))
  have h1 : ∫⁻ y, ENNReal.ofReal (mollifier R (x - y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hk
      (Eventually.of_forall fun y => mollifier_nonneg hR.le _), integral_mollifier_sub hR]
    simp
  calc ∫⁻ y, ENNReal.ofReal (mollifier R (x - y)) ^ q
      ≤ ∫⁻ y, ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) ^ (q - 1) *
          ENNReal.ofReal (mollifier R (x - y)) := by
        refine lintegral_mono fun y => ?_
        by_cases h0 : ENNReal.ofReal (mollifier R (x - y)) = 0
        · rw [h0, ENNReal.zero_rpow_of_pos (by linarith)]; simp
        · have : ENNReal.ofReal (mollifier R (x - y)) ^ q =
              ENNReal.ofReal (mollifier R (x - y)) ^ (q - 1) *
                ENNReal.ofReal (mollifier R (x - y)) := by
            conv_lhs => rw [show q = (q - 1) + 1 by ring,
              ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top, ENNReal.rpow_one]
          rw [this]
          gcongr
          exact mollifier_le hR _
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofReal_ne_top), h1, mul_one]

/-- Hölder bound for the mollification of `u ∈ L^p`. -/
theorem enorm_mollify_le_eLpNorm {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {u : E → ℝ}
    (hu : MemLp u p) {R : ℝ} (hR : 0 < R) (x : E) :
    ‖mollify R u x‖ₑ ≤ eLpNorm u p volume *
      ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1
    simpa using this
  rcases hpr.eq_or_lt with h1 | h1
  · -- `p = 1`
    have hp' : p = 1 := by
      have := (ENNReal.toReal_eq_one_iff p).1 h1.symm
      exact this
    subst hp'
    have := enorm_mollify_le hR u x
    refine this.trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    rw [mul_comm]
    exact mul_le_mul_left (setLIntegral_le_lintegral _ _) _
  · set P := p.toReal
    have hpq := Real.HolderConjugate.conjExponent h1
    set q := Real.conjExponent P
    have hq1 : 1 < q := hpq.symm.lt
    have hint : ‖mollify R u x‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (mollifier R (x - y)) * ‖u y‖ₑ := by
      by_cases hI : Integrable fun y ↦ mollifier R (x - y) * u y
      · refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        refine lintegral_congr fun y => ?_
        rw [eNorm_mul, Real.eNorm_eq_ofReal (mollifier_nonneg hR.le _)]
      · unfold mollify
        rw [integral_undef hI]
        simp
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm
      (f := fun y ↦ ENNReal.ofReal (mollifier R (x - y))) (g := fun y ↦ ‖u y‖ₑ)
      (((contDiff_mollifier (E := E) R).continuous.comp
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal.aemeasurable)
      hu.aestronglyMeasurable.eNorm
    have h2 : (∫⁻ y, ENNReal.ofReal (mollifier R (x - y)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) ^ (1 / P) := by
      refine (ENNReal.rpow_le_rpow (lintegral_mollifier_rpow_le hR x hq1.le)
        (by positivity)).trans (le_of_eq ?_)
      rw [← ENNReal.rpow_mul]
      congr 1
      have := hpq.inv_add_inv_eq_one
      have e : P + q = P * q := by
        field_simp at this
        linarith
      field_simp
      linarith
    have h3 : (∫⁻ y, ‖u y‖ₑ ^ P) ^ (1 / P) = eLpNorm u p volume :=
      (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hu.aestronglyMeasurable).symm
    calc ‖mollify R u x‖ₑ ≤ _ := hint
      _ ≤ _ := hholder
      _ ≤ _ := by
        rw [h3, mul_comm]
        gcongr

/-- For `u ∈ L^p(E)`, `1 ≤ p < ∞`: `u * η_R(x) → 0` as `R → ∞` (Hölder:
`|u * η_R(x)| ≤ ‖η_R‖_{p'} ‖u‖_p = R^{−n/p} ‖η_1‖_{p'} ‖u‖_p`). -/
theorem tendsto_mollify_atTop_of_memLp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {u : E → ℝ} (hu : MemLp u p) (x : E) :
    Tendsto (fun R ↦ mollify R u x) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hn : finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hM : Tendsto (fun R : ℝ ↦ (mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop hn).inv_tendsto_atTop).const_mul (mollifierMass E)⁻¹
  have h1 : Tendsto (fun R : ℝ ↦
      ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) ^ (1 / p.toReal)) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal ((mollifierMass E)⁻¹ *
        (R ^ finrank ℝ E)⁻¹)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp hM
      rwa [ENNReal.ofReal_zero] at this
    have h3 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp h2
    rwa [ENNReal.zero_rpow_of_pos (one_div_pos.2 hpr)] at h3
  have hC : eLpNorm u p volume ≠ ∞ := hu.eLpNorm_ne_top
  have h4 : Tendsto (fun R : ℝ ↦ eLpNorm u p volume *
      ENNReal.ofReal ((mollifierMass E)⁻¹ * (R ^ finrank ℝ E)⁻¹) ^ (1 / p.toReal)) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hC)
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact enorm_mollify_le_eLpNorm hp1 hp hu hR x

end BrOC
