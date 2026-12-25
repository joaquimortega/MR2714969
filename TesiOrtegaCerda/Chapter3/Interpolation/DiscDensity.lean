/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.Defs
import BerndtssonOrtegaCerda.Disc.Geometry
import FiniteRiemannSurfaces.Disc.Kernel

/-!
# The radial weights of the disc and their mass (chapter 3, sections 3 and 4)

For `κ ≥ 0` the weight `discWeight κ = κ log (1 / (1 - |z|²))` belongs to the class `FRS.Disc.IsDW`
with Laplacian `κ • areaDisc`, and the mass of the truncated Green function for this measure is
explicit.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace Tesi.Interpolation

/-- The weight `discWeight κ` is `C²` in the disc. -/
theorem contDiffOn_discWeight (κ : ℝ) : ContDiffOn ℝ 2 (discWeight κ) (ball 0 1) := by
  intro z hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by
    have := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have e : discWeight κ = fun w : ℂ ↦ κ * -Real.log (1 - ‖w‖ ^ 2) := by
    funext w
    rw [discWeight, one_div, Real.log_inv]
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) z :=
    contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  have h3 : ContDiffAt ℝ 2 Real.log (1 - ‖z‖ ^ 2) := Real.contDiffAt_log.2 h1.ne'
  rw [e]
  exact (contDiffAt_const.mul (h3.comp z h2).neg).contDiffWithinAt

/-- The Laplacian `∂²/∂z∂z̄` of `discWeight κ` is `κ (1 - |z|²)⁻²`. -/
theorem lap_discWeight (κ : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    BOC.lap (discWeight κ) z = κ * (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by
    have := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have h : (1 - ‖z‖ ^ 2) ^ 2 * BOC.lap (discWeight κ) z = κ := BOC.invLap_log_bergman κ hz
  rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 h1.ne'), mul_comm, h]

/-- **Step C1.** The weight `κ log (1 / (1 - |z|²))` is a weight of the class `IsDW κ κ`, with
Laplacian `κ` times the area of curvature `-1`. -/
theorem isDW_discWeight {κ : ℝ} (hκ : 0 ≤ κ) :
    FRS.Disc.IsDW κ.toNNReal κ.toNNReal (discWeight κ) (κ.toNNReal • FRS.areaDisc) := by
  refine ⟨?_, le_rfl, le_rfl⟩
  have hΔ : ∀ z ∈ ball (0 : ℂ) 1,
      Laplacian.laplacian (discWeight κ) z = 4 * κ * (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
    intro z hz
    have h := lap_discWeight κ hz
    rw [BOC.lap] at h
    linear_combination 4 * h
  have e : (volume.restrict (ball (0 : ℂ) 1)).withDensity
      (fun z ↦ ENNReal.ofReal (Laplacian.laplacian (discWeight κ) z)) =
        κ.toNNReal • FRS.areaDisc := by
    have h1 : (volume.restrict (ball (0 : ℂ) 1)).withDensity
        (fun z ↦ ENNReal.ofReal (Laplacian.laplacian (discWeight κ) z)) =
          (volume.restrict (ball (0 : ℂ) 1)).withDensity
            (ENNReal.ofReal (4 * κ) • fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2)) := by
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [hΔ z hz, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    rw [h1, withDensity_smul' _ _ ENNReal.ofReal_ne_top, FRS.areaDisc,
      AnalysisToolkit.hyperbolicArea, smul_smul]
    have hk : ENNReal.ofReal (4 * κ) = ((κ.toNNReal * 4 : ℝ≥0) : ℝ≥0∞) := by
      rw [mul_comm 4 κ, ENNReal.ofReal_mul hκ, ENNReal.ofReal_ofNat, ENNReal.coe_mul]
      rfl
    rw [hk]
    rfl
  rw [← e]
  refine AnalysisToolkit.isSubharmonicWeight_of_contDiffOn isOpen_ball
    (contDiffOn_discWeight κ) fun z hz ↦ ?_
  rw [hΔ z hz]
  positivity

/-- **Step C2**: the full mass of the truncated Green function for the weight `discWeight κ`. -/
theorem fullMass_discWeight {κ : ℝ} (hκ : 0 ≤ κ) {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (FRS.Disc.gR R (FRS.Disc.dd z w))
        ∂(κ.toNNReal • FRS.areaDisc)) / ENNReal.ofReal (2 * Real.pi) =
      ENNReal.ofReal (κ * Real.log (1 / (1 - Real.tanh (R / 2) ^ 2))) := by
  have := Real.pi_pos
  have := Real.cosh_pos (R / 2)
  have h1 : 1 - Real.tanh (R / 2) ^ 2 = (Real.cosh (R / 2) ^ 2)⁻¹ := by
    have h2 := Real.cosh_sq_sub_sinh_sq (R / 2)
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination h2
  have hlog : Real.log (1 / (1 - Real.tanh (R / 2) ^ 2)) = 2 * Real.log (Real.cosh (R / 2)) := by
    rw [h1, one_div, inv_inv, Real.log_pow, Nat.cast_ofNat]
  have hae : (FRS.areaDisc.restrict (ball (0 : ℂ) 1)) = FRS.areaDisc :=
    Measure.restrict_eq_self_of_ae_mem FRS.Disc.ae_mem_areaDisc
  rw [Measure.restrict_smul, hae, lintegral_smul_measure,
    ← ofReal_integral_eq_lintegral_ofReal (FRS.Disc.integrable_gR hR hz)
      (.of_forall fun w ↦ le_max_left _ _), FRS.Disc.integral_gR hR hz, ENNReal.smul_def,
    smul_eq_mul, ← ENNReal.ofReal.eq_1, ← ENNReal.ofReal_mul hκ,
    ← ENNReal.ofReal_div_of_pos Real.two_pi_pos, hlog]
  congr 1
  field_simp
  ring

/-- **Step C3**: the lower bound for the mass of the kernel of the density for the weight
`discWeight κ`. -/
theorem le_discMass_discWeight {κ : ℝ} (hκ : 0 ≤ κ) {R : ℝ} (hR : 1 ≤ R) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal (κ * Real.log (1 / (1 - Real.tanh (R / 2) ^ 2)) - κ / Real.pi) ≤
      FRS.Disc.discMass R (κ.toNNReal • FRS.areaDisc) z := by
  have h := (FRS.Disc.discMass_bounds (isDW_discWeight hκ) hR hz).2.2.1
  rw [fullMass_discWeight hκ (by linarith) hz, Real.coe_toNNReal κ hκ] at h
  rw [ENNReal.ofReal_sub _ (div_nonneg hκ Real.pi_pos.le)]
  exact tsub_le_iff_right.2 h

end Tesi.Interpolation
