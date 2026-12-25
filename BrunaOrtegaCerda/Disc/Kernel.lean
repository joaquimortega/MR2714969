/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Defs
import BrunaOrtegaCerda.Disc.Calculus
import OrtegaCerdaMultipliers.Potential.GlobalKernels

/-!
# The kernel `K(z, ζ)` of the disc (M12, §4.1, p. 582)

See `blueprint/M12_DiscKernels.md`, §§1–2.

* `discKernel_eq_log_pseudoHyp`:
  `K(z, ζ) = (2π)⁻¹ log ρ(ζ, z) + (4π)⁻¹ (1 − |ζ|²) Re((1 + ζ̄z)/(1 − ζ̄z))`
  (valid for all `z, ζ`, with Lean's conventions `x / 0 = 0`, `log 0 = 0`); the second term is
  harmonic in `z` off `ζ̄z = 1`.
* `abs_discKernel_le`: the estimate (5) with the explicit constant `4/π` (from `OC.abs_kDisc_le`).
* `integral_discKernel_mul_laplacian`, `isWeakLaplacian_discKernel`: `Δ_z K(·, ζ) = δ_ζ` on `𝔻`.
* `exists_integral_abs_discKernel_le`: `∫_{|z| ≤ r} |K(z, ζ)| dA(z) ≲_r (1 − |ζ|²)²`.
* `discKernel_le_neg`: `K(z, ζ) ≤ −(1 − |ζ|²)² / (64π)` for `|z| ≤ 1/4 ≤ 3/4 ≤ |ζ| < 1`.

## Implementation notes

* The file now imports `Disc.Calculus` (for `sq_log_le_four_div`, `log_one_sub_add_le`).
* `abs_discKernel_le_aux` factors the common part of (★), (★★) and
  `exists_integral_abs_discKernel_le`; `integrable_log_pseudoHyp_mul_laplacian` and
  `integrableOn_sq_log_norm_sub_disc` are helpers for §1.5–1.6.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-- The part of `K(·, ζ)` that is harmonic on `{z : ζ̄ z ≠ 1}`:
`(1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z)) = (1 − |ζ|²)(1 − |ζ|²|z|²)/|1 − ζ̄ z|²`. -/
def poissonPart (ζ z : ℂ) : ℝ :=
  (1 - ‖ζ‖ ^ 2) * ((1 + conj ζ * z) / (1 - conj ζ * z)).re

/-- The kernel `K` of `Defs` agrees with the kernel `OC.kDisc` of the vendored library on
`𝔻 × 𝔻`. -/
theorem discKernel_eq_kDisc {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    discKernel z ζ = OC.kDisc z ζ := by
  have hD := OC.norm_one_sub_conj_mul_pos hζ hz
  rw [OC.kDisc_eq hz hζ]
  unfold discKernel OC.pseudoHyp
  have hb : (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2 =
      1 - (‖ζ - z‖ / ‖1 - conj ζ * z‖) ^ 2 := by
    have := OC.norm_one_sub_conj_mul_sq_sub ζ z
    rw [div_pow]
    field_simp
    linarith
  have hc : ‖z‖ ^ 2 * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 =
      ‖z‖ ^ 2 * (1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2 := by
    rw [div_pow]; ring
  rw [hb, hc, div_pow]

/-- `Re((1 + w)/(1 − w)) = (1 − |w|²)/|1 − w|²`. -/
theorem re_div_one_add (w : ℂ) (h : 1 - w ≠ 0) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have hn : Complex.normSq (1 - w) ≠ 0 := (Complex.normSq_pos.2 h).ne'
  rw [Complex.div_re, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im, Complex.normSq_apply] at *
  field_simp [hn]
  ring

/-- **The clean form of (4).**  For all `z, ζ ∈ ℂ` (both sides vanish when `ζ̄ z = 1`):
`K(z, ζ) = (2π)⁻¹ log ρ(ζ, z) + (4π)⁻¹ (1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z))`. -/
theorem discKernel_eq_log_pseudoHyp (z ζ : ℂ) :
    discKernel z ζ =
      (2 * Real.pi)⁻¹ * Real.log (OC.pseudoHyp ζ z) + (4 * Real.pi)⁻¹ * poissonPart ζ z := by
  by_cases h : 1 - conj ζ * z = 0
  · simp [discKernel, OC.pseudoHyp, poissonPart, h]
  · have hD : 0 < ‖1 - conj ζ * z‖ := norm_pos_iff.2 h
    unfold discKernel poissonPart
    rw [re_div_one_add _ h]
    have hl : Real.log (‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) =
        2 * Real.log (OC.pseudoHyp ζ z) := by
      unfold OC.pseudoHyp
      rw [← div_pow, Real.log_pow]; push_cast; ring
    rw [hl]
    have hw : ‖conj ζ * z‖ ^ 2 = ‖ζ‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_conj]; ring
    rw [hw]
    field_simp [hD.ne']
    ring

/-- `z ↦ (1 − |ζ|²) Re((1 + ζ̄ z)/(1 − ζ̄ z))` is harmonic where `ζ̄ z ≠ 1`. -/
theorem harmonicOnNhd_poissonPart (ζ : ℂ) :
    InnerProductSpace.HarmonicOnNhd (poissonPart ζ) {z | 1 - conj ζ * z ≠ 0} := by
  intro z hz
  have hF : AnalyticAt ℂ (fun z : ℂ ↦ (1 + conj ζ * z) / (1 - conj ζ * z)) z := by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 + conj ζ * z) z := by fun_prop
    have h2 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - conj ζ * z) z := by fun_prop
    exact h1.div h2 hz
  have := (hF.harmonicAt_re).const_smul (c := 1 - ‖ζ‖ ^ 2)
  exact this

/-- The uncurried kernel is Borel measurable. -/
theorem measurable_discKernel : Measurable (Function.uncurry discKernel) := by
  unfold discKernel Function.uncurry
  fun_prop

/-- **Estimate (5)** (p. 582), with the explicit constant `4/π`:
`|K(z, ζ)| ≤ (4/π) ((1 − |ζ|²)/|1 − ζ̄ z|)² (1 + log |(1 − ζ̄ z)/(ζ − z)|)` on `𝔻 × 𝔻`
(at `z = ζ` the logarithm is `log 0 = 0` in Lean and the bound still holds). -/
theorem abs_discKernel_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |discKernel z ζ| ≤
      4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 *
        (1 + Real.log (‖1 - conj ζ * z‖ / ‖ζ - z‖)) := by
  have hD := OC.norm_one_sub_conj_mul_pos hζ hz
  by_cases hne : z = ζ
  · subst hne
    have hD' := OC.norm_one_sub_conj_mul_self hz
    have ha : 0 < 1 - ‖z‖ ^ 2 := OC.one_sub_normSq_pos hz
    have hn : ‖z‖ ^ 2 ≤ 1 := by linarith
    simp only [discKernel, sub_self, norm_zero, hD', div_zero, Real.log_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, div_self ha.ne',
      one_pow, mul_one]
    have : (1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 = 1 := by
      field_simp
    rw [this]
    rw [abs_of_nonneg (by positivity)]
    rw [← sub_nonneg]
    have : 4 / Real.pi - (4 * Real.pi)⁻¹ * (0 + 1 + ‖z‖ ^ 2) =
        (15 - ‖z‖ ^ 2) / (4 * Real.pi) := by
      field_simp
      ring
    rw [this]
    apply div_nonneg _ (by positivity)
    linarith [hn]
  · rw [discKernel_eq_kDisc hz hζ]
    have := OC.abs_kDisc_le hz hζ hne
    unfold OC.pseudoHyp at this
    rwa [one_div_div] at this

/-- The logarithmic factor of (5) is at most `1 + log 2 + |log |z − ζ||`. -/
theorem one_add_log_le {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    1 + Real.log (‖1 - conj ζ * z‖ / ‖ζ - z‖) ≤ 1 + Real.log 2 + |Real.log ‖z - ζ‖| := by
  have hD := OC.norm_one_sub_conj_mul_pos hζ hz
  have hD2 : ‖1 - conj ζ * z‖ ≤ 2 := by
    have := OC.norm_one_sub_conj_mul_le ζ z
    have h1 := OC.norm_lt_one_of_mem_disc hz
    have h2 := OC.norm_lt_one_of_mem_disc hζ
    nlinarith [norm_nonneg z, norm_nonneg ζ]
  have hl2 : Real.log ‖1 - conj ζ * z‖ ≤ Real.log 2 := Real.log_le_log hD hD2
  rw [norm_sub_rev ζ z]
  rcases (norm_nonneg (z - ζ)).eq_or_lt with h | h
  · rw [← h]
    simp only [div_zero, Real.log_zero, abs_zero, add_zero]
    have := Real.log_pos (one_lt_two (α := ℝ))
    linarith
  · rw [Real.log_div hD.ne' h.ne']
    have := le_abs_self (-Real.log ‖z - ζ‖)
    rw [abs_neg] at this
    linarith

/-- Auxiliary form of (★), (★★): any bound `M` on the square factor of (5). -/
theorem abs_discKernel_le_aux {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) {M : ℝ}
    (hM : ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 ≤ M) :
    |discKernel z ζ| ≤ 4 / Real.pi * M * (1 + Real.log 2 + |Real.log ‖z - ζ‖|) := by
  have h1 := abs_discKernel_le hz hζ
  have h2 := one_add_log_le hz hζ
  set A := ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2
  have hA0 : 0 ≤ A := sq_nonneg _
  have hY : 0 ≤ 1 + Real.log 2 + |Real.log ‖z - ζ‖| := by
    have := Real.log_pos (one_lt_two (α := ℝ)); positivity
  refine h1.trans ?_
  have : A * (1 + Real.log (‖1 - conj ζ * z‖ / ‖ζ - z‖)) ≤
      M * (1 + Real.log 2 + |Real.log ‖z - ζ‖|) := by
    nlinarith [mul_nonneg hA0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hM) hY]
  calc 4 / Real.pi * A * (1 + Real.log (‖1 - conj ζ * z‖ / ‖ζ - z‖))
      = 4 / Real.pi * (A * (1 + Real.log (‖1 - conj ζ * z‖ / ‖ζ - z‖))) := by ring
    _ ≤ 4 / Real.pi * (M * (1 + Real.log 2 + |Real.log ‖z - ζ‖|)) := by gcongr
    _ = _ := by ring

/-- **(★) Bound uniform in `ζ`**: `|K(z, ζ)| ≤ (16/π)(1 + log 2 + |log |z − ζ||)` on `𝔻 × 𝔻`
(from (5), `(1 − |ζ|²)/|1 − ζ̄ z| ≤ 2` and `|1 − ζ̄ z| ≤ 2`). -/
theorem abs_discKernel_le_log {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |discKernel z ζ| ≤ 16 / Real.pi * (1 + Real.log 2 + |Real.log ‖z - ζ‖|) := by
  have hD := OC.norm_one_sub_conj_mul_pos hζ hz
  have h1 := OC.norm_lt_one_of_mem_disc hz
  have h2 := OC.norm_lt_one_of_mem_disc hζ
  have hD1 := OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z
  have hA : (1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖ ≤ 2 := by
    rw [div_le_iff₀ hD]
    nlinarith [norm_nonneg z, norm_nonneg ζ]
  have hA0 : 0 ≤ (1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖ := by
    apply div_nonneg _ hD.le; nlinarith [norm_nonneg ζ]
  have := abs_discKernel_le_aux hz hζ (M := 4) (by nlinarith)
  convert this using 1
  ring

/-- **(★★) Bound in the second variable**:
`|K(z, ζ)| ≤ (4/π)(1 − |z|)⁻² (1 + log 2 + |log |z − ζ||)` on `𝔻 × 𝔻`
(from (5), `|1 − ζ̄ z| ≥ 1 − |z|` and `1 − |ζ|² ≤ 1`). -/
theorem abs_discKernel_le_log' {z ζ : ℂ} (hz : z ∈ disc) (hζ : ζ ∈ disc) :
    |discKernel z ζ| ≤ 4 / Real.pi * (1 - ‖z‖)⁻¹ ^ 2 * (1 + Real.log 2 + |Real.log ‖z - ζ‖|) := by
  have hD := OC.norm_one_sub_conj_mul_pos hζ hz
  have h1 := OC.norm_lt_one_of_mem_disc hz
  have h2 := OC.norm_lt_one_of_mem_disc hζ
  have hD1 := OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z
  have hz0 : 0 < 1 - ‖z‖ := by linarith
  have hA : (1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖ ≤ (1 - ‖z‖)⁻¹ := by
    rw [div_le_iff₀ hD, inv_mul_eq_div, le_div_iff₀ hz0]
    nlinarith [norm_nonneg z, norm_nonneg ζ, mul_nonneg (norm_nonneg ζ) (sub_nonneg.2 h1.le)]
  have hA0 : 0 ≤ (1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖ := by
    apply div_nonneg _ hD.le; nlinarith [norm_nonneg ζ]
  exact abs_discKernel_le_aux hz hζ (M := (1 - ‖z‖)⁻¹ ^ 2) (by gcongr)

/-- `log ρ(ζ, ·) ΔΦ` is integrable for `Φ` of class `C²` with compact support in `𝔻`. -/
theorem integrable_log_pseudoHyp_mul_laplacian {ζ : ℂ} (hζ : ζ ∈ disc) {Φ : ℂ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hc : HasCompactSupport Φ) (hs : tsupport Φ ⊆ disc) :
    Integrable (fun z ↦ Real.log (OC.pseudoHyp ζ z) * Δ Φ z) := by
  set Ω : Set ℂ := {z | 1 - conj ζ * z ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne_fun (by fun_prop) continuous_const
  have hdΩ : disc ⊆ Ω := fun z hz ↦ OC.one_sub_conj_mul_ne_zero_of_mem hζ hz
  set h : ℂ → ℝ := fun z ↦ Real.log ‖1 - conj ζ * z‖
  have hharm : InnerProductSpace.HarmonicOnNhd h Ω := fun z hz ↦
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm hz
  have hΔc := OC.continuous_laplacian hΦ
  have hΔs := OC.hasCompactSupport_laplacian hc
  have hlogint : Integrable (fun z ↦ Real.log ‖z - ζ‖ * Δ Φ z) := by
    simpa [smul_eq_mul] using
      (OC.locallyIntegrable_log_norm_sub ζ).integrable_smul_right_of_hasCompactSupport hΔc hΔs
  have hhint : Integrable (fun z ↦ h z * Δ Φ z) :=
    OC.integrable_mul_of_tsupport_subset_real hΩ (hharm.contDiffOn.continuousOn) hΔc hΔs
      ((OC.tsupport_laplacian_subset Φ).trans (hs.trans hdΩ))
  refine (hlogint.sub hhint).congr ?_
  filter_upwards [Measure.ae_ne volume ζ] with z hz
  by_cases hz𝔻 : z ∈ disc
  · have h1 : ‖ζ - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hz))
    have h2 : ‖1 - conj ζ * z‖ ≠ 0 :=
      norm_ne_zero_iff.2 (OC.one_sub_conj_mul_ne_zero_of_mem hζ hz𝔻)
    simp only [Pi.sub_apply, h]
    rw [OC.pseudoHyp, Real.log_div h1 h2, norm_sub_rev]
    ring
  · have : Δ Φ z = 0 := OC.laplacian_eq_zero_of_notMem_tsupport fun h' ↦ hz𝔻 (hs h')
    simp [this]

/-- **`Δ_z K(·, ζ) = δ_ζ`** against `C²` functions with compact support in `𝔻`. -/
theorem integral_discKernel_mul_laplacian {ζ : ℂ} (hζ : ζ ∈ disc) {Φ : ℂ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hc : HasCompactSupport Φ) (hs : tsupport Φ ⊆ disc) :
    ∫ z, discKernel z ζ * Δ Φ z = Φ ζ := by
  set Ω : Set ℂ := {z | 1 - conj ζ * z ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne_fun (by fun_prop) continuous_const
  have hdΩ : disc ⊆ Ω := fun z hz ↦ OC.one_sub_conj_mul_ne_zero_of_mem hζ hz
  have hharm := harmonicOnNhd_poissonPart ζ
  have hΔc := OC.continuous_laplacian hΦ
  have hΔs := OC.hasCompactSupport_laplacian hc
  have hI2 : Integrable (fun z ↦ poissonPart ζ z * Δ Φ z) :=
    OC.integrable_mul_of_tsupport_subset_real hΩ (hharm.contDiffOn.continuousOn) hΔc hΔs
      ((OC.tsupport_laplacian_subset Φ).trans (hs.trans hdΩ))
  have hI1 := integrable_log_pseudoHyp_mul_laplacian hζ hΦ hc hs
  have hpt : (fun z ↦ discKernel z ζ * Δ Φ z) = fun z ↦
      (2 * Real.pi)⁻¹ * (Real.log (OC.pseudoHyp ζ z) * Δ Φ z) +
        (4 * Real.pi)⁻¹ * (poissonPart ζ z * Δ Φ z) := by
    funext z
    rw [discKernel_eq_log_pseudoHyp]
    ring
  rw [hpt, integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
    integral_const_mul, OC.integral_log_pseudoHyp_mul_laplacian hΦ hc hs hζ,
    OC.integral_mul_laplacian_eq_zero_of_harmonicOnNhd hΩ hharm hΦ hc (hs.trans hdΩ)]
  have := Real.pi_pos
  field_simp
  ring

/-- `(log |z − ζ|)²` is integrable on `𝔻` for `ζ ∈ 𝔻`. -/
theorem integrableOn_sq_log_norm_sub_disc {ζ : ℂ} (hζ : ζ ∈ disc) :
    IntegrableOn (fun z : ℂ ↦ Real.log ‖z - ζ‖ ^ 2) disc := by
  have hsub : disc ⊆ ball ζ 2 := by
    intro z hz
    have h1 := OC.norm_lt_one_of_mem_disc hz
    have h2 := OC.norm_lt_one_of_mem_disc hζ
    rw [mem_ball_iff_norm]
    calc ‖z - ζ‖ ≤ ‖z‖ + ‖ζ‖ := norm_sub_le _ _
      _ < 2 := by linarith
  have hI := (OC.integrableOn_inv_sub_ball ζ 2).mono_set hsub
  refine (hI.norm.const_mul 4).mono' ?_ ?_
  · exact ((Measurable.pow_const (Real.measurable_log.comp (by fun_prop)) 2)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz ↦ ?_)
    have h1 := OC.norm_lt_one_of_mem_disc hz
    have h2 := OC.norm_lt_one_of_mem_disc hζ
    have hle : ‖z - ζ‖ ≤ 2 := by
      calc ‖z - ζ‖ ≤ ‖z‖ + ‖ζ‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_inv]
    rcases (norm_nonneg (z - ζ)).eq_or_lt with h | h
    · rw [← h]; simp
    · have := sq_log_le_four_div h hle
      exact this

/-- `K(·, ζ) ∈ L²(𝔻)` (it is bounded by `C (1 + |log |z − ζ||)` on `𝔻`). -/
theorem memLp_two_discKernel_left {ζ : ℂ} (hζ : ζ ∈ disc) :
    MemLp (fun z ↦ discKernel z ζ) 2 (volume.restrict disc) := by
  have hmeas : Measurable (fun z ↦ discKernel z ζ) :=
    measurable_discKernel.of_uncurry_right
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hl := integrableOn_sq_log_norm_sub_disc hζ
  have hc : IntegrableOn (fun _ : ℂ ↦ (1 + Real.log 2) ^ 2) disc :=
    integrableOn_const (measure_ball_lt_top).ne
  refine ((hc.add hl).const_mul (2 * (16 / Real.pi) ^ 2)).mono' ?_ ?_
  · exact (hmeas.pow_const 2).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz ↦ ?_)
    have h := abs_discKernel_le_log hz hζ
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |discKernel z ζ| ^ 2 ≤ (16 / Real.pi * (1 + Real.log 2 + |Real.log ‖z - ζ‖|)) ^ 2 := by
          gcongr
      _ ≤ 2 * (16 / Real.pi) ^ 2 * ((1 + Real.log 2) ^ 2 + Real.log ‖z - ζ‖ ^ 2) := by
          have := sq_abs (Real.log ‖z - ζ‖)
          have h0 : 0 ≤ (16 / Real.pi) ^ 2 := sq_nonneg _
          nlinarith [mul_nonneg h0 (sq_nonneg (1 + Real.log 2 - |Real.log ‖z - ζ‖|))]

/-- `K(·, ζ) ∈ L¹(𝔻)`. -/
theorem integrableOn_discKernel_left {ζ : ℂ} (hζ : ζ ∈ disc) :
    IntegrableOn (fun z ↦ discKernel z ζ) disc := by
  have : IsFiniteMeasure (volume.restrict disc) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (memLp_two_discKernel_left hζ).integrable one_le_two

/-- `K(z, ·) ∈ L¹(𝔻)` for `z ∈ 𝔻` (it is bounded by `C_z (1 + |log |ζ − z||)` on `𝔻`). -/
theorem integrableOn_discKernel_right {z : ℂ} (hz : z ∈ disc) :
    IntegrableOn (discKernel z) disc := by
  have hsub : disc ⊆ closedBall z 2 := by
    intro w hw
    have h1 := OC.norm_lt_one_of_mem_disc hz
    have h2 := OC.norm_lt_one_of_mem_disc hw
    rw [mem_closedBall_iff_norm]
    calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hl := ((OC.integrableOn_log_norm_sub_closedBall z (R := 2) (by norm_num)).mono_set
    hsub).abs
  have hc : IntegrableOn (fun _ : ℂ ↦ (1 + Real.log 2)) disc :=
    integrableOn_const (measure_ball_lt_top).ne
  have hmeas : Measurable (discKernel z) :=
    measurable_discKernel.of_uncurry_left
  refine ((hc.add hl).const_mul (4 / Real.pi * (1 - ‖z‖)⁻¹ ^ 2)).mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w hw ↦ ?_)
  have h := abs_discKernel_le_log' hz hw
  rw [Real.norm_eq_abs]
  refine h.trans (le_of_eq ?_)
  rw [norm_sub_rev z w]
  simp only [Pi.add_apply]

/-- `Δ K(·, ζ) = δ_ζ` on `𝔻` in the sense of `IsWeakLaplacian`. -/
theorem isWeakLaplacian_discKernel {ζ : ℂ} (hζ : ζ ∈ disc) :
    IsWeakLaplacian disc (fun z ↦ discKernel z ζ) (Measure.dirac ζ) := by
  refine ⟨(integrableOn_discKernel_left hζ).locallyIntegrableOn, fun Φ hΦ ↦ ?_⟩
  rw [integral_discKernel_mul_laplacian hζ (hΦ.1.of_le (by norm_cast)) hΦ.2.1 hΦ.2.2,
    integral_dirac]

/-- **Local `L¹` bound in the first variable.** For `r < 1` there is `C` with
`∫_{|z| ≤ r} |K(z, ζ)| dA(z) ≤ C (1 − |ζ|²)²` for every `ζ ∈ 𝔻`. -/
theorem exists_integral_abs_discKernel_le {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ disc,
      IntegrableOn (fun z ↦ discKernel z ζ) (closedBall 0 r) ∧
        ∫ z in closedBall 0 r, |discKernel z ζ| ≤ C * (1 - ‖ζ‖ ^ 2) ^ 2 := by
  set r' := max r 0
  have hr'1 : r' < 1 := max_lt hr one_pos
  have hr'0 : 0 < 1 - r' := by linarith
  obtain ⟨M0, hM0⟩ := OC.integrableOn_log_norm_sub_uniform (isCompact_closedBall (0 : ℂ) r)
    (isCompact_closedBall (0 : ℂ) 1)
  have hM0nn : 0 ≤ M0 := by
    have := (hM0 0 (mem_closedBall_self zero_le_one)).2
    exact le_trans (integral_nonneg fun _ ↦ abs_nonneg _) this
  set V : ℝ := (volume (disc)).toReal
  have hvol : (volume (closedBall (0 : ℂ) r)).toReal ≤ V := by
    apply ENNReal.toReal_mono measure_ball_lt_top.ne
    exact measure_mono (closedBall_subset_ball hr)
  set a : ℝ := 1 + Real.log 2
  have ha0 : 0 ≤ a := by have := Real.log_pos (one_lt_two (α := ℝ)); positivity
  refine ⟨4 / Real.pi * (1 - r') ⁻¹ ^ 2 * (a * V + M0), by positivity, fun ζ hζ ↦ ?_⟩
  set c : ℝ := 4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / (1 - r')) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ z ∈ closedBall (0 : ℂ) r, |discKernel z ζ| ≤
      c * (a + |Real.log ‖z - ζ‖|) := by
    intro z hz
    have hz' : ‖z‖ ≤ r' := (mem_closedBall_zero_iff.1 hz).trans (le_max_left _ _)
    have hzd : z ∈ disc := by
      rw [mem_ball_zero_iff]; linarith
    have hD := OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z
    have hDpos := OC.norm_one_sub_conj_mul_pos hζ hzd
    have h2 := OC.norm_lt_one_of_mem_disc hζ
    have hA : (1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖ ≤ (1 - ‖ζ‖ ^ 2) / (1 - r') := by
      apply div_le_div_of_nonneg_left (by nlinarith [norm_nonneg ζ]) hr'0
      nlinarith [norm_nonneg ζ, norm_nonneg z]
    have hA0 : 0 ≤ (1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖ := by
      apply div_nonneg _ hDpos.le; nlinarith [norm_nonneg ζ]
    have := abs_discKernel_le_aux hzd hζ (M := ((1 - ‖ζ‖ ^ 2) / (1 - r')) ^ 2) (by gcongr)
    convert this using 2
  have hζcb : ζ ∈ closedBall (0 : ℂ) 1 := by
    simpa using (OC.norm_lt_one_of_mem_disc hζ).le
  have hlog : IntegrableOn (fun z : ℂ ↦ |Real.log ‖z - ζ‖|) (closedBall 0 r) :=
    (hM0 ζ hζcb).1.abs
  have hconst : IntegrableOn (fun _ : ℂ ↦ a) (closedBall (0 : ℂ) r) :=
    integrableOn_const (measure_closedBall_lt_top).ne
  have hmaj : IntegrableOn (fun z : ℂ ↦ c * (a + |Real.log ‖z - ζ‖|)) (closedBall 0 r) :=
    (hconst.add hlog).const_mul c
  have hmeas : Measurable (fun z ↦ discKernel z ζ) := measurable_discKernel.of_uncurry_right
  have hint : IntegrableOn (fun z ↦ discKernel z ζ) (closedBall 0 r) :=
    hmaj.mono' hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_closedBall).2
        (Eventually.of_forall fun z hz ↦ by simpa [Real.norm_eq_abs] using hpt z hz))
  refine ⟨hint, ?_⟩
  have h1 : ∫ z in closedBall (0 : ℂ) r, |discKernel z ζ| ≤
      ∫ z in closedBall (0 : ℂ) r, c * (a + |Real.log ‖z - ζ‖|) :=
    setIntegral_mono_on hint.abs hmaj measurableSet_closedBall hpt
  refine h1.trans ?_
  rw [integral_const_mul, integral_add hconst hlog]
  simp only [integral_const, smul_eq_mul]
  have h3 : ∫ z in closedBall (0 : ℂ) r, |Real.log ‖z - ζ‖| ≤ M0 :=
    (hM0 ζ hζcb).2
  have h4 : (volume.restrict (closedBall (0 : ℂ) r)).real univ * a ≤ V * a := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact mul_le_mul_of_nonneg_right hvol ha0
  calc c * ((volume.restrict (closedBall (0 : ℂ) r)).real univ • a + _) ≤ c * (V * a + M0) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ h3) hc0
        simpa [smul_eq_mul] using h4
    _ = _ := by rw [hc]; field_simp

/-- **A pointwise lower bound for `−K`.** For `|z| ≤ 1/4` and `3/4 ≤ |ζ| < 1`,
`K(z, ζ) ≤ −(1 − |ζ|²)² / (64π)`. -/
theorem discKernel_le_neg {z ζ : ℂ} (hz : ‖z‖ ≤ 1 / 4) (hζ1 : 3 / 4 ≤ ‖ζ‖) (hζ : ζ ∈ disc) :
    discKernel z ζ ≤ -(64 * Real.pi)⁻¹ * (1 - ‖ζ‖ ^ 2) ^ 2 := by
  have hzd : z ∈ disc := by rw [mem_ball_zero_iff]; linarith
  have hne : z ≠ ζ := by
    rintro rfl; linarith
  have h2 := OC.norm_lt_one_of_mem_disc hζ
  have hD := OC.norm_one_sub_conj_mul_pos hζ hzd
  have hDl := OC.one_sub_mul_le_norm_one_sub_conj_mul ζ z
  have hDu := OC.norm_one_sub_conj_mul_le ζ z
  set D := ‖1 - conj ζ * z‖
  set s := 1 - ‖ζ‖ ^ 2
  have hs0 : 0 < s := by nlinarith [norm_nonneg ζ]
  have hDl' : 3 / 4 ≤ D := by nlinarith [norm_nonneg ζ, norm_nonneg z]
  have hDu' : D ≤ 5 / 4 := by nlinarith [norm_nonneg ζ, norm_nonneg z]
  have hD2l : 9 / 16 ≤ D ^ 2 := by nlinarith
  have hD2u : D ^ 2 ≤ 25 / 16 := by nlinarith
  have hD2 : 0 < D ^ 2 := by positivity
  rw [discKernel_eq_kDisc hzd hζ, OC.kDisc_eq hzd hζ]
  set ρ := OC.pseudoHyp ζ z with hρ
  have hρ0 : 0 < ρ := by
    apply div_pos _ hD
    exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have hρ1 : ρ < 1 := OC.pseudoHyp_lt_one hζ hzd
  set t := 1 - ρ ^ 2 with ht
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t < 1 := by nlinarith
  have hlog : Real.log (ρ ^ 2) + t ≤ -(t ^ 2 / 2) := by
    have := log_one_sub_add_le ht0 ht1
    rwa [ht, sub_sub_cancel] at this
  have htD : t = s * (1 - ‖z‖ ^ 2) / D ^ 2 := by
    have h5 : D ^ 2 - ‖ζ - z‖ ^ 2 = s * (1 - ‖z‖ ^ 2) := OC.norm_one_sub_conj_mul_sq_sub ζ z
    have hρ2 : ρ ^ 2 = ‖ζ - z‖ ^ 2 / D ^ 2 := by
      rw [hρ]; unfold OC.pseudoHyp; rw [div_pow]
    rw [ht, hρ2, eq_div_iff hD2.ne', sub_mul, div_mul_cancel₀ _ hD2.ne']
    linarith
  have hz2 : ‖z‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg z]
  have htl : 3 / 5 * s ≤ t := by
    rw [htD, le_div_iff₀ hD2]
    nlinarith
  have hlast : ‖z‖ ^ 2 * s ^ 2 / D ^ 2 ≤ s ^ 2 / 9 := by
    rw [div_le_iff₀ hD2]
    nlinarith [sq_nonneg s]
  have hX : Real.log (ρ ^ 2) + (1 - ρ ^ 2) + ‖z‖ ^ 2 * s ^ 2 / D ^ 2 ≤ -(1 / 16) * s ^ 2 := by
    have : 9 / 25 * s ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith [sq_nonneg s]
  calc (4 * Real.pi)⁻¹ * (Real.log (ρ ^ 2) + (1 - ρ ^ 2) + ‖z‖ ^ 2 * s ^ 2 / D ^ 2)
      ≤ (4 * Real.pi)⁻¹ * (-(1 / 16) * s ^ 2) := by gcongr
    _ = -(64 * Real.pi)⁻¹ * s ^ 2 := by field_simp; ring

end Disc

end BrOC
