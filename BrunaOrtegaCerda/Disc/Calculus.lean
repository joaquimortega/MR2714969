/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Foundations.Calculus
import OrtegaCerdaMultipliers.Foundations.Wirtinger

/-!
# Calculus helpers for the disc kernels (M12)

See `blueprint/M12_DiscKernels.md`, §1.0.

* `laplacian_comp_normSq_mul`: the radial form of the product rule for the Laplacian (M01's
  `BrOC.laplacian_mul`), `Δ(c(|ζ|²) Ψ) = c ΔΨ + 4 (c′ + |ζ|² c″) Ψ + 4 c′ DΨ(ζ)[ζ]`.
* `fderiv_comp_normSq_apply`, `fderiv_log_normSq_apply`, `fderiv_re_apply`: directional derivatives
  of `c(|·|²)`, `log |g|²` and `Re F` (`g`, `F` holomorphic).
* Elementary inequalities: `log(1 − t) + t ≤ −t²/2`, `t²/2 ≤ (1 − t) log(1 − t) + t ≤ t²`,
  `(log s)² ≤ 4/s`, `t |log t| ≤ e⁻¹`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## Product rules -/

/-- The derivative of `w ↦ c(|w|²)`: `D[c(|·|²)](ζ)[h] = 2 c′(|ζ|²) ⟨ζ, h⟩`. -/
theorem fderiv_comp_normSq_apply {c : ℝ → ℝ} {ζ : ℂ} (hc : DifferentiableAt ℝ c (‖ζ‖ ^ 2))
    (h : ℂ) :
    fderiv ℝ (fun w ↦ c (‖w‖ ^ 2)) ζ h = 2 * deriv c (‖ζ‖ ^ 2) * (ζ.re * h.re + ζ.im * h.im) := by
  have hd : HasFDerivAt (fun u : ℂ ↦ c (‖u‖ ^ 2))
      (deriv c (‖ζ‖ ^ 2) • (2 • innerSL ℝ ζ : ℂ →L[ℝ] ℝ)) ζ :=
    hc.hasDerivAt.comp_hasFDerivAt ζ (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt
  rw [hd.fderiv]
  simp [Complex.inner]
  ring

/-- **Radial factor times a function** (M01's product rule `BrOC.laplacian_mul` with
`f = c(|·|²)`):
`Δ(c(|ζ|²) Ψ) = c ΔΨ + 4 (c′ + |ζ|² c″) Ψ + 4 c′ DΨ(ζ)[ζ]`. -/
theorem laplacian_comp_normSq_mul {c : ℝ → ℝ} {Ψ : ℂ → ℝ} {ζ : ℂ} (hc : ContDiff ℝ 2 c)
    (hΨ : ContDiffAt ℝ 2 Ψ ζ) :
    Δ (fun w ↦ c (‖w‖ ^ 2) * Ψ w) ζ =
      c (‖ζ‖ ^ 2) * Δ Ψ ζ +
        4 * (deriv c (‖ζ‖ ^ 2) + ‖ζ‖ ^ 2 * deriv (deriv c) (‖ζ‖ ^ 2)) * Ψ ζ +
        4 * deriv c (‖ζ‖ ^ 2) * fderiv ℝ Ψ ζ ζ := by
  have hf : ContDiffAt ℝ 2 (fun w : ℂ ↦ c (‖w‖ ^ 2)) ζ :=
    hc.contDiffAt.comp ζ (contDiff_norm_sq ℝ).contDiffAt
  rw [BrOC.laplacian_mul hf hΨ, OC.laplacian_eq_four_mul_lap (fun w : ℂ ↦ c (‖w‖ ^ 2)),
    OC.lap_comp_normSq hc.contDiffAt]
  have h1 : inner ℝ (gradient (fun w : ℂ ↦ c (‖w‖ ^ 2)) ζ) (gradient Ψ ζ) =
      fderiv ℝ (fun w : ℂ ↦ c (‖w‖ ^ 2)) ζ (gradient Ψ ζ) := inner_gradient_left
  have h2 : fderiv ℝ Ψ ζ ζ = inner ℝ (gradient Ψ ζ) ζ := (inner_gradient_left).symm
  rw [h1, fderiv_comp_normSq_apply (hc.contDiffAt.differentiableAt (by norm_num)), h2]
  simp only [Complex.inner]
  simp
  ring

/-- `D(log |g|²)(z)[h] = 2 Re(g′(z) h / g(z))` for `g` holomorphic at `z`, `g z ≠ 0`. -/
theorem fderiv_log_normSq_apply {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hz : g z ≠ 0) (h : ℂ) :
    fderiv ℝ (fun w ↦ Real.log (‖g w‖ ^ 2)) z h = 2 * (deriv g z * h / g z).re := by
  have h1 : HasFDerivAt (fun u : ℂ ↦ ‖u‖ ^ 2) (2 • innerSL ℝ (g z) : ℂ →L[ℝ] ℝ) (g z) :=
    (hasStrictFDerivAt_norm_sq (g z)).hasFDerivAt
  have h2 := h1.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hne : ‖g z‖ ^ 2 ≠ 0 := by positivity
  have h3 := (Real.hasDerivAt_log hne).comp_hasFDerivAt z h2
  have h4 : fderiv ℝ (fun w ↦ Real.log (‖g w‖ ^ 2)) z = _ := h3.fderiv
  rw [h4]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply]
  simp only [coe_innerSL_apply, Complex.inner, mul_re, conj_re, mul_im, conj_im, mul_neg,
    sub_neg_eq_add, smul_add, nsmul_eq_mul, Nat.cast_ofNat, Complex.div_re,
    Complex.normSq_eq_norm_sq]
  have : ‖g z‖ ^ 2 = (g z).re ^ 2 + (g z).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn : (g z).re ^ 2 + (g z).im ^ 2 ≠ 0 := this ▸ hne
  rw [this]
  field_simp
  ring

/-- `D(Re F)(z)[h] = Re(F′(z) h)` for `F` holomorphic at `z`. -/
theorem fderiv_re_apply {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) (h : ℂ) :
    fderiv ℝ (fun w ↦ (F w).re) z h = (deriv F z * h).re := by
  have h1 := Complex.reCLM.hasFDerivAt.comp z (hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have : HasFDerivAt (fun w ↦ (F w).re) _ z := h1
  rw [this.fderiv]
  simp
  ring

/-! ## Elementary inequalities -/

/-- `log(1 − t) + t ≤ −t²/2` for `0 ≤ t < 1`. -/
theorem log_one_sub_add_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Real.log (1 - t) + t ≤ -(t ^ 2 / 2) := by
  have hd : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) + t + t ^ 2 / 2)
      (-(x ^ 2 / (1 - x))) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have := (((hasDerivAt_id x).const_sub 1).log hx1).add (hasDerivAt_id x)
      |>.add (((hasDerivAt_id x).pow 2).div_const 2)
    refine HasDerivAt.congr_deriv this ?_
    simp only [id]
    field_simp
    ring
  have hanti : AntitoneOn (fun t : ℝ ↦ Real.log (1 - t) + t + t ^ 2 / 2) (Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro x hx
      exact (hd x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      rw [(hd x ⟨hx.1.le, hx.2⟩).deriv]
      have : 0 < 1 - x := by linarith [hx.2]
      have : 0 ≤ x ^ 2 / (1 - x) := by positivity
      linarith
  have := hanti (a := 0) (b := t) ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  simp at this
  linarith

/-- `t²/2 ≤ (1 − t) log(1 − t) + t ≤ t²` for `0 ≤ t ≤ 1` (with `0 · log 0 = 0` at `t = 1`). -/
theorem sq_div_two_le_and_le_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t ^ 2 / 2 ≤ (1 - t) * Real.log (1 - t) + t ∧ (1 - t) * Real.log (1 - t) + t ≤ t ^ 2 := by
  rcases h1.eq_or_lt with rfl | h1
  · norm_num
  have hpos : 0 < 1 - t := by linarith
  have hlog : Real.log (1 - t) ≤ -t := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  constructor
  · have hd : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt
        (fun t : ℝ ↦ (1 - t) * Real.log (1 - t) + t - t ^ 2 / 2)
        (-Real.log (1 - x) - x) x := by
      intro x hx
      have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
      have := ((((hasDerivAt_id x).const_sub 1).mul (((hasDerivAt_id x).const_sub 1).log hx1)).add
        (hasDerivAt_id x)).sub (((hasDerivAt_id x).pow 2).div_const 2)
      refine HasDerivAt.congr_deriv this ?_
      simp only [id]
      field_simp
      ring
    have hmono : MonotoneOn (fun t : ℝ ↦ (1 - t) * Real.log (1 - t) + t - t ^ 2 / 2) (Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro x hx
        exact (hd x hx).continuousAt.continuousWithinAt
      · rw [interior_Ico]
        intro x hx
        exact (hd x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Ico]
        intro x hx
        rw [(hd x ⟨hx.1.le, hx.2⟩).deriv]
        have h2 := log_one_sub_add_le hx.1.le hx.2
        nlinarith [sq_nonneg x]
    have := hmono (a := 0) (b := t) ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
    simp at this
    linarith
  · nlinarith

/-- `(log s)² ≤ 4/s` for `0 < s ≤ 2`. -/
theorem sq_log_le_four_div {s : ℝ} (h0 : 0 < s) (h2 : s ≤ 2) : Real.log s ^ 2 ≤ 4 / s := by
  rcases le_or_gt s 1 with h | h
  · have hu : 0 < Real.sqrt s := Real.sqrt_pos.2 h0
    have hu2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt h0.le
    have hl : Real.log s = 2 * Real.log (Real.sqrt s) := by
      conv_lhs => rw [← hu2]
      rw [Real.log_pow]; push_cast; ring
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hu)
    rw [Real.log_inv] at h3
    have h4 : -Real.log (Real.sqrt s) ≤ (Real.sqrt s)⁻¹ := by linarith [inv_pos.2 hu]
    have h5 : 0 ≤ -Real.log (Real.sqrt s) := by
      have := Real.log_nonpos hu.le (by nlinarith : Real.sqrt s ≤ 1)
      linarith
    have : Real.log s ^ 2 = 4 * (-Real.log (Real.sqrt s)) ^ 2 := by rw [hl]; ring
    rw [this]
    calc 4 * (-Real.log (Real.sqrt s)) ^ 2 ≤ 4 * ((Real.sqrt s)⁻¹) ^ 2 := by gcongr
      _ = 4 / s := by rw [inv_pow, hu2]; ring
  · have h3 := Real.log_le_sub_one_of_pos h0
    have h4 : 0 ≤ Real.log s := Real.log_nonneg h.le
    rw [le_div_iff₀ h0]
    nlinarith

/-- `t |log t| ≤ e⁻¹` for `0 ≤ t ≤ 1`. -/
theorem mul_abs_log_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * |Real.log t| ≤ Real.exp (-1) := by
  rcases h0.eq_or_lt with rfl | h
  · simp [(Real.exp_pos _).le]
  rw [abs_of_nonpos (Real.log_nonpos h0 h1)]
  have h2 := Real.log_le_sub_one_of_pos (show 0 < t⁻¹ * Real.exp (-1) by positivity)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_exp] at h2
  have h3 : -Real.log t ≤ t⁻¹ * Real.exp (-1) := by linarith
  calc t * -Real.log t ≤ t * (t⁻¹ * Real.exp (-1)) := by gcongr
    _ = Real.exp (-1) := by field_simp

end Disc

end BrOC
