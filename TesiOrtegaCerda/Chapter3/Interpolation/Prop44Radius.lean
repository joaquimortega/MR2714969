/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Disc.Geometry
import TesiOrtegaCerda.Chapter3.Interpolation.Prop44
import TesiOrtegaCerda.Foundations.Dilation

/-!
# Proposition 4.4 with discs of any radius

Blueprint `M50_GeneralData.md`, A1: the case of weights of class `C²` and discs of radius `ρ`, by
dilation.
-/

open MeasureTheory Metric Set Filter Topology BOC Complex
open scoped ENNReal NNReal

noncomputable section

namespace Tesi.Interpolation

/-- If `∂̄v = ρ f(ρ ·)`, then `∂̄(v(· / ρ)) = f`. -/
private lemma isWeakDbarSol_scale {ρ : ℝ} (hρ : 0 < ρ) {v f : ℂ → ℂ}
    (h : IsWeakDbarSol univ v fun z ↦ ρ * f (ρ * z)) :
    IsWeakDbarSol univ (fun z ↦ v ((ρ⁻¹ : ℝ) * z)) f := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  obtain ⟨h1, h2, h3⟩ := h
  rw [locallyIntegrableOn_univ] at h1 h2
  have hf : LocallyIntegrable f := by
    have := (locallyIntegrable_scale (inv_pos.2 hρ) h2).smul (ρ : ℂ)⁻¹
    refine this.congr (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
    rw [← mul_assoc, inv_mul_cancel₀ hρc, one_mul, ← mul_assoc, mul_inv_cancel₀ hρc, one_mul]
  refine ⟨locallyIntegrableOn_univ.2 (locallyIntegrable_scale (inv_pos.2 hρ) h1),
    locallyIntegrableOn_univ.2 hf, fun α hα hc _ ↦ ?_⟩
  have hm : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ ↦ (ρ : ℂ) * z := contDiff_const.mul contDiff_id
  have hαρ : ContDiff ℝ (⊤ : ℕ∞) fun z ↦ α (ρ * z) := hα.comp hm
  have hcρ : HasCompactSupport fun z ↦ α (ρ * z) :=
    hc.comp_homeomorph (Homeomorph.mulLeft₀ (ρ : ℂ) hρc)
  have hd : ∀ z, dbar (fun z ↦ α (ρ * z)) z = ρ * dbar α (ρ * z) := by
    intro z
    have hz : HasFDerivAt (fun z : ℂ ↦ (ρ : ℂ) * z)
        ((ρ : ℂ) • ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).const_mul (ρ : ℂ)
    have hαz := ((hα.differentiable (by simp)) (ρ * z)).hasFDerivAt.comp z hz
    have hαz' : fderiv ℝ (fun z ↦ α (ρ * z)) z = _ := hαz.fderiv
    have hr : ∀ w : ℂ, fderiv ℝ α (ρ * z) (ρ * w) = ρ * fderiv ℝ α (ρ * z) w := fun w ↦ by
      simpa only [Complex.real_smul] using (fderiv ℝ α (ρ * z)).map_smul ρ w
    have hi : ∀ w : ℂ, ((ρ : ℂ) • ContinuousLinearMap.id ℝ ℂ) w = ρ * w := fun w ↦ rfl
    rw [dbar, dbar, hαz']
    simp only [ContinuousLinearMap.comp_apply, hi, hr]
    ring
  have key := h3 _ hαρ hcρ (subset_univ _)
  simp only [hd] at key
  have e1 : ∫ z, v z * (ρ * dbar α (ρ * z)) =
      (ρ ^ 2)⁻¹ • ∫ z, v ((ρ⁻¹ : ℝ) * z) * (ρ * dbar α z) := by
    rw [← integral_scale hρ]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only
    rw [← mul_assoc ((ρ⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul, inv_mul_cancel₀ hρ.ne',
      Complex.ofReal_one, one_mul]
  have e2 : ∫ z, (ρ : ℂ) * f (ρ * z) * α (ρ * z) = (ρ ^ 2)⁻¹ • ∫ z, (ρ : ℂ) * f z * α z :=
    integral_scale hρ fun z ↦ (ρ : ℂ) * f z * α z
  rw [e1, e2, ← smul_neg] at key
  have hne : ((ρ ^ 2)⁻¹ : ℝ) ≠ 0 := by positivity
  have key' := smul_right_injective ℂ hne key
  have e3 : ∫ z, v ((ρ⁻¹ : ℝ) * z) * (ρ * dbar α z) =
      ρ * ∫ z, v ((ρ⁻¹ : ℝ) * z) * dbar α z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only; ring)
  have e4 : ∫ z, (ρ : ℂ) * f z * α z = ρ * ∫ z, f z * α z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only; ring)
  rw [e3, e4, ← mul_neg] at key'
  exact mul_left_cancel₀ hρc key'

private lemma lap_scale {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (ρ : ℝ) (z : ℂ) :
    lap (fun z ↦ ψ (ρ * z)) z = ρ ^ 2 * lap ψ (ρ * z) := by
  have hd : ∀ w : ℂ, HasDerivAt (fun z : ℂ ↦ (ρ : ℂ) * z) (ρ : ℂ) w := fun w ↦ by
    simpa using (hasDerivAt_id w).const_mul (ρ : ℂ)
  have h := lap_comp_holomorphic (u := ψ) (F := fun z : ℂ ↦ (ρ : ℂ) * z) (z := z)
    (Eventually.of_forall fun w ↦ (hd w).differentiableAt) hψ.contDiffAt
    (contDiff_const.mul contDiff_id).contDiffAt
  rw [(hd z).deriv, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm] at h
  exact h

private lemma supBall_scale (ψ : ℂ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    supBall (fun z ↦ ψ (ρ * z)) 1 z = supBall ψ ρ (ρ * z) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hn : ∀ w : ℂ, dist (ρ * w) (ρ * z) = ρ * dist w z := fun w ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  refine Equiv.iSup_congr
    ((Homeomorph.mulLeft₀ (ρ : ℂ) hρc).toEquiv.subtypeEquiv fun w ↦ ?_) fun w ↦ rfl
  change w ∈ ball z 1 ↔ (ρ : ℂ) * w ∈ ball ((ρ : ℂ) * z) ρ
  rw [mem_ball, mem_ball, hn, mul_lt_iff_lt_one_right hρ]

/-- Proposition 4.4 for weights of class `C²`, with the supremum over discs of radius `ρ`. -/
lemma proposition4_4_radius {p : ℝ} (hp : 2 ≤ p) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → (∀ z, δ ≤ lap ψ z) → ∀ f : ℂ → ℂ,
      AEStronglyMeasurable f →
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * ψ z)) < ∞ →
      ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧
        ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ p * Real.exp (-(p / 2) * supBall ψ ρ z)) ≤
          ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * ψ z)) := by
  obtain ⟨C, hC⟩ := proposition4_4 hp (δ := ρ ^ 2 * δ) (by positivity)
  have hinv : ∀ z : ℂ, ((ρ⁻¹ : ℝ) : ℂ) * (ρ * z) = z := fun z ↦ by
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hρ.ne', Complex.ofReal_one, one_mul]
  refine ⟨ρ ^ p * C, fun ψ hψ hlap f hf hfin ↦ ?_⟩
  have hm := quasiMeasurePreserving_scale hρ
  have e : ∀ z, ENNReal.ofReal (‖(ρ : ℂ) * f (ρ * z)‖ ^ p * Real.exp (-(p / 2) * ψ (ρ * z))) =
      ENNReal.ofReal (ρ ^ p) *
        ENNReal.ofReal (‖f (ρ * z)‖ ^ p * Real.exp (-(p / 2) * ψ (ρ * z))) := fun z ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le (norm_nonneg _), mul_assoc]
  have hI : ∫⁻ z, ENNReal.ofReal (‖(ρ : ℂ) * f (ρ * z)‖ ^ p *
      Real.exp (-(p / 2) * ψ (ρ * z))) = ENNReal.ofReal (ρ ^ p) * (ENNReal.ofReal (ρ ^ 2)⁻¹ *
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * ψ z))) := by
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_scale hρ fun z ↦ ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * ψ z))]
  obtain ⟨v, hv, hvI⟩ := hC (fun z ↦ ψ (ρ * z)) (hψ.comp (contDiff_const.mul contDiff_id))
    (fun z ↦ by
      rw [lap_scale hψ]
      exact mul_le_mul_of_nonneg_left (hlap _) (sq_nonneg ρ))
    (fun z ↦ ρ * f (ρ * z)) ((hf.comp_quasiMeasurePreserving hm).const_mul _)
    (by rw [hI]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
  refine ⟨_, isWeakDbarSol_scale hρ hv, ?_⟩
  rw [hI] at hvI
  have e5 : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ p *
      Real.exp (-(p / 2) * supBall (fun z ↦ ψ (ρ * z)) 1 z)) = ENNReal.ofReal (ρ ^ 2)⁻¹ *
        ∫⁻ z, ENNReal.ofReal (‖v ((ρ⁻¹ : ℝ) * z)‖ ^ p *
          Real.exp (-(p / 2) * supBall ψ ρ z)) := by
    rw [← lintegral_scale hρ]
    refine lintegral_congr fun z ↦ ?_
    rw [supBall_scale ψ hρ, hinv]
  rw [e5] at hvI
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le p)]
  have h0 : ENNReal.ofReal (ρ ^ 2)⁻¹ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 (hvI.trans_eq ?_)
  ring

end Tesi.Interpolation
