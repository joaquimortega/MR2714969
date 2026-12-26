/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.CauchyTransform
public import TesiOrtegaCerda.Chapter2.Bounded.Form.Wirtinger

/-!
# The Cauchy transform in one variable, with the other variable as a parameter

For `F` smooth in `ℂ²` and a smooth cut-off `χ` with compact support, the function
`z ↦ C[χ F(·, z₂)](z₁)` is smooth in `ℂ²`, solves `∂̄₁ v = χ(z₁) F(z)`, and `∂̄₂` commutes with
the transform.
-/

public section

open MeasureTheory Metric Set Filter TauCeti
open scoped ContDiff Convolution Topology

namespace Tesi.Bounded

/-- The Cauchy transform of `w ↦ χ w * F (w, z₂)`, evaluated at `z₁`. -/
@[expose] noncomputable def cauchyParam (χ : ℂ → ℂ) (F : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  cauchyTransform (fun w ↦ χ w * F (w, z.2)) z.1

variable {χ : ℂ → ℂ} {F : ℂ × ℂ → ℂ}

private noncomputable def kern (t : ℂ) : ℂ := (Real.pi : ℂ)⁻¹ * t⁻¹

private theorem locallyIntegrable_kern : LocallyIntegrable kern := by
  have h : LocallyIntegrable (fun t : ℂ ↦ (0 - t)⁻¹) := Complex.locallyIntegrable_sub_inv 0
  have e : kern = (-(Real.pi : ℂ)⁻¹) • fun t : ℂ ↦ (0 - t)⁻¹ := by
    funext t
    simp [kern, inv_neg]
  rw [e]
  exact h.smul _

private theorem cauchyParam_eq_integral (χ : ℂ → ℂ) (F : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    cauchyParam χ F z = ∫ t, kern t * (χ (z.1 - t) * F (z.1 - t, z.2)) := by
  rw [cauchyParam, cauchyTransform_apply, smul_eq_mul, ← integral_const_mul,
    ← integral_sub_left_eq_self _ volume z.1]
  congr 1 with t
  simp only [kern, sub_sub_cancel, smul_eq_mul, mul_assoc]

/-- The transform with parameter is smooth. -/
theorem contDiff_cauchyParam (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (cauchyParam χ F) := by
  have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (P := ℂ) (G := ℂ) (n := ⊤)
    (f := kern) (μ := volume) (g := fun p x ↦ χ x * F (x, p)) (s := univ) (k := tsupport χ)
    (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ hχc
    (fun p x _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
    locallyIntegrable_kern
    (((hχ.comp contDiff_snd).mul (hF.comp (contDiff_snd.prodMk contDiff_fst))).contDiffOn)
  rw [univ_prod_univ, contDiffOn_univ] at h
  have e : cauchyParam χ F = (fun q : ℂ × ℂ ↦
      (kern ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fun x ↦ χ x * F (x, q.1)) q.2) ∘
        fun z ↦ (z.2, z.1) := by
    funext z
    rw [cauchyParam_eq_integral]
    rfl
  rw [e]
  exact h.comp (contDiff_snd.prodMk contDiff_fst)

private theorem contDiff_data (hχ : ContDiff ℝ ∞ χ) (hF : ContDiff ℝ ∞ F) (p : ℂ) :
    ContDiff ℝ ∞ fun w ↦ χ w * F (w, p) :=
  hχ.mul (hF.comp (contDiff_id.prodMk contDiff_const))

/-- `∂̄₁ C[χ F(·, z₂)](z₁) = χ(z₁) F(z)`. -/
theorem dzbar_zero_cauchyParam (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hF : ContDiff ℝ ∞ F) (z : ℂ × ℂ) : ZB.dzbar 0 (cauchyParam χ F) z = χ z.1 * F z := by
  have h := AnalysisToolkit.dbar_cauchyTransform
    ((contDiff_data hχ hF z.2).of_le (by simp)) (hχc.mul_right) z.1
  have hd : HasFDerivAt (fun w : ℂ ↦ cauchyParam χ F (w, z.2))
      ((fderiv ℝ (cauchyParam χ F) z).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z.1 :=
    ((contDiff_cauchyParam hχ hχc hF).differentiable (by simp)).differentiableAt.hasFDerivAt.comp
      z.1 (hasFDerivAt_prodMk_left z.1 z.2)
  have e : (fun w : ℂ ↦ cauchyParam χ F (w, z.2)) =
      cauchyTransform fun w ↦ χ w * F (w, z.2) := rfl
  rw [e] at hd
  rw [AnalysisToolkit.dbar, hd.fderiv] at h
  rw [ZB.dzbar, ← h]
  have e1 : ZB.dir 0 = (1, 0) := by simp [ZB.dir]
  have e2 : Complex.I • ZB.dir 0 = (Complex.I, 0) := by simp [ZB.dir]
  rw [e2, e1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  ring

private theorem continuous_paramFDeriv_snd (hF : ContDiff ℝ ∞ F) (v : ℂ) :
    Continuous fun q : ℂ × ℂ ↦ fderiv ℝ F q (0, v) :=
  (hF.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Differentiation of the transform with respect to the parameter. -/
private theorem hasFDerivAt_cauchyParam_snd (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hF : ContDiff ℝ ∞ F) (x p₀ v : ℂ) :
    fderiv ℝ (cauchyParam χ F) (x, p₀) (0, v) =
      cauchyParam χ (fun q ↦ fderiv ℝ F q (0, v)) (x, p₀) := by
  let G : ℂ × ℂ → ℂ →L[ℝ] ℂ := fun q ↦ (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)
  have hG : Continuous G := (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have hk : ∀ p, Continuous fun t : ℂ ↦ χ (x - t) * F (x - t, p) := fun p ↦
    (contDiff_data hχ hF p).continuous.comp (continuous_const.sub continuous_id)
  have hi : ∀ p, Integrable fun t ↦ kern t * (χ (x - t) * F (x - t, p)) := fun p ↦ by
    have hs : HasCompactSupport fun t : ℂ ↦ χ (x - t) * F (x - t, p) :=
      (hχc.mul_right (f' := fun w ↦ F (w, p))).comp_homeomorph (Homeomorph.subLeft x)
    exact locallyIntegrable_kern.integrable_smul_right_of_hasCompactSupport (hk p) hs
  set K : Set ℂ := (fun w ↦ x - w) '' tsupport χ
  have hK : IsCompact K := hχc.image (continuous_const.sub continuous_id)
  have hKm : ∀ t ∉ K, χ (x - t) = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ ht ⟨x - t, h, sub_sub_cancel x t⟩
  obtain ⟨C, hC⟩ := (hχc.prod (isCompact_closedBall p₀ 1)).exists_bound_of_continuousOn
    (f := fun q : ℂ × ℂ ↦ χ q.1 • G q)
    (((hχ.continuous.comp continuous_fst).smul hG).continuousOn)
  have hb : Integrable (K.indicator fun t ↦ ‖kern t‖ * C) :=
    (integrable_indicator_iff hK.measurableSet).2
      ((locallyIntegrable_kern.integrableOn_isCompact hK).norm.mul_const C)
  let F' : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun p t ↦ kern t • χ (x - t) • G (x - t, p)
  have hF' : ∀ p, AEStronglyMeasurable (F' p) volume := fun p ↦
    locallyIntegrable_kern.aestronglyMeasurable.smul
      ((hχ.continuous.comp (continuous_const.sub continuous_id)).smul
        (hG.comp ((continuous_const.sub continuous_id).prodMk
          continuous_const))).aestronglyMeasurable
  have hbd : ∀ t, ∀ p ∈ ball p₀ 1, ‖F' p t‖ ≤ K.indicator (fun t ↦ ‖kern t‖ * C) t := by
    intro t p hp
    by_cases ht : t ∈ K
    · obtain ⟨w, hw, rfl⟩ := ht
      rw [indicator_of_mem (show x - w ∈ K from ⟨w, hw, rfl⟩), norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [sub_sub_cancel]
      exact hC (w, p) ⟨hw, ball_subset_closedBall hp⟩
    · have h0 : F' p t = 0 := by
        refine ContinuousLinearMap.ext fun y ↦ ?_
        change kern t * (χ (x - t) * G (x - t, p) y) = 0
        rw [hKm t ht, zero_mul, mul_zero]
      rw [h0, norm_zero, indicator_of_notMem ht]
  have hder : ∀ t p, HasFDerivAt (fun p ↦ kern t * (χ (x - t) * F (x - t, p))) (F' p t) p := by
    intro t p
    have h : HasFDerivAt (fun p ↦ F (x - t, p)) (G (x - t, p)) p :=
      (hF.differentiable (by simp)).differentiableAt.hasFDerivAt.comp p
        (hasFDerivAt_prodMk_right (x - t) p)
    exact (h.const_mul (χ (x - t))).const_mul (kern t)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun p t ↦ kern t * (χ (x - t) * F (x - t, p))) (F' := F') (x₀ := p₀) (s := ball p₀ 1)
    (bound := K.indicator fun t ↦ ‖kern t‖ * C) (ball_mem_nhds p₀ one_pos)
    (Eventually.of_forall fun p ↦ (hi p).aestronglyMeasurable) (hi p₀) (hF' p₀)
    (Eventually.of_forall hbd) hb (Eventually.of_forall fun t p _ ↦ hder t p)
  have h1 : HasFDerivAt (fun p ↦ cauchyParam χ F (x, p))
      ((fderiv ℝ (cauchyParam χ F) (x, p₀)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) p₀ :=
    ((contDiff_cauchyParam hχ hχc hF).differentiable (by simp)).differentiableAt.hasFDerivAt.comp
      p₀ (hasFDerivAt_prodMk_right x p₀)
  simp only [cauchyParam_eq_integral χ F] at h1
  have h2 := DFunLike.congr_fun (h1.unique hmain) v
  have hint : Integrable (F' p₀) :=
    hb.mono' (hF' p₀) (Eventually.of_forall fun t ↦ hbd t p₀ (mem_ball_self one_pos))
  rw [ContinuousLinearMap.integral_apply hint] at h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h2
  rw [h2, cauchyParam_eq_integral]
  rfl

private theorem cauchyParam_add_const_mul (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    {G H : ℂ × ℂ → ℂ} (hG : Continuous G) (hH : Continuous H) (c : ℂ) (z : ℂ × ℂ) :
    cauchyParam χ (fun q ↦ (G q + c * H q) / 2) z =
      (cauchyParam χ G z + c * cauchyParam χ H z) / 2 := by
  have hi : ∀ G : ℂ × ℂ → ℂ, Continuous G →
      Integrable fun t ↦ kern t * (χ (z.1 - t) * G (z.1 - t, z.2)) := fun G hG ↦ by
    have hk : Continuous fun t : ℂ ↦ χ (z.1 - t) * G (z.1 - t, z.2) :=
      (hχ.comp (continuous_const.sub continuous_id)).mul
        (hG.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
    have hs : HasCompactSupport fun t : ℂ ↦ χ (z.1 - t) * G (z.1 - t, z.2) :=
      (hχc.mul_right (f' := fun w ↦ G (w, z.2))).comp_homeomorph (Homeomorph.subLeft z.1)
    exact locallyIntegrable_kern.integrable_smul_right_of_hasCompactSupport hk hs
  simp only [cauchyParam_eq_integral]
  rw [← integral_const_mul, ← integral_add (hi G hG) ((hi H hH).const_mul c), ← integral_div]
  congr 1 with t
  ring

/-- `∂̄₂` commutes with the Cauchy transform in the first variable. -/
theorem dzbar_one_cauchyParam (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hF : ContDiff ℝ ∞ F) (z : ℂ × ℂ) :
    ZB.dzbar 1 (cauchyParam χ F) z = cauchyParam χ (ZB.dzbar 1 F) z := by
  have e1 : ZB.dir 1 = (0, 1) := by simp [ZB.dir]
  have e2 : Complex.I • ZB.dir 1 = (0, Complex.I) := by simp [ZB.dir]
  have e : ZB.dzbar 1 F = fun q ↦
      (fderiv ℝ F q (0, 1) + Complex.I * fderiv ℝ F q (0, Complex.I)) / 2 := by
    funext q
    rw [ZB.dzbar, e2, e1]
  rw [ZB.dzbar, e2, e1, e, cauchyParam_add_const_mul hχ.continuous hχc
    (continuous_paramFDeriv_snd hF 1) (continuous_paramFDeriv_snd hF Complex.I),
    hasFDerivAt_cauchyParam_snd hχ hχc hF, hasFDerivAt_cauchyParam_snd hχ hχc hF]

end Tesi.Bounded
