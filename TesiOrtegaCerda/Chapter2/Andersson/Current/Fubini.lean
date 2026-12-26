/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.Product
public import ZeroSetsBidisk.Slices

/-!
# Andersson's formula for currents: exchange of the integrals

The absolute convergence of the integrals of `L` for almost every `z`, and Fubini's theorem against
a test function (blueprint `M50_GeneralData.md`, step C4).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Tesi.Andersson

open ZB

variable {a b : ℂ → ℂ → ℂ} {p q : ℕ} {r : ℝ} {φ : ℂ × ℂ → ℂ} {ν : Measure (ℂ × ℂ)}
  {F : ℂ × ℂ → ℂ} [SFinite ν]

/-- The integrals of the product kernels are absolutely convergent on `box r × ν`. -/
lemma integrable_prod_ker (ha : NiceKer a p) (hb : NiceKer b q) (hr0 : 0 ≤ r) (hr : r < 1)
    (hν : ∀ᵐ ζ ∂ν, ζ ∈ (bidisc : Set (ℂ × ℂ))) (hF : AEStronglyMeasurable F ν)
    (hFi : Integrable (fun ζ ↦ weight p q ζ * ‖F ζ‖) ν) :
    Integrable (fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ a x.2.1 x.1.1 * b x.2.2 x.1.2 * F x.2)
      ((volume.restrict (box r)).prod ν) := by
  obtain ⟨C, hC⟩ := exists_lintegral_prod_le ha hb hr0 hr
  have hka : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ a x.2.1 x.1.1 :=
    ha.meas.comp (measurable_snd.fst.prodMk measurable_fst.fst)
  have hkb : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ b x.2.2 x.1.2 :=
    hb.meas.comp (measurable_snd.snd.prodMk measurable_fst.snd)
  have hm : AEStronglyMeasurable
      (fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ a x.2.1 x.1.1 * b x.2.2 x.1.2 * F x.2)
      ((volume.restrict (box r)).prod ν) :=
    (hka.mul hkb).aestronglyMeasurable.mul hF.comp_snd
  refine ⟨hm, show ∫⁻ x : (ℂ × ℂ) × (ℂ × ℂ), ‖a x.2.1 x.1.1 * b x.2.2 x.1.2 * F x.2‖ₑ
    ∂((volume.restrict (box r)).prod ν) < ∞ from ?_⟩
  rw [lintegral_prod_symm _ hm.eNorm]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ζ ↦
    C * ‖weight p q ζ * ‖F ζ‖‖ₑ) (hν.mono fun ζ hζ ↦ ?_)) ?_
  · simp only [eNorm_mul _ (F ζ)]
    rw [lintegral_mul_const' _ _ eNorm_ne_top, eNorm_mul, eNorm_norm, ← mul_assoc,
      Real.eNorm_of_nonneg (weight_nonneg hζ)]
    exact mul_le_mul_left (hC ζ hζ) _
  · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hFi.hasFiniteIntegral

/-- For almost every `z` the integral of the product kernel converges. -/
lemma ae_integrable_ker (ha : NiceKer a p) (hb : NiceKer b q) (hr0 : 0 ≤ r) (hr : r < 1)
    (hν : ∀ᵐ ζ ∂ν, ζ ∈ (bidisc : Set (ℂ × ℂ))) (hF : AEStronglyMeasurable F ν)
    (hFi : Integrable (fun ζ ↦ weight p q ζ * ‖F ζ‖) ν) :
    ∀ᵐ z ∂volume.restrict (box r), Integrable (fun ζ ↦ a ζ.1 z.1 * b ζ.2 z.2 * F ζ) ν :=
  (integrable_prod_ker ha hb hr0 hr hν hF hFi).prod_right_ae

/-- The integral of the product kernel is integrable in `z`. -/
lemma integrableOn_ker (ha : NiceKer a p) (hb : NiceKer b q) (hr0 : 0 ≤ r) (hr : r < 1)
    (hν : ∀ᵐ ζ ∂ν, ζ ∈ (bidisc : Set (ℂ × ℂ))) (hF : AEStronglyMeasurable F ν)
    (hFi : Integrable (fun ζ ↦ weight p q ζ * ‖F ζ‖) ν) :
    IntegrableOn (fun z ↦ ∫ ζ, a ζ.1 z.1 * b ζ.2 z.2 * F ζ ∂ν) (box r) :=
  (integrable_prod_ker ha hb hr0 hr hν hF hFi).integral_prod_left

/-- **Fubini** against a test function. -/
lemma integral_mul_ker (ha : NiceKer a p) (hb : NiceKer b q) (hr0 : 0 ≤ r) (hr : r < 1)
    (hν : ∀ᵐ ζ ∂ν, ζ ∈ (bidisc : Set (ℂ × ℂ))) (hF : AEStronglyMeasurable F ν)
    (hFi : Integrable (fun ζ ↦ weight p q ζ * ‖F ζ‖) ν) (hφ : Continuous φ)
    (hs : ∀ z ∉ box r, φ z = 0) :
    ∫ z in box r, φ z * ∫ ζ, a ζ.1 z.1 * b ζ.2 z.2 * F ζ ∂ν
      = ∫ ζ, kerInt a b φ ζ * F ζ ∂ν := by
  obtain ⟨M, -, hM⟩ := exists_bound_of_support hφ hs
  have h : Integrable (Function.uncurry fun z ζ : ℂ × ℂ ↦
      φ z * (a ζ.1 z.1 * b ζ.2 z.2 * F ζ)) ((volume.restrict (box r)).prod ν) :=
    (integrable_prod_ker ha hb hr0 hr hν hF hFi).bdd_mul (c := M)
      (hφ.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun x ↦ hM _)
  simp only [← integral_const_mul]
  rw [integral_integral_swap h]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only [kerInt_eq_setIntegral hs, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only
  ring

/-! ### The slice term -/

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}
  {κ₁ κ₂ : Kernel ℂ ℂ}

lemma enorm_H00_eq (hH : IsDensity Θ σ H) (ζ : ℂ × ℂ) : (‖H 0 0 ζ‖ : ℂ) = H 0 0 ζ := by
  have h := hH.diag_nonneg 0 ζ
  exact (RCLike.norm_of_nonneg' h)

/-- The Tonelli bound of the slice term. -/
lemma lintegral_slice_lt_top (ha : NiceKer a p) (hr0 : 0 ≤ r) (hr : r < 1)
    (hH : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) (hσ : ∀ᵐ ζ ∂σ, ζ ∈ (bidisc : Set (ℂ × ℂ)))
    (hFi : Integrable (fun ζ ↦ weight p 0 ζ * ‖H 0 0 ζ‖) σ) :
    ∫⁻ z in box r, ∫⁻ w, ‖a w z.1‖ₑ ∂(κ₁ z.2) < ∞ := by
  have := hκ.left.isSFiniteKernel
  obtain ⟨C, hC⟩ := ha.bound r hr0 hr
  have hm : Measurable fun z : ℂ × ℂ ↦ ∫⁻ w, ‖a w z.1‖ₑ ∂(κ₁ z.2) := by
    have h : Measurable fun x : (ℂ × ℂ) × ℂ ↦ ‖a x.2 x.1.1‖ₑ :=
      (ha.meas.comp (measurable_snd.prodMk measurable_fst.fst)).eNorm
    exact Measurable.lintegral_kernel_prod_right (κ := κ₁.comap Prod.snd measurable_snd) h
  have hw : Measurable fun ζ : ℂ × ℂ ↦ ENNReal.ofReal (rho ζ.1 ^ p) := by
    unfold rho; fun_prop
  set G : ℂ → ℝ≥0∞ := fun y ↦ ∫⁻ w, ENNReal.ofReal (rho w ^ p) ∂(κ₁ y)
  have h1 : ∫⁻ z in box r, ∫⁻ w, ‖a w z.1‖ₑ ∂(κ₁ z.2)
      ≤ ∫⁻ y in closedBall (0 : ℂ) r, C * G y := by
    rw [box, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _
      hm.aemeasurable]
    refine lintegral_mono fun y ↦ ?_
    have h2 : Measurable (Function.uncurry fun x w : ℂ ↦ ‖a w x‖ₑ) :=
      (ha.meas.comp measurable_swap).eNorm
    simp only
    rw [lintegral_lintegral_swap h2.aemeasurable]
    have h3 : ∀ᵐ w ∂(κ₁ y), w ∈ disc :=
      measure_eq_zero_iff_ae_notMem.1 (hκ.left.measure_compl y) |>.mono fun _ h ↦ not_not.1 h
    rw [show (C : ℝ≥0∞) * G y = ∫⁻ w, C * ENNReal.ofReal (rho w ^ p) ∂(κ₁ y) from
      (lintegral_const_mul' _ _ ENNReal.coe_ne_top).symm]
    exact lintegral_mono_ae (h3.mono fun w hw ↦ hC w hw)
  refine h1.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ((lintegral_mono_set
    (closedBall_subset_ball hr)).trans_lt ?_)
  rw [show ∫⁻ y in ball (0 : ℂ) 1, G y = _ from (hκ.lintegral_left hH hw).symm]
  refine lt_of_le_of_lt (lintegral_mono_ae (hσ.mono fun ζ hζ ↦ ?_)) hFi.hasFiniteIntegral
  rw [eNorm_mul, eNorm_norm, weight, pow_zero, mul_one,
    Real.eNorm_of_nonneg (pow_nonneg (rho_pos hζ.1).le _)]

/-- `∫ ∫ F(w, y) dκ₁(y)(w) dm(y) = ∫ F H₁₁ dσ`. -/
lemma integral_integral_slice (hH : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂) {G : ℂ × ℂ → ℂ}
    (hG : Integrable (fun x : ℂ × ℂ ↦ G x.swap) (volume.restrict disc ⊗ₘ κ₁)) :
    ∫ y in disc, ∫ w, G (w, y) ∂(κ₁ y) = ∫ ζ, G ζ * H 0 0 ζ ∂σ := by
  have := hκ.left.isSFiniteKernel
  have h := Measure.integral_compProd hG
  simp only [Prod.swap_prod_mk] at h
  refine h.symm.trans ?_
  rw [hκ.compProd_left hH]
  refine (integral_map_equiv (MeasurableEquiv.prodComm (α := ℂ) (β := ℂ))
    (fun x ↦ G x.swap)).trans ?_
  change ∫ ζ, G ζ.swap.swap ∂(diagMeasure σ H 0) = _
  simp only [Prod.swap_swap, diagMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul (hH.measurable 0 0).eNorm
    (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  simp only [toReal_eNorm, Complex.real_smul, enorm_H00_eq hH]
  ring

end Tesi.Andersson
