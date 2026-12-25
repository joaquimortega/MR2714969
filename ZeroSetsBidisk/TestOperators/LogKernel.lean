/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.TestOperators.Basic
public import TauCeti.Analysis.Complex.CauchyKernel
public import TauCeti.Analysis.Complex.Pompeiu.Newtonian
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# The logarithmic part of the operator with kernel `m`

The operator `opFst kerL`, a convolution in the first variable. Smoothness and derivatives come from
the convolution, and the fundamental solution property from the Cauchy-Pompeiu formula of Tau Ceti.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter
open scoped ENNReal ComplexConjugate ContDiff Topology Convolution

namespace ZB

/-- `z ↦ (1/π) log |z|²`. -/
def logKernel (z : ℂ) : ℝ := Real.log (‖z‖ ^ 2) / Real.pi

theorem logKernel_eq (z : ℂ) : logKernel z = -4 * TauCeti.planarNewtonianKernel z := by
  rw [logKernel, TauCeti.planarNewtonianKernel_def, Real.log_pow]
  push_cast
  field_simp
  ring

theorem locallyIntegrable_logKernel : LocallyIntegrable logKernel := by
  simp only [funext logKernel_eq]
  exact TauCeti.locallyIntegrable_planarNewtonianKernel.smul (-4 : ℝ)

theorem kerL_eq (ζ w : ℂ) : kerL ζ w = (logKernel (ζ - w) : ℂ) := rfl

/-! ## One variable -/

/-- The integral `∫ L(ζ - w) f(w) dm(w)` converges for `f` continuous with compact support. -/
theorem integrable_logKernel_mul {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (ζ : ℂ) : Integrable fun w ↦ (logKernel (ζ - w) : ℂ) * f w := by
  have h := (hc.convolutionExists_right (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_logKernel hf ζ).integrable_swap
  simpa using h

/-- `∫ L(ζ - w) ∂f(w) dm(w) = (1/π) ∫ f(w) / (ζ - w) dm(w)` for real `f`. -/
theorem integral_logKernel_mul_dz₁_ofReal {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ζ : ℂ) :
    ∫ w, (logKernel (ζ - w) : ℂ) * dz₁ (fun w ↦ (f w : ℂ)) w =
      (Real.pi : ℂ)⁻¹ * ∫ w, (ζ - w)⁻¹ * (f w : ℂ) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have h := hc.pi_inv_smul_integral_sub_inv_smul_eq_fderiv_planarNewtonianKernel_convolution hf1 ζ
  simp only [smul_eq_mul] at h
  have hD (v : ℂ) : fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ f) ζ v =
      ∫ w, TauCeti.planarNewtonianKernel (ζ - w) * fderiv ℝ f w v := by
    rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      TauCeti.locallyIntegrable_planarNewtonianKernel hf1 ζ).fderiv, convolution_precompR_apply _
      TauCeti.locallyIntegrable_planarNewtonianKernel (hc.fderiv ℝ)
      (hf1.continuous_fderiv one_ne_zero), convolution_eq_swap]
    simp
  have hd (w v : ℂ) : fderiv ℝ (fun w ↦ (f w : ℂ)) w v = (fderiv ℝ f w v : ℂ) := by
    have h1 : HasFDerivAt (fun w ↦ (f w : ℂ)) _ w :=
      ofRealCLM.hasFDerivAt.comp w ((hf1.differentiable one_ne_zero) w).hasFDerivAt
    rw [h1.fderiv]; simp
  have hi (v : ℂ) : Integrable fun w ↦ (logKernel (ζ - w) : ℂ) * (fderiv ℝ f w v : ℂ) :=
    integrable_logKernel_mul (continuous_ofReal.comp
      ((hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      ((hc.fderiv_apply ℝ v).comp_left (g := ofReal) ofReal_zero) ζ
  have hI (v : ℂ) : ∫ w, (logKernel (ζ - w) : ℂ) * (fderiv ℝ f w v : ℂ) =
      -4 * (fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ f) ζ v : ℂ) := by
    rw [hD, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [logKernel_eq]; push_cast; ring
  have he : (fun w ↦ (logKernel (ζ - w) : ℂ) * dz₁ (fun w ↦ (f w : ℂ)) w) = fun w ↦
      ((logKernel (ζ - w) : ℂ) * (fderiv ℝ f w 1 : ℂ) -
        I * ((logKernel (ζ - w) : ℂ) * (fderiv ℝ f w I : ℂ))) / 2 := by
    funext w; simp only [dz₁, hd]; ring
  rw [h, he, integral_div, integral_sub (hi 1) ((hi I).const_mul I), integral_const_mul, hI, hI]
  ring

/-- `∫ L(ζ - w) ∂f(w) dm(w) = (1/π) ∫ f(w) / (ζ - w) dm(w)`. -/
theorem integral_logKernel_mul_dz₁ {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ζ : ℂ) :
    ∫ w, (logKernel (ζ - w) : ℂ) * dz₁ f w =
      (Real.pi : ℂ)⁻¹ * ∫ w, (ζ - w)⁻¹ * f w := by
  have hr : ContDiff ℝ ∞ fun w ↦ (f w).re := reCLM.contDiff.comp hf
  have hi : ContDiff ℝ ∞ fun w ↦ (f w).im := imCLM.contDiff.comp hf
  have hrc : HasCompactSupport fun w ↦ (f w).re := hc.comp_left (g := re) rfl
  have hic : HasCompactSupport fun w ↦ (f w).im := hc.comp_left (g := im) rfl
  have h1 := integral_logKernel_mul_dz₁_ofReal hr hrc ζ
  have h2 := integral_logKernel_mul_dz₁_ofReal hi hic ζ
  have hrC : ContDiff ℝ ∞ fun w ↦ ((f w).re : ℂ) := ofRealCLM.contDiff.comp hr
  have hiC : ContDiff ℝ ∞ fun w ↦ ((f w).im : ℂ) := ofRealCLM.contDiff.comp hi
  have hrcC : HasCompactSupport fun w ↦ ((f w).re : ℂ) := hrc.comp_left (g := ofReal) ofReal_zero
  have hicC : HasCompactSupport fun w ↦ ((f w).im : ℂ) := hic.comp_left (g := ofReal) ofReal_zero
  have hdc {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
      Integrable fun w ↦ (logKernel (ζ - w) : ℂ) * dz₁ g w := by
    have h3 (v : ℂ) : Continuous fun w ↦ fderiv ℝ g w v :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    refine integrable_logKernel_mul (((h3 1).sub (continuous_const.mul (h3 I))).div_const 2)
      ((hgc.fderiv ℝ).mono fun w hw h ↦ hw ?_) ζ
    simp [h]
  have hcc {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
      Integrable fun w ↦ (ζ - w)⁻¹ * g w := by
    have h3 := (hgc.convolutionExists_right (μ := volume) (ContinuousLinearMap.lsmul ℝ ℂ)
      Complex.locallyIntegrable_inv hg.continuous ζ).integrable_swap
    simpa using h3
  have he : dz₁ f = fun w ↦ dz₁ (fun w ↦ ((f w).re : ℂ)) w +
      I * dz₁ (fun w ↦ ((f w).im : ℂ)) w := by
    funext w
    have h4 := (HasWirtAt.of_differentiableAt (hrC.differentiable (by simp) w)).add
      ((HasWirtAt.of_differentiableAt (hiC.differentiable (by simp) w)).const_mul I)
    have h5 : (fun w ↦ ((f w).re : ℂ) + I * ((f w).im : ℂ)) = f := by
      funext w; rw [mul_comm]; exact re_add_im _
    rw [h5] at h4
    exact h4.dz_eq
  have e1 : (fun w ↦ (logKernel (ζ - w) : ℂ) * dz₁ f w) = fun w ↦
      (logKernel (ζ - w) : ℂ) * dz₁ (fun w ↦ ((f w).re : ℂ)) w +
        I * ((logKernel (ζ - w) : ℂ) * dz₁ (fun w ↦ ((f w).im : ℂ)) w) := by
    funext w; rw [he]; ring
  have e2 : (fun w ↦ (ζ - w)⁻¹ * f w) = fun w ↦
      (ζ - w)⁻¹ * ((f w).re : ℂ) + I * ((ζ - w)⁻¹ * ((f w).im : ℂ)) := by
    funext w
    conv_lhs => rw [← re_add_im (f w)]
    ring
  rw [e1, e2, integral_add (hdc hrC hrcC) ((hdc hiC hicC).const_mul I),
    integral_add (hcc hrC hrcC) ((hcc hiC hicC).const_mul I), integral_const_mul,
    integral_const_mul, h1, h2]
  ring

/-- `(1/π) ∫ ∂̄f(w) / (ζ - w) dm(w) = f(ζ)` (Cauchy-Pompeiu). -/
theorem integral_inv_mul_dzbar₁ {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ζ : ℂ) : (Real.pi : ℂ)⁻¹ * ∫ w, (ζ - w)⁻¹ * dzbar₁ f w = f ζ := by
  have h := hc.two_pi_inv_smul_integral_sub_inv_smul_fderiv_apply_one_add_I_smul_apply_I
    (hf.of_le (by simp)) ζ
  rw [← h, smul_eq_mul, mul_inv, mul_comm (2 : ℂ)⁻¹, mul_assoc, ← integral_const_mul (2 : ℂ)⁻¹]
  congr 1
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [dzbar₁, smul_eq_mul]
  ring

/-! ## Two variables -/

/-- `opFst kerL F` as a convolution. -/
theorem opFst_kerL_eq {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hF : SuppFst K F) (hKd : K ⊆ disc)
    {ζ : ℂ × ℂ} (hζ : ζ.2 ∈ disc) :
    opFst kerL F ζ =
      (logKernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun w ↦ F (w, ζ.2)) ζ.1 := by
  rw [opFst, setIntegral_disc_eq hF hKd hζ, convolution_eq_swap]
  simp [kerL_eq]

theorem SuppFst.contDiffOn_comp_swap {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hF : SuppFst K F)
    (hK : IsClosed K) (hKd : K ⊆ disc) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ F (q.2, q.1)) (disc ×ˢ univ) :=
  (hF.contDiffOn_univ hK hKd).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    fun q hq ↦ ⟨mem_univ q.2, hq.1⟩

/-- (O1) for the logarithmic part. -/
theorem contDiffOn_opFst_kerL {F : ℂ × ℂ → ℂ} (hF : FstCompact F) :
    ContDiffOn ℝ ∞ (opFst kerL F) bidisc := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  have h := contDiffOn_convolution_right_with_param (μ := volume) (n := ⊤)
    (g := fun p x ↦ F (x, p)) (ContinuousLinearMap.lsmul ℝ ℝ) isOpen_disc hK
    (fun p x hp hx ↦ hF.eq_zero x hx p hp) locallyIntegrable_logKernel
    (hF.contDiffOn_comp_swap hK.isClosed hKd)
  have hmaps : MapsTo (fun ζ : ℂ × ℂ ↦ (ζ.2, ζ.1)) bidisc (disc ×ˢ univ) :=
    fun ζ hζ ↦ ⟨hζ.2, mem_univ ζ.1⟩
  have h1 : ContDiffOn ℝ ∞ (fun ζ : ℂ × ℂ ↦ (ζ.2, ζ.1)) bidisc :=
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
  exact (h.comp h1 hmaps).congr fun ζ hζ ↦ opFst_kerL_eq hF hKd (mem_bidisc.1 hζ).2

/-- The derivative of the logarithmic part falls on `F`. -/
theorem fderiv_opFst_kerL {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hK : IsCompact K) (hKd : K ⊆ disc)
    (hF : SuppFst K F) {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) (v : ℂ × ℂ) :
    fderiv ℝ (opFst kerL F) ζ v = ∫ w, kerL ζ.1 w * fderiv ℝ F (w, ζ.2) v ∧
      Integrable fun w ↦ kerL ζ.1 w * fderiv ℝ F (w, ζ.2) v := by
  have hcl := hK.isClosed
  have hsm := (hF.contDiffOn_comp_swap hcl hKd).of_le (m := 1) (by simp)
  have hsw (w : ℂ) (u : ℂ × ℂ) :
      fderiv ℝ (fun q : ℂ × ℂ ↦ F (q.2, q.1)) (ζ.2, w) u = fderiv ℝ F (w, ζ.2) u.swap :=
    fderiv_comp_swap F (ζ.2, w) u
  have hc1 : Continuous fun w ↦ fderiv ℝ (fun q : ℂ × ℂ ↦ F (q.2, q.1)) (ζ.2, w) :=
    (hsm.continuousOn_fderiv_of_isOpen (isOpen_disc.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) fun w ↦ ⟨hζ.2, mem_univ w⟩
  have hs1 : HasCompactSupport fun w ↦ fderiv ℝ (fun q : ℂ × ℂ ↦ F (q.2, q.1)) (ζ.2, w) := by
    refine HasCompactSupport.intro hK fun w hw ↦ ContinuousLinearMap.ext fun u ↦ ?_
    rw [hsw, hF.fderiv_eq_zero hcl hw hζ.2]; simp
  have hcv : Continuous fun w ↦ fderiv ℝ F (w, ζ.2) v := by
    have h := hc1.clm_apply (continuous_const (y := v.swap))
    simpa only [hsw, Prod.swap_swap] using h
  have hsv : HasCompactSupport fun w ↦ fderiv ℝ F (w, ζ.2) v :=
    HasCompactSupport.intro hK fun w hw ↦ by simp [hF.fderiv_eq_zero hcl hw hζ.2]
  refine ⟨?_, integrable_logKernel_mul hcv hsv ζ.1⟩
  have h := (hasFDerivAt_convolution_right_with_param (μ := volume)
    (g := fun p x ↦ F (x, p)) (ContinuousLinearMap.lsmul ℝ ℝ) isOpen_disc hK
    (fun p x hp hx ↦ hF.eq_zero x hx p hp) locallyIntegrable_logKernel hsm (ζ.2, ζ.1) hζ.2).comp
      ζ (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).hasFDerivAt
  have h2 := h.congr_of_eventuallyEq (f₁ := opFst kerL F)
    (by filter_upwards [isOpen_bidisc.mem_nhds hζ] with ζ' hζ' using opFst_kerL_eq hF hKd hζ'.2)
  rw [h2.fderiv, ContinuousLinearMap.comp_apply]
  refine (convolution_precompR_apply _ locallyIntegrable_logKernel hs1 hc1 _ _).trans ?_
  rw [convolution_eq_swap]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  change logKernel (ζ.1 - w) • fderiv ℝ (fun q : ℂ × ℂ ↦ F (q.2, q.1)) (ζ.2, w) v.swap = _
  rw [hsw, Prod.swap_swap, real_smul]
  rfl

/-- The logarithmic part commutes with all the derivatives. -/
theorem dz_opFst_kerL {F : ℂ × ℂ → ℂ} (hF : FstCompact F) (j : Fin 2) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz j (opFst kerL F) ζ = opFst kerL (dz j F) ζ ∧
      dzbar j (opFst kerL F) ζ = opFst kerL (dzbar j F) ζ := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  have h1 := fderiv_opFst_kerL hK hKd hF hζ (dir j)
  have h2 := fderiv_opFst_kerL hK hKd hF hζ (I • dir j)
  constructor
  · rw [dz, h1.1, h2.1, ← integral_const_mul, ← integral_sub h1.2 (h2.2.const_mul I),
      ← integral_div, opFst, setIntegral_disc_eq (hF.dz hK.isClosed j) hKd hζ.2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [dz]
    ring
  · rw [dzbar, h1.1, h2.1, ← integral_const_mul, ← integral_add h1.2 (h2.2.const_mul I),
      ← integral_div, opFst, setIntegral_disc_eq (hF.dzbar hK.isClosed j) hKd hζ.2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [dzbar]
    ring

/-- The slice of `∂₀F` is the derivative of the slice, on `ℂ × D`. -/
theorem SuppFst.dz_eq_slice {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hF : SuppFst K F) (hK : IsClosed K)
    (hKd : K ⊆ disc) {ζ₂ : ℂ} (hζ : ζ₂ ∈ disc) (w : ℂ) :
    ZB.dz 0 F (w, ζ₂) = dz₁ (fun w ↦ F (w, ζ₂)) w ∧
      ZB.dzbar 0 F (w, ζ₂) = dzbar₁ (fun w ↦ F (w, ζ₂)) w := by
  have h : DifferentiableAt ℝ F (w, ζ₂) := ((hF.contDiffOn_univ hK hKd).contDiffAt
    ((isOpen_univ.prod isOpen_disc).mem_nhds (mk_mem_prod (mem_univ w) hζ))).differentiableAt
      (by simp)
  exact ⟨dz_zero_eq_slice h, dzbar_zero_eq_slice h⟩

/-- `L ∂₀F = (1/π) ∫ F(w, ζ₂) / (ζ₁ - w) dm(w)`. -/
theorem opFst_kerL_dz {F : ℂ × ℂ → ℂ} (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ.2 ∈ disc) :
    opFst kerL (dz 0 F) ζ = ∫ w in disc, (Real.pi : ℂ)⁻¹ * (ζ.1 - w)⁻¹ * F (w, ζ.2) := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  rw [opFst, setIntegral_disc_eq (hF.dz hK.isClosed 0) hKd hζ, setIntegral_disc_eq hF hKd hζ]
  simp only [(hF.dz_eq_slice hK.isClosed hKd hζ _).1, kerL_eq, mul_assoc, integral_const_mul]
  exact integral_logKernel_mul_dz₁ (hF.contDiff_slice hK.isClosed hKd hζ)
    (hF.hasCompactSupport_slice hK hζ) ζ.1

/-- `L ∂₀∂̄₀F = F`. -/
theorem opFst_kerL_dz_dzbar {F : ℂ × ℂ → ℂ} (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ.2 ∈ disc) :
    opFst kerL (dz 0 (dzbar 0 F)) ζ = F ζ := by
  rw [opFst_kerL_dz (hF.dzbar 0) hζ]
  obtain ⟨K, hKd, hK, hF⟩ := hF
  rw [setIntegral_disc_eq (hF.dzbar hK.isClosed 0) hKd hζ]
  simp only [(hF.dz_eq_slice hK.isClosed hKd hζ _).2, mul_assoc, integral_const_mul]
  exact integral_inv_mul_dzbar₁ (hF.contDiff_slice hK.isClosed hKd hζ)
    (hF.hasCompactSupport_slice hK hζ) ζ.1

end ZB
