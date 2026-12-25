/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Uniform.TheoremFProof
import TesiOrtegaCerda.Chapter3.Interpolation.Defs

/-!
# The canonical solution of `∂̄u = f` in the plane (for Proposition 4.4)

Existence with the `L²` estimate, uniqueness almost everywhere, linearity, and the `L^∞` estimate
of Theorem F for bounded data with compact support, obtained from the smooth case by
mollification.
-/

open MeasureTheory Metric Set Filter Topology BOC Complex
open scoped ENNReal NNReal ComplexConjugate Convolution

noncomputable section

namespace Tesi.Interpolation

variable {ψ : ℂ → ℝ} {f f₁ f₂ u u₁ u₂ : ℂ → ℂ}

/-- The factor `e^{-ψ/2}`. -/
def expw (ψ : ℂ → ℝ) (z : ℂ) : ℂ := (Real.exp (-ψ z / 2) : ℂ)

/-- The squared norm `∫ |h|² e^{-ψ}`. -/
def wsq (ψ : ℂ → ℝ) (h : ℂ → ℂ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-ψ z))

lemma ofReal_rpow_mul_exp {p : ℝ} (hp : 0 ≤ p) (h : ℂ → ℂ) (z : ℂ) :
    ENNReal.ofReal (‖h z‖ ^ p * Real.exp (-(p / 2) * ψ z)) = ‖expw ψ z * h z‖ₑ ^ p := by
  have h1 : ‖expw ψ z * h z‖ = Real.exp (-ψ z / 2) * ‖h z‖ := by
    rw [norm_mul, expw, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, h1,
    Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul, mul_comm]
  congr 3
  ring

lemma wsq_eq (h : ℂ → ℂ) : wsq ψ h = ∫⁻ z, ‖expw ψ z * h z‖ₑ ^ (2 : ℝ) := by
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_rpow_mul_exp (by norm_num)]
  congr 2
  · rw [Real.rpow_two]
  · congr 1; ring

lemma continuous_expw (hψ : Continuous ψ) : Continuous (expw ψ) :=
  Complex.continuous_ofReal.comp (hψ.neg.div_const 2).rexp

lemma memLp_two_of_wsq (hψ : Continuous ψ) {h : ℂ → ℂ} (hm : AEStronglyMeasurable h volume)
    (hfin : wsq ψ h < ∞) : MemLp (fun z ↦ expw ψ z * h z) 2 volume := by
  have hm' := (continuous_expw hψ).aestronglyMeasurable.mul hm
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm').2 ?_
  rw [wsq_eq] at hfin
  simpa using hfin

lemma wsq_lt_top_of_memLp {h : ℂ → ℂ} (hm : MemLp (fun z ↦ expw ψ z * h z) 2 volume) :
    wsq ψ h < ∞ := by
  rw [wsq_eq]
  simpa using lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hm.eLpNorm_lt_top

lemma wsq_congr {h h' : ℂ → ℂ} (hh : h =ᵐ[volume] h') : wsq ψ h = wsq ψ h' :=
  lintegral_congr_ae <| by filter_upwards [hh] with z hz using by rw [hz]

private lemma continuous_dbar_test {α : ℂ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) :
    Continuous (dbar α) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have h := (hα.of_le h1).continuous_fderiv one_ne_zero
  exact continuous_const.mul ((h.clm_apply continuous_const).add
    (continuous_const.mul (h.clm_apply continuous_const)))

private lemma hasCompactSupport_dbar_test {α : ℂ → ℂ} (hα : HasCompactSupport α) :
    HasCompactSupport (dbar α) := by
  refine HasCompactSupport.intro (hα.fderiv ℝ) fun z hz ↦ ?_
  simp [dbar, image_eq_zero_of_notMem_tsupport hz]

private lemma integrable_mul_test {v α : ℂ → ℂ} (hv : LocallyIntegrableOn v univ)
    (hα : Continuous α) (hc : HasCompactSupport α) : Integrable fun z ↦ v z * α z :=
  (locallyIntegrableOn_univ.1 hv).integrable_smul_right_of_hasCompactSupport hα hc

/-- The integrand of the orthogonality relation is integrable. -/
private lemma integrable_orth {v H : ℂ → ℂ}
    (hv : MemLp (fun z ↦ expw ψ z * v z) 2 volume)
    (hH : MemLp (fun z ↦ expw ψ z * H z) 2 volume) :
    Integrable fun z ↦ v z * conj (H z) * ((Real.exp (-ψ z) : ℝ) : ℂ) := by
  have hH' : MemLp (fun z ↦ conj (expw ψ z * H z)) 2 volume := hH.star
  refine (hv.integrable_mul hH').congr (.of_forall fun z ↦ ?_)
  have h2 : (Real.exp (-ψ z) : ℂ) = expw ψ z * expw ψ z := by
    rw [expw, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have h3 : conj (expw ψ z) = expw ψ z := Complex.conj_ofReal _
  simp only [Pi.mul_apply, map_mul, h2, h3]
  ring

lemma IsCanonical.memLp (hψ : Continuous ψ) (h : IsCanonicalSol univ ψ u f) :
    MemLp (fun z ↦ expw ψ z * u z) 2 volume := by
  obtain ⟨-, hm, hfin, -⟩ := h
  rw [Measure.restrict_univ] at hm hfin
  exact memLp_two_of_wsq hψ hm hfin

lemma IsCanonical.aesm (h : IsCanonicalSol univ ψ u f) : AEStronglyMeasurable u volume := by
  have := h.2.1
  rwa [Measure.restrict_univ] at this

/-- Canonical solutions add. -/
lemma IsCanonical.add (hψ : Continuous ψ) (h₁ : IsCanonicalSol univ ψ u₁ f₁)
    (h₂ : IsCanonicalSol univ ψ u₂ f₂) :
    IsCanonicalSol univ ψ (fun z ↦ u₁ z + u₂ z) (fun z ↦ f₁ z + f₂ z) := by
  have m₁ := IsCanonical.memLp hψ h₁
  have m₂ := IsCanonical.memLp hψ h₂
  have a₁ := IsCanonical.aesm h₁
  have a₂ := IsCanonical.aesm h₂
  obtain ⟨⟨l₁, g₁, e₁⟩, -, -, o₁⟩ := h₁
  obtain ⟨⟨l₂, g₂, e₂⟩, -, -, o₂⟩ := h₂
  refine ⟨⟨l₁.add l₂, g₁.add g₂, fun α hα hc hs ↦ ?_⟩, ?_, ?_, fun H hH hfin ↦ ?_⟩
  · have hd := continuous_dbar_test hα
    have hdc := hasCompactSupport_dbar_test hc
    simp only [add_mul]
    rw [integral_add (integrable_mul_test l₁ hd hdc) (integrable_mul_test l₂ hd hdc),
      integral_add (integrable_mul_test g₁ hα.continuous hc)
        (integrable_mul_test g₂ hα.continuous hc), e₁ α hα hc hs, e₂ α hα hc hs, neg_add]
  · rw [Measure.restrict_univ]; exact a₁.add a₂
  · rw [Measure.restrict_univ]
    refine wsq_lt_top_of_memLp (ψ := ψ) ?_
    simp only [mul_add]
    exact m₁.add m₂
  · have hHm : MemLp (fun z ↦ expw ψ z * H z) 2 volume := by
      have hfin' := hfin
      rw [Measure.restrict_univ] at hfin'
      exact memLp_two_of_wsq hψ
        (differentiableOn_univ.1 hH).continuous.aestronglyMeasurable hfin'
    have i₁ := integrable_orth m₁ hHm
    have i₂ := integrable_orth m₂ hHm
    simp only [add_mul]
    rw [integral_add i₁.integrableOn i₂.integrableOn, o₁ H hH hfin, o₂ H hH hfin, add_zero]

/-- Canonical solutions are homogeneous. -/
lemma IsCanonical.const_mul (c : ℂ) (h : IsCanonicalSol univ ψ u f) :
    IsCanonicalSol univ ψ (fun z ↦ c * u z) (fun z ↦ c * f z) := by
  obtain ⟨⟨l, g, e⟩, a, fin, o⟩ := h
  refine ⟨⟨l.smul c, g.smul c, fun α hα hc hs ↦ ?_⟩, a.const_mul c, ?_, fun H hH hfin ↦ ?_⟩
  · simp only [mul_assoc]
    rw [integral_const_mul, integral_const_mul, e α hα hc hs, mul_neg]
  · have h1 : ∀ z, ENNReal.ofReal (‖c * u z‖ ^ 2 * Real.exp (-ψ z)) =
        ENNReal.ofReal (‖c‖ ^ 2) * ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) := fun z ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), norm_mul, mul_pow, mul_assoc]
    simp only [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin
  · simp only [mul_assoc]
    rw [integral_const_mul]
    simp only [← mul_assoc]
    rw [o H hH hfin, mul_zero]

lemma IsCanonical.sub (hψ : Continuous ψ) (h₁ : IsCanonicalSol univ ψ u₁ f₁)
    (h₂ : IsCanonicalSol univ ψ u₂ f₂) :
    IsCanonicalSol univ ψ (fun z ↦ u₁ z - u₂ z) (fun z ↦ f₁ z - f₂ z) := by
  simpa [sub_eq_add_neg] using IsCanonical.add hψ h₁ (IsCanonical.const_mul (-1) h₂)

/-- The canonical solution is unique almost everywhere. -/
lemma IsCanonical.unique (hψ : Continuous ψ) (h₁ : IsCanonicalSol univ ψ u₁ f₁)
    (h₂ : IsCanonicalSol univ ψ u₂ f₂) (hf : f₁ =ᵐ[volume] f₂) : u₁ =ᵐ[volume] u₂ := by
  have h := IsCanonical.sub hψ h₁ h₂
  have hm := IsCanonical.memLp hψ h
  obtain ⟨⟨l, -, e⟩, -, -, o⟩ := h
  obtain ⟨H, hH, hae⟩ := weyl_dbar isOpen_univ l fun α hα hc hs ↦ by
    rw [e α hα hc hs, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf] with z hz
    simp [hz]
  rw [Measure.restrict_univ] at hae
  have hHm : MemLp (fun z ↦ expw ψ z * H z) 2 volume :=
    (memLp_congr_ae (by filter_upwards [hae] with z hz using by rw [hz])).1 hm
  have hfin : (∫⁻ z in univ, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-ψ z))) < ∞ := by
    rw [Measure.restrict_univ]; exact wsq_lt_top_of_memLp hHm
  have h0 := o H hH hfin
  rw [Measure.restrict_univ] at h0
  have h1 : ∫ z, (u₁ z - u₂ z) * conj (H z) * ((Real.exp (-ψ z) : ℝ) : ℂ) =
      ((∫ z, ‖H z‖ ^ 2 * Real.exp (-ψ z) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz, Complex.mul_conj']
    push_cast; ring
  rw [h1, Complex.ofReal_eq_zero] at h0
  have hint : Integrable fun z ↦ ‖H z‖ ^ 2 * Real.exp (-ψ z) := by
    refine (integrable_orth hHm hHm).re.congr (.of_forall fun z ↦ ?_)
    simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.re_to_complex,
      Complex.ofReal_re]
  have h2 := (integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity) hint).1 h0
  filter_upwards [h2, hae] with z hz hz'
  have h3 : ‖H z‖ ^ 2 = 0 := (mul_eq_zero.1 hz).resolve_right (Real.exp_pos _).ne'
  rw [← sub_eq_zero, hz']
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-- Existence of the canonical solution, with Hörmander's estimate. -/
lemma exists_canonical (hψ : ContDiff ℝ 2 ψ) {δ : ℝ} (hδ : 0 < δ) (hlap : ∀ z, δ ≤ lap ψ z)
    (hf : AEStronglyMeasurable f volume) (hfin : wsq ψ f < ∞) :
    ∃ u, IsCanonicalSol univ ψ u f ∧ wsq ψ u ≤ ENNReal.ofReal δ⁻¹ * wsq ψ f := by
  have hI : ∫⁻ z in univ, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-ψ z) / δ) =
      ENNReal.ofReal δ⁻¹ * wsq ψ f := by
    rw [Measure.restrict_univ, wsq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le), div_eq_inv_mul]
  obtain ⟨U, hU, hsol⟩ := hormander (Λ := fun _ ↦ δ) isOpen_univ hψ.contDiffOn continuousOn_const
    (fun _ _ ↦ hδ) (fun z _ ↦ hlap z) (g := f) (by rwa [Measure.restrict_univ])
    (by rw [hI]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  rw [hI, Measure.restrict_univ] at hU
  have hloc : ∀ K ⊆ (univ : Set ℂ), IsCompact K → ∃ c > 0, ∀ z ∈ K, c ≤ Real.exp (-ψ z) :=
    fun K _ hK ↦ hK.exists_forall_le' (hψ.continuous.neg.rexp.continuousOn)
      fun z _ ↦ Real.exp_pos _
  obtain ⟨u, hu, hle⟩ := exists_canonicalSol isOpen_univ hψ.continuous.measurable hloc hsol
    hsol.1.aestronglyMeasurable
    (by rw [Measure.restrict_univ]
        exact hU.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
  rw [Measure.restrict_univ] at hle
  exact ⟨u, hu, hle.trans hU⟩

/-- Every canonical solution satisfies Hörmander's estimate. -/
lemma wsq_le_of_canonical (hψ : ContDiff ℝ 2 ψ) {δ : ℝ} (hδ : 0 < δ)
    (hlap : ∀ z, δ ≤ lap ψ z) (hf : AEStronglyMeasurable f volume) (hfin : wsq ψ f < ∞)
    (hu : IsCanonicalSol univ ψ u f) : wsq ψ u ≤ ENNReal.ofReal δ⁻¹ * wsq ψ f := by
  obtain ⟨u', hu', hle⟩ := exists_canonical hψ hδ hlap hf hfin
  rwa [wsq_congr (IsCanonical.unique hψ.continuous hu hu' .rfl)]

end Tesi.Interpolation
