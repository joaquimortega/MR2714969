/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Disc.Geometry
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Local
import BerndtssonOrtegaCerda.Plane.Averaged
import BerndtssonOrtegaCerda.Disc.Theorem3SamplingAux

/-!
# M19 (auxiliary) — tools for Theorem 4

See `blueprint/M19_Theorem4.md`.

* bounded perturbations of the weight in the disc;
* differentiation under the integral sign for jointly `C²` compactly supported kernels;
* the invariant convolution with a smooth radial kernel: regularity, commutation with `Δ̃`
  (via Green's identity), boundedness of `φ ∗ K − φ`, comparison with `ξ_r`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Bounded perturbations of the weight in the disc -/

theorem t4_bergmanNormSq_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K)
    (f : ℂ → ℂ) : bergmanNormSq φ f ≤ ENNReal.ofReal (Real.exp K) * bergmanNormSq φ' f := by
  unfold bergmanNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
  have h1 := one_sub_normSq_pos hz
  have e : ∀ ψ : ℂ → ℝ, ‖f z‖ ^ 2 * Real.exp (-ψ z) / (1 - ‖z‖ ^ 2) =
      (‖f z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * Real.exp (-ψ z) := fun ψ ↦ by ring
  rw [e φ, e φ']
  exact ofReal_mul_exp_le (by positivity) (hK z hz)

theorem t4_diskSeqNormSq_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K)
    (Γ : Set ℂ) (c : ℂ → ℂ) :
    diskSeqNormSq φ Γ c ≤ ENNReal.ofReal (Real.exp K) * diskSeqNormSq φ' Γ c := by
  unfold diskSeqNormSq
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z ↦ ?_
  by_cases hz : (z : ℂ) ∈ 𝔻
  · have h1 := one_sub_normSq_pos hz
    have e : ∀ ψ : ℂ → ℝ, ‖c z‖ ^ 2 * Real.exp (-ψ z) * (1 - ‖(z : ℂ)‖ ^ 2) =
        (‖c z‖ ^ 2 * (1 - ‖(z : ℂ)‖ ^ 2)) * Real.exp (-ψ z) := fun ψ ↦ by ring
    rw [e φ, e φ']
    exact ofReal_mul_exp_le (by positivity) (hK z hz)
  · have h1 : 1 - ‖(z : ℂ)‖ ^ 2 ≤ 0 := by
      rw [mem_disc_iff_norm_lt_one, not_lt] at hz; nlinarith
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1)]
    exact zero_le

theorem t4_memBergman_of_abs_sub_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z ∈ 𝔻, |φ z - φ' z| ≤ K)
    {f : ℂ → ℂ} (hf : MemBergman φ' f) : MemBergman φ f :=
  ⟨hf.1, (t4_bergmanNormSq_le hK f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-! ### Differentiation under the integral sign for jointly smooth kernels -/

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The partial derivative of `G : ℂ → ℂ → E` in the first variable. -/
def t4Pd (G : ℂ → ℂ → E) (z ζ : ℂ) : ℂ →L[ℝ] E :=
  (fderiv ℝ (Function.uncurry G) (z, ζ)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)

omit [CompleteSpace E] in
theorem t4_hasFDerivAt_pd {G : ℂ → ℂ → E} (hG : Differentiable ℝ (Function.uncurry G))
    (z ζ : ℂ) : HasFDerivAt (fun z ↦ G z ζ) (t4Pd G z ζ) z :=
  ((hG (z, ζ)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z ζ) :)

omit [CompleteSpace E] in
theorem t4_contDiff_pd {G : ℂ → ℂ → E} {n : ℕ}
    (hG : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry G)) :
    ContDiff ℝ n (Function.uncurry (t4Pd G)) := by
  have : ContDiff ℝ n (fun p : ℂ × ℂ ↦ fderiv ℝ (Function.uncurry G) p) :=
    hG.fderiv_right le_rfl
  exact this.clm_comp contDiff_const

omit [CompleteSpace E] in
theorem t4_hasCompactSupport_pd {G : ℂ → ℂ → E}
    (hG : HasCompactSupport (Function.uncurry G)) :
    HasCompactSupport (Function.uncurry (t4Pd G)) := by
  have h := (hG.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : ℂ × ℂ →L[ℝ] E ↦ L.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) (by simp)
  exact h

omit [CompleteSpace E] in
theorem t4_integrable_smul {G : ℂ → E} (hG : Continuous G) {C : ℝ} (hC : ∀ ζ, ‖G ζ‖ ≤ C)
    {h : ℂ → ℝ} (hh : Integrable h) : Integrable (fun ζ ↦ h ζ • G ζ) :=
  (hh.norm.mul_const C).mono' (hh.aestronglyMeasurable.smul hG.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC ζ) (norm_nonneg _))

omit [CompleteSpace E] in
theorem t4_continuous_integral {G : ℂ → ℂ → E} (hG : Continuous (Function.uncurry G))
    (hGc : HasCompactSupport (Function.uncurry G)) {h : ℂ → ℝ} (hh : Integrable h) :
    Continuous (fun z ↦ ∫ ζ, h ζ • G z ζ) := by
  obtain ⟨C, hC⟩ := hG.bounded_above_of_compact_support hGc
  refine continuous_of_dominated (bound := fun ζ ↦ ‖h ζ‖ * C) (fun z ↦ ?_) (fun z ↦ ?_)
    (hh.norm.mul_const C) (Filter.Eventually.of_forall fun ζ ↦ ?_)
  · exact hh.aestronglyMeasurable.smul (hG.uncurry_left z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ζ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC (z, ζ)) (norm_nonneg _)
  · exact continuous_const.smul (hG.uncurry_right ζ)

omit [CompleteSpace E] in
theorem t4_hasFDerivAt_integral {G : ℂ → ℂ → E} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hGc : HasCompactSupport (Function.uncurry G)) {h : ℂ → ℝ} (hh : Integrable h) (z₀ : ℂ) :
    HasFDerivAt (fun z ↦ ∫ ζ, h ζ • G z ζ) (∫ ζ, h ζ • t4Pd G z₀ ζ) z₀ := by
  have hpd : Continuous (Function.uncurry (t4Pd G)) :=
    (t4_contDiff_pd (G := G) (n := 0) (by simpa using hG)).continuous
  obtain ⟨C, hC⟩ := hpd.bounded_above_of_compact_support (t4_hasCompactSupport_pd hGc)
  have hGcont := hG.continuous
  obtain ⟨C₀, hC₀⟩ := hGcont.bounded_above_of_compact_support hGc
  have hdiff : Differentiable ℝ (Function.uncurry G) := hG.differentiable one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (s := univ)
    (F := fun z ζ ↦ h ζ • G z ζ) (F' := fun z ζ ↦ h ζ • t4Pd G z ζ)
    (bound := fun ζ ↦ ‖h ζ‖ * C) Filter.univ_mem ?_ ?_ ?_ ?_ (hh.norm.mul_const C) ?_
  · exact Filter.Eventually.of_forall fun z ↦
      hh.aestronglyMeasurable.smul (hGcont.uncurry_left z).aestronglyMeasurable
  · exact t4_integrable_smul (hGcont.uncurry_left z₀) (fun ζ ↦ hC₀ (z₀, ζ)) hh
  · exact hh.aestronglyMeasurable.smul (hpd.uncurry_left z₀).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ζ z _ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC (z, ζ)) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun ζ z _ ↦
      (t4_hasFDerivAt_pd hdiff z ζ).const_smul (h ζ)

end Param

/-- Parametric integrals of a jointly `C²`, compactly supported kernel are `C²`. -/
theorem t4_contDiff_integral {F : ℂ → ℂ → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hFc : HasCompactSupport (Function.uncurry F)) {h : ℂ → ℝ} (hh : Integrable h) :
    ContDiff ℝ 2 (fun z ↦ ∫ ζ, h ζ * F z ζ) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 (Function.uncurry (t4Pd F)) :=
    t4_contDiff_pd (n := 1) (by simpa [one_add_one_eq_two] using hF)
  have hF1c := t4_hasCompactSupport_pd hFc
  have hF2 : ContDiff ℝ 0 (Function.uncurry (t4Pd (t4Pd F))) :=
    t4_contDiff_pd (n := 0) (by simpa using hF1)
  have hF2c := t4_hasCompactSupport_pd hF1c
  change ContDiff ℝ 2 (fun z ↦ ∫ ζ, h ζ • F z ζ)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun z ↦ ∫ ζ, h ζ • t4Pd F z ζ, ?_, fun z ↦ t4_hasFDerivAt_integral h1 hFc hh z⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun z ↦ ∫ ζ, h ζ • t4Pd (t4Pd F) z ζ, ?_,
    fun z ↦ t4_hasFDerivAt_integral hF1 hF1c hh z⟩
  rw [Nat.cast_zero, contDiff_zero]
  exact t4_continuous_integral (contDiff_zero.mp hF2) hF2c hh

/-- Laplacian of a parametric integral of a jointly `C²`, compactly supported kernel. -/
theorem t4_lap_integral {F : ℂ → ℂ → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hFc : HasCompactSupport (Function.uncurry F)) {h : ℂ → ℝ} (hh : Integrable h) (z : ℂ) :
    lap (fun z ↦ ∫ ζ, h ζ * F z ζ) z = ∫ ζ, h ζ * lap (fun z ↦ F z ζ) z := by
  have h1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 (Function.uncurry (t4Pd F)) :=
    t4_contDiff_pd (n := 1) (by simpa [one_add_one_eq_two] using hF)
  have hF1c := t4_hasCompactSupport_pd hFc
  have hF2 : ContDiff ℝ 0 (Function.uncurry (t4Pd (t4Pd F))) :=
    t4_contDiff_pd (n := 0) (by simpa using hF1)
  have hF2c := t4_hasCompactSupport_pd hF1c
  have hF2cont : Continuous (Function.uncurry (t4Pd (t4Pd F))) := contDiff_zero.mp hF2
  obtain ⟨C, hC⟩ := hF2cont.bounded_above_of_compact_support hF2c
  have hdiff : Differentiable ℝ (Function.uncurry F) := h1.differentiable one_ne_zero
  have hdiff1 : Differentiable ℝ (Function.uncurry (t4Pd F)) := hF1.differentiable one_ne_zero
  have hD1 : fderiv ℝ (fun z ↦ ∫ ζ, h ζ • F z ζ) = fun z ↦ ∫ ζ, h ζ • t4Pd F z ζ :=
    funext fun z ↦ (t4_hasFDerivAt_integral h1 hFc hh z).fderiv
  have hD2 : fderiv ℝ (fderiv ℝ (fun z ↦ ∫ ζ, h ζ • F z ζ)) z =
      ∫ ζ, h ζ • t4Pd (t4Pd F) z ζ := by
    rw [hD1]; exact (t4_hasFDerivAt_integral hF1 hF1c hh z).fderiv
  have hs2 : ∀ ζ, fderiv ℝ (fderiv ℝ (fun z ↦ F z ζ)) z = t4Pd (t4Pd F) z ζ := by
    intro ζ
    have : fderiv ℝ (fun z ↦ F z ζ) = fun z ↦ t4Pd F z ζ :=
      funext fun z ↦ (t4_hasFDerivAt_pd hdiff z ζ).fderiv
    rw [this]; exact (t4_hasFDerivAt_pd hdiff1 z ζ).fderiv
  have hc2 : Continuous (fun ζ ↦ t4Pd (t4Pd F) z ζ) := hF2cont.uncurry_left z
  have happ : ∀ v : ℂ, (∫ ζ, h ζ • t4Pd (t4Pd F) z ζ) v v =
      ∫ ζ, h ζ * t4Pd (t4Pd F) z ζ v v := by
    intro v
    have i1 : Integrable (fun ζ ↦ h ζ • t4Pd (t4Pd F) z ζ) :=
      t4_integrable_smul hc2 (fun ζ ↦ hC (z, ζ)) hh
    have i2 : Integrable (fun ζ ↦ h ζ • t4Pd (t4Pd F) z ζ v) :=
      t4_integrable_smul (hc2.clm_apply continuous_const)
        (fun ζ ↦ (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hC (z, ζ)) (norm_nonneg v))) hh
    rw [ContinuousLinearMap.integral_apply i1]
    simp only [FunLike.coe_smul, Pi.smul_apply]
    rw [ContinuousLinearMap.integral_apply i2]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hint : ∀ v : ℂ, Integrable (fun ζ ↦ h ζ * t4Pd (t4Pd F) z ζ v v) := by
    intro v
    exact t4_integrable_smul ((hc2.clm_apply continuous_const).clm_apply continuous_const)
      (fun ζ ↦ (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hC (z, ζ))
          (norm_nonneg v))) (norm_nonneg v))) hh
  change lap (fun z ↦ ∫ ζ, h ζ • F z ζ) z = _
  rw [lap_eq_fderiv_fderiv, hD2, happ, happ, ← integral_add (hint 1) (hint I),
    ← integral_const_mul]
  congr 1; ext ζ
  rw [lap_eq_fderiv_fderiv, hs2]; ring

/-! ### Geometric helpers -/

/-- If `|φ_z(ζ)|² ≤ τ` then `1 - |ζ|² ≥ (1 - |z|²)(1 - τ)/4`. -/
theorem t4_one_sub_normSq_ge {z ζ : ℂ} (hz : z ∈ 𝔻) (hζ : ζ ∈ 𝔻) {τ : ℝ}
    (h : ‖mobius z ζ‖ ^ 2 ≤ τ) : (1 - ‖z‖ ^ 2) * (1 - τ) / 4 ≤ 1 - ‖ζ‖ ^ 2 := by
  have hw : mobius z ζ ∈ 𝔻 := mobius_mem_disc hz hζ
  have key := one_sub_normSq_mobius hz hw
  rw [mobius_mobius hz hζ] at key
  set w := mobius z ζ
  have hD := norm_one_sub_conj_mul_pos hz hw
  have hDle := norm_one_sub_conj_mul_le z w
  have hz1 := norm_lt_one_of_mem_disc hz
  have hw1 := norm_lt_one_of_mem_disc hw
  have hzw : ‖z‖ * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  have hD2 : ‖1 - conj z * w‖ ^ 2 ≤ 4 := by nlinarith
  have hA : 0 ≤ 1 - ‖z‖ ^ 2 := (one_sub_normSq_pos hz).le
  have hB : (1 - τ) * ‖1 - conj z * w‖ ^ 2 ≤ (1 - ‖w‖ ^ 2) * 4 := by
    rcases le_or_gt 0 (1 - τ) with h0 | h0
    · calc (1 - τ) * ‖1 - conj z * w‖ ^ 2 ≤ (1 - τ) * 4 := mul_le_mul_of_nonneg_left hD2 h0
        _ ≤ (1 - ‖w‖ ^ 2) * 4 := by nlinarith
    · have h3 : (1 - τ) * ‖1 - conj z * w‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0.le (sq_nonneg _)
      have h4 : 0 ≤ (1 - ‖w‖ ^ 2) * 4 := by
        have := pow_lt_one₀ (norm_nonneg w) hw1 two_ne_zero
        linarith
      linarith
  rw [key, div_le_div_iff₀ (by norm_num) (by positivity)]
  calc (1 - ‖z‖ ^ 2) * (1 - τ) * ‖1 - conj z * w‖ ^ 2
      = (1 - ‖z‖ ^ 2) * ((1 - τ) * ‖1 - conj z * w‖ ^ 2) := by ring
    _ ≤ (1 - ‖z‖ ^ 2) * ((1 - ‖w‖ ^ 2) * 4) := mul_le_mul_of_nonneg_left hB hA
    _ = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) * 4 := by ring

/-- Uniform support bound: for `|z| < R`, the pseudo-hyperbolic disc of radius `√τ` about `z` lies
in a fixed Euclidean disc of radius `ρ₁ < 1`. -/
theorem t4_setup {τ R : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1) (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ ρ₁ : ℝ, R < ρ₁ ∧ ρ₁ < 1 ∧ ∀ z ζ : ℂ, ‖z‖ < R → ζ ∈ 𝔻 → ‖mobius z ζ‖ ^ 2 ≤ τ →
      ‖ζ‖ ≤ ρ₁ := by
  refine ⟨1 - (1 - R ^ 2) * (1 - τ) / 8, ?_, ?_, fun z ζ hz hζ h ↦ ?_⟩
  · have : (1 - R ^ 2) * (1 - τ) = (1 - R) * ((1 + R) * (1 - τ)) := by ring
    have h1 : (1 + R) * (1 - τ) < 8 := by nlinarith
    have h2 : (1 - R) * ((1 + R) * (1 - τ)) < (1 - R) * 8 :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    linarith
  · have : 0 < (1 - R ^ 2) * (1 - τ) := mul_pos (by nlinarith) (by linarith)
    linarith
  · have hz𝔻 : z ∈ 𝔻 := mem_disc_iff_norm_lt_one.2 (hz.trans hR1)
    have h1 := t4_one_sub_normSq_ge hz𝔻 hζ h
    have h2 : (1 - R ^ 2) * (1 - τ) ≤ (1 - ‖z‖ ^ 2) * (1 - τ) :=
      mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) (by linarith)
    nlinarith [sq_nonneg (1 - ‖ζ‖)]

theorem t4_contDiffAt_mobius_joint {p : ℂ × ℂ} (hp : 1 - conj p.1 * p.2 ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (fun q : ℂ × ℂ ↦ mobius q.1 q.2) p := by
  have hc0 : ContDiff ℝ n (fun x : ℂ ↦ conj x) := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff
  have hc : ContDiff ℝ n (fun q : ℂ × ℂ ↦ conj q.1) := hc0.comp contDiff_fst
  have hden : ContDiffAt ℝ n (fun q : ℂ × ℂ ↦ 1 - conj q.1 * q.2) p :=
    contDiffAt_const.sub (hc.contDiffAt.mul contDiffAt_snd)
  unfold mobius
  simp_rw [div_eq_mul_inv]
  exact (contDiffAt_fst.sub contDiffAt_snd).mul (hden.inv hp)

theorem t4_continuousOn_invDensity : ContinuousOn invDensity 𝔻 := by
  intro z hz
  have h := one_sub_normSq_pos hz
  unfold invDensity
  exact (continuousAt_const.mul ((continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).pow
    2)).inv₀ (mul_pos Real.pi_pos (pow_pos h 2)).ne' |>.continuousWithinAt

theorem t4_invDensity_pos {ζ : ℂ} (hζ : ζ ∈ 𝔻) : 0 < invDensity ζ := by
  have := one_sub_normSq_pos hζ
  unfold invDensity; positivity

theorem t4_lap_eq {f : ℂ → ℝ} {ζ : ℂ} (hζ : ζ ∈ 𝔻) :
    lap f ζ = Real.pi * (invLap f ζ * invDensity ζ) := by
  have := one_sub_normSq_pos hζ
  unfold invLap invDensity
  field_simp

/-- Cut-off principle: a function `C^n` on an open set, multiplied by a `C^n` function with
topological support in that set, is `C^n` everywhere. -/
theorem t4_contDiff_mul_of_tsupport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} (hΩ : IsOpen Ω) {χ U : X → ℝ} {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ)
    (hU : ContDiffOn ℝ n U Ω) (hs : tsupport χ ⊆ Ω) : ContDiff ℝ n (fun x ↦ χ x * U x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hχ.contDiffAt.mul (hU.contDiffAt (hΩ.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h ↦ hx (hs h)
    rw [notMem_tsupport_iff_eventuallyEq] at hx'
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hx'] with y hy
    simp [hy]

/-! ### Cut-off functions in the disc -/

/-- A smooth cut-off equal to `1` on `closedBall 0 a` and supported in `closedBall 0 b`. -/
def t4Bump {a b : ℝ} (ha : 0 < a) (hab : a < b) : ContDiffBump (0 : ℂ) := ⟨a, b, ha, hab⟩

theorem t4_bump_eq_one {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : ℂ} (hx : ‖x‖ ≤ a) :
    t4Bump ha hab x = 1 :=
  (t4Bump ha hab).one_of_mem_closedBall (show x ∈ closedBall (0 : ℂ) a by simpa using hx)

theorem t4_bump_eventually_one {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : ℂ} (hx : ‖x‖ < a) :
    ∀ᶠ y in 𝓝 x, t4Bump ha hab y = 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  exact t4_bump_eq_one ha hab (mem_ball_zero_iff.1 hy).le

theorem t4_bump_eq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : ℂ} (hx : b ≤ ‖x‖) :
    t4Bump ha hab x = 0 := by
  have : x ∉ Function.support (t4Bump ha hab) := by
    rw [(t4Bump ha hab).support_eq]
    simp only [mem_ball, dist_zero_right, not_lt]
    exact hx
  exact Function.notMem_support.1 this

theorem t4_tsupport_bump {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    tsupport (t4Bump ha hab) ⊆ 𝔻 := by
  rw [(t4Bump ha hab).tsupport_eq]
  exact closedBall_subset_ball hb

/-! ### Radial kernels -/

/-- The radial function `w ↦ κ(|w|²)`. -/
def t4Rad (κ : ℝ → ℝ) (w : ℂ) : ℝ := κ (‖w‖ ^ 2)

section Radial

variable {κ : ℝ → ℝ} {τ : ℝ}

theorem t4_rad_mobius_comm (κ : ℝ → ℝ) (z ζ : ℂ) :
    t4Rad κ (mobius z ζ) = t4Rad κ (mobius ζ z) := by
  unfold t4Rad
  rw [show ‖mobius z ζ‖ = ‖mobius ζ z‖ from pseudoHyp_comm z ζ]

theorem t4_contDiff_rad (hκ : ContDiff ℝ 2 κ) : ContDiff ℝ 2 (t4Rad κ) :=
  hκ.comp (contDiff_norm_sq ℝ)

theorem t4_invLap_rad_eq_zero (hκ0 : ∀ t, τ ≤ t → κ t = 0) {w : ℂ} (hw : τ < ‖w‖ ^ 2) :
    invLap (t4Rad κ) w = 0 := by
  have hev : t4Rad κ =ᶠ[𝓝 w] fun _ ↦ 0 := by
    have : IsOpen {w' : ℂ | τ < ‖w'‖ ^ 2} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [this.mem_nhds hw] with w' hw'
    exact hκ0 _ (le_of_lt hw')
  unfold invLap
  rw [lap_congr hev]
  simp [lap]

theorem t4_invLap_rad_congr (hκ : ContDiff ℝ 2 κ) {a b : ℂ} (h : ‖a‖ = ‖b‖) :
    invLap (t4Rad κ) a = invLap (t4Rad κ) b := by
  unfold invLap t4Rad
  rw [lap_comp_normSq hκ.contDiffAt, lap_comp_normSq hκ.contDiffAt, h]

theorem t4_contDiffOn_rad_mobius (hκ : ContDiff ℝ 2 κ) :
    ContDiffOn ℝ 2 (fun q : ℂ × ℂ ↦ t4Rad κ (mobius q.1 q.2)) (𝔻 ×ˢ 𝔻) := by
  intro p hp
  have hne := one_sub_conj_mul_ne_zero_of_mem hp.1 hp.2
  exact ((t4_contDiff_rad hκ).contDiffAt.comp p
    (t4_contDiffAt_mobius_joint hne)).contDiffWithinAt

/-- `lap (K ∘ φ_a) = π · Δ̃K(φ_a) · invDensity`. -/
theorem t4_lap_rad_comp_mobius (hκ : ContDiff ℝ 2 κ) {a ζ : ℂ} (ha : a ∈ 𝔻) (hζ : ζ ∈ 𝔻) :
    lap (fun x ↦ t4Rad κ (mobius a x)) ζ =
      Real.pi * (invLap (t4Rad κ) (mobius a ζ) * invDensity ζ) := by
  have h := invLap_comp_mobius (u := t4Rad κ) ha hζ (t4_contDiff_rad hκ).contDiffAt
  rw [t4_lap_eq hζ, ← h]
  rfl

end Radial

theorem t4_exists_cutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ 𝔻 ∧
      (∀ x, ‖x‖ ≤ a → χ x = 1) ∧ (∀ x, b ≤ ‖x‖ → χ x = 0) :=
  ⟨t4Bump ha hab, (t4Bump ha hab).contDiff, (t4Bump ha hab).hasCompactSupport,
    t4_tsupport_bump ha hab hb, fun _ hx ↦ t4_bump_eq_one ha hab hx,
    fun _ hx ↦ t4_bump_eq_zero ha hab hx⟩

theorem t4_eventually_eq_one {χ : ℂ → ℝ} {a : ℝ} (h1 : ∀ x, ‖x‖ ≤ a → χ x = 1) {x : ℂ}
    (hx : ‖x‖ < a) : ∀ᶠ y in 𝓝 x, χ y = 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  exact h1 y (mem_ball_zero_iff.1 hy).le

/-! ### Regularity of the invariant convolution and its invariant Laplacian -/

/-- Invariant convolution (same body as `BOC.invConv` in `Disc/Theorem4.lean`, which is defined
downstream of this file; the two agree definitionally). -/
def t4Conv (f : ℂ → ℝ) (K : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ ζ in 𝔻, K (mobius z ζ) * f ζ * invDensity ζ

section Conv

variable {κ : ℝ → ℝ} {τ : ℝ}

/-- The joint kernel `χ z χ ζ k z ζ` has compact support if `χ` vanishes outside `B̄(0, ρ)`. -/
theorem t4_hasCompactSupport_joint {χ : ℂ → ℝ} {ρ : ℝ} (hχ0 : ∀ z : ℂ, ρ ≤ ‖z‖ → χ z = 0)
    (k : ℂ → ℂ → ℝ) : HasCompactSupport (Function.uncurry fun z ζ ↦ (χ z * χ ζ) * k z ζ) := by
  refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℂ) ρ).prod
    (isCompact_closedBall (0 : ℂ) ρ)) fun q hq ↦ ?_
  rw [mem_prod, not_and_or, mem_closedBall_zero_iff, mem_closedBall_zero_iff, not_le,
    not_le] at hq
  simp only [Function.uncurry]
  rcases hq with h | h
  · rw [hχ0 _ h.le, zero_mul, zero_mul]
  · rw [hχ0 _ h.le, mul_zero, zero_mul]

/-- Local representation of `φ ∗ K` as a parametric integral of a jointly smooth, compactly
supported kernel; this gives `C²` regularity and `Δ̃(φ ∗ K)(z) = ∫ Δ̃K(φ_z ζ) φ(ζ) dλ(ζ)`.
Only continuity of `φ` is needed. -/
theorem t4_conv_local (hκ : ContDiff ℝ 2 κ) (hτ0 : 0 ≤ τ) (hτ : τ < 1)
    (hκ0 : ∀ t, τ ≤ t → κ t = 0) {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {z₀ : ℂ}
    (hz₀ : z₀ ∈ 𝔻) :
    ContDiffAt ℝ 2 (t4Conv φ (t4Rad κ)) z₀ ∧
      invLap (t4Conv φ (t4Rad κ)) z₀ =
        ∫ ζ in 𝔻, invLap (t4Rad κ) (mobius z₀ ζ) * φ ζ * invDensity ζ := by
  have hz₀1 := norm_lt_one_of_mem_disc hz₀
  have hz₀0 := norm_nonneg z₀
  obtain ⟨ρ₁, hRρ, hρ1, hsupp⟩ :=
    t4_setup (R := (‖z₀‖ + 1) / 2) hτ0 hτ (by positivity) (by linarith)
  have hR : ‖z₀‖ < (‖z₀‖ + 1) / 2 := by linarith
  obtain ⟨χ, hχc, -, hχts, hχ1, hχ0⟩ :=
    t4_exists_cutoff (a := (1 + ρ₁) / 2) (b := (3 + ρ₁) / 4) (by linarith) (by linarith)
      (by linarith)
  have hK0 : ∀ z ζ : ℂ, ‖z‖ < (‖z₀‖ + 1) / 2 → ζ ∈ 𝔻 → ρ₁ < ‖ζ‖ →
      t4Rad κ (mobius z ζ) = 0 := by
    intro z ζ hz hζ hρ
    apply hκ0
    by_contra hlt
    exact absurd (hsupp z ζ hz hζ (not_le.1 hlt).le) (not_le.2 hρ)
  have hL0 : ∀ z ζ : ℂ, ‖z‖ < (‖z₀‖ + 1) / 2 → ζ ∈ 𝔻 → ρ₁ < ‖ζ‖ →
      invLap (t4Rad κ) (mobius z ζ) = 0 := by
    intro z ζ hz hζ hρ
    apply t4_invLap_rad_eq_zero hκ0
    by_contra hle
    exact absurd (hsupp z ζ hz hζ (not_lt.1 hle)) (not_le.2 hρ)
  -- the joint kernel
  obtain ⟨J, hJ_def⟩ : ∃ J : ℂ → ℂ → ℝ,
      J = fun z ζ ↦ (χ z * χ ζ) * t4Rad κ (mobius z ζ) := ⟨_, rfl⟩
  have hJ : ContDiff ℝ 2 (Function.uncurry J) := by
    have hts : tsupport (fun q : ℂ × ℂ ↦ χ q.1 * χ q.2) ⊆ 𝔻 ×ˢ 𝔻 := by
      refine (closure_minimal ?_ ((isClosed_tsupport χ).prod (isClosed_tsupport χ))).trans
        (prod_mono hχts hχts)
      intro q hq
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hq),
        subset_tsupport _ (right_ne_zero_of_mul hq)⟩
    rw [hJ_def]
    exact t4_contDiff_mul_of_tsupport (isOpen_ball.prod isOpen_ball)
      ((hχc.comp contDiff_fst).mul (hχc.comp contDiff_snd)) (t4_contDiffOn_rad_mobius hκ) hts
  have hJc : HasCompactSupport (Function.uncurry J) := by
    rw [hJ_def]
    exact t4_hasCompactSupport_joint hχ0 fun z ζ ↦ t4Rad κ (mobius z ζ)
  -- the density
  have hsub : closedBall (0 : ℂ) ρ₁ ⊆ 𝔻 := closedBall_subset_ball hρ1
  obtain ⟨h, hh_def⟩ : ∃ h : ℂ → ℝ,
      h = (closedBall (0 : ℂ) ρ₁).indicator (fun ζ ↦ φ ζ * invDensity ζ) := ⟨_, rfl⟩
  have hh : Integrable h := by
    rw [hh_def, integrable_indicator_iff measurableSet_closedBall]
    exact ((hφ.mul t4_continuousOn_invDensity).mono hsub).integrableOn_compact
      (isCompact_closedBall 0 ρ₁)
  -- local representation
  have hEq : ∀ z, ‖z‖ < (‖z₀‖ + 1) / 2 → t4Conv φ (t4Rad κ) z = ∫ ζ, h ζ * J z ζ := by
    intro z hz
    unfold t4Conv
    rw [← integral_indicator measurableSet_ball]
    congr 1; ext ζ
    by_cases hζ : ζ ∈ closedBall (0 : ℂ) ρ₁
    · have hζ' := mem_closedBall_zero_iff.1 hζ
      rw [indicator_of_mem (hsub hζ), hh_def, indicator_of_mem hζ, hJ_def]
      simp only
      rw [hχ1 z (by linarith), hχ1 ζ (by linarith)]
      ring
    · rw [hh_def, indicator_of_notMem hζ, zero_mul]
      by_cases hζ𝔻 : ζ ∈ 𝔻
      · rw [indicator_of_mem hζ𝔻,
          hK0 z ζ hz hζ𝔻 (not_le.1 (mt mem_closedBall_zero_iff.2 hζ)), zero_mul, zero_mul]
      · rw [indicator_of_notMem hζ𝔻]
  have hEv : t4Conv φ (t4Rad κ) =ᶠ[𝓝 z₀] fun z ↦ ∫ ζ, h ζ * J z ζ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hR)] with z hz
    exact hEq z (mem_ball_zero_iff.1 hz)
  refine ⟨(t4_contDiff_integral hJ hJc hh).contDiffAt.congr_of_eventuallyEq hEv, ?_⟩
  rw [show invLap (t4Conv φ (t4Rad κ)) z₀ =
      (1 - ‖z₀‖ ^ 2) ^ 2 * lap (t4Conv φ (t4Rad κ)) z₀ from rfl, lap_congr hEv,
    t4_lap_integral hJ hJc hh z₀, ← integral_const_mul,
    ← integral_indicator measurableSet_ball]
  congr 1; ext ζ
  by_cases hζ : ζ ∈ closedBall (0 : ℂ) ρ₁
  · have hζ' := mem_closedBall_zero_iff.1 hζ
    have hζ𝔻 := hsub hζ
    rw [indicator_of_mem hζ𝔻, hh_def, indicator_of_mem hζ]
    have hev : (fun z ↦ J z ζ) =ᶠ[𝓝 z₀] fun z ↦ t4Rad κ (mobius ζ z) := by
      filter_upwards [t4_eventually_eq_one hχ1 (show ‖z₀‖ < (1 + ρ₁) / 2 by linarith)]
        with z hz
      rw [hJ_def]
      simp only
      rw [hz, hχ1 ζ (by linarith), one_mul, one_mul, t4_rad_mobius_comm]
    rw [lap_congr hev, t4_lap_rad_comp_mobius hκ hζ𝔻 hz₀,
      t4_invLap_rad_congr hκ (show ‖mobius ζ z₀‖ = ‖mobius z₀ ζ‖ from pseudoHyp_comm ζ z₀)]
    have h1 := one_sub_normSq_pos hz₀
    unfold invDensity
    field_simp
  · rw [hh_def, indicator_of_notMem hζ, zero_mul, mul_zero]
    by_cases hζ𝔻 : ζ ∈ 𝔻
    · rw [indicator_of_mem hζ𝔻, hL0 z₀ ζ hR hζ𝔻 (not_le.1 (mt mem_closedBall_zero_iff.2 hζ)),
        zero_mul, zero_mul]
    · rw [indicator_of_notMem hζ𝔻]

/-- **Self-adjointness of `Δ̃` with respect to `λ`** (Green's identity against the compactly
supported `K ∘ φ_z`): `∫ Δ̃K(φ_z ζ) φ(ζ) dλ(ζ) = ((Δ̃φ) ∗ K)(z)`. -/
theorem t4_green (hκ : ContDiff ℝ 2 κ) (hτ0 : 0 ≤ τ) (hτ : τ < 1)
    (hκ0 : ∀ t, τ ≤ t → κ t = 0) {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻) {z : ℂ} (hz : z ∈ 𝔻) :
    ∫ ζ in 𝔻, invLap (t4Rad κ) (mobius z ζ) * φ ζ * invDensity ζ =
      t4Conv (invLap φ) (t4Rad κ) z := by
  have hz1 := norm_lt_one_of_mem_disc hz
  have hz0 := norm_nonneg z
  obtain ⟨ρ₁, hRρ, hρ1, hsupp⟩ :=
    t4_setup (R := (‖z‖ + 1) / 2) hτ0 hτ (by positivity) (by linarith)
  have hR : ‖z‖ < (‖z‖ + 1) / 2 := by linarith
  obtain ⟨χ, hχc, hχcs, hχts, hχ1, hχ0⟩ :=
    t4_exists_cutoff (a := (1 + ρ₁) / 2) (b := (3 + ρ₁) / 4) (by linarith) (by linarith)
      (by linarith)
  have hK0 : ∀ ζ : ℂ, ζ ∈ 𝔻 → ρ₁ < ‖ζ‖ → t4Rad κ (mobius z ζ) = 0 := by
    intro ζ hζ hρ
    apply hκ0
    by_contra hlt
    exact absurd (hsupp z ζ hR hζ (not_le.1 hlt).le) (not_le.2 hρ)
  have hL0 : ∀ ζ : ℂ, ζ ∈ 𝔻 → ρ₁ < ‖ζ‖ → invLap (t4Rad κ) (mobius z ζ) = 0 := by
    intro ζ hζ hρ
    apply t4_invLap_rad_eq_zero hκ0
    by_contra hle
    exact absurd (hsupp z ζ hR hζ (not_lt.1 hle)) (not_le.2 hρ)
  have hout : ∀ ζ : ℂ, ζ ∉ 𝔻 → χ ζ = 0 := fun ζ hζ ↦
    hχ0 ζ (by rw [mem_disc_iff_norm_lt_one, not_lt] at hζ; linarith)
  obtain ⟨g, hg_def⟩ : ∃ g : ℂ → ℝ, g = fun ζ ↦ χ ζ * t4Rad κ (mobius z ζ) := ⟨_, rfl⟩
  have hg : ContDiff ℝ 2 g := by
    rw [hg_def]
    exact t4_contDiff_mul_of_tsupport isOpen_ball hχc (fun ζ hζ ↦
      ((t4_contDiff_rad hκ).contDiffAt.comp ζ (contDiffAt_mobius hz hζ)).contDiffWithinAt) hχts
  have hgc : HasCompactSupport g := by rw [hg_def]; exact hχcs.mul_right
  have hgs : tsupport g ⊆ 𝔻 := by rw [hg_def]; exact tsupport_mul_subset_left.trans hχts
  have hG := t3b_integral_mul_lap isOpen_ball hg hgc hgs hφ
  have hL : ∫ ζ, g ζ * lap φ ζ = Real.pi * t4Conv (invLap φ) (t4Rad κ) z := by
    unfold t4Conv
    rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
    congr 1; ext ζ
    simp only [hg_def]
    by_cases hζ𝔻 : ζ ∈ 𝔻
    · rw [indicator_of_mem hζ𝔻]
      by_cases hρ : ρ₁ < ‖ζ‖
      · rw [hK0 ζ hζ𝔻 hρ]; ring
      · rw [hχ1 ζ (by linarith [not_lt.1 hρ]), t4_lap_eq hζ𝔻]; ring
    · rw [indicator_of_notMem hζ𝔻, hout ζ hζ𝔻, zero_mul, zero_mul, mul_zero]
  have hRhs : ∫ ζ, lap g ζ * φ ζ =
      Real.pi * ∫ ζ in 𝔻, invLap (t4Rad κ) (mobius z ζ) * φ ζ * invDensity ζ := by
    rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
    congr 1; ext ζ
    by_cases hρ : ρ₁ < ‖ζ‖
    · have hev : g =ᶠ[𝓝 ζ] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hρ] with y hy
        simp only [hg_def]
        by_cases hy𝔻 : y ∈ 𝔻
        · rw [hK0 y hy𝔻 hy, mul_zero]
        · rw [hout y hy𝔻, zero_mul]
      have hlap0 : lap g ζ = 0 := by rw [lap_congr hev]; simp [lap]
      rw [hlap0, zero_mul]
      by_cases hζ𝔻 : ζ ∈ 𝔻
      · rw [indicator_of_mem hζ𝔻, hL0 ζ hζ𝔻 hρ]; ring
      · rw [indicator_of_notMem hζ𝔻, mul_zero]
    · have : ‖ζ‖ ≤ ρ₁ := not_lt.1 hρ
      have hζ𝔻 : ζ ∈ 𝔻 := mem_disc_iff_norm_lt_one.2 (by linarith)
      have hev : g =ᶠ[𝓝 ζ] fun x ↦ t4Rad κ (mobius z x) := by
        filter_upwards [t4_eventually_eq_one hχ1 (show ‖ζ‖ < (1 + ρ₁) / 2 by linarith)]
          with y hy
        simp only [hg_def, hy, one_mul]
      rw [lap_congr hev, t4_lap_rad_comp_mobius hκ hz hζ𝔻, indicator_of_mem hζ𝔻]
      ring
  rw [hL, hRhs] at hG
  exact (mul_left_cancel₀ Real.pi_pos.ne' hG).symm

/-- **Commutation** `Δ̃(φ ∗ K) = (Δ̃φ) ∗ K` for a smooth radial kernel `K` compactly supported in
`𝔻`, together with the `C²` regularity of `φ ∗ K`. -/
theorem t4_conv_regular (hκ : ContDiff ℝ 2 κ) (hτ0 : 0 ≤ τ) (hτ : τ < 1)
    (hκ0 : ∀ t, τ ≤ t → κ t = 0) {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻) :
    ContDiffOn ℝ 2 (t4Conv φ (t4Rad κ)) 𝔻 ∧
      ∀ z ∈ 𝔻, invLap (t4Conv φ (t4Rad κ)) z = t4Conv (invLap φ) (t4Rad κ) z := by
  refine ⟨fun z hz ↦ (t4_conv_local hκ hτ0 hτ hκ0 hφ.continuousOn hz).1.contDiffWithinAt,
    fun z hz ↦ ?_⟩
  rw [(t4_conv_local hκ hτ0 hτ hκ0 hφ.continuousOn hz).2, t4_green hκ hτ0 hτ hκ0 hφ hz]

end Conv

/-! ### Change of variables, radial mean values, and `|φ ∗ K − φ| ≤ C` -/

/-- `(f ∗ K)(z) = ∫ K(w) f(φ_z w) dλ(w)` (invariance of `λ` and `φ_z ∘ φ_z = id`). -/
theorem t4_conv_eq (f K : ℂ → ℝ) {z : ℂ} (hz : z ∈ 𝔻) :
    t4Conv f K z = ∫ w in 𝔻, K w * f (mobius z w) * invDensity w := by
  unfold t4Conv
  rw [← integral_comp_mobius (f := fun ζ ↦ K (mobius z ζ) * f ζ) hz]
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  simp only [mobius_mobius hz hw]

/-- A function continuous on `closedBall 0 r₁ ⊂ 𝔻` and vanishing on the rest of `𝔻` is integrable
on `𝔻`. -/
theorem t4_integrableOn_disc {F : ℂ → ℝ} {r₁ : ℝ}
    (hF : ContinuousOn F (closedBall 0 r₁)) (h0 : ∀ w ∈ 𝔻, r₁ < ‖w‖ → F w = 0) :
    IntegrableOn F 𝔻 :=
  (hF.integrableOn_compact (isCompact_closedBall 0 r₁)).of_forall_sdiff_eq_zero
    measurableSet_ball fun w hw ↦ h0 w hw.1 (by
      have := hw.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this)

/-- Mean value property against a radial weight. -/
theorem t4_integral_radial_mul_re {G : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hG : DifferentiableOn ℂ G (ball 0 R)) {ρ : ℝ → ℝ}
    (hρ : IntegrableOn (fun w : ℂ ↦ ρ ‖w‖) (ball 0 r)) :
    ∫ w in ball (0 : ℂ) r, ρ ‖w‖ * (G w).re = (G 0).re * ∫ w in ball (0 : ℂ) r, ρ ‖w‖ := by
  have hcont : ContinuousOn G (closedBall 0 r) :=
    hG.continuousOn.mono (closedBall_subset_ball hrR)
  obtain ⟨B, hB⟩ : ∃ B, ∀ w ∈ closedBall (0 : ℂ) r, ‖(G w).re‖ ≤ B :=
    (isCompact_closedBall 0 r).exists_bound_of_continuousOn
      (continuous_re.comp_continuousOn hcont)
  have hint : IntegrableOn (fun w ↦ ρ ‖w‖ * (G w).re) (ball 0 r) := by
    refine Integrable.mul_bdd hρ ?_ (c := B) ?_
    · exact ((continuous_re.comp_continuousOn hcont).mono ball_subset_closedBall
        ).aestronglyMeasurable measurableSet_ball
    · exact ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
        hB w (ball_subset_closedBall hw)
  rw [setIntegral_ball_eq_intervalIntegral_circleAverage 0 hr.le hint,
    setIntegral_ball_eq_intervalIntegral_circleAverage 0 hr.le hρ,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr.le] at hs
  have hsub : closedBall (0 : ℂ) |s| ⊆ ball 0 R := by
    rw [abs_of_nonneg hs.1]; exact closedBall_subset_ball (hs.2.trans_lt hrR)
  have hmv : Real.circleAverage (fun z ↦ (G z).re) 0 s = (G 0).re := by
    have hci : CircleIntegrable G 0 s :=
      ContinuousOn.circleIntegrable' (hG.continuousOn.mono
        (sphere_subset_closedBall.trans hsub))
    have := ContinuousLinearMap.circleAverage_comp_comm Complex.reCLM hci
    simp only [Complex.reCLM_apply] at this
    rw [show (fun z ↦ (G z).re) = (Complex.reCLM ∘ G) from rfl, this,
      (hG.diffContOnCl_ball hsub).circleAverage]
  have h1 : Real.circleAverage (fun w ↦ ρ ‖w‖ * (G w).re) 0 s = ρ |s| * (G 0).re := by
    rw [Real.circleAverage_congr_sphere (f₂ := fun w ↦ ρ |s| • (G w).re) (fun w hw ↦ by
      simp only [smul_eq_mul]; rw [mem_sphere_zero_iff_norm.1 hw]),
      Real.circleAverage_fun_smul, hmv, smul_eq_mul]
  have h2 : Real.circleAverage (fun w : ℂ ↦ ρ ‖w‖) 0 s = ρ |s| :=
    Real.circleAverage_const_on_circle (fun w hw ↦ by rw [mem_sphere_zero_iff_norm.1 hw])
  simp only [h1, h2, smul_eq_mul]
  ring

section Bound

variable {κ : ℝ → ℝ} {τ : ℝ}

/-- `|φ − φ ∗ K| ≤ C` on `𝔻` for a normalised nonnegative radial kernel supported in a fixed
pseudo-hyperbolic disc, by the local holomorphic approximation of `φ` and the mean value
property of `Re G` against radial weights. -/
theorem t4_abs_sub_conv_le (hκ : ContDiff ℝ 2 κ) (hτ0 : 0 ≤ τ) (hτ : τ < 1)
    (hκ0 : ∀ t, τ ≤ t → κ t = 0) (hκnn : ∀ t, 0 ≤ κ t)
    (hnorm : ∫ w in 𝔻, t4Rad κ w * invDensity w = 1) {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻)
    {M : ℝ} (hM : ∀ z ∈ 𝔻, |invLap φ z| ≤ M) :
    ∃ C : ℝ, ∀ z ∈ 𝔻, |φ z - t4Conv φ (t4Rad κ) z| ≤ C := by
  set r₁ := (1 + τ) / 2 with hr₁_def
  set s := (3 + τ) / 4 with hs_def
  have hr₁0 : 0 < r₁ := by linarith
  have hr₁s : r₁ < s := by linarith
  have hs1 : s < 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hτr : τ ≤ r₁ ^ 2 := by nlinarith
  obtain ⟨C, hC⟩ := disc_local_holo_approx hφ hM hs0 hs1
  refine ⟨C, fun z hz ↦ ?_⟩
  obtain ⟨G, hGd, hGz, hGb⟩ := hC z hz
  -- the kernel vanishes off `ball 0 r₁`
  have hK0 : ∀ w : ℂ, r₁ ≤ ‖w‖ → t4Rad κ w = 0 := fun w hw ↦
    hκ0 _ (hτr.trans (pow_le_pow_left₀ hr₁0.le hw 2))
  have hball : ball (0 : ℂ) r₁ ⊆ 𝔻 := ball_subset_ball (by linarith)
  have hmaps : MapsTo (mobius z) (ball 0 s) {ζ ∈ 𝔻 | pseudoHyp z ζ < s} := by
    intro w hw
    have hw𝔻 : w ∈ 𝔻 := ball_subset_ball hs1.le hw
    refine ⟨mobius_mem_disc hz hw𝔻, ?_⟩
    rw [pseudoHyp, mobius_mobius hz hw𝔻]
    exact mem_ball_zero_iff.1 hw
  set Gt : ℂ → ℂ := fun w ↦ G (mobius z w) with hGt_def
  have hGtd : DifferentiableOn ℂ Gt (ball 0 s) :=
    hGd.comp ((differentiableOn_mobius hz).mono (ball_subset_ball hs1.le)) hmaps
  have hGt0 : Gt 0 = 0 := by simp only [hGt_def, mobius_zero, hGz]
  have hcGt : ContinuousOn (fun w ↦ (Gt w).re) (closedBall 0 r₁) :=
    (continuous_re.comp_continuousOn hGtd.continuousOn).mono (closedBall_subset_ball hr₁s)
  have hcK : Continuous (t4Rad κ) := (t4_contDiff_rad hκ).continuous
  have hcD : ContinuousOn invDensity (closedBall 0 r₁) :=
    t4_continuousOn_invDensity.mono (closedBall_subset_ball (by linarith))
  have hcφ : ContinuousOn (fun w ↦ φ (mobius z w)) (closedBall 0 r₁) :=
    hφ.continuousOn.comp ((differentiableOn_mobius hz).continuousOn.mono
      (closedBall_subset_ball (by linarith))) (fun w hw ↦ mobius_mem_disc hz
        (closedBall_subset_ball (by linarith : r₁ < 1) hw))
  have i1 : IntegrableOn (fun w ↦ t4Rad κ w * invDensity w * φ (mobius z w)) 𝔻 :=
    t4_integrableOn_disc ((hcK.continuousOn.mul hcD).mul hcφ) fun w _ h ↦ by
      rw [hK0 w h.le]; ring
  have i2 : IntegrableOn (fun w ↦ t4Rad κ w * invDensity w) 𝔻 :=
    t4_integrableOn_disc (hcK.continuousOn.mul hcD) fun w _ h ↦ by
      rw [hK0 w h.le]; ring
  have i3 : IntegrableOn (fun w ↦ t4Rad κ w * invDensity w * (Gt w).re) 𝔻 :=
    t4_integrableOn_disc ((hcK.continuousOn.mul hcD).mul hcGt) fun w _ h ↦ by
      rw [hK0 w h.le]; ring
  -- the harmonic part integrates to zero
  have hE : ∫ w in 𝔻, t4Rad κ w * invDensity w * (Gt w).re = 0 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hball
      (fun w hw ↦ by
        have := hw.2; rw [mem_ball_zero_iff, not_lt] at this; rw [hK0 w this]; ring)]
    have hρ : IntegrableOn (fun w : ℂ ↦ κ (‖w‖ ^ 2) * (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹)
        (ball 0 r₁) :=
      ((hcK.continuousOn.mul hcD).integrableOn_compact (isCompact_closedBall 0 r₁)).mono_set
        ball_subset_closedBall
    have := t4_integral_radial_mul_re (G := Gt) hr₁0 hr₁s hGtd
      (ρ := fun t ↦ κ (t ^ 2) * (Real.pi * (1 - t ^ 2) ^ 2)⁻¹) hρ
    rw [hGt0, zero_re, zero_mul] at this
    exact this
  -- decomposition
  have hdec : t4Conv φ (t4Rad κ) z - φ z =
      ∫ w in 𝔻, t4Rad κ w * invDensity w *
        (φ (mobius z w) - φ z - 2 * (Gt w).re) := by
    have e : ∀ w, t4Rad κ w * invDensity w * (φ (mobius z w) - φ z - 2 * (Gt w).re) =
        t4Rad κ w * invDensity w * φ (mobius z w) - φ z * (t4Rad κ w * invDensity w) -
          2 * (t4Rad κ w * invDensity w * (Gt w).re) := fun w ↦ by ring
    simp_rw [e]
    rw [integral_sub (f := fun w ↦ t4Rad κ w * invDensity w * φ (mobius z w) -
        φ z * (t4Rad κ w * invDensity w))
      (g := fun w ↦ 2 * (t4Rad κ w * invDensity w * (Gt w).re))
      (i1.sub (i2.const_mul (φ z))) (i3.const_mul 2),
      integral_sub (f := fun w ↦ t4Rad κ w * invDensity w * φ (mobius z w))
      (g := fun w ↦ φ z * (t4Rad κ w * invDensity w)) i1 (i2.const_mul (φ z)),
      integral_const_mul, integral_const_mul, hE, hnorm, t4_conv_eq φ (t4Rad κ) hz]
    have : ∫ w in 𝔻, t4Rad κ w * φ (mobius z w) * invDensity w =
        ∫ w in 𝔻, t4Rad κ w * invDensity w * φ (mobius z w) :=
      setIntegral_congr_fun measurableSet_ball fun w _ ↦ by ring
    rw [this]; ring
  rw [abs_sub_comm, hdec, ← Real.norm_eq_abs]
  calc ‖∫ w in 𝔻, t4Rad κ w * invDensity w * (φ (mobius z w) - φ z - 2 * (Gt w).re)‖
      ≤ ∫ w in 𝔻, t4Rad κ w * invDensity w * C := by
        refine norm_integral_le_of_norm_le (i2.mul_const C)
          (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_)
        have hKD : 0 ≤ t4Rad κ w * invDensity w :=
          mul_nonneg (hκnn _) (t4_invDensity_pos hw).le
        rw [norm_mul, Real.norm_of_nonneg hKD]
        by_cases hwr : ‖w‖ < r₁
        · refine mul_le_mul_of_nonneg_left ?_ hKD
          rw [Real.norm_eq_abs]
          have hw𝔻 : w ∈ 𝔻 := hw
          refine hGb (mobius z w) (mobius_mem_disc hz hw𝔻) ?_
          rw [pseudoHyp, mobius_mobius hz hw𝔻]
          linarith
        · rw [hK0 w (not_lt.1 hwr)]; simp
    _ = C := by rw [integral_mul_const, hnorm, one_mul]

end Bound

/-! ### Comparing averages against two probability weights on `𝔻` -/

section Weights

variable {a b g : ℂ → ℝ} {M : ℝ}

theorem t4_integrableOn_mul_weight (ha : IntegrableOn a 𝔻)
    (hg : AEStronglyMeasurable g (volume.restrict 𝔻)) (hg0 : ∀ w ∈ 𝔻, 0 ≤ g w)
    (hgM : ∀ w ∈ 𝔻, g w ≤ M) : IntegrableOn (fun w ↦ g w * a w) 𝔻 :=
  Integrable.bdd_mul (c := M) ha hg (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ by
    rw [Real.norm_of_nonneg (hg0 w hw)]; exact hgM w hw)

theorem t4_integral_mul_weight_bounds (ha : IntegrableOn a 𝔻) (ha0 : ∀ w ∈ 𝔻, 0 ≤ a w)
    (hia : ∫ w in 𝔻, a w = 1) (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hg0 : ∀ w ∈ 𝔻, 0 ≤ g w) (hgM : ∀ w ∈ 𝔻, g w ≤ M) :
    0 ≤ ∫ w in 𝔻, g w * a w ∧ ∫ w in 𝔻, g w * a w ≤ M := by
  have hga := t4_integrableOn_mul_weight ha hg hg0 hgM
  refine ⟨setIntegral_nonneg measurableSet_ball fun w hw ↦ mul_nonneg (hg0 w hw) (ha0 w hw), ?_⟩
  calc ∫ w in 𝔻, g w * a w ≤ ∫ w in 𝔻, M * a w :=
        setIntegral_mono_on hga (ha.const_mul M) measurableSet_ball fun w hw ↦
          mul_le_mul_of_nonneg_right (hgM w hw) (ha0 w hw)
    _ = M := by rw [integral_const_mul, hia, mul_one]

/-- If `0 ≤ a ≤ L b` with `∫ a = ∫ b = 1`, then averages of `0 ≤ g ≤ M` against `a` and `b`
differ by at most `M (L - 1)`. -/
theorem t4_abs_integral_weights_sub_le {L : ℝ} (ha : IntegrableOn a 𝔻) (hb : IntegrableOn b 𝔻)
    (ha0 : ∀ w ∈ 𝔻, 0 ≤ a w) (hab : ∀ w ∈ 𝔻, a w ≤ L * b w) (hia : ∫ w in 𝔻, a w = 1)
    (hib : ∫ w in 𝔻, b w = 1) (hg : AEStronglyMeasurable g (volume.restrict 𝔻))
    (hg0 : ∀ w ∈ 𝔻, 0 ≤ g w) (hgM : ∀ w ∈ 𝔻, g w ≤ M) :
    |(∫ w in 𝔻, g w * a w) - ∫ w in 𝔻, g w * b w| ≤ M * (L - 1) := by
  have hL : 1 ≤ L := by
    calc (1 : ℝ) = ∫ w in 𝔻, a w := hia.symm
      _ ≤ ∫ w in 𝔻, L * b w := setIntegral_mono_on ha (hb.const_mul L) measurableSet_ball hab
      _ = L := by rw [integral_const_mul, hib, mul_one]
  have hb0 : ∀ w ∈ 𝔻, 0 ≤ b w := fun w hw ↦
    (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < L)).1 ((ha0 w hw).trans (hab w hw))
  have hga := t4_integrableOn_mul_weight ha hg hg0 hgM
  have hgb := t4_integrableOn_mul_weight hb hg hg0 hgM
  obtain ⟨hIb0, hIbM⟩ := t4_integral_mul_weight_bounds hb hb0 hib hg hg0 hgM
  have h1 : ∫ w in 𝔻, g w * a w ≤ L * ∫ w in 𝔻, g w * b w := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hga (hgb.const_mul L) measurableSet_ball fun w hw ↦ by
      calc g w * a w ≤ g w * (L * b w) := mul_le_mul_of_nonneg_left (hab w hw) (hg0 w hw)
        _ = L * (g w * b w) := by ring
  have h4 : L * (∫ w in 𝔻, g w * b w) - ∫ w in 𝔻, g w * a w ≤ M * (L - 1) := by
    rw [← integral_const_mul, ← integral_sub (hgb.const_mul L) hga]
    calc ∫ w in 𝔻, (L * (g w * b w) - g w * a w)
        ≤ ∫ w in 𝔻, M * (L * b w - a w) :=
          setIntegral_mono_on ((hgb.const_mul L).sub hga)
            (((hb.const_mul L).sub ha).const_mul M) measurableSet_ball fun w hw ↦ by
            have hd : 0 ≤ L * b w - a w := by linarith [hab w hw]
            calc L * (g w * b w) - g w * a w = g w * (L * b w - a w) := by ring
              _ ≤ M * (L * b w - a w) := mul_le_mul_of_nonneg_right (hgM w hw) hd
      _ = M * (L - 1) := by
          rw [integral_const_mul, integral_sub (hb.const_mul L) ha, integral_const_mul, hib, hia,
            mul_one]
  rw [abs_sub_le_iff]
  constructor
  · nlinarith
  · nlinarith

end Weights

/-! ### The smooth kernel `discKernel` of M17 -/

/-- The profile `κ(t) = log(1/t) θ(t) / c̃` of `discKernel`. -/
def t4Discκ (t₁ t₂ t₃ t₄ : ℝ) (t : ℝ) : ℝ :=
  Real.log (1 / t) * bumpT t₁ t₂ t₃ t₄ t / discConst t₁ t₂ t₃ t₄

section DiscKernel

variable {t₁ t₂ t₃ t₄ : ℝ}

theorem t4_discKernel_eq : discKernel t₁ t₂ t₃ t₄ = t4Rad (t4Discκ t₁ t₂ t₃ t₄) := rfl

theorem t4_contDiff_discκ (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₃₄ : t₃ < t₄) (h₄ : t₄ < 1) :
    ContDiff ℝ 2 (t4Discκ t₁ t₂ t₃ t₄) := by
  have e : t4Discκ t₁ t₂ t₃ t₄ =
      fun t ↦ discIntegrand t₁ t₂ t₃ t₄ t * (1 - t) ^ 2 / discConst t₁ t₂ t₃ t₄ := by
    funext t
    unfold t4Discκ discIntegrand xiDensity
    by_cases ht : t = 1
    · subst ht; simp
    · have : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm ht))
      field_simp
  rw [e]
  exact (((contDiff_discIntegrand h₁ h₁₂ h₃₄ h₄).of_le (WithTop.coe_le_coe.2 le_top)).mul
    (by fun_prop)).div_const _

theorem t4_discκ_eq_zero (h₃₄ : t₃ < t₄) {t : ℝ} (ht : t₄ ≤ t) :
    t4Discκ t₁ t₂ t₃ t₄ t = 0 := by
  rw [t4Discκ, bumpT_eq_zero_of_ge h₃₄ ht, mul_zero, zero_div]

theorem t4_discκ_nonneg (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₄)
    (h₄ : t₄ < 1) (t : ℝ) : 0 ≤ t4Discκ t₁ t₂ t₃ t₄ t :=
  div_nonneg (log_mul_bumpT_nonneg h₁ h₁₂ h₃₄ h₄ t) (discConst_pos h₁ h₁₂ h₂₃ h₃₄ h₄).le

/-- `∫_𝔻 K̃ dλ = 1`. -/
theorem t4_integral_discKernel (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ < t₄)
    (h₄ : t₄ < 1) : ∫ w in 𝔻, discKernel t₁ t₂ t₃ t₄ w * invDensity w = 1 := by
  have hc := discConst_pos h₁ h₁₂ h₂₃ h₃₄ h₄
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ,
      F = fun t ↦ discIntegrand t₁ t₂ t₃ t₄ t / (discConst t₁ t₂ t₃ t₄ * Real.pi) := ⟨_, rfl⟩
  have hpt : ∀ w : ℂ, discKernel t₁ t₂ t₃ t₄ w * invDensity w = F (‖w - 0‖ ^ 2) := by
    intro w
    simp only [hF, sub_zero]
    unfold discKernel invDensity discIntegrand xiDensity
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hcont : Continuous (discIntegrand t₁ t₂ t₃ t₄) :=
    (contDiff_discIntegrand h₁ h₁₂ h₃₄ h₄).continuous
  have hcs : HasCompactSupport (discIntegrand t₁ t₂ t₃ t₄) :=
    HasCompactSupport.intro (isCompact_Icc (a := t₁) (b := t₄)) fun t ht ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · exact discIntegrand_eq_zero_of_le h₁₂ ht.le
      · exact discIntegrand_eq_zero_of_ge h₃₄ ht.le
  have hFint : IntegrableOn F (Ioi 0) := by
    rw [hF]; exact ((hcont.integrable_of_hasCompactSupport hcs).div_const _).integrableOn
  have hsupp : ∀ w ∉ 𝔻, discKernel t₁ t₂ t₃ t₄ w * invDensity w = 0 := by
    intro w hw
    rw [mem_disc_iff_norm_lt_one, not_lt] at hw
    have : t₄ ≤ ‖w‖ ^ 2 := by nlinarith
    rw [discKernel, bumpT_eq_zero_of_ge h₃₄ this]; simp
  have hI : ∫ t in Ioi (0 : ℝ), discIntegrand t₁ t₂ t₃ t₄ t = discConst t₁ t₂ t₃ t₄ := by
    rw [discConst_eq_integral, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun t ht ↦ discIntegrand_eq_zero_of_ge h₃₄ ?_
    have h1 := ht.1
    have h2 := ht.2
    rw [mem_Ioi] at h1
    rw [mem_Ioc, not_and_or, not_lt, not_le] at h2
    rcases h2 with h | h
    · exact absurd h1 (not_lt.2 h)
    · linarith
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    show (fun w ↦ discKernel t₁ t₂ t₃ t₄ w * invDensity w) = fun w ↦ F (‖w - 0‖ ^ 2) from
      funext hpt, integral_comp_normSq_sub 0 hFint, hF, integral_div, hI]
  field_simp

/-- `∫_𝔻 ξ_r dλ = 1`. -/
theorem t4_integral_xi {r : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) :
    ∫ w in 𝔻, xi r w * invDensity w = 1 := by
  have hc := xiConst_pos hr hr1
  have : (fun w ↦ xi r w * invDensity w) = fun w ↦ xiRaw r w * invDensity w / xiConst r := by
    funext w; unfold xi; ring
  rw [this, integral_div]
  exact div_self hc.ne'

/-- `c_r ≤ c̃ + 2Cη` for the inner approximation (extracted from the proof of
`disc_thin_kernel`). -/
theorem t4_xiConst_le {r η : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) (hη : 0 < η)
    (hη1 : η ≤ (r ^ 2 - 1 / 4) / 2) :
    xiConst r ≤ discConst (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2) +
      2 * ((1 / 4 : ℝ)⁻¹ / (1 - r ^ 2) ^ 2) * η := by
  have hr21 : r ^ 2 < 1 := by nlinarith
  have h₁ : (0 : ℝ) < 1 / 4 := by norm_num
  have h₁₂ : (1 / 4 : ℝ) < 1 / 4 + η := by linarith
  have h₂₃ : 1 / 4 + η ≤ r ^ 2 - η := by linarith
  have h₃₄ : r ^ 2 - η < r ^ 2 := by linarith
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = (1 / 4 : ℝ)⁻¹ / (1 - r ^ 2) ^ 2 := ⟨_, rfl⟩
  rw [← hC_def]
  obtain ⟨c, hc_def⟩ : ∃ c, c = discConst (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2) := ⟨_, rfl⟩
  rw [← hc_def]
  have hcont := continuousOn_xiDensity (a := 1 / 4) (b := r ^ 2) h₁ hr21
  have hii : ∀ u v : ℝ, 1 / 4 ≤ u → u ≤ v → v ≤ r ^ 2 →
      IntervalIntegrable xiDensity volume u v := fun u v hu huv hv ↦
    (hcont.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  rw [xiConst_eq hr hr1,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 4 + η)
      (hii _ _ le_rfl h₁₂.le (by linarith)) (hii _ _ h₁₂.le (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 1 / 4 + η) (b := r ^ 2 - η)
      (c := r ^ 2) (hii _ _ h₁₂.le h₂₃ (by linarith)) (hii _ _ (by linarith) h₃₄.le le_rfl)]
  have e1 := integral_xiDensity_le (u := 1 / 4) (v := 1 / 4 + η) h₁ hr21 le_rfl h₁₂.le
    (by linarith)
  have e3 := integral_xiDensity_le (u := r ^ 2 - η) (v := r ^ 2) h₁ hr21 (by linarith) h₃₄.le
    le_rfl
  rw [← hC_def] at e1 e3
  have e2 : ∫ t in (1 / 4 + η)..(r ^ 2 - η), xiDensity t ≤ c := by
    rw [hc_def, discConst_eq_integral_Icc h₁ h₁₂ h₃₄ hr21]
    have hq := (contDiff_discIntegrand (t₂ := 1 / 4 + η) (t₃ := r ^ 2 - η) h₁ h₁₂ h₃₄
      hr21).continuous
    calc ∫ t in (1 / 4 + η)..(r ^ 2 - η), xiDensity t
        = ∫ t in (1 / 4 + η)..(r ^ 2 - η),
            discIntegrand (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2) t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le h₂₃] at ht
          rw [discIntegrand, bumpT_eq_one h₁₂ h₃₄ ht.1 ht.2, mul_one]
      _ ≤ ∫ t in (1 / 4)..(r ^ 2),
            discIntegrand (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2) t :=
          intervalIntegral.integral_mono_interval h₁₂.le h₂₃ h₃₄.le
            (ae_of_all _ (discIntegrand_nonneg h₁ h₁₂ h₃₄ hr21)) (hq.intervalIntegrable _ _)
  linarith

/-- The smooth kernel can be chosen with `c_r / c̃ ≤ 1 + ε`. -/
theorem t4_exists_eta {r ε : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ (r ^ 2 - 1 / 4) / 2 ∧
      xiConst r / discConst (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2) ≤ 1 + ε := by
  have hr2 : (1 / 4 : ℝ) < r ^ 2 := by nlinarith
  have hr21 : r ^ 2 < 1 := by nlinarith
  have hcr := xiConst_pos hr hr1
  set C := (1 / 4 : ℝ)⁻¹ / (1 - r ^ 2) ^ 2 with hC_def
  set η := min ((r ^ 2 - 1 / 4) / 2) (min (xiConst r / (4 * C)) (ε * xiConst r / (4 * C)))
   
  have hη : 0 < η := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ (r ^ 2 - 1 / 4) / 2 := min_le_left _ _
  have hη2 : η ≤ xiConst r / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ ε * xiConst r / (4 * C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, hη1, ?_⟩
  have hkey := t4_xiConst_le hr hr1 hη hη1
  rw [← hC_def] at hkey
  set c := discConst (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2)
  have h2 : 2 * C * η ≤ xiConst r / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).1 hη2; nlinarith
  have h3 : 2 * C * η ≤ ε * xiConst r / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).1 hη3; nlinarith
  have hcpos : 0 < c := by linarith
  rw [div_le_iff₀ hcpos]
  nlinarith

end DiscKernel

/-! ### The smoothed weight `φ' = φ ∗ K̃` -/

theorem t4_continuousOn_invLap {φ : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ 𝔻) :
    ContinuousOn (invLap φ) 𝔻 := by
  have := continuousOn_lap isOpen_ball hφ
  exact ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).pow 2).mul this

/-- **Main construction for Theorem 4.** Given a good weight `φ` and `r ∈ (1/2, 1)`, `δ > 0`,
there is a good weight `φ'` with `|φ − φ'| ≤ C` on `𝔻` and `|Δ̃φ' − (Δ̃φ) ∗ ξ_r| ≤ δ/2`.
Namely `φ' = φ ∗ K̃` with `K̃` the smooth kernel of M17 close to `ξ_r`. -/
theorem t4_smoothed_weight {φ : ℂ → ℝ} (hφ : GoodDiskWeight φ) {r : ℝ} (hr : 1 / 2 < r)
    (hr1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ' : ℂ → ℝ, GoodDiskWeight φ' ∧ (∃ C, ∀ z ∈ 𝔻, |φ z - φ' z| ≤ C) ∧
      ∀ z ∈ 𝔻, |invLap φ' z - t4Conv (invLap φ) (xi r) z| ≤ δ / 2 := by
  obtain ⟨M, hM⟩ := hφ.invLap_bdd
  have hL0 : ∀ z ∈ 𝔻, 0 ≤ invLap φ z := fun z hz ↦
    mul_nonneg (by positivity) (hφ.lap_nonneg z hz)
  have h0D : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hM0 : 0 ≤ M := (hL0 0 h0D).trans (hM 0 h0D)
  have hMabs : ∀ z ∈ 𝔻, |invLap φ z| ≤ M := fun z hz ↦ by
    rw [abs_of_nonneg (hL0 z hz)]; exact hM z hz
  have hr21 : r ^ 2 < 1 := by nlinarith
  obtain ⟨η, hη, hη1, hηL⟩ := t4_exists_eta hr hr1 (ε := δ / (2 * (M + 1))) (by positivity)
  have h₁ : (0 : ℝ) < 1 / 4 := by norm_num
  have h₁₂ : (1 / 4 : ℝ) < 1 / 4 + η := by linarith
  have h₂₃ : 1 / 4 + η ≤ r ^ 2 - η := by linarith
  have h₃₄ : r ^ 2 - η < r ^ 2 := by linarith
  obtain ⟨κ, hκ_def⟩ : ∃ κ, κ = t4Discκ (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2) := ⟨_, rfl⟩
  have hκ : ContDiff ℝ 2 κ := hκ_def ▸ t4_contDiff_discκ h₁ h₁₂ h₃₄ hr21
  have hκ0 : ∀ t, r ^ 2 ≤ t → κ t = 0 := fun t ht ↦ hκ_def ▸ t4_discκ_eq_zero h₃₄ ht
  have hκnn : ∀ t, 0 ≤ κ t := fun t ↦ hκ_def ▸ t4_discκ_nonneg h₁ h₁₂ h₂₃ h₃₄ hr21 t
  have hKeq : t4Rad κ = discKernel (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2) := by
    rw [hκ_def]; rfl
  have hnorm : ∫ w in 𝔻, t4Rad κ w * invDensity w = 1 := by
    rw [hKeq]; exact t4_integral_discKernel h₁ h₁₂ h₂₃ h₃₄ hr21
  obtain ⟨hreg, hcomm⟩ := t4_conv_regular hκ (sq_nonneg r) hr21 hκ0 hφ.contDiffOn
  obtain ⟨C, hC⟩ := t4_abs_sub_conv_le hκ (sq_nonneg r) hr21 hκ0 hκnn hnorm hφ.contDiffOn hMabs
  -- the two weights
  have hc := discConst_pos h₁ h₁₂ h₂₃ h₃₄ hr21
  obtain ⟨c, hc_def⟩ : ∃ c, c = discConst (1 / 4) (1 / 4 + η) (r ^ 2 - η) (r ^ 2) := ⟨_, rfl⟩
  rw [← hc_def] at hc hηL
  have ha : IntegrableOn (fun w ↦ t4Rad κ w * invDensity w) 𝔻 :=
    Integrable.of_integral_ne_zero (by rw [hnorm]; exact one_ne_zero)
  have hxi := t4_integral_xi hr hr1
  have hb : IntegrableOn (fun w ↦ xi r w * invDensity w) 𝔻 :=
    Integrable.of_integral_ne_zero (by rw [hxi]; exact one_ne_zero)
  have ha0 : ∀ w ∈ 𝔻, 0 ≤ t4Rad κ w * invDensity w := fun w hw ↦
    mul_nonneg (hκnn _) (t4_invDensity_pos hw).le
  have hab : ∀ w ∈ 𝔻, t4Rad κ w * invDensity w ≤ (xiConst r / c) * (xi r w * invDensity w) := by
    intro w hw
    have hK := discKernel_le_xiRaw_div (t₁ := 1 / 4) (t₂ := 1 / 4 + η) (t₃ := r ^ 2 - η)
      (t₄ := r ^ 2) (by linarith) h₁₂ h₃₄ le_rfl le_rfl hr1.le (hc_def ▸ hc) w
    rw [← hKeq, ← hc_def] at hK
    have hcr := xiConst_pos hr hr1
    calc t4Rad κ w * invDensity w ≤ xiRaw r w / c * invDensity w :=
          mul_le_mul_of_nonneg_right hK (t4_invDensity_pos hw).le
      _ = xiConst r / c * (xi r w * invDensity w) := by unfold xi; field_simp
  have hcont : ContinuousOn (invLap φ) 𝔻 := t4_continuousOn_invLap hφ.contDiffOn
  have hgen : ∀ z ∈ 𝔻,
      AEStronglyMeasurable (fun w ↦ invLap φ (mobius z w)) (volume.restrict 𝔻) ∧
        (∀ w ∈ 𝔻, 0 ≤ invLap φ (mobius z w)) ∧ (∀ w ∈ 𝔻, invLap φ (mobius z w) ≤ M) := by
    intro z hz
    exact ⟨(hcont.comp (differentiableOn_mobius hz).continuousOn
      (fun w hw ↦ mobius_mem_disc hz hw)).aestronglyMeasurable measurableSet_ball,
      fun w hw ↦ hL0 _ (mobius_mem_disc hz hw), fun w hw ↦ hM _ (mobius_mem_disc hz hw)⟩
  have hrepr : ∀ (K : ℂ → ℝ) (z : ℂ), z ∈ 𝔻 →
      t4Conv (invLap φ) K z = ∫ w in 𝔻, invLap φ (mobius z w) * (K w * invDensity w) := by
    intro K z hz
    rw [t4_conv_eq _ _ hz]
    exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ by ring
  have hclose : ∀ z ∈ 𝔻,
      |invLap (t4Conv φ (t4Rad κ)) z - t4Conv (invLap φ) (xi r) z| ≤ δ / 2 := by
    intro z hz
    obtain ⟨hg, hg0, hgM⟩ := hgen z hz
    rw [hcomm z hz, hrepr _ z hz, hrepr _ z hz]
    calc _ ≤ M * (xiConst r / c - 1) :=
          t4_abs_integral_weights_sub_le ha hb ha0 hab hnorm hxi hg hg0 hgM
      _ ≤ M * (δ / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (by linarith) hM0
      _ = δ / 2 * (M / (M + 1)) := by field_simp
      _ ≤ δ / 2 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨t4Conv φ (t4Rad κ), ⟨hreg, fun z hz ↦ ?_, ⟨M, fun z hz ↦ ?_⟩⟩, ⟨C, hC⟩, hclose⟩
  · obtain ⟨hg, hg0, hgM⟩ := hgen z hz
    have h0 : 0 ≤ invLap (t4Conv φ (t4Rad κ)) z := by
      rw [hcomm z hz, hrepr _ z hz]
      exact (t4_integral_mul_weight_bounds ha ha0 hnorm hg hg0 hgM).1
    have hpos := one_sub_normSq_pos hz
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h0
  · obtain ⟨hg, hg0, hgM⟩ := hgen z hz
    rw [hcomm z hz, hrepr _ z hz]
    exact (t4_integral_mul_weight_bounds ha ha0 hnorm hg hg0 hgM).2

end BOC
