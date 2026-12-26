/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter2.Complements.GaussBasic
import TesiOrtegaCerda.Chapter3.OhsawaRegularization
import TesiOrtegaCerda.Foundations.Dilation

/-!
# Subharmonic functions in the plane

Blueprint `M50_GeneralData.md`, A2 and A3: local integrability, and comparison with the
mollifications, from the results for the unit disc by dilation.
-/

open MeasureTheory Metric Set Filter Topology Complex
open AnalysisToolkit (mollifierKernel mollifierKernel_nonneg contDiff_mollifierKernel)
open AnalysisToolkit (integral_mollifierKernel_sub mollifierKernel_eq_zero)
open AnalysisToolkit (hasCompactSupport_mollifierKernel)
open scoped ENNReal NNReal

noncomputable section

namespace Tesi.Chapter3

section Subharmonic

variable {ψ : ℂ → EReal}

private lemma subharmonic_scale (hψ : Chapter2.IsSubharmonicOn univ ψ) {T : ℝ} (hT : 0 < T) :
    Chapter2.IsSubharmonicOn (ball 0 1) fun z ↦ ψ (T * z) where
  upperSemicontinuousOn := by
    have h := upperSemicontinuousOn_univ_iff.1 hψ.upperSemicontinuousOn
    exact (h.comp (continuous_const.mul continuous_id)).upperSemicontinuousOn _
  lt_top z _ := hψ.lt_top _ (mem_univ _)
  submean z r hr _ M hM := by
    have hc : ∀ t, (T : ℂ) * circleMap z r t = circleMap (T * z) (T * r) t := fun t ↦ by
      simp only [circleMap, Complex.ofReal_mul]; ring
    simp_rw [hc]
    refine hψ.submean (T * z) (T * r) (by positivity) (subset_univ _) M fun w hw ↦ ?_
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
    have h := hM ((T : ℂ)⁻¹ * w) (by
      rw [mem_sphere, dist_eq_norm] at hw ⊢
      have e : (T : ℂ)⁻¹ * w - z = (T : ℂ)⁻¹ * (w - T * z) := by field_simp
      rw [e, norm_mul, hw, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le,
        ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul])
    rwa [← mul_assoc, mul_inv_cancel₀ hTc, one_mul] at h

private lemma scale_mem {T : ℝ} (hT : 0 < T) {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ T * a) :
    ((T⁻¹ : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) a ∧ (T : ℂ) * (((T⁻¹ : ℝ) : ℂ) * z) = z := by
  constructor
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hT]
    exact hz
  · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hT.ne', Complex.ofReal_one, one_mul]

/-- A subharmonic function is bounded above on discs. -/
lemma exists_le_closedBall (hψ : Chapter2.IsSubharmonicOn univ ψ) (R : ℝ) :
    ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ψ z ≤ M := by
  have hT : 0 < 2 * (|R| + 1) := by positivity
  obtain ⟨M, -, hM⟩ := Chapter2.Gauss.exists_bound (subharmonic_scale hψ hT)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨M, fun z hz ↦ ?_⟩
  have h := scale_mem hT (z := z) (a := 1 / 2) (by
    have := mem_closedBall_zero_iff.1 hz
    linarith [le_abs_self R])
  have := hM _ h.1
  rwa [h.2] at this

private lemma exists_ne_bot_scale (hne : ∃ z, ψ z ≠ ⊥) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ ≤ T → ∃ z ∈ ball (0 : ℂ) 1, ψ (T * z) ≠ ⊥ := by
  obtain ⟨z, hz⟩ := hne
  refine ⟨2 * (‖z‖ + 1), by positivity, fun T hT ↦ ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h := scale_mem hT0 (z := z) (a := 1 / 2) (by linarith)
  exact ⟨_, closedBall_subset_ball (by norm_num) h.1, by rwa [h.2]⟩

/-- A subharmonic function `≢ -∞` is finite almost everywhere. -/
lemma ae_ne_bot (hψ : Chapter2.IsSubharmonicOn univ ψ) (hne : ∃ z, ψ z ≠ ⊥) :
    ∀ᵐ z, ψ z ≠ ⊥ := by
  obtain ⟨T₀, hT₀, h⟩ := exists_ne_bot_scale hne
  have key : ∀ n : ℕ, ∀ᵐ z, z ∈ ball (0 : ℂ) (T₀ + n) → ψ z ≠ ⊥ := by
    intro n
    have hT : 0 < T₀ + n := by positivity
    have h1 := (ae_restrict_iff' measurableSet_ball).1
      (Chapter2.Gauss.ae_ne_bot (subharmonic_scale hψ hT) (h _ (by simp)))
    have hq : QuasiMeasurePreserving (fun z : ℂ ↦ (((T₀ + n)⁻¹ : ℝ) : ℂ) * z) :=
      quasiMeasurePreserving_scale (inv_pos.2 hT)
    filter_upwards [hq.ae h1] with z hz hzb
    have h2 := scale_mem hT (z := z) (a := ‖z‖ / (T₀ + n)) (by
      rw [mul_div_cancel₀ _ hT.ne'])
    have h3 := hz (closedBall_subset_ball (by
      rw [div_lt_one hT]; exact mem_ball_zero_iff.1 hzb) h2.1)
    rwa [h2.2] at h3
  filter_upwards [ae_all_iff.2 key] with z hz
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact hz n (mem_ball_zero_iff.2 (by linarith))

/-- A subharmonic function `≢ -∞` is locally integrable. -/
lemma locallyIntegrable_toReal (hψ : Chapter2.IsSubharmonicOn univ ψ)
    (hne : ∃ z, ψ z ≠ ⊥) : LocallyIntegrable fun z ↦ (ψ z).toReal := by
  obtain ⟨T₀, hT₀, h⟩ := exists_ne_bot_scale hne
  intro x
  set T := T₀ + 2 * (‖x‖ + 1)
  have hT : 0 < T := by positivity
  have h1 := Chapter2.Gauss.locallyIntegrableOn_toReal (subharmonic_scale hψ hT)
    (h T (by simp only [T]; linarith [norm_nonneg x]))
  have h2 : IntegrableOn (fun z ↦ (ψ (T * z)).toReal) (closedBall 0 (1 / 2)) :=
    h1.integrableOn_compact_subset (closedBall_subset_ball (by norm_num))
      (isCompact_closedBall _ _)
  refine ⟨closedBall 0 (T / 2), closedBall_mem_nhds_of_mem ?_, ?_⟩
  · rw [mem_ball_zero_iff]; simp only [T]; linarith
  rw [← integrable_indicator_iff measurableSet_closedBall] at h2 ⊢
  rw [← integrable_comp_smul_iff volume _ hT.ne']
  refine h2.congr (ae_of_all _ fun z ↦ ?_)
  have e : (z ∈ closedBall (0 : ℂ) (1 / 2)) ↔ (T • z ∈ closedBall (0 : ℂ) (T / 2)) := by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hT.le]
    constructor <;> intro h <;> nlinarith
  by_cases hz : z ∈ closedBall (0 : ℂ) (1 / 2)
  · have h' := e.1 hz
    simp only [Complex.real_smul] at h' ⊢
    simp only [indicator_of_mem hz, indicator_of_mem h']
  · have h' : (T : ℂ) * z ∉ closedBall (0 : ℂ) (T / 2) := fun h ↦ hz (e.2 (by simpa using h))
    simp only [Complex.real_smul, indicator_of_notMem hz, indicator_of_notMem h']

private lemma kernel_eq_norm (s : ℝ) (z : ℂ) :
    mollifierKernel s z = mollifierKernel s ((‖z‖ : ℝ) : ℂ) := by
  simp only [mollifierKernel, AnalysisToolkit.averagingKernel, AnalysisToolkit.radialKernel,
    Complex.norm_real, norm_norm]

private lemma integrable_kernel {s : ℝ} (hs : 0 < s) (z : ℂ) :
    Integrable fun w ↦ mollifierKernel s (w - z) :=
  ((contDiff_mollifierKernel s).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierKernel hs)).comp_sub_right z

private lemma lintegral_kernel {s : ℝ} (hs : 0 < s) (z : ℂ) :
    ∫⁻ w, ENNReal.ofReal (mollifierKernel s (w - z)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kernel hs z)
    (ae_of_all _ fun w ↦ mollifierKernel_nonneg hs _), integral_mollifierKernel_sub hs,
    ENNReal.ofReal_one]

private lemma lintegral_kernel_eq {s : ℝ} (hs : 0 < s) (z : ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ w, ENNReal.ofReal (mollifierKernel s (w - z)) * g w =
      ∫⁻ w in ball z s, ENNReal.ofReal (mollifierKernel s ((‖w - z‖ : ℝ) : ℂ)) * g w := by
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ ball z s
  · rw [indicator_of_mem hw, ← kernel_eq_norm]
  · rw [indicator_of_notMem hw, mollifierKernel_eq_zero hs, ENNReal.ofReal_zero, zero_mul]
    rwa [mem_ball, dist_eq_norm, not_lt] at hw

/-- The sub-mean value inequality for the mollifying kernel. -/
private lemma lintegral_kernel_mul_le (hψ : Chapter2.IsSubharmonicOn univ ψ) {s : ℝ} (hs : 0 < s)
    {z : ℂ} {M : ℝ} (hM : ∀ w ∈ closedBall z s, ψ w ≤ M) :
    ∫⁻ w, ENNReal.ofReal (mollifierKernel s (w - z)) * ((M : EReal) - ψ w).toENNReal ≤
      ((M : EReal) - ψ z).toENNReal := by
  have hψm : Measurable ψ :=
    (upperSemicontinuousOn_univ_iff.1 hψ.upperSemicontinuousOn).measurable
  have hD : Measurable fun w ↦ ((M : EReal) - ψ w).toENNReal := by fun_prop
  have hk : Measurable fun r : ℝ ↦ ENNReal.ofReal (mollifierKernel s ((r : ℝ) : ℂ)) :=
    ((contDiff_mollifierKernel s).continuous.comp
      Complex.continuous_ofReal).measurable.ennreal_ofReal
  have hkz : Measurable fun w : ℂ ↦
      ENNReal.ofReal (mollifierKernel s ((‖w - z‖ : ℝ) : ℂ)) :=
    hk.comp (measurable_id.sub_const z).norm
  have hkD : Measurable fun w ↦ ENNReal.ofReal (mollifierKernel s ((‖w - z‖ : ℝ) : ℂ)) *
      ((M : EReal) - ψ w).toENNReal := hkz.mul hD
  have hmass := lintegral_kernel_eq hs z fun _ ↦ 1
  simp only [mul_one, lintegral_kernel hs z] at hmass
  rw [lintegral_kernel_eq hs]
  refine le_of_le_of_eq ?_ (one_mul _)
  rw [hmass, AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap z s hkD,
    AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap z s hkz,
    ← lintegral_mul_const'' _ (Measurable.aemeasurable ?_)]
  swap
  · refine ENNReal.measurable_ofReal.mul (Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal
        (mollifierKernel s ((‖circleMap z p.1 p.2 - z‖ : ℝ) : ℂ))) (hk.comp ?_))
    unfold circleMap
    fun_prop
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  have hk' : ∀ x, ENNReal.ofReal (mollifierKernel s ((‖circleMap z t x - z‖ : ℝ) : ℂ)) =
      ENNReal.ofReal (mollifierKernel s ((t : ℝ) : ℂ)) := fun x ↦ by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos ht.1]
  simp_rw [hk']
  have h : AEMeasurable (fun x ↦ ((M : EReal) - ψ (circleMap z t x)).toENNReal)
      (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    (hD.comp (by unfold circleMap; fun_prop)).aemeasurable
  rw [lintegral_const_mul'' _ h, setLIntegral_const, Real.volume_Ioc, sub_zero,
    mul_assoc (ENNReal.ofReal t), mul_assoc (ENNReal.ofReal (mollifierKernel s _))]
  gcongr
  exact hψ.submean z t ht.1 (subset_univ _) M fun w hw ↦
    hM w (sphere_subset_closedBall.trans (closedBall_subset_closedBall ht.2.le) hw)

private lemma toENNReal_sub {x : EReal} (hx : x ≠ ⊥) (hx' : x ≠ ⊤) (M : ℝ) :
    ((M : EReal) - x).toENNReal = ENNReal.ofReal (M - x.toReal) := by
  lift x to ℝ using ⟨hx', hx⟩
  rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
    EReal.toReal_coe]

/-- The product of the mollifying kernel and a subharmonic function is integrable. -/
lemma integrable_kernel_mul (hψ : Chapter2.IsSubharmonicOn univ ψ) (hne : ∃ z, ψ z ≠ ⊥) {s : ℝ}
    (hs : 0 < s) (z : ℂ) : Integrable fun w ↦ mollifierKernel s (w - z) * (ψ w).toReal := by
  have hc : Continuous fun w ↦ mollifierKernel s (w - z) :=
    (contDiff_mollifierKernel s).continuous.comp (continuous_id.sub continuous_const)
  have hcs : HasCompactSupport fun w ↦ mollifierKernel s (w - z) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z s) fun w hw ↦ ?_
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact hw (mollifierKernel_eq_zero hs (not_le.1 h).le)
  have h := (locallyIntegrable_toReal hψ hne).integrable_smul_left_of_hasCompactSupport hc hcs
  simpa only [smul_eq_mul] using h

/-- A subharmonic function is below its mollifications. -/
lemma le_moll (hψ : Chapter2.IsSubharmonicOn univ ψ) (hne : ∃ z, ψ z ≠ ⊥) {s : ℝ}
    (hs : 0 < s) {z : ℂ} (hz : ψ z ≠ ⊥) :
    (ψ z).toReal ≤ moll (fun w ↦ (ψ w).toReal) s z := by
  obtain ⟨M, hM⟩ := exists_le_closedBall hψ (‖z‖ + s)
  have hM' : ∀ w ∈ closedBall z s, ψ w ≤ M := fun w hw ↦ hM w
    (closedBall_subset_closedBall' (by rw [dist_zero_right, add_comm]) hw)
  have htop : ∀ w, ψ w ≠ ⊤ := fun w ↦ (hψ.lt_top w (mem_univ w)).ne
  have hle : ∀ w ∈ closedBall z s, ψ w ≠ ⊥ → 0 ≤ M - (ψ w).toReal := fun w hw hw' ↦
    sub_nonneg.2 ((EReal.toReal_le_toReal (hM' w hw) hw' (EReal.coe_ne_top M)).trans_eq
      (EReal.toReal_coe M))
  have hki := integrable_kernel hs z
  have hkψ := integrable_kernel_mul hψ hne hs z
  have hi : Integrable fun w ↦ mollifierKernel s (w - z) * (M - (ψ w).toReal) := by
    refine ((hki.mul_const M).sub hkψ).congr (ae_of_all _ fun w ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have h := lintegral_kernel_mul_le hψ hs hM'
  have e : ∫⁻ w, ENNReal.ofReal (mollifierKernel s (w - z)) * ((M : EReal) - ψ w).toENNReal =
      ENNReal.ofReal (∫ w, mollifierKernel s (w - z) * (M - (ψ w).toReal)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi]
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_ne_bot hψ hne] with w hw
      rw [toENNReal_sub hw (htop w), ENNReal.ofReal_mul (mollifierKernel_nonneg hs _)]
    · filter_upwards [ae_ne_bot hψ hne] with w hw
      by_cases hwb : w ∈ closedBall z s
      · exact mul_nonneg (mollifierKernel_nonneg hs _) (hle w hwb hw)
      · rw [mem_closedBall, dist_eq_norm, not_le] at hwb
        simp [mollifierKernel_eq_zero hs hwb.le]
  rw [e, toENNReal_sub hz (htop z),
    ENNReal.ofReal_le_ofReal_iff (hle z (mem_closedBall_self hs.le) hz)] at h
  have e2 : ∫ w, mollifierKernel s (w - z) * (M - (ψ w).toReal) =
      M - moll (fun w ↦ (ψ w).toReal) s z := by
    rw [moll_eq_integral_kernel_mul]
    simp_rw [mul_sub]
    rw [integral_sub (hki.mul_const M) hkψ, integral_mul_const,
      integral_mollifierKernel_sub hs, one_mul]
  rw [e2] at h
  linarith

/-- The mollifications are smooth. -/
lemma contDiff_moll_of_locallyIntegrable {f : ℂ → ℝ} (hf : LocallyIntegrable f) {s : ℝ}
    (hs : 0 < s) : ContDiff ℝ (⊤ : ℕ∞) (moll f s) := by
  rw [moll_eq_convolution]
  exact (hasCompactSupport_mollifierKernel hs).contDiff_convolution_right _ hf
    (contDiff_mollifierKernel s)

/-- `Δ(f * k_s) ≥ δ` if `Δf ≥ δ` in the sense of distributions. -/
lemma le_lap_moll_of_locallyIntegrable {f : ℂ → ℝ} (hf : LocallyIntegrable f) {δ : ℝ}
    (h : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → (∀ z, 0 ≤ χ z) →
      δ * ∫ z, χ z ≤ ∫ z, f z * BOC.lap χ z) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    δ ≤ BOC.lap (moll f s) z := by
  have key := h (fun w ↦ mollifierKernel s (z - w))
    ((contDiff_mollifierKernel s).comp (contDiff_const.sub contDiff_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z s)
      ((subset_tsupport _).trans (tsupport_mollifierKernel_sub_subset hs z)))
    (fun w ↦ mollifierKernel_nonneg hs _)
  have h1 : ∫ w, mollifierKernel s (z - w) = 1 := by
    rw [integral_sub_left_eq_self (mollifierKernel s)]
    simpa using integral_mollifierKernel_sub hs 0
  rw [h1, mul_one] at key
  refine key.trans_eq ?_
  have h2 : Laplacian.laplacian (moll f s) z =
      ∫ w, f w * Laplacian.laplacian (mollifierKernel s) (z - w) := by
    rw [moll_eq_convolution, (hasCompactSupport_mollifierKernel hs).laplacian_convolution_right _
      hf ((contDiff_mollifierKernel s).of_le (WithTop.coe_le_coe.2 le_top))]
    rfl
  rw [BOC.lap, h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [BOC.lap, laplacian_mollifierKernel_sub]
  ring

end Subharmonic

end Tesi.Chapter3
