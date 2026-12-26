/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.OneKernel

/-!
# Andersson's formula for currents: the kernels `b`, `s`, `t`, `m` are admissible

Blueprint `M50_GeneralData.md`, step C1.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Tesi.Andersson

open ZB

variable {a b : ℂ → ℂ → ℂ} {p : ℕ} {r : ℝ}

/-! ### Closure properties -/

lemma L1Cont.congr (h : L1Cont r a)
    (e : ∀ ζ ∈ disc, a ζ =ᵐ[volume.restrict (closedBall (0 : ℂ) r)] b ζ) : L1Cont r b := by
  intro ζ₀ hζ₀
  refine (h ζ₀ hζ₀).congr' ?_
  filter_upwards [isOpen_ball.mem_nhds hζ₀] with ζ hζ
  refine lintegral_congr_ae ?_
  filter_upwards [e ζ hζ, e ζ₀ hζ₀] with z h1 h2
  rw [h1, h2]

lemma L1Cont.add (ha : L1Cont r a) (hb : L1Cont r b) (ham : Measurable (Function.uncurry a)) :
    L1Cont r fun ζ z ↦ a ζ z + b ζ z := by
  intro ζ₀ hζ₀
  have h := (ha ζ₀ hζ₀).add (hb ζ₀ hζ₀)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun ζ ↦ ?_
  have hm : Measurable fun z ↦ ‖a ζ z - a ζ₀ z‖ₑ :=
    ((ham.comp measurable_prodMk_left).sub (ham.comp measurable_prodMk_left)).eNorm
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun z ↦ ?_
  rw [add_sub_add_comm]
  exact eNorm_add_le _ _

lemma L1Cont.const_mul (ha : L1Cont r a) (c : ℂ) : L1Cont r fun ζ z ↦ c * a ζ z := by
  intro ζ₀ hζ₀
  have h := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) (ha ζ₀ hζ₀) (Or.inr eNorm_ne_top)
  rw [mul_zero] at h
  refine h.congr fun ζ ↦ ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  simp only [← mul_sub, eNorm_mul]

lemma L1Cont.conj (ha : L1Cont r a) : L1Cont r fun ζ z ↦ conj (a ζ z) := by
  intro ζ₀ hζ₀
  refine (ha ζ₀ hζ₀).congr fun ζ ↦ lintegral_congr fun z ↦ ?_
  rw [← map_sub, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]

lemma NiceKer.const_mul (h : NiceKer a p) (c : ℂ) : NiceKer (fun ζ z ↦ c * a ζ z) p where
  meas := measurable_const.mul h.meas
  bound r hr0 hr := by
    obtain ⟨C, hC⟩ := h.bound r hr0 hr
    refine ⟨‖c‖₊ * C, fun ζ hζ ↦ ?_⟩
    simp only [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hC ζ hζ) _
  cont r hr0 hr := (h.cont r hr0 hr).const_mul c

lemma NiceKer.conj (h : NiceKer a p) : NiceKer (fun ζ z ↦ conj (a ζ z)) p where
  meas := Complex.continuous_conj.measurable.comp h.meas
  bound r hr0 hr := by
    obtain ⟨C, hC⟩ := h.bound r hr0 hr
    refine ⟨C, fun ζ hζ ↦ le_of_eq_of_le (lintegral_congr fun z ↦ ?_) (hC ζ hζ)⟩
    rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
  cont r hr0 hr := (h.cont r hr0 hr).conj

/-! ### The kernels -/

lemma locallyIntegrable_inv_complex : LocallyIntegrable fun w : ℂ ↦ w⁻¹ := by
  have h := (Complex.locallyIntegrable_sub_inv 0).neg
  refine h.congr (ae_of_all _ fun w ↦ ?_)
  simp [inv_neg]

lemma integrableOn_one_closedBall : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) (closedBall 0 2) :=
  integrableOn_const measure_closedBall_lt_top.ne

lemma continuousOn_one_sub_conj_mul (s : Set (ℂ × ℂ)) :
    ContinuousOn (fun q : ℂ × ℂ ↦ 1 - conj q.1 * q.2) s :=
  (continuous_const.sub
    ((Complex.continuous_conj.comp continuous_fst).mul continuous_snd)).continuousOn

lemma niceKer_one : NiceKer (fun _ _ ↦ 1) 0 where
  meas := measurable_const
  bound r _ hr := by
    refine bound_of_le hr zero_le_one integrableOn_one_closedBall fun ζ _ ↦ ae_of_all _ fun _ ↦ ?_
    simp
  cont _ _ _ := l1Cont_of_continuousOn continuousOn_const measurable_const

lemma niceKer_bKer : NiceKer bKer 0 where
  meas := by unfold bKer Function.uncurry; fun_prop
  bound r _ hr := by
    have : 0 < 1 - r := by linarith
    refine bound_of_le hr (C := 1 / (Real.pi * (1 - r) ^ 2)) (by positivity)
      integrableOn_one_closedBall fun ζ hζ ↦ ?_
    refine (ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ ?_
    have h := le_norm_one_sub hζ hz
    rw [bKer, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, pow_zero, mul_one, mul_one]
    gcongr
  cont r _ hr := by
    refine l1Cont_of_continuousOn ?_ (by unfold bKer Function.uncurry; fun_prop)
    refine continuousOn_const.div (continuousOn_const.mul
      ((continuousOn_one_sub_conj_mul _).pow 2)) fun q hq ↦ ?_
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
      (pow_ne_zero _ (one_sub_ne_zero' hr hq.1 hq.2))

lemma continuous_rho_fst : Continuous fun q : ℂ × ℂ ↦ (rho q.1 : ℂ) :=
  continuous_ofReal_rho.comp continuous_fst

lemma niceKer_tKer : NiceKer tKer 1 where
  meas := by unfold tKer rho Function.uncurry; fun_prop
  bound r hr0 hr := by
    have : 0 < 1 - r := by linarith
    refine bound_of_le hr (C := r * (1 / (1 - r) + 1 / (1 - r) ^ 2) / Real.pi) (by positivity)
      integrableOn_one_closedBall fun ζ hζ ↦ ?_
    refine (ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ ?_
    have h := le_norm_one_sub hζ hz
    have hρ := (rho_pos hζ).le
    have hz' := mem_closedBall_zero_iff.1 hz
    have h1 : ‖1 / (1 - conj ζ * z) + 1 / (1 - conj ζ * z) ^ 2‖
        ≤ 1 / (1 - r) + 1 / (1 - r) ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_one]; gcongr
      · rw [norm_div, norm_one, norm_pow]; gcongr
    rw [tKer, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hρ, Real.norm_of_nonneg Real.pi_pos.le, pow_one, mul_one]
    calc rho ζ * ‖z‖ * ‖1 / (1 - conj ζ * z) + 1 / (1 - conj ζ * z) ^ 2‖ / Real.pi
        ≤ rho ζ * r * (1 / (1 - r) + 1 / (1 - r) ^ 2) / Real.pi := by gcongr
      _ = _ := by ring
  cont r _ hr := by
    refine l1Cont_of_continuousOn ?_ (by unfold tKer rho Function.uncurry; fun_prop)
    have h1 := continuousOn_one_sub_conj_mul (disc ×ˢ closedBall (0 : ℂ) r)
    refine ((continuous_rho_fst.continuousOn.mul continuous_snd.continuousOn).mul
      ((continuousOn_const.div h1 fun q hq ↦ one_sub_ne_zero' hr hq.1 hq.2).add
      (continuousOn_const.div (h1.pow 2) fun q hq ↦
        pow_ne_zero _ (one_sub_ne_zero' hr hq.1 hq.2)))).div_const _

lemma niceKer_sKer : NiceKer sKer 1 where
  meas := by unfold sKer rho Function.uncurry; fun_prop
  bound r _ hr := by
    have : 0 < 1 - r := by linarith
    refine bound_of_le hr (C := 1 / (Real.pi * (1 - r))) (by positivity)
      (M := fun w ↦ ‖w⁻¹‖) ?_ fun ζ hζ ↦ ?_
    · exact (locallyIntegrable_inv_complex.integrableOn_isCompact (isCompact_closedBall 0 2)).norm
    refine (ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦ ?_
    have h := le_norm_one_sub hζ hz
    have hρ := (rho_pos hζ).le
    rw [sKer, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hρ, Real.norm_of_nonneg Real.pi_pos.le, pow_one, norm_inv]
    calc rho ζ / (Real.pi * (‖1 - conj ζ * z‖ * ‖z - ζ‖))
        = rho ζ / (Real.pi * ‖1 - conj ζ * z‖) * ‖z - ζ‖⁻¹ := by
          rw [← mul_assoc, ← div_div, ← div_eq_mul_inv]
      _ ≤ rho ζ / (Real.pi * (1 - r)) * ‖z - ζ‖⁻¹ := by gcongr
      _ = _ := by ring
  cont r _ hr := by
    have h := locallyIntegrable_inv_complex
    have hc : ContinuousOn
        (Function.uncurry fun ζ z : ℂ ↦ (rho ζ : ℂ) / (Real.pi * (1 - conj ζ * z)))
        (disc ×ˢ closedBall 0 r) :=
      continuous_rho_fst.continuousOn.div
        (continuousOn_const.mul (continuousOn_one_sub_conj_mul _)) fun q hq ↦
        mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (one_sub_ne_zero' hr hq.1 hq.2)
    refine (l1Cont_mul hr hc (by unfold rho Function.uncurry; fun_prop) (N := fun w ↦ w⁻¹)
      measurable_inv (h.integrableOn_isCompact (isCompact_closedBall 0 3))).congr
      fun ζ _ ↦ ae_of_all _ fun z ↦ ?_
    simp only [sKer]
    rw [← div_eq_mul_inv, div_div, mul_assoc]

end Tesi.Andersson
