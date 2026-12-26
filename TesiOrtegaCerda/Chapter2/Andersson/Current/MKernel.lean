/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.Kernels
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Andersson's formula for currents: the kernel `m` is admissible of order two

Blueprint `M50_GeneralData.md`, step C1.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Tesi.Andersson

open ZB

variable {ζ z : ℂ} {r : ℝ}

lemma sq_norm_one_sub_conj_mul_sub (ζ z : ℂ) :
    ‖1 - conj ζ * z‖ ^ 2 - ‖ζ - z‖ ^ 2 = rho ζ * rho z := by
  simp only [rho, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- `π m = log (1 - x) + x + |z|² (1 - |ζ|²)² / |1 - ζ̄ z|²`, `x = ρ(ζ) ρ(z) / |1 - ζ̄ z|²`. -/
lemma mKer_eq (hD : 1 - conj ζ * z ≠ 0) :
    mKer ζ z = (Real.log (1 - rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2) +
      rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2 +
      ‖z‖ ^ 2 * rho ζ ^ 2 / ‖1 - conj ζ * z‖ ^ 2) / Real.pi := by
  have hD2 : ‖1 - conj ζ * z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hD)
  have h1 : ‖ζ - z‖ ^ 2 / ‖1 - conj ζ * z‖ ^ 2
      = 1 - rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2 := by
    rw [← sq_norm_one_sub_conj_mul_sub, sub_div, div_self hD2]
    ring
  have h2 : rho ζ * (1 - ‖ζ * z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2
      = rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2 + ‖z‖ ^ 2 * rho ζ ^ 2 / ‖1 - conj ζ * z‖ ^ 2 := by
    rw [← add_div, norm_mul]
    simp only [rho]
    ring
  rw [mKer, h1, h2]
  ring

lemma abs_log_one_sub_add_le {x : ℝ} (h1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have hx : (0 : ℝ) < 1 - x := by linarith
  have h2 := Real.log_le_sub_one_of_pos hx
  have h3 := Real.one_sub_inv_le_log_of_pos hx
  have h5 : -x - 2 * x ^ 2 ≤ 1 - (1 - x)⁻¹ := by
    have e : 1 - (1 - x)⁻¹ = -x / (1 - x) := by field_simp; ring
    rw [e, le_div_iff₀ hx]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [sq_nonneg x]

/-- The pointwise bound of `m` for `|z| ≤ r`. -/
lemma exists_norm_mKer_le (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ disc, ∀ z ∈ closedBall (0 : ℂ) r, z ≠ ζ →
      |mKer ζ z| ≤ C * rho ζ ^ 2 * (1 + |Real.log ‖z - ζ‖|) := by
  set δ : ℝ := 1 - r with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set A : ℝ := 2 * (|Real.log δ| + Real.log 2) + 1 + 1 / δ ^ 2 + 2 with hA
  have hA0 : 2 ≤ A := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have h1 : 0 ≤ 1 / δ ^ 2 := by positivity
    rw [hA]; linarith [abs_nonneg (Real.log δ)]
  refine ⟨2 / δ ^ 4 + 1 / δ ^ 2 + A * (4 / δ ^ 4), by positivity, fun ζ hζ z hz hne ↦ ?_⟩
  have hD : δ ≤ ‖1 - conj ζ * z‖ := le_norm_one_sub hζ hz
  have hD0 : 1 - conj ζ * z ≠ 0 := one_sub_ne_zero' hr hζ hz
  have hζ1 := norm_lt_one_of_mem_disc hζ
  have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).trans_lt hr
  have hD2 : ‖1 - conj ζ * z‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  have hρ0 : 0 < rho ζ := rho_pos hζ
  have hρ1 : rho ζ ≤ 1 := by simp only [rho]; nlinarith [norm_nonneg ζ]
  have hρz : 0 < rho z := rho_pos (mem_ball_zero_iff.2 hz1)
  have hρz1 : rho z ≤ 1 := by simp only [rho]; nlinarith [norm_nonneg z]
  set D : ℝ := ‖1 - conj ζ * z‖ with hDdef
  set x : ℝ := rho ζ * rho z / D ^ 2 with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h3 : |‖z‖ ^ 2 * rho ζ ^ 2 / D ^ 2| ≤ 1 / δ ^ 2 * rho ζ ^ 2 := by
    rw [abs_of_nonneg (by positivity), one_div_mul_eq_div]
    refine div_le_div₀ (sq_nonneg _) ?_ (pow_pos hδ 2) (pow_le_pow_left₀ hδ.le hD 2)
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1.le)
  have hπ : |mKer ζ z| ≤ |Real.log (1 - x) + x + ‖z‖ ^ 2 * rho ζ ^ 2 / D ^ 2| := by
    rw [mKer_eq hD0, ← hDdef, ← hx, abs_div, abs_of_pos Real.pi_pos]
    exact div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])
  set L : ℝ := |Real.log ‖z - ζ‖| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  have hC1 : (0 : ℝ) ≤ 2 / δ ^ 4 := by positivity
  have hC2 : (0 : ℝ) ≤ 1 / δ ^ 2 := by positivity
  have hC3 : (0 : ℝ) ≤ A * (4 / δ ^ 4) := mul_nonneg (by linarith) (by positivity)
  refine hπ.trans ((abs_add_le _ _).trans ?_)
  rcases le_or_gt x (1 / 2) with h | h
  · have h4 : x ≤ rho ζ / δ ^ 2 := by
      rw [hx]
      exact div_le_div₀ hρ0.le (mul_le_of_le_one_right hρ0.le hρz1) (pow_pos hδ 2)
        (pow_le_pow_left₀ hδ.le hD 2)
    have h5 : 2 * x ^ 2 ≤ 2 / δ ^ 4 * rho ζ ^ 2 := by
      have e : 2 / δ ^ 4 * rho ζ ^ 2 = 2 * (rho ζ / δ ^ 2) ^ 2 := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 h4 2) two_pos.le
    calc |Real.log (1 - x) + x| + |‖z‖ ^ 2 * rho ζ ^ 2 / D ^ 2|
        ≤ (2 / δ ^ 4 + 1 / δ ^ 2) * rho ζ ^ 2 := by
          rw [add_mul]
          exact add_le_add ((abs_log_one_sub_add_le h).trans h5) h3
      _ ≤ (2 / δ ^ 4 + 1 / δ ^ 2 + A * (4 / δ ^ 4)) * rho ζ ^ 2 * 1 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
  · have hρlow : δ ^ 2 / 2 ≤ rho ζ := by
      rw [hx, lt_div_iff₀ (pow_pos (hδ.trans_le hD) 2)] at h
      have := pow_le_pow_left₀ hδ.le hD 2
      have := mul_le_of_le_one_right hρ0.le hρz1
      linarith
    have hx1 : 1 - x = ‖ζ - z‖ ^ 2 / D ^ 2 := by
      have : D ^ 2 ≠ 0 := (pow_pos (hδ.trans_le hD) 2).ne'
      rw [hx, ← sq_norm_one_sub_conj_mul_sub, ← hDdef, sub_div, div_self this]
      ring
    have hzζ : 0 < ‖z - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hxlt : x ≤ 1 := by
      have : 0 ≤ ‖ζ - z‖ ^ 2 / D ^ 2 := by positivity
      linarith
    have hlogD : |Real.log D| ≤ |Real.log δ| + Real.log 2 := by
      have h1 := Real.log_le_log hδ hD
      have h2 := Real.log_le_log (hδ.trans_le hD) hD2
      have h0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log δ)]
      · linarith [abs_nonneg (Real.log δ)]
    have hlog : |Real.log (1 - x)| ≤ 2 * L + 2 * (|Real.log δ| + Real.log 2) := by
      rw [hx1, norm_sub_rev, Real.log_div (pow_ne_zero _ hzζ.ne')
        (pow_ne_zero _ (hδ.trans_le hD).ne'), Real.log_pow, Real.log_pow, hL]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      norm_num
      linarith
    have h6 : |Real.log (1 - x) + x| + |‖z‖ ^ 2 * rho ζ ^ 2 / D ^ 2| ≤ A * (1 + L) := by
      have h7 : |‖z‖ ^ 2 * rho ζ ^ 2 / D ^ 2| ≤ 1 / δ ^ 2 :=
        h3.trans (mul_le_of_le_one_right hC2 (pow_le_one₀ hρ0.le hρ1))
      have h8 := abs_add_le (Real.log (1 - x)) x
      rw [abs_of_nonneg hx0] at h8
      have h9 : 2 * L ≤ A * L := mul_le_mul_of_nonneg_right hA0 hL0
      rw [mul_one_add]
      linarith
    have h10 : 1 ≤ 4 / δ ^ 4 * rho ζ ^ 2 := by
      have e : 4 / δ ^ 4 * (δ ^ 2 / 2) ^ 2 = 1 := by field_simp; ring
      rw [← e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρlow 2) (by positivity)
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    calc A ≤ A * (4 / δ ^ 4 * rho ζ ^ 2) := le_mul_of_one_le_right (by linarith) h10
      _ = A * (4 / δ ^ 4) * rho ζ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

lemma locallyIntegrable_one_add_abs_log :
    LocallyIntegrable fun w : ℂ ↦ 1 + |Real.log ‖w‖| := by
  have h := TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume)
  exact (locallyIntegrable_const 1).add
    (locallyIntegrable_iff.2 fun _ hK ↦ (h.integrableOn_isCompact hK).abs)

lemma niceKer_mKer : NiceKer (fun ζ z ↦ (mKer ζ z : ℂ)) 2 where
  meas := by unfold mKer rho Function.uncurry; fun_prop
  bound r _ hr := by
    obtain ⟨C, hC, h⟩ := exists_norm_mKer_le hr
    refine bound_of_le hr hC (M := fun w ↦ 1 + |Real.log ‖w‖|)
      (locallyIntegrable_one_add_abs_log.integrableOn_isCompact (isCompact_closedBall 0 2))
      fun ζ hζ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (Measure.ae_ne volume ζ)] with z hz hne
    rw [Complex.norm_real]
    exact h ζ hζ z hz hne
  cont r _ hr := by
    set c : ℂ → ℂ → ℂ := fun ζ z ↦ ((-(2 * Real.log ‖1 - conj ζ * z‖) +
      rho ζ * (1 - ‖ζ * z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2) / Real.pi : ℝ) with hcdef
    have hcm : Measurable (Function.uncurry c) := by
      rw [hcdef]; unfold rho Function.uncurry; fun_prop
    have hc : ContinuousOn (Function.uncurry c) (disc ×ˢ closedBall 0 r) := by
      have h1 := (continuousOn_one_sub_conj_mul (disc ×ˢ closedBall (0 : ℂ) r)).norm
      have h0 : ∀ q ∈ disc ×ˢ closedBall (0 : ℂ) r, ‖1 - conj q.1 * q.2‖ ≠ 0 := fun q hq ↦
        norm_ne_zero_iff.2 (one_sub_ne_zero' hr hq.1 hq.2)
      refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div_const ?_ _)
      refine (continuousOn_const.mul (h1.log h0)).neg.add (ContinuousOn.div ?_ (h1.pow 2)
        fun q hq ↦ pow_ne_zero _ (h0 q hq))
      unfold rho
      fun_prop
    have hN : Measurable fun w : ℂ ↦ (Real.log ‖w‖ : ℂ) := by fun_prop
    have hNi : IntegrableOn (fun w : ℂ ↦ (Real.log ‖w‖ : ℂ)) (closedBall 0 3) :=
      ((TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume)).integrableOn_isCompact
        (isCompact_closedBall 0 3)).ofReal
    have h2 := l1Cont_mul hr (c := fun _ _ ↦ ((2 / Real.pi : ℝ) : ℂ)) continuousOn_const
      measurable_const hN hNi
    refine ((l1Cont_of_continuousOn hc hcm).add h2 hcm).congr fun ζ hζ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (Measure.ae_ne volume ζ)] with z hz hne
    have hD : ‖1 - conj ζ * z‖ ≠ 0 := norm_ne_zero_iff.2 (one_sub_ne_zero' hr hζ hz)
    have hzζ : ‖ζ - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne.symm)
    simp only [hcdef, mKer, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [Real.log_div (pow_ne_zero _ hzζ) (pow_ne_zero _ hD), Real.log_pow, Real.log_pow,
      norm_sub_rev z ζ]
    congr 1
    push_cast
    ring

end Tesi.Andersson
