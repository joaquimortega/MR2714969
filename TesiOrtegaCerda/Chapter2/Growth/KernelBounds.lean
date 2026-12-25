/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Kernels
public import ZeroSetsBidisk.Sufficiency.Decay

/-!
# Bounds of the kernels for the weight `(1 - |ζ|²)ⁿ`

Pointwise bounds of `t`, `s` and `m`, and the decay `ZB.KernelDecay` at the boundary of the
integrals of the kernels over compact sets. The bound of `m` uses the identity
`π m = 2 L(ρ u) - L(ρ)`, `L(x) = log |1 - x| + ∑_{k ≤ n+1} Re x^k / k`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Finset
open scoped ENNReal NNReal ComplexConjugate

namespace Tesi.Growth.Sym

open ZB

variable {n : ℕ} {ζ w : ℂ}

theorem norm_rhoC (hζ : ζ ∈ disc) : ‖(rho ζ : ℂ)‖ = rho ζ := by
  rw [norm_real, Real.norm_of_nonneg (rho_pos hζ).le]

theorem norm_piC : ‖(Real.pi : ℂ)‖ = Real.pi := by
  rw [norm_real, Real.norm_of_nonneg Real.pi_pos.le]

/-! ## Pointwise bounds -/

theorem norm_kerT_le (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    ‖kerT n ζ w‖ ≤ (n + 2) * 2 ^ (n + 2) * rho ζ ^ (n + 1) * ‖uKer ζ w‖ ^ (n + 2) := by
  have hr := rho_pos hζ
  have hU : 1 ≤ 2 * ‖uKer ζ w‖ := by linarith [half_le_norm_uKer hζ hw]
  have h1 : ‖∑ k ∈ range (n + 2), uKer ζ w ^ (k + 1)‖ ≤ (n + 2) * (2 * ‖uKer ζ w‖) ^ (n + 2) := by
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ k ∈ range (n + 2), ‖uKer ζ w ^ (k + 1)‖ ≤ (2 * ‖uKer ζ w‖) ^ (n + 2) := by
      intro k hk
      rw [norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) ?_ _).trans
        (pow_le_pow_right₀ hU (mem_range.1 hk))
      linarith [norm_nonneg (uKer ζ w)]
    refine (sum_le_card_nsmul _ _ _ h2).trans_eq ?_
    rw [card_range, nsmul_eq_mul]; push_cast; ring
  have h3 : ‖(-(rho ζ ^ (n + 1) / Real.pi) : ℂ)‖ ≤ rho ζ ^ (n + 1) := by
    rw [norm_neg, norm_div, norm_pow, norm_rhoC hζ, norm_piC]
    exact div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  rw [kerT, norm_mul, norm_mul]
  calc _ ≤ rho ζ ^ (n + 1) * 1 * ((n + 2) * (2 * ‖uKer ζ w‖) ^ (n + 2)) := by
        gcongr; exact (mem_disc.1 hw).le
    _ = _ := by rw [mul_pow]; ring

theorem norm_kerSing_eq (hζ : ζ ∈ disc) :
    ‖kerSing n ζ w‖ = (rho ζ * ‖uKer ζ w‖) ^ (n + 1) / Real.pi * ‖ζ - w‖⁻¹ := by
  rw [kerSing, norm_div, norm_pow, norm_mul, norm_mul, norm_rhoC hζ, norm_piC, norm_sub_rev w ζ]
  ring

theorem norm_kerB (hζ : ζ ∈ disc) :
    ‖kerB n ζ w‖ = (n + 1) / Real.pi * rho ζ ^ n * ‖uKer ζ w‖ ^ (n + 2) := by
  have h : ‖(n + 1 : ℂ)‖ = n + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [kerB, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_rhoC hζ, norm_piC, h]

theorem norm_kerE (hζ : ζ ∈ disc) : ‖kerE n ζ w‖ = (n + 1) / Real.pi * rho ζ ^ n := by
  have h : ‖(n + 1 : ℂ)‖ = n + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [kerE, norm_mul, norm_div, norm_pow, norm_rhoC hζ, norm_piC, h]

/-! ## The bound of `m` -/

/-- `L(x) = log |1 - x| + ∑_{k ≤ n+1} Re x^k / k`. -/
def logRem (n : ℕ) (x : ℂ) : ℝ :=
  Real.log ‖1 - x‖ + ∑ k ∈ range (n + 1), (x ^ (k + 1)).re / (k + 1)

/-- Taylor's remainder. -/
theorem abs_logRem_le {x : ℂ} (hx : ‖x‖ < 1) :
    |logRem n x| ≤ ‖x‖ ^ (n + 2) * (1 - ‖x‖)⁻¹ := by
  have h := Complex.norm_log_sub_logTaylor_le (n + 1) (z := -x) (by rwa [norm_neg])
  have h1 : Complex.logTaylor (n + 1 + 1) (-x) = -∑ k ∈ range (n + 1), x ^ (k + 1) / (k + 1) := by
    have h2 : ∀ M : ℕ, Complex.logTaylor (M + 1) (-x) =
        -∑ k ∈ range M, x ^ (k + 1) / (k + 1) := by
      intro M
      induction M with
      | zero => simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
      | succ M ih =>
        rw [Complex.logTaylor_succ, sum_range_succ, neg_add]
        simp only [Pi.add_apply, ih, Nat.cast_add, Nat.cast_one]
        congr 1
        rw [neg_pow x, ← mul_assoc, ← pow_add,
          Odd.neg_one_pow (by exact ⟨M + 1, by ring⟩)]
        ring
    exact h2 (n + 1)
  rw [h1, sub_neg_eq_add, ← sub_eq_add_neg, norm_neg] at h
  have h3 : logRem n x = (Complex.log (1 - x) + ∑ k ∈ range (n + 1), x ^ (k + 1) / (k + 1)).re := by
    rw [add_re, Complex.log_re, re_sum, logRem]
    refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
    have hk : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := (Nat.cast_add_one k).symm
    rw [hk, div_natCast_re, Nat.cast_add_one]
  rw [h3]
  refine (abs_re_le_norm _).trans (h.trans ?_)
  have h4 : 0 ≤ ‖x‖ ^ (n + 1 + 1) * (1 - ‖x‖)⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.2 (by linarith))
  exact div_le_self h4 (by push_cast; linarith [n.cast_nonneg (α := ℝ)])

/-- The constant in the bound of `m`. -/
def mConst (n : ℕ) : ℝ := 2 ^ (n + 2) * (4 + (n + 1) * (2 ^ (n + 2) + 1)) + 4

theorem mConst_pos (n : ℕ) : 0 < mConst n := by unfold mConst; positivity

/-- `π m` without the factor `π⁻¹` of its definition. -/
private lemma pi_mul_mR (n : ℕ) (ζ w : ℂ) :
    Real.pi * mR n ζ w = Real.log (‖ζ - w‖ ^ 2 / ‖1 - conj ζ * w‖ ^ 2) +
      ∑ k ∈ range (n + 1),
        rho ζ ^ (k + 1) / (k + 1) * (2 * (uKer ζ w ^ (k + 1)).re - 1) := by
  rw [mR, mul_div_cancel₀ _ Real.pi_ne_zero]

/-- The bound of `m` where `p = ρ(ζ) u` is small: the logarithm cancels the sum, up to the
remainders of Taylor's formula. -/
private lemma abs_pi_mul_mR_le_of_small (hζ : ζ ∈ disc) (hw : w ∈ disc)
    (hsm : ‖(rho ζ : ℂ) * uKer ζ w‖ ≤ 1 / 2) :
    |Real.pi * mR n ζ w| ≤ mConst n * ‖(rho ζ : ℂ) * uKer ζ w‖ ^ (n + 2) := by
  have hr := rho_pos hζ
  have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hw)
  set p : ℂ := rho ζ * uKer ζ w with hp
  have hpn : ‖p‖ = rho ζ * ‖uKer ζ w‖ := by rw [hp, norm_mul, norm_rhoC hζ]
  have hpre : ∀ k : ℕ, (p ^ k).re = rho ζ ^ k * (uKer ζ w ^ k).re := fun k ↦ by
    rw [hp, mul_pow, ← ofReal_pow, re_ofReal_mul]
  have hm := pi_mul_mR n ζ w
  have hρp : rho ζ = ‖p‖ * ‖1 - conj ζ * w‖ := by
    rw [hpn, norm_uKer, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  have h2 := norm_one_sub_le_two hζ hw
  have hρ2 : rho ζ ≤ 2 * ‖p‖ := by nlinarith [norm_nonneg p]
  have hρ34 : rho ζ ≤ 3 / 4 := by
    have h3 : ‖1 - conj ζ * w‖ ≤ 1 + ‖ζ‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, RCLike.norm_conj]
      nlinarith [mem_disc.1 hw, norm_nonneg ζ]
    have h4 : rho ζ ≤ (1 + ‖ζ‖) / 2 := by
      rw [hρp]
      nlinarith [norm_nonneg p, norm_nonneg ζ, mul_le_mul_of_nonneg_left h3 (norm_nonneg p)]
    unfold rho at h4 ⊢
    nlinarith [norm_nonneg ζ, mem_disc.1 hζ]
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp [rho] at hρ34
    norm_num at hρ34
  have h1p : 1 - p = conj ζ * (ζ - w) * uKer ζ w := one_sub_rho_mul_uKer hζ hw
  have hne : ζ ≠ w := by
    intro h
    have : p = 1 := by
      have h0 := h1p
      rw [sub_eq_zero.2 h, mul_zero, zero_mul, sub_eq_zero] at h0
      exact h0.symm
    rw [this, norm_one] at hsm
    norm_num at hsm
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have hwn : 0 < ‖ζ - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hid : Real.pi * mR n ζ w = 2 * logRem n p - logRem n (rho ζ) := by
    have e1 : ‖1 - p‖ = ‖ζ‖ * ‖ζ - w‖ / ‖1 - conj ζ * w‖ := by
      rw [h1p, norm_mul, norm_mul, RCLike.norm_conj, norm_uKer, div_eq_mul_inv]
    have e2 : ‖1 - (rho ζ : ℂ)‖ = ‖ζ‖ ^ 2 := by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg]
      · simp [rho]
      · exact sub_nonneg.2 (rho_le_one ζ)
    have e3 : Real.log (‖ζ - w‖ ^ 2 / ‖1 - conj ζ * w‖ ^ 2) =
        2 * Real.log ‖1 - p‖ - Real.log ‖1 - (rho ζ : ℂ)‖ := by
      rw [e1, e2, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) hd.ne', Real.log_mul hζn.ne' hwn.ne', Real.log_pow,
        Real.log_pow, Real.log_pow]
      push_cast; ring
    have e4 : ∑ k ∈ range (n + 1),
          rho ζ ^ (k + 1) / (k + 1) * (2 * (uKer ζ w ^ (k + 1)).re - 1) =
        2 * ∑ k ∈ range (n + 1), (p ^ (k + 1)).re / (k + 1) -
          ∑ k ∈ range (n + 1), ((rho ζ : ℂ) ^ (k + 1)).re / (k + 1) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hpre, ← ofReal_pow, ofReal_re]; ring
    rw [hm, e3, e4, logRem, logRem]; ring
  have hp1 : ‖p‖ < 1 := by linarith
  have hρn : ‖(rho ζ : ℂ)‖ < 1 := by rw [norm_rhoC hζ]; linarith
  have b1 : |logRem n p| ≤ 2 * ‖p‖ ^ (n + 2) := by
    refine (abs_logRem_le hp1).trans ?_
    rw [mul_comm 2]
    gcongr
    exact inv_le_of_inv_le₀ two_pos (by norm_num; linarith)
  have b2 : |logRem n (rho ζ)| ≤ 4 * (2 ^ (n + 2) * ‖p‖ ^ (n + 2)) := by
    refine (abs_logRem_le hρn).trans ?_
    rw [norm_rhoC hζ, mul_comm 4, ← mul_pow]
    gcongr
    · exact inv_nonneg.2 (by linarith)
    · exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  have : 0 ≤ ‖p‖ ^ (n + 2) := by positivity
  have h6 : 4 + 4 * 2 ^ (n + 2) ≤ mConst n := by
    unfold mConst
    have h7 : (4 : ℝ) ≤ 4 + (n + 1) * (2 ^ (n + 2) + 1) :=
      le_add_of_nonneg_right (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 2 ^ (n + 2) by positivity)
    linarith
  calc 2 * |logRem n p| + |logRem n (rho ζ)|
      ≤ (4 + 4 * 2 ^ (n + 2)) * ‖p‖ ^ (n + 2) := by linarith
    _ ≤ mConst n * ‖p‖ ^ (n + 2) := by gcongr

/-- The bound of `m` where `p = ρ(ζ) u` is not small: every term is bounded separately. -/
private lemma abs_pi_mul_mR_le_of_large (hζ : ζ ∈ disc) (hw : w ∈ disc)
    (h2p : 1 ≤ 2 * ‖(rho ζ : ℂ) * uKer ζ w‖) :
    |Real.pi * mR n ζ w| ≤ mConst n * ‖(rho ζ : ℂ) * uKer ζ w‖ ^ (n + 2) *
      (1 + Real.log (‖1 - conj ζ * w‖ ^ 2 / ‖ζ - w‖ ^ 2)) := by
  have hr := rho_pos hζ
  have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hw)
  have hl := log_div_nonneg hζ hw
  set l := Real.log (‖1 - conj ζ * w‖ ^ 2 / ‖ζ - w‖ ^ 2) with hldef
  set p : ℂ := rho ζ * uKer ζ w with hp
  have hpn : ‖p‖ = rho ζ * ‖uKer ζ w‖ := by rw [hp, norm_mul, norm_rhoC hζ]
  have hpre : ∀ k : ℕ, (p ^ k).re = rho ζ ^ k * (uKer ζ w ^ k).re := fun k ↦ by
    rw [hp, mul_pow, ← ofReal_pow, re_ofReal_mul]
  have hm := pi_mul_mR n ζ w
  have hlog : |Real.log (‖ζ - w‖ ^ 2 / ‖1 - conj ζ * w‖ ^ 2)| = l := by
    rw [← inv_div, Real.log_inv, abs_neg, ← hldef, abs_of_nonneg hl]
  have hsum : |∑ k ∈ range (n + 1),
      rho ζ ^ (k + 1) / (k + 1) * (2 * (uKer ζ w ^ (k + 1)).re - 1)| ≤
        (n + 1) * (2 ^ (n + 2) + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h3 : ∀ k ∈ range (n + 1),
        |rho ζ ^ (k + 1) / (k + 1) * (2 * (uKer ζ w ^ (k + 1)).re - 1)| ≤
          2 ^ (n + 2) + 1 := by
      intro k hk
      have hρ1 : rho ζ ^ (k + 1) ≤ 1 := pow_le_one₀ hr.le (rho_le_one _)
      have hp2 : ‖p‖ ≤ 2 := by
        rw [hpn, norm_uKer, ← div_eq_mul_inv, div_le_iff₀ hd]
        exact rho_le_two_mul hζ hw
      have h4 : |(p ^ (k + 1)).re| ≤ 2 ^ (n + 1) := by
        refine (abs_re_le_norm _).trans ?_
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hp2 _).trans
          (pow_le_pow_right₀ one_le_two (mem_range.1 hk))
      have h5 : |rho ζ ^ (k + 1) * (2 * (uKer ζ w ^ (k + 1)).re - 1)| ≤ 2 ^ (n + 2) + 1 := by
        have h6 : rho ζ ^ (k + 1) * (2 * (uKer ζ w ^ (k + 1)).re - 1) =
            2 * (p ^ (k + 1)).re - rho ζ ^ (k + 1) := by rw [hpre]; ring
        rw [h6]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_two, abs_of_nonneg (pow_nonneg hr.le _), pow_succ' 2 (n + 1)]
        linarith
      rw [div_mul_eq_mul_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      exact (div_le_self (abs_nonneg _) (by simp)).trans h5
    refine (sum_le_card_nsmul _ _ _ h3).trans_eq ?_
    rw [card_range, nsmul_eq_mul]; push_cast; ring
  set A : ℝ := (n + 1) * (2 ^ (n + 2) + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  rw [hm]
  refine (abs_add_le _ _).trans ?_
  rw [hlog]
  have h7 : l + A ≤ (4 + A) * (1 + l) := by nlinarith
  have h8 : (1 : ℝ) ≤ 2 ^ (n + 2) * ‖p‖ ^ (n + 2) := by
    rw [← mul_pow]; exact one_le_pow₀ h2p
  have h9 : 2 ^ (n + 2) * (4 + A) ≤ mConst n := by unfold mConst; rw [hA]; linarith
  calc l + |∑ k ∈ range (n + 1),
        rho ζ ^ (k + 1) / (k + 1) * (2 * (uKer ζ w ^ (k + 1)).re - 1)|
      ≤ 1 * ((4 + A) * (1 + l)) := by rw [one_mul]; linarith
    _ ≤ 2 ^ (n + 2) * ‖p‖ ^ (n + 2) * ((4 + A) * (1 + l)) := by
        gcongr
    _ = 2 ^ (n + 2) * (4 + A) * ‖p‖ ^ (n + 2) * (1 + l) := by ring
    _ ≤ mConst n * ‖p‖ ^ (n + 2) * (1 + l) := by gcongr

theorem abs_mR_le (hζ : ζ ∈ disc) (hw : w ∈ disc) :
    |mR n ζ w| ≤ mConst n * (rho ζ * ‖uKer ζ w‖) ^ (n + 2) *
      (1 + Real.log (‖1 - conj ζ * w‖ ^ 2 / ‖ζ - w‖ ^ 2)) := by
  have hl := log_div_nonneg hζ hw
  have hpn : ‖(rho ζ : ℂ) * uKer ζ w‖ = rho ζ * ‖uKer ζ w‖ := by rw [norm_mul, norm_rhoC hζ]
  rw [← hpn]
  have key : |Real.pi * mR n ζ w| ≤ mConst n * ‖(rho ζ : ℂ) * uKer ζ w‖ ^ (n + 2) *
      (1 + Real.log (‖1 - conj ζ * w‖ ^ 2 / ‖ζ - w‖ ^ 2)) := by
    by_cases hsm : ‖(rho ζ : ℂ) * uKer ζ w‖ ≤ 1 / 2
    · exact (abs_pi_mul_mR_le_of_small hζ hw hsm).trans (le_mul_of_one_le_right
        (mul_nonneg (mConst_pos n).le (by positivity)) (by linarith))
    · exact abs_pi_mul_mR_le_of_large hζ hw (by linarith)
  rw [abs_mul, abs_of_pos Real.pi_pos] at key
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])) key

/-! ## Decay of the integrals of the kernels -/

/-- A kernel bounded on compact sets of `w` by `ρ(ζ)^a (1 + |ζ - w|⁻¹)` has decay `ρ^a`. -/
theorem kernelDecay_of_le {k : ℂ → ℂ → ℂ} {a : ℕ} (hk : Measurable (Function.uncurry k))
    (h : ∀ K ⊆ disc, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ disc, ∀ w ∈ K,
      ‖k ζ w‖ ≤ C * rho ζ ^ a * (1 + ‖ζ - w‖⁻¹)) : KernelDecay k a := by
  obtain ⟨D, hD, hi⟩ := exists_integral_inv_norm_le
  refine ⟨hk, fun K hK hKc ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := h K hK hKc
  set V := volume.real disc
  refine ⟨(C * (V + D)).toNNReal, fun ζ hζ ↦ ?_⟩
  have hr := (rho_pos hζ).le
  have hfin : volume disc ≠ ⊤ := measure_ball_lt_top.ne
  have hc : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) disc := integrableOn_const hfin
  have hint : IntegrableOn (fun w ↦ C * rho ζ ^ a * (1 + ‖ζ - w‖⁻¹)) disc :=
    (hc.add (hi ζ hζ).1).const_mul _
  have h0 : ∀ w : ℂ, 0 ≤ C * rho ζ ^ a * (1 + ‖ζ - w‖⁻¹) := fun w ↦ by positivity
  calc ∫⁻ w in K, ‖k ζ w‖ₑ
      ≤ ∫⁻ w in K, ENNReal.ofReal (C * rho ζ ^ a * (1 + ‖ζ - w‖⁻¹)) :=
        setLIntegral_mono' hKc.measurableSet fun w hw ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb ζ hζ w hw)
    _ ≤ ∫⁻ w in disc, ENNReal.ofReal (C * rho ζ ^ a * (1 + ‖ζ - w‖⁻¹)) := lintegral_mono_set hK
    _ = ENNReal.ofReal (∫ w in disc, C * rho ζ ^ a * (1 + ‖ζ - w‖⁻¹)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0)).symm
    _ ≤ ENNReal.ofReal (C * (V + D) * rho ζ ^ a) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_add hc (hi ζ hζ).1]
        have h2 : ∫ _ in disc, (1 : ℝ) = V := by simp [V]
        rw [h2]
        calc _ ≤ C * rho ζ ^ a * (V + D) := by gcongr; exact (hi ζ hζ).2
          _ = _ := by ring
    _ = _ := by
        have hD0 : 0 ≤ C * (V + D) := mul_nonneg hC (add_nonneg measureReal_nonneg hD)
        rw [ENNReal.ofReal_mul hD0]; rfl

theorem kernelDecay_of_uKer {k : ℂ → ℂ → ℂ} {a : ℕ} (hk : Measurable (Function.uncurry k))
    (h : ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ disc, ∀ w ∈ disc, ‖uKer ζ w‖ ≤ B →
      ‖k ζ w‖ ≤ C * rho ζ ^ a * (1 + ‖ζ - w‖⁻¹)) : KernelDecay k a := by
  refine kernelDecay_of_le hk fun K hK hKc ↦ ?_
  obtain ⟨B, hB1, hB⟩ := exists_norm_uKer_le hKc hK
  obtain ⟨C, hC, h⟩ := h B hB1
  exact ⟨C, hC, fun ζ hζ w hw ↦ h ζ hζ w (hK hw) (hB ζ hζ w hw)⟩

/-- For a bounded kernel the singular factor is not needed. -/
theorem le_mul_one_add_inv {x C r : ℝ} (h : x ≤ C * r) (hC : 0 ≤ C) (hr : 0 ≤ r) (ζ w : ℂ) :
    x ≤ C * r * (1 + ‖ζ - w‖⁻¹) :=
  h.trans (le_mul_of_one_le_right (mul_nonneg hC hr) (le_add_of_nonneg_right (by positivity)))

theorem kernelDecay_kerT (n : ℕ) : KernelDecay (kerT n) (n + 1) := by
  refine kernelDecay_of_uKer (measurable_kerT n) fun B hB ↦
    ⟨(n + 2) * 2 ^ (n + 2) * B ^ (n + 2), by positivity, fun ζ hζ w hw hu ↦ ?_⟩
  have hr := rho_pos hζ
  refine le_mul_one_add_inv ((norm_kerT_le hζ hw).trans ?_) (by positivity) (by positivity) ζ w
  rw [mul_right_comm]
  gcongr

theorem kernelDecay_kerSing (n : ℕ) : KernelDecay (kerSing n) (n + 1) := by
  refine kernelDecay_of_uKer (measurable_kerSing n) fun B hB ↦
    ⟨B ^ (n + 1), by positivity, fun ζ hζ w _ hu ↦ ?_⟩
  have hr := rho_pos hζ
  rw [norm_kerSing_eq hζ]
  have h1 : (rho ζ * ‖uKer ζ w‖) ^ (n + 1) / Real.pi ≤ B ^ (n + 1) * rho ζ ^ (n + 1) := by
    refine (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans ?_
    rw [← mul_pow, mul_comm B]
    gcongr
  exact mul_le_mul h1 (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)

theorem kernelDecay_kerB (n : ℕ) : KernelDecay (kerB n) n := by
  refine kernelDecay_of_uKer (measurable_kerB n) fun B hB ↦
    ⟨(n + 1) / Real.pi * B ^ (n + 2), by positivity, fun ζ hζ w _ hu ↦ ?_⟩
  have hr := rho_pos hζ
  refine le_mul_one_add_inv ?_ (by positivity) (by positivity) ζ w
  rw [norm_kerB hζ, mul_right_comm]
  gcongr

theorem kernelDecay_kerE (n : ℕ) : KernelDecay (kerE n) n := by
  refine kernelDecay_of_uKer (measurable_kerE n) fun _ _ ↦
    ⟨(n + 1) / Real.pi, by positivity, fun ζ hζ w _ _ ↦ ?_⟩
  have hr := rho_pos hζ
  exact le_mul_one_add_inv (norm_kerE hζ).le (by positivity) (by positivity) ζ w

theorem kernelDecay_kerM (n : ℕ) : KernelDecay (kerM n) (n + 2) := by
  refine kernelDecay_of_uKer (measurable_kerM n) fun B hB ↦
    ⟨mConst n * B ^ (n + 2) * 5, by have := mConst_pos n; positivity, fun ζ hζ w hw hu ↦ ?_⟩
  have hr := rho_pos hζ
  have hm := mConst_pos n
  have hl := log_div_nonneg hζ hw
  have hl2 : Real.log (‖1 - conj ζ * w‖ ^ 2 / ‖ζ - w‖ ^ 2) ≤ 4 * ‖ζ - w‖⁻¹ := by
    rcases eq_or_ne ζ w with rfl | hne
    · simp
    have h0 : 0 < ‖ζ - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hw)
    rw [← div_pow, Real.log_pow]
    have h1 := Real.log_le_self (div_nonneg hd.le h0.le)
    have h2 : ‖1 - conj ζ * w‖ / ‖ζ - w‖ ≤ 2 * ‖ζ - w‖⁻¹ := by
      rw [div_eq_mul_inv]; gcongr; exact norm_one_sub_le_two hζ hw
    push_cast; linarith
  rw [kerM, norm_real, Real.norm_eq_abs]
  refine (abs_mR_le hζ hw).trans ?_
  calc _ ≤ mConst n * (rho ζ * B) ^ (n + 2) * (5 * (1 + ‖ζ - w‖⁻¹)) := by
        gcongr
        linarith [inv_nonneg.2 (norm_nonneg (ζ - w))]
    _ = _ := by rw [mul_pow]; ring

end Tesi.Growth.Sym
