/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Smooth extensions of the monomials with controlled derivatives

`cutMono n z = zⁿ η(n (|z|² - 1))`, where `η` is smooth, `1` on `(-∞, 0]` and `0` on `[1, ∞)`. It
equals `zⁿ` in the closed disc, and its derivatives of order `k` are `O(nᵏ)`.
-/

public section

open Set Filter Metric
open scoped ContDiff Topology Nat

namespace Tesi.Bounded

private noncomputable def etaC (s : ℝ) : ℂ := (Real.smoothTransition (1 - s) : ℝ)

/-- The smooth function `zⁿ η(n (|z|² - 1))`. -/
noncomputable def cutMono (n : ℕ) (z : ℂ) : ℂ :=
  z ^ n * (Real.smoothTransition (1 - (n : ℝ) * (‖z‖ ^ 2 - 1)) : ℝ)

private theorem cutMono_eq (n : ℕ) :
    cutMono n = fun z ↦ z ^ n * (etaC ∘ fun w : ℂ ↦ (n : ℝ) • (‖w‖ ^ 2 - 1)) z := rfl

private theorem contDiff_etaC : ContDiff ℝ ∞ etaC :=
  Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem contDiff_h : ContDiff ℝ ∞ fun w : ℂ ↦ ‖w‖ ^ 2 - 1 :=
  (contDiff_norm_sq ℝ).sub contDiff_const

/-- `cutMono n` is smooth. -/
theorem contDiff_cutMono (n : ℕ) : ContDiff ℝ ∞ (cutMono n) := by
  rw [cutMono_eq]
  exact (contDiff_id.pow n).mul (contDiff_etaC.comp (contDiff_h.const_smul (n : ℝ)))

/-- `cutMono n z = zⁿ` in the closed disc. -/
theorem cutMono_of_norm_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : cutMono n z = z ^ n := by
  have h : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  rw [cutMono, Real.smoothTransition.one_of_one_le, Complex.ofReal_one, mul_one]
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (sub_nonpos.2 h)
  linarith

private theorem cutMono_eventuallyEq_zero {n : ℕ} {z : ℂ} (hz : 1 < (n : ℝ) * (‖z‖ ^ 2 - 1)) :
    cutMono n =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hc : Continuous fun w : ℂ ↦ (n : ℝ) * (‖w‖ ^ 2 - 1) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hz] with w hw
  change 1 < (n : ℝ) * (‖w‖ ^ 2 - 1) at hw
  rw [cutMono, Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero, mul_zero]

private theorem exists_bound_etaC (i : ℕ) : ∃ C, ∀ s, ‖iteratedFDeriv ℝ i etaC s‖ ≤ C := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨1, fun s ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, etaC, Complex.norm_real,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_etaC.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max C 0, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hC s hs).trans (le_max_left _ _)
  have hconst : ∃ c : ℂ, etaC =ᶠ[𝓝 s] fun _ ↦ c := by
    rcases not_and_or.1 hs with h | h
    · refine ⟨1, ?_⟩
      filter_upwards [Iio_mem_nhds (not_le.1 h)] with t (ht : t < 0)
      rw [etaC, Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]
    · refine ⟨0, ?_⟩
      filter_upwards [Ioi_mem_nhds (not_le.1 h)] with t (ht : 1 < t)
      rw [etaC, Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero]
  obtain ⟨c, hc⟩ := hconst
  rw [(hc.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi.ne']
  simp

private theorem exists_bound_etaC_upTo (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ k, ∀ s, ‖iteratedFDeriv ℝ i etaC s‖ ≤ C := by
  choose C hC using exists_bound_etaC
  have h0 : ∀ i, 0 ≤ C i := fun i ↦ (norm_nonneg _).trans (hC i 0)
  refine ⟨∑ i ∈ Finset.range (k + 1), C i, Finset.sum_nonneg fun i _ ↦ h0 i, fun i hi s ↦ ?_⟩
  exact (hC i s).trans (Finset.single_le_sum (fun j _ ↦ h0 j)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))

private theorem exists_bound_h (k : ℕ) :
    ∃ M, 1 ≤ M ∧ ∀ i ≤ k, ∀ z : ℂ, ‖z‖ ≤ 2 →
      ‖iteratedFDeriv ℝ i (fun w : ℂ ↦ ‖w‖ ^ 2 - 1) z‖ ≤ M := by
  have hb : ∀ i : ℕ, ∃ C, ∀ z ∈ closedBall (0 : ℂ) 2,
      ‖iteratedFDeriv ℝ i (fun w : ℂ ↦ ‖w‖ ^ 2 - 1) z‖ ≤ C := fun i ↦
    (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
      (contDiff_h.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  choose C hC using hb
  have h0 : ∀ i, 0 ≤ C i := fun i ↦ (norm_nonneg _).trans (hC i 0 (by simp))
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), C i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ h0 i), fun i hi z hz ↦ ?_⟩
  refine (hC i z (mem_closedBall_zero_iff.2 hz)).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  exact Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

private theorem exists_bound_eta_comp (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ i ≤ k, ∀ z : ℂ, ‖z‖ ≤ 2 →
      ‖iteratedFDeriv ℝ i (etaC ∘ fun w : ℂ ↦ (n : ℝ) • (‖w‖ ^ 2 - 1)) z‖ ≤ C * (n : ℝ) ^ i := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_etaC_upTo k
  obtain ⟨M, hM1, hM⟩ := exists_bound_h k
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  refine ⟨k ! * C * M ^ k, mul_nonneg (by positivity) (pow_nonneg hM0 k), fun n hn i hi z hz ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD1 : 1 ≤ (n : ℝ) * M := one_le_mul_of_one_le_of_one_le hn1 hM1
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := etaC)
    (f := fun w : ℂ ↦ (n : ℝ) • (‖w‖ ^ 2 - 1)) (n := i) (N := ∞) contDiff_etaC
    (contDiff_h.const_smul (n : ℝ)) (by exact_mod_cast le_top) z (C := C) (D := n * M)
    (fun j hj ↦ hC j (hj.trans hi) _) (fun j hj1 hj ↦ by
      have e : (fun w : ℂ ↦ (n : ℝ) • (‖w‖ ^ 2 - 1)) =
          (n : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2 - 1 := rfl
      rw [e, iteratedFDeriv_const_smul_apply
        (contDiff_h.of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul,
        Real.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (hM j (hj.trans hi) z hz) (Nat.cast_nonneg _)).trans
        (le_self_pow₀ hD1 (Nat.one_le_iff_ne_zero.1 hj1)))
  refine h.trans ?_
  have h1 : (i ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hi
  have h2 : M ^ i ≤ M ^ k := pow_le_pow_right₀ hM1 hi
  rw [mul_pow]
  calc (i ! : ℝ) * C * ((n : ℝ) ^ i * M ^ i) ≤ k ! * C * ((n : ℝ) ^ i * M ^ k) := by gcongr
    _ = k ! * C * M ^ k * (n : ℝ) ^ i := by ring

private theorem norm_iteratedFDeriv_pow_le {n : ℕ} (i : ℕ) {z : ℂ}
    (hz : (n : ℝ) * (‖z‖ ^ 2 - 1) ≤ 1) (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ i (fun w : ℂ ↦ w ^ n) z‖ ≤ 3 * (n : ℝ) ^ i := by
  have hc : ContDiffAt ℂ i (fun w : ℂ ↦ w ^ n) z := (contDiff_id.pow n).contDiffAt
  rw [← hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_pow, norm_mul, norm_pow, Complex.norm_natCast]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : ‖z‖ ^ (n - i) ≤ 3 := by
    have h1 : max 1 ‖z‖ ^ 2 ≤ 1 + 1 / (n : ℝ) := by
      have h2 : ‖z‖ ^ 2 ≤ 1 + 1 / (n : ℝ) := by
        have : ‖z‖ ^ 2 - 1 ≤ 1 / (n : ℝ) := by
          rw [le_div_iff₀ hn0, mul_comm]
          exact hz
        linarith
      rcases max_cases 1 ‖z‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · rw [one_pow]
        exact le_add_of_nonneg_right (by positivity)
      · exact h2
    have h4 : (max 1 ‖z‖ ^ n) ^ 2 ≤ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      refine (pow_le_pow_left₀ (by positivity) h1 n).trans ?_
      have h6 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / n) := by
        linarith [Real.add_one_le_exp (1 / (n : ℝ))]
      refine (pow_le_pow_left₀ (by positivity) h6 n).trans ?_
      rw [← Real.exp_natCast_mul, mul_one_div_cancel hn0.ne']
      exact Real.exp_one_lt_three.le
    have h5 : max 1 ‖z‖ ^ n ≤ 3 := by
      have : 1 ≤ max 1 ‖z‖ ^ n := one_le_pow₀ (le_max_left _ _)
      nlinarith
    refine (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans ?_
    exact (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)).trans h5
  have hd : (n.descFactorial i : ℝ) ≤ (n : ℝ) ^ i := by
    exact_mod_cast Nat.descFactorial_le_pow n i
  rw [mul_comm 3]
  exact mul_le_mul hd h3 (by positivity) (by positivity)

/-- The derivatives of order `k` of `cutMono n` are `O(nᵏ)`. -/
theorem exists_norm_iteratedFDeriv_cutMono_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z, ‖iteratedFDeriv ℝ k (cutMono n) z‖ ≤ C * (n : ℝ) ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_eta_comp k
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * 3 * C,
    Finset.sum_nonneg fun i _ ↦ by positivity, fun n hn z ↦ ?_⟩
  by_cases hz : 1 < (n : ℝ) * (‖z‖ ^ 2 - 1)
  · rw [((cutMono_eventuallyEq_zero hz).iteratedFDeriv ℝ k).eq_of_nhds]
    have : iteratedFDeriv ℝ k (fun _ : ℂ ↦ (0 : ℂ)) z = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · ext m; simp
      · rw [iteratedFDeriv_const_of_ne hk.ne']
        rfl
    rw [this, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) (by positivity)
  rw [not_lt] at hz
  have hz2 : ‖z‖ ≤ 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : ‖z‖ ^ 2 ≤ 2 := by
      by_contra h
      nlinarith [not_le.1 h]
    nlinarith [norm_nonneg z]
  rw [cutMono_eq]
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (contDiff_id.pow n)
    (contDiff_etaC.comp (contDiff_h.const_smul (n : ℝ))) z (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  have h1 := norm_iteratedFDeriv_pow_le i hz hn
  have h2 := hC n hn (k - i) (Nat.sub_le _ _) z hz2
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (by positivity)).trans_eq ?_
  have e : (n : ℝ) ^ i * (n : ℝ) ^ (k - i) = (n : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' hik]
  rw [← e]
  ring

end Tesi.Bounded
