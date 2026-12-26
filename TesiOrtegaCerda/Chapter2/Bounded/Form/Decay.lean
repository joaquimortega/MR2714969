/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Fourier
public import TesiOrtegaCerda.Chapter2.Bounded.Form.ParamIntegral

/-!
# Decay of Fourier coefficients depending smoothly on a parameter

For `G(t, w)` smooth, `2π`-periodic in `t` and supported in a compact set of the parameter `w`, all
derivatives in `w` of the Fourier coefficient of order `n` decay faster than any power of `n`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ContDiff Real Topology Interval

namespace Tesi.Bounded

/-- The Fourier coefficient of order `n` of `t ↦ G (t, w)`. -/
@[expose] noncomputable def paramCoeff (G : ℝ × ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  cf (fun t ↦ G (t, w)) n

/-- Smooth, periodic in the first variable, and supported in `K` in the second one. -/
structure IsPeriodicSupported (K : Set ℂ) (G : ℝ × ℂ → ℂ) : Prop where
  /-- Smoothness. -/
  contDiff : ContDiff ℝ ∞ G
  /-- Periodicity. -/
  periodic : ∀ t w, G (t + 2 * π, w) = G (t, w)
  /-- The support in the parameter. -/
  zero : ∀ t, ∀ w ∉ K, G (t, w) = 0

variable {K : Set ℂ} {G : ℝ × ℂ → ℂ}

private noncomputable def dt (G : ℝ × ℂ → ℂ) (p : ℝ × ℂ) : ℂ := fderiv ℝ G p (1, 0)

private theorem hasDerivAt_dt (h : ContDiff ℝ ∞ G) (t : ℝ) (w : ℂ) :
    HasDerivAt (fun s ↦ G (s, w)) (dt G (t, w)) t :=
  ((h.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))

private theorem IsPeriodicSupported.dt (h : IsPeriodicSupported K G) :
    IsPeriodicSupported K (dt G) where
  contDiff := (h.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  periodic t w := by
    refine (hasDerivAt_dt h.contDiff (t + 2 * π) w).unique ?_ |>.symm ▸ rfl
    have h1 := (hasDerivAt_dt h.contDiff t w)
    have e : (fun s ↦ G (s, w)) = fun s ↦ G (s - 2 * π, w) := by
      funext s
      rw [← h.periodic (s - 2 * π) w, sub_add_cancel]
    rw [e]
    exact HasDerivAt.comp_sub_const (t + 2 * π) (2 * π)
      (by rwa [add_sub_cancel_right])
  zero t w hw := by
    have e : (fun s ↦ G (s, w)) = fun _ ↦ 0 := funext fun s ↦ h.zero s w hw
    have h1 := hasDerivAt_dt h.contDiff t w
    rw [e] at h1
    exact h1.unique (hasDerivAt_const t 0)

private theorem IsPeriodicSupported.iterate (h : IsPeriodicSupported K G) (N : ℕ) :
    IsPeriodicSupported K (Tesi.Bounded.dt^[N] G) := by
  induction N generalizing G with
  | zero => exact h
  | succ _ ih => exact ih h.dt

private theorem cf_iterate (h : IsPeriodicSupported K G) (N n : ℕ) (w : ℂ) :
    cf (fun t ↦ (Tesi.Bounded.dt^[N] G) (t, w)) n =
      ((n : ℂ) * Complex.I) ^ N * cf (fun t ↦ G (t, w)) n := by
  induction N generalizing G with
  | zero => simp
  | succ N ih =>
    have h1 := cf_deriv (f := fun t ↦ G (t, w)) (f' := fun t ↦ Tesi.Bounded.dt G (t, w))
      (fun t ↦ hasDerivAt_dt h.contDiff t w)
      (h.dt.contDiff.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t ↦ h.periodic t w) n
    rw [Function.iterate_succ_apply, ih h.dt, h1, pow_succ, Int.cast_natCast]
    ring

private theorem norm_iteratedFDeriv_slice_le (h : ContDiff ℝ ∞ G) (i : ℕ) (t : ℝ) (w : ℂ) :
    ‖iteratedFDeriv ℝ i (fun y ↦ G (t, y)) w‖ ≤ ‖iteratedFDeriv ℝ i G (t, w)‖ := by
  have e : (fun y ↦ G (t, y)) =
      (fun q ↦ G (q + (t, 0))) ∘ ContinuousLinearMap.inr ℝ ℝ ℂ := by
    funext y
    simp
  have h' : ContDiff ℝ ∞ fun q : ℝ × ℂ ↦ G (q + (t, 0)) :=
    h.comp (contDiff_id.add contDiff_const)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ h' w (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  have e2 : (ContinuousLinearMap.inr ℝ ℝ ℂ) w + (t, 0) = (t, w) := by simp
  rw [e2, Finset.prod_const]
  refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [Prod.norm_def]

private theorem exists_bound_slice (hK : IsCompact K) (h : IsPeriodicSupported K G) (i : ℕ) :
    ∃ M, ∀ t ∈ Icc (0 : ℝ) (2 * π), ∀ w,
      ‖iteratedFDeriv ℝ i (fun y ↦ G (t, y)) w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * π) ×ˢ K)
    (h.contDiff.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max M 0, fun t ht w ↦ ?_⟩
  by_cases hw : w ∈ K
  · exact (norm_iteratedFDeriv_slice_le h.contDiff i t w).trans
      ((hM (t, w) ⟨ht, hw⟩).trans (le_max_left _ _))
  · have e : (fun y ↦ G (t, y)) =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with y hy
      exact h.zero t y hy
    rw [(e.iteratedFDeriv ℝ i).eq_of_nhds]
    simp

private theorem contDiff_integrand_coeff (h : ContDiff ℝ ∞ G) (n : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ ↦ G p * ex n p.1 := by
  have he : ContDiff ℝ ∞ (ex n) := by
    unfold ex
    exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).neg.cexp
  exact h.mul (he.comp contDiff_fst)

private theorem paramCoeff_eq (G : ℝ × ℂ → ℂ) (n : ℕ) :
    paramCoeff G n = (2 * (π : ℂ))⁻¹ • fun w ↦ ∫ t in (0)..(2 * π), G (t, w) * ex n t := rfl

/-- The coefficients are smooth in the parameter. -/
theorem contDiff_paramCoeff (h : IsPeriodicSupported K G) (n : ℕ) :
    ContDiff ℝ ∞ (paramCoeff G n) := by
  rw [paramCoeff_eq]
  exact (contDiff_paramIntegral (contDiff_integrand_coeff h.contDiff n)
    0 (2 * π)).const_smul (2 * (π : ℂ))⁻¹

private theorem norm_iteratedFDeriv_paramCoeff_le (h : IsPeriodicSupported K G) (i n : ℕ)
    (w : ℂ) {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) (2 * π),
      ‖iteratedFDeriv ℝ i (fun y ↦ G (t, y)) w‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (paramCoeff G n) w‖ ≤ M := by
  have hF := contDiff_integrand_coeff h.contDiff n
  have h1 : ‖iteratedFDeriv ℝ i (fun y ↦ ∫ t in (0)..(2 * π), G (t, y) * ex n t) w‖
      ≤ M * |2 * π - 0| := by
    refine norm_iteratedFDeriv_paramIntegral_le hF 0 (2 * π) i w fun t ht ↦ ?_
    rw [uIcc_of_le Real.two_pi_pos.le] at ht
    have hs : ContDiff ℝ ∞ fun y ↦ G (t, y) :=
      h.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have e : (fun y ↦ G (t, y) * ex n t) = ex n t • fun y ↦ G (t, y) := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [e, iteratedFDeriv_const_smul_apply (hs.of_le (by exact_mod_cast le_top)).contDiffAt,
      norm_smul, norm_ex, one_mul]
    exact hM t ht
  have h2 : ContDiff ℝ ∞ fun y ↦ ∫ t in (0)..(2 * π), G (t, y) * ex n t :=
    contDiff_paramIntegral hF 0 (2 * π)
  rw [paramCoeff_eq, iteratedFDeriv_const_smul_apply
    (h2.of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul]
  have hn : ‖(2 * (π : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
  rw [hn, inv_mul_le_iff₀ Real.two_pi_pos, mul_comm (2 * π)]
  exact h1

/-- The derivatives of the coefficients decay rapidly. -/
theorem exists_norm_iteratedFDeriv_paramCoeff_le (hK : IsCompact K)
    (h : IsPeriodicSupported K G) (i N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ w,
      ‖iteratedFDeriv ℝ i (paramCoeff G n) w‖ ≤ C / (n : ℝ) ^ N := by
  obtain ⟨M, hM⟩ := exists_bound_slice hK (h.iterate N) i
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, Real.two_pi_pos.le⟩ 0)
  refine ⟨M, hM0, fun n hn w ↦ ?_⟩
  have hn0 : (n : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)) Complex.I_ne_zero
  have e : paramCoeff G n =
      (((n : ℂ) * Complex.I) ^ N)⁻¹ • paramCoeff (Tesi.Bounded.dt^[N] G) n := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, paramCoeff, paramCoeff, cf_iterate h,
      inv_mul_cancel_left₀ (pow_ne_zero _ hn0)]
  rw [e, iteratedFDeriv_const_smul_apply
    ((contDiff_paramCoeff (h.iterate N) n).of_le (by exact_mod_cast le_top)).contDiffAt,
    norm_smul, norm_inv, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
    inv_mul_eq_div]
  gcongr
  exact norm_iteratedFDeriv_paramCoeff_le (h.iterate N) i n w fun t ht ↦ hM t ht w

end Tesi.Bounded
