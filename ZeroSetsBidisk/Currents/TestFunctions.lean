/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Calculus
public import ZeroSetsBidisk.Disc
public import ZeroSetsBidisk.Currents.PositiveFunctional
public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Test functions of the bidisc

* The derivatives `ZB.dz`, `ZB.dzbar` in terms of `TauCeti.wirtingerDeriv` and
  `TauCeti.conjWirtingerDeriv`, their product rule and their values on products `f(z₁) g(z₂)`.
* `ZB.exists_cutoff`: cutoffs `η_n` of the disc with `|∇η_n| ≤ C / (1 - |ζ|²)`.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace Function Filter
open scoped Topology ContDiff ComplexConjugate Distributions
open TauCeti (wirtingerDeriv conjWirtingerDeriv)

namespace ZB

theorem mem_disc_of_rho_pos {ζ : ℂ} (h : 0 < rho ζ) : ζ ∈ disc := by
  unfold rho at h
  rw [mem_disc]
  nlinarith [norm_nonneg ζ]

/-- The coordinate `z_l`. -/
@[expose] def coord (l : Fin 2) (z : ℂ × ℂ) : ℂ := if l = 0 then z.1 else z.2

theorem coord_mem_disc {z : ℂ × ℂ} (hz : z ∈ bidisc) (l : Fin 2) : coord l z ∈ disc := by
  fin_cases l
  · exact (mem_bidisc.1 hz).1
  · exact (mem_bidisc.1 hz).2

/-! ### Wirtinger derivatives -/

theorem dz_eq_wirtingerDeriv (j : Fin 2) (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    dz j φ z = wirtingerDeriv φ z (dir j) := by
  rw [TauCeti.wirtingerDeriv_apply, dz, smul_eq_mul, smul_eq_mul]
  ring

theorem dzbar_eq_conjWirtingerDeriv (j : Fin 2) (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    dzbar j φ z = conjWirtingerDeriv φ z (dir j) := by
  rw [TauCeti.conjWirtingerDeriv_apply, dzbar, smul_eq_mul, smul_eq_mul]
  ring

theorem dz_congr_nhds {j : Fin 2} {φ ψ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    dz j φ z = dz j ψ z := by
  rw [dz, dz, h.fderiv_eq]

theorem dz_mul {φ ψ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) (j : Fin 2) :
    dz j (fun w ↦ φ w * ψ w) z = φ z * dz j ψ z + dz j φ z * ψ z := by
  have := (hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv
  simp only [dz]
  rw [show (fun w ↦ φ w * ψ w) = φ * ψ from rfl, this]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `∂ φ̄` is the conjugate of `∂̄φ`. -/
theorem dz_conj_comp (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) (j : Fin 2) :
    dz j (fun w ↦ conj (φ w)) z = conj (dzbar j φ z) := by
  rw [dz_eq_wirtingerDeriv, dzbar_eq_conjWirtingerDeriv, TauCeti.wirtingerDeriv_conj_comp_apply]

section Product

variable {f g : ℂ → ℂ} {z : ℂ × ℂ}

theorem hasFDerivAt_fst_mul_snd (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g z.2) :
    HasFDerivAt (fun w : ℂ × ℂ ↦ f w.1 * g w.2)
      (f z.1 • (fderiv ℝ g z.2).comp (.snd ℝ ℂ ℂ) + g z.2 • (fderiv ℝ f z.1).comp (.fst ℝ ℂ ℂ)) z :=
  (hf.hasFDerivAt.comp z hasFDerivAt_fst).mul (hg.hasFDerivAt.comp z hasFDerivAt_snd)

theorem dz_zero_fst_mul_snd (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g z.2) :
    dz 0 (fun w ↦ f w.1 * g w.2) z = wirtingerDeriv f z.1 1 * g z.2 := by
  rw [dz, (hasFDerivAt_fst_mul_snd hf hg).fderiv, TauCeti.wirtingerDeriv_apply]
  simp [dir]
  ring

theorem dz_one_fst_mul_snd (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g z.2) :
    dz 1 (fun w ↦ f w.1 * g w.2) z = f z.1 * wirtingerDeriv g z.2 1 := by
  rw [dz, (hasFDerivAt_fst_mul_snd hf hg).fderiv, TauCeti.wirtingerDeriv_apply]
  simp [dir]
  ring

theorem dzbar_zero_fst_mul_snd (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g z.2) :
    dzbar 0 (fun w ↦ f w.1 * g w.2) z = conjWirtingerDeriv f z.1 1 * g z.2 := by
  rw [dzbar, (hasFDerivAt_fst_mul_snd hf hg).fderiv, TauCeti.conjWirtingerDeriv_apply]
  simp [dir]
  ring

theorem dzbar_one_fst_mul_snd (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g z.2) :
    dzbar 1 (fun w ↦ f w.1 * g w.2) z = f z.1 * conjWirtingerDeriv g z.2 1 := by
  rw [dzbar, (hasFDerivAt_fst_mul_snd hf hg).fderiv, TauCeti.conjWirtingerDeriv_apply]
  simp [dir]
  ring

end Product

/-! ### Cutoffs -/

/-- The derivative of `Real.smoothTransition` is bounded and vanishes on `(1, ∞)`. -/
theorem exists_deriv_smoothTransition_le : ∃ M : ℝ, 0 ≤ M ∧
    (∀ t, |deriv Real.smoothTransition t| ≤ M) ∧
      ∀ t, 1 < t → deriv Real.smoothTransition t = 0 := by
  have h1 : ∀ t, 1 < t → deriv Real.smoothTransition t = 0 := fun t ht ↦ by
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [lt_mem_nhds ht] with s hs using Real.smoothTransition.one_of_one_le hs.le
    rw [this.deriv_eq, deriv_const]
  have h0 : ∀ t, t < 0 → deriv Real.smoothTransition t = 0 := fun t ht ↦ by
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
    rw [this.deriv_eq, deriv_const]
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨M, (norm_nonneg _).trans (hM 0 (by simp)), fun t ↦ ?_, h1⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hM t ht
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
    rcases not_and_or.1 ht with h | h
    · rw [h0 t (not_le.1 h), abs_zero]; exact hM0
    · rw [h1 t (not_le.1 h), abs_zero]; exact hM0

theorem hasFDerivAt_rho (ζ : ℂ) : HasFDerivAt rho (-((2 : ℝ) • innerSL ℝ ζ)) ζ := by
  have h := (hasStrictFDerivAt_norm_sq (F := ℂ) ζ).hasFDerivAt.const_sub 1
  rw [show (2 : ℝ) • innerSL ℝ ζ = (2 : ℕ) • innerSL ℝ ζ by simp [two_smul]]
  exact h

theorem contDiff_rho_real : ContDiff ℝ ∞ rho := contDiff_const.sub (contDiff_norm_sq ℝ)

/-- Cutoffs `η_n → 1` of the disc whose derivatives are `O(1 / ρ)`, uniformly in `n`. -/
theorem exists_cutoff : ∃ (η : ℕ → ℂ → ℂ) (C : ℝ), (∀ n, ContDiff ℝ ∞ (η n)) ∧
    (∀ n, ∃ K ⊆ disc, IsCompact K ∧ ∀ ζ ∉ K, η n ζ = 0) ∧ (∀ n ζ, ‖η n ζ‖ ≤ 1) ∧
    (∀ ζ ∈ disc, ∀ᶠ n in atTop, η n =ᶠ[𝓝 ζ] fun _ ↦ 1) ∧
    ∀ n, ∀ ζ ∈ disc, ‖fderiv ℝ (η n) ζ‖ ≤ C / rho ζ := by
  obtain ⟨M, hM0, hM, hM1⟩ := exists_deriv_smoothTransition_le
  let a : ℕ → ℂ → ℝ := fun n ζ ↦ n * rho ζ - 1
  have ha : ∀ n, ContDiff ℝ ∞ (a n) := fun n ↦
    (contDiff_const.mul contDiff_rho_real).sub contDiff_const
  refine ⟨fun n ζ ↦ (Real.smoothTransition (a n ζ) : ℂ), 4 * M, fun n ↦ ?_, fun n ↦ ?_,
    fun n ζ ↦ ?_, fun ζ hζ ↦ ?_, fun n ζ hζ ↦ ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (ha n))
  · have hcl : IsClosed {ζ : ℂ | 1 ≤ n * rho ζ} :=
      isClosed_le continuous_const (continuous_const.mul contDiff_rho_real.continuous)
    have hsub : {ζ : ℂ | 1 ≤ n * rho ζ} ⊆ disc := fun ζ (hζ : 1 ≤ n * rho ζ) ↦
      mem_disc_of_rho_pos (pos_of_mul_pos_right (one_pos.trans_le hζ) n.cast_nonneg)
    refine ⟨_, hsub, (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl
      (hsub.trans ball_subset_closedBall), fun ζ hζ ↦ ?_⟩
    beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
    have : ¬ 1 ≤ n * rho ζ := hζ
    simp only [a]
    linarith
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / rho ζ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : 2 < n * rho ζ := by
      rw [div_lt_iff₀ (rho_pos hζ)] at hN
      exact hN.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (rho_pos hζ).le)
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.mul contDiff_rho_real.continuous)).mem_nhds h] with w hw
    have hw' : 2 < n * rho w := hw
    rw [Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
    simp only [a]
    linarith
  · have hρ := rho_pos hζ
    have h1 : HasFDerivAt (a n) ((n : ℝ) • (-((2 : ℝ) • innerSL ℝ ζ))) ζ :=
      ((hasFDerivAt_rho ζ).const_mul (n : ℝ)).sub_const 1
    have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (a n ζ)) (a n ζ) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp ζ (h2.comp_hasFDerivAt ζ h1)
    have h4 : fderiv ℝ (fun ζ ↦ (Real.smoothTransition (a n ζ) : ℂ)) ζ = _ := h3.fderiv
    rw [h4]
    have hnorm : ‖innerSL ℝ ζ‖ ≤ 1 := by
      rw [innerSL_apply_norm]
      exact (mem_disc.1 hζ).le
    have h5 : ‖Complex.ofRealCLM.comp (deriv Real.smoothTransition (a n ζ) •
        (n : ℝ) • (-((2 : ℝ) • innerSL ℝ ζ)))‖ ≤
          |deriv Real.smoothTransition (a n ζ)| * (n * 2) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [Complex.ofRealCLM_norm, one_mul, norm_smul, norm_smul, norm_neg, norm_smul]
      simp only [Real.norm_eq_abs, Nat.abs_cast, abs_two]
      gcongr
      linarith
    refine h5.trans ?_
    by_cases ht : 1 < a n ζ
    · rw [hM1 _ ht, abs_zero, zero_mul]
      positivity
    · rw [le_div_iff₀ hρ]
      have : n * rho ζ ≤ 2 := by simp only [a] at ht; linarith
      calc _ = |deriv Real.smoothTransition (a n ζ)| * (2 * (n * rho ζ)) := by ring
        _ ≤ M * (2 * 2) := by
          gcongr
          exact hM _
        _ = 4 * M := by ring

end ZB
