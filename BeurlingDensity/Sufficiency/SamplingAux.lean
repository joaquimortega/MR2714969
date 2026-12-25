/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Gaussian
import BeurlingDensity.BergmanAndDbar.ProjectionAux

/-!
# M12 auxiliary: `ℓ^p → L^p` estimates from the pointwise inequality `(⋆)`

Abstract `ℝ≥0∞`-valued estimates. Given `A : ℂ → ℝ≥0∞` and `B : Γ' → ℝ≥0∞` with
`A z ≤ K (∑_γ (B γ e^{-ε|z-γ|²})²)^{1/2}` (the inequality `(⋆)`), we bound `‖A‖_{L^p}` by
`‖B‖_{ℓ^p}` for `2 ≤ p < ∞` (Hölder + Gaussian sum bound), for `1 ≤ p < 2` (subadditivity of
`t ↦ t^{p/2}`), and `sup A` by `sup B` for `p = ∞`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Subadditivity of `t ↦ t^q` for `0 < q ≤ 1` over countable sums in `ℝ≥0∞`. -/
lemma tsum_rpow_le_tsum_rpow {ι : Type*} (x : ι → ℝ≥0∞) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑' i, x i) ^ q ≤ ∑' i, x i ^ q := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hq0]
  refine iSup_le fun s ↦ ?_
  classical
  have key : ∀ s : Finset ι, (∑ i ∈ s, x i) ^ q ≤ ∑ i ∈ s, x i ^ q := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hq0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1).trans (by gcongr)
  exact (key s).trans (sum_le_tsum s)

/-- Real powers of the Gaussian factor. -/
lemma gaussFactor_rpow (ε s : ℝ) (x : ℝ) :
    ENNReal.ofReal (Real.exp (-ε * x)) ^ s = ENNReal.ofReal (Real.exp (-(ε * s) * x)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2; ring

/-- Hölder step: `(∑ E B)^q ≤ (∑ E)^(q-1) ∑ E B^q` over a countable set of points. -/
lemma tsum_mul_rpow_le {Γ : Set ℂ} [Countable Γ] (E B : Γ → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∑' i, E i * B i) ^ q ≤ (∑' i, E i) ^ (q - 1) * ∑' i, E i * B i ^ q := by
  have h := lintegral_mul_rpow_le_of_one_le (ν := Measure.count)
    (measurable_of_countable E).aemeasurable (measurable_of_countable B).aemeasurable hq
  simpa only [lintegral_count] using h

lemma mul_gaussFactor_rpow_two (b : ℝ≥0∞) (ε x : ℝ) :
    (b * ENNReal.ofReal (Real.exp (-ε * x))) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp (-(ε * 2) * x)) * b ^ (2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), gaussFactor_rpow, mul_comm]

/-- Case `p = ∞`: `A z ≤ K √S₀ sup B`. -/
lemma sup_bound {Γ : Set ℂ} {A : ℂ → ℝ≥0∞} {B : Γ → ℝ≥0∞} {ε K S₀ : ℝ}
    (hstar : ∀ z : ℂ, A z ≤ ENNReal.ofReal K * (∑' γ : Γ,
      (B γ * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hsum : ∀ z : ℂ, ∑' γ : Γ, ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal S₀) (z : ℂ) :
    A z ≤ ENNReal.ofReal K * ENNReal.ofReal S₀ ^ (1 / 2 : ℝ) * ⨆ γ, B γ := by
  refine (hstar z).trans ?_
  rw [mul_assoc]
  gcongr
  have h1 : ∑' γ : Γ, (B γ * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ) ≤
      (⨆ γ, B γ) ^ (2 : ℝ) * ENNReal.ofReal S₀ := by
    calc _ = ∑' γ : Γ, ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) * B γ ^ (2 : ℝ) :=
          tsum_congr fun γ ↦ mul_gaussFactor_rpow_two _ _ _
      _ ≤ ∑' γ : Γ, ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) * (⨆ γ, B γ) ^ (2 : ℝ) :=
          tsum_le_tsum fun γ ↦ by gcongr; exact le_iSup B γ
      _ = (∑' γ : Γ, ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2))) * (⨆ γ, B γ) ^ (2 : ℝ) :=
          ENNReal.tsum_mul_right
      _ ≤ _ := by rw [mul_comm]; gcongr; exact hsum z
  calc _ ≤ ((⨆ γ, B γ) ^ (2 : ℝ) * ENNReal.ofReal S₀) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
      exact mul_comm _ _

/-- Case `2 ≤ p < ∞` (Hölder + Gaussian sum bound + Tonelli). -/
lemma lintegral_bound_ge_two {Γ : Set ℂ} [Countable Γ] {A : ℂ → ℝ≥0∞} {B : Γ → ℝ≥0∞}
    {ε K S₀ p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (hstar : ∀ z : ℂ, A z ≤ ENNReal.ofReal K * (∑' γ : Γ,
      (B γ * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hsum : ∀ z : ℂ, ∑' γ : Γ, ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) ≤
      ENNReal.ofReal S₀) :
    ∫⁻ z, A z ^ p ≤ ENNReal.ofReal K ^ p * ENNReal.ofReal S₀ ^ (p / 2 - 1) *
      (ENNReal.ofReal (Real.pi / (ε * 2)) * ∑' γ : Γ, B γ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ p / 2 := by linarith
  have hpt : ∀ z, A z ^ p ≤ ENNReal.ofReal K ^ p * ENNReal.ofReal S₀ ^ (p / 2 - 1) *
      ∑' γ : Γ, ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) * B γ ^ p := fun z ↦ by
    have h1 := ENNReal.rpow_le_rpow (hstar z) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul] at h1
    have h2 : (1 / 2 * p : ℝ) = p / 2 := by ring
    rw [h2] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    gcongr
    have h3 : ∀ γ : Γ, (B γ * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ) =
        ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) * B γ ^ (2 : ℝ) := fun γ ↦
      mul_gaussFactor_rpow_two _ _ _
    have h5 := tsum_mul_rpow_le (Γ := Γ)
      (fun γ ↦ ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2))) (fun γ ↦ B γ ^ (2 : ℝ)) hq
    have h4 : ∀ γ : Γ, (B γ ^ (2 : ℝ)) ^ (p / 2) = B γ ^ p := fun γ ↦ by
      rw [← ENNReal.rpow_mul]; congr 1; ring
    simp only [h4] at h5
    rw [tsum_congr h3]
    refine h5.trans ?_
    gcongr
    exact hsum z
  have hmeasE : ∀ γ : Γ, Measurable fun z : ℂ ↦
      ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) := fun γ ↦ by fun_prop
  have hmeas : ∀ γ : Γ, Measurable fun z : ℂ ↦
      ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) * B γ ^ p := fun γ ↦
    (hmeasE γ).mul measurable_const
  have hc : ENNReal.ofReal K ^ p * ENNReal.ofReal S₀ ^ (p / 2 - 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ hc, lintegral_tsum fun γ ↦ (hmeas γ).aemeasurable]
  congr 1
  have : ∀ γ : Γ, ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-(ε * 2) * ‖z - γ‖ ^ 2)) * B γ ^ p =
      B γ ^ p * ENNReal.ofReal (Real.pi / (ε * 2)) := fun γ ↦ by
    rw [lintegral_mul_const _ (hmeasE γ), lintegral_exp_neg_mul_normSq (ε * 2)
      (by positivity) γ, mul_comm]
  rw [tsum_congr this, ENNReal.tsum_mul_right, mul_comm]

/-- Case `1 ≤ p < 2` (subadditivity of `t ↦ t^{p/2}` + Tonelli). -/
lemma lintegral_bound_lt_two {Γ : Set ℂ} [Countable Γ] {A : ℂ → ℝ≥0∞} {B : Γ → ℝ≥0∞}
    {ε K p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hstar : ∀ z : ℂ, A z ≤ ENNReal.ofReal K * (∑' γ : Γ,
      (B γ * ENNReal.ofReal (Real.exp (-ε * ‖z - γ‖ ^ 2))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :
    ∫⁻ z, A z ^ p ≤
      ENNReal.ofReal K ^ p * (ENNReal.ofReal (Real.pi / (ε * p)) * ∑' γ : Γ, B γ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ z, A z ^ p ≤ ENNReal.ofReal K ^ p *
      ∑' γ : Γ, ENNReal.ofReal (Real.exp (-(ε * p) * ‖z - γ‖ ^ 2)) * B γ ^ p := fun z ↦ by
    have h1 := ENNReal.rpow_le_rpow (hstar z) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul] at h1
    have h2 : (1 / 2 * p : ℝ) = p / 2 := by ring
    rw [h2] at h1
    refine h1.trans ?_
    gcongr
    refine (tsum_rpow_le_tsum_rpow _ (by positivity) (by linarith)).trans (le_of_eq ?_)
    refine tsum_congr fun γ ↦ ?_
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), gaussFactor_rpow,
      mul_comm]
    congr 3 <;> ring
  have hmeasE : ∀ γ : Γ, Measurable fun z : ℂ ↦
      ENNReal.ofReal (Real.exp (-(ε * p) * ‖z - γ‖ ^ 2)) := fun γ ↦ by fun_prop
  have hmeas : ∀ γ : Γ, Measurable fun z : ℂ ↦
      ENNReal.ofReal (Real.exp (-(ε * p) * ‖z - γ‖ ^ 2)) * B γ ^ p := fun γ ↦
    (hmeasE γ).mul measurable_const
  have hc : ENNReal.ofReal K ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ hc, lintegral_tsum fun γ ↦ (hmeas γ).aemeasurable]
  congr 1
  have : ∀ γ : Γ, ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-(ε * p) * ‖z - γ‖ ^ 2)) * B γ ^ p =
      B γ ^ p * ENNReal.ofReal (Real.pi / (ε * p)) := fun γ ↦ by
    rw [lintegral_mul_const _ (hmeasE γ), lintegral_exp_neg_mul_normSq (ε * p)
      (by positivity) γ, mul_comm]
  rw [tsum_congr this, ENNReal.tsum_mul_right, mul_comm]

end BD
