/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Complements.CircleSum
public import AnalysisToolkit.Complex.Polar

/-!
# A bound for the mean of `|h|²` by a Dirichlet integral

For `h` holomorphic past the closed unit disc, the mean of `|h|²` on the unit circle
is at most `4^N ε² + D / (π (N + 1))`, where `ε` bounds `|h|` on the circle of radius `1/2` and
`D` bounds `∫_𝔻 |h'|²`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped Real Topology

@[expose] public noncomputable section

namespace Tesi.Chapter2

/-- The integral over the unit disc of `‖∑_{n < M} a_n z^n‖²`. -/
theorem setIntegral_norm_sq_polynomial (M : ℕ) (a : ℕ → ℂ) :
    ∫ z in ball (0 : ℂ) 1, ‖∑ n ∈ Finset.range M, a n * z ^ n‖ ^ 2 =
      π * ∑ n ∈ Finset.range M, ‖a n‖ ^ 2 / (n + 1) := by
  have hint : IntegrableOn (fun z : ℂ ↦ ‖∑ n ∈ Finset.range M, a n * z ^ n‖ ^ 2) (ball 0 1) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  rw [AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage 0 zero_le_one hint,
    Finset.mul_sum]
  have h : ∀ s : ℝ, (2 * π * s) • Real.circleAverage
      (fun z : ℂ ↦ ‖∑ n ∈ Finset.range M, a n * z ^ n‖ ^ 2) 0 s =
      ∑ n ∈ Finset.range M, 2 * π * ‖a n‖ ^ 2 * s ^ (2 * n + 1) := by
    intro s
    rw [circleAverage_norm_sq_sum (Finset.range M) (fun n ↦ n) (fun _ _ _ _ h ↦ h), smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun n _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [one_pow, zero_pow (by omega), sub_zero]
  field_simp
  ring

/-- The Taylor coefficients of `h` at `0`. -/
def taylorCoeff (h : ℂ → ℂ) (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0

variable {h : ℂ → ℂ} {R : ℝ}

theorem summable_taylorCoeff (hh : DifferentiableOn ℂ h (ball 0 R)) (hR : 1 < R) :
    ∃ ρ : ℝ, 1 < ρ ∧ Summable (fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeff h n‖ * ρ ^ n) ∧
      Summable (fun n : ℕ ↦ ‖taylorCoeff h n‖ * ρ ^ n) := by
  obtain ⟨ρ, h1ρ, hρR⟩ := exists_between hR
  obtain ⟨σ, hρσ, hσR⟩ := exists_between hρR
  have hρ0 : 0 < ρ := zero_lt_one.trans h1ρ
  have hσ0 : 0 < σ := hρ0.trans hρσ
  have hmem : (σ : ℂ) ∈ ball (0 : ℂ) R := by
    simpa [mem_ball_zero_iff, abs_of_pos hσ0] using hσR
  have hs := (Complex.hasSum_taylorSeries_on_ball hh hmem).summable.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := hs.bddAbove_range
  have hb : ∀ n, ‖taylorCoeff h n‖ * σ ^ n ≤ C := fun n ↦ by
    refine le_of_eq_of_le ?_ (hC ⟨n, rfl⟩)
    simp only [taylorCoeff, sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hσ0.le]
    ring
  set q := ρ / σ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0]
    exact (div_lt_one hσ0).2 hρσ
  have hle : ∀ n, ‖taylorCoeff h n‖ * ρ ^ n ≤ C * q ^ n := fun n ↦ by
    have e : ‖taylorCoeff h n‖ * ρ ^ n = (‖taylorCoeff h n‖ * σ ^ n) * q ^ n := by
      rw [hq, div_pow]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hq0 _)
  refine ⟨ρ, h1ρ, ?_, ?_⟩
  · have := (summable_pow_mul_geometric_of_norm_lt_one 1 hq1).mul_left C
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) this
    rw [pow_one, mul_assoc, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hle n) (Nat.cast_nonneg _)
  · exact Summable.of_nonneg_of_le (fun n ↦ by positivity) hle
      ((summable_geometric_of_norm_lt_one hq1).mul_left C)

/-- The Taylor polynomial of degree `< M`. -/
def taylorPoly (h : ℂ → ℂ) (M : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Finset.range M, taylorCoeff h n * z ^ n

theorem tendsto_taylorPoly (hh : DifferentiableOn ℂ h (ball 0 R)) {z : ℂ} (hz : z ∈ ball 0 R) :
    Tendsto (fun M ↦ taylorPoly h M z) atTop (𝓝 (h z)) := by
  refine ((Complex.hasSum_taylorSeries_on_ball hh hz).tendsto_sum_nat).congr fun M ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [taylorCoeff, sub_zero, smul_eq_mul]
  ring

/-- Parseval's identity on a circle of radius `r ≤ 1`, as a limit of partial sums. -/
theorem tendsto_sum_taylorCoeff_circleAverage (hh : DifferentiableOn ℂ h (ball 0 R)) (hR : 1 < R)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Tendsto (fun M ↦ ∑ n ∈ Finset.range M, ‖taylorCoeff h n‖ ^ 2 * r ^ (2 * n)) atTop
      (𝓝 (Real.circleAverage (fun z ↦ ‖h z‖ ^ 2) 0 r)) := by
  obtain ⟨ρ, h1ρ, -, hs⟩ := summable_taylorCoeff hh hR
  have hs1 : Summable fun n ↦ ‖taylorCoeff h n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h1ρ.le)) hs
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) R := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]
    exact hr1.trans_lt hR
  have hbound : ∀ (M : ℕ) (θ : ℝ),
      ‖taylorPoly h M (circleMap 0 r θ)‖ ≤ ∑' n, ‖taylorCoeff h n‖ := fun M θ ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
      (hs1.sum_le_tsum _ fun _ _ ↦ norm_nonneg _))
    rw [norm_mul, norm_pow, norm_circleMap_zero, abs_of_nonneg hr0]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)
  have hlim : Tendsto (fun M ↦ ∫ θ in (0 : ℝ)..2 * π, ‖taylorPoly h M (circleMap 0 r θ)‖ ^ 2)
      atTop (𝓝 (∫ θ in (0 : ℝ)..2 * π, ‖h (circleMap 0 r θ)‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (∑' n, ‖taylorCoeff h n‖) ^ 2) (.of_forall fun M ↦ ?_) (.of_forall fun M ↦ ?_)
      intervalIntegrable_const (.of_forall fun θ _ ↦ ?_)
    · unfold taylorPoly
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · refine .of_forall fun θ _ ↦ ?_
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound M θ) 2
    · exact (tendsto_taylorPoly hh (hmem θ)).norm.pow 2
  refine (hlim.const_mul (2 * π)⁻¹).congr fun M ↦ ?_
  rw [← circleAverage_norm_sq_sum (Finset.range M) (fun n ↦ n) (fun _ _ _ _ h ↦ h)]
  rfl

/-- The Dirichlet integral dominates `π ∑ n |b_n|²`. -/
theorem sum_mul_taylorCoeff_le (hh : DifferentiableOn ℂ h (ball 0 R)) (hR : 1 < R) (M : ℕ) :
    π * ∑ n ∈ Finset.range M, (n + 1 : ℝ) * ‖taylorCoeff h (n + 1)‖ ^ 2 ≤
      ∫ z in ball (0 : ℂ) 1, ‖deriv h z‖ ^ 2 := by
  obtain ⟨ρ, h1ρ, hsn, -⟩ := summable_taylorCoeff hh hR
  obtain ⟨σ, h1σ, hσ⟩ := exists_between (lt_min h1ρ hR)
  have hσρ : σ < ρ := hσ.trans_le (min_le_left _ _)
  have hσR : σ < R := hσ.trans_le (min_le_right _ _)
  set d : ℕ → ℂ := fun n ↦ (n + 1 : ℂ) * taylorCoeff h (n + 1) with hd
  have hdnorm : ∀ n : ℕ, ‖d n‖ = (n + 1 : ℝ) * ‖taylorCoeff h (n + 1)‖ := fun n ↦ by
    rw [hd]
    simp only [norm_mul]
    norm_cast
  have hmaj : Summable fun n : ℕ ↦ ‖d n‖ * σ ^ n := by
    have hs' := (summable_nat_add_iff 1).2 hsn
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs'
    rw [hdnorm, Nat.cast_add, Nat.cast_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (pow_le_pow_left₀ (by linarith) hσρ.le n).trans (pow_le_pow_right₀ h1ρ.le n.le_succ)
  have hbound : ∀ n, ∀ z ∈ ball (0 : ℂ) σ, ‖d n * z ^ n‖ ≤ ‖d n‖ * σ ^ n := fun n z hz ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz).le n) (norm_nonneg _)
  have hunif : TendstoUniformlyOn (fun M z ↦ ∑ n ∈ Finset.range M, d n * z ^ n)
      (fun z ↦ ∑' n, d n * z ^ n) atTop (ball 0 σ) :=
    tendstoUniformlyOn_tsum_nat hmaj hbound
  have hder : ∀ z ∈ ball (0 : ℂ) σ, deriv h z = ∑' n, d n * z ^ n := fun z hz ↦ by
    have hsub : ball (0 : ℂ) σ ⊆ ball 0 R := ball_subset_ball hσR.le
    have hp : ∀ (M : ℕ) (x : ℂ), HasDerivAt (taylorPoly h (M + 1))
        (∑ n ∈ Finset.range M, d n * x ^ n) x := fun M x ↦ by
      have e : taylorPoly h (M + 1) = fun y ↦
          (∑ n ∈ Finset.range M, taylorCoeff h (n + 1) * y ^ (n + 1)) + taylorCoeff h 0 := by
        funext y
        rw [taylorPoly, Finset.sum_range_succ', pow_zero, mul_one]
      rw [e]
      refine (HasDerivAt.fun_sum fun n _ ↦ ?_).add_const _
      refine ((hasDerivAt_pow (n + 1) x).const_mul (taylorCoeff h (n + 1))).congr_deriv ?_
      rw [hd, Nat.add_sub_cancel]
      push_cast
      ring
    refine (hasDerivAt_of_tendstoUniformlyOn isOpen_ball hunif
      (.of_forall fun M x _ ↦ hp M x) (fun x hx ↦ ?_) hz).deriv
    exact (tendsto_taylorPoly hh (hsub hx)).comp (tendsto_add_atTop_nat 1)
  have h1sub : ball (0 : ℂ) 1 ⊆ ball 0 σ := ball_subset_ball h1σ.le
  have hC : ∀ M : ℕ, ∀ z ∈ ball (0 : ℂ) 1,
      ‖∑ n ∈ Finset.range M, d n * z ^ n‖ ≤ ∑' n, ‖d n‖ * σ ^ n := fun M z hz ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hbound n z (h1sub hz)).trans
      (hmaj.sum_le_tsum _ fun _ _ ↦ by positivity))
  have hlim : Tendsto (fun M ↦ ∫ z in ball (0 : ℂ) 1, ‖∑ n ∈ Finset.range M, d n * z ^ n‖ ^ 2)
      atTop (𝓝 (∫ z in ball (0 : ℂ) 1, ‖deriv h z‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (∑' n, ‖d n‖ * σ ^ n) ^ 2)
      (fun M ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (integrableOn_const measure_ball_lt_top.ne) (fun M ↦ ?_) ?_
    · refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz ↦ ?_)
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC M z hz) 2
    · refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz ↦ ?_)
      rw [hder z (h1sub hz)]
      exact ((hunif.tendsto_at (h1sub hz)).norm).pow 2
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨M, fun K hK ↦ ?_⟩)
  rw [setIntegral_norm_sq_polynomial]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ ↦ by positivity)
  rw [hdnorm]
  field_simp

/-- The mean of `‖h‖²` on the unit circle is controlled by the size of `h` on the circle of radius
`1/2` and by the Dirichlet integral. -/
theorem circleAverage_norm_sq_le (hh : DifferentiableOn ℂ h (ball 0 R)) (hR : 1 < R)
    {ε D : ℝ} (hε : ∀ w ∈ sphere (0 : ℂ) (1 / 2), ‖h w‖ ≤ ε)
    (hD : ∫ z in ball (0 : ℂ) 1, ‖deriv h z‖ ^ 2 ≤ D) (N : ℕ) :
    Real.circleAverage (fun z ↦ ‖h z‖ ^ 2) 0 1 ≤ 4 ^ N * ε ^ 2 + D / (π * (N + 1)) := by
  set b := taylorCoeff h with hb
  have hlow : ∑ n ∈ Finset.range (N + 1), ‖b n‖ ^ 2 ≤ 4 ^ N * ε ^ 2 := by
    have havg : Real.circleAverage (fun z ↦ ‖h z‖ ^ 2) 0 (1 / 2) ≤ ε ^ 2 := by
      refine Real.circleAverage_mono_on_of_le_circle ?_ fun w hw ↦ ?_
      · refine ContinuousOn.circleIntegrable (by norm_num) ?_
        refine ((hh.continuousOn.mono fun w hw ↦ ?_).norm.pow 2)
        rw [mem_sphere_zero_iff_norm] at hw
        rw [mem_ball_zero_iff, hw]
        linarith
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hw
        exact pow_le_pow_left₀ (norm_nonneg _) (hε w hw) 2
    have hpart : ∑ n ∈ Finset.range (N + 1), ‖b n‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * n) ≤ ε ^ 2 := by
      refine le_trans ?_ havg
      refine ge_of_tendsto (tendsto_sum_taylorCoeff_circleAverage hh hR (by norm_num) (by norm_num))
        (eventually_atTop.2 ⟨N + 1, fun K hK ↦ ?_⟩)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
        fun _ _ _ ↦ by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpart (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn' : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have e : (4 : ℝ) ^ N * (‖b n‖ ^ 2 * (1 / 2) ^ (2 * n)) = ‖b n‖ ^ 2 * 4 ^ (N - n) := by
      have : (1 / 2 : ℝ) ^ (2 * n) = (4 ^ n)⁻¹ := by
        rw [pow_mul, ← inv_pow]
        norm_num
      rw [this, pow_sub₀ (4 : ℝ) (by norm_num) hn']
      ring
    rw [e]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by norm_num))
  have hN : (0 : ℝ) < π * (N + 1) := by positivity
  have hlim := tendsto_sum_taylorCoeff_circleAverage hh hR zero_le_one le_rfl
  simp only [one_pow, mul_one] at hlim
  refine le_of_tendsto hlim (eventually_atTop.2 ⟨N + 1, fun M hM ↦ ?_⟩)
  rw [← Finset.sum_range_add_sum_Ico _ hM]
  refine add_le_add hlow ?_
  rw [le_div_iff₀ hN]
  have h1 := sum_mul_taylorCoeff_le hh hR M
  rw [← hb] at h1
  refine le_trans ?_ (h1.trans hD)
  have h2 : (∑ n ∈ Finset.Ico (N + 1) M, ‖b n‖ ^ 2) * (N + 1) ≤
      ∑ n ∈ Finset.range M, (n + 1 : ℝ) * ‖b (n + 1)‖ ^ 2 := by
    have e : ∑ n ∈ Finset.range M, (n + 1 : ℝ) * ‖b (n + 1)‖ ^ 2 =
        ∑ n ∈ Finset.range (M + 1), (n : ℝ) * ‖b n‖ ^ 2 := by
      rw [Finset.sum_range_succ']
      simp
    rw [e, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun n hn ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico (N + 1) M) (fun n hn ↦ ?_)
        fun _ _ _ ↦ by positivity)
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast (Finset.mem_Ico.1 hn).1
    · exact Finset.mem_range.2 ((Finset.mem_Ico.1 hn).2.trans M.lt_succ_self)
  calc (∑ n ∈ Finset.Ico (N + 1) M, ‖b n‖ ^ 2) * (π * (N + 1))
      = π * ((∑ n ∈ Finset.Ico (N + 1) M, ‖b n‖ ^ 2) * (N + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le

end Tesi.Chapter2
