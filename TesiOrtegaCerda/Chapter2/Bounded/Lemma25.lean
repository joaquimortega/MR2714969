/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma27
public import TesiOrtegaCerda.Chapter2.Bounded.Fourier2

/-!
# Lemma 2.5: the boundary values of a solution

## Implementation notes

* SIMPLIFICATION. The thesis takes the solution of minimal norm in `L²(T²)` and applies Stokes'
  theorem. Here the pluriharmonic function `u - v` is given by its Fourier series.
* CORRECTION. The sign of the term over `Δ` in (71), (72) is wrong; `torusTerm` has the right one.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Laplacian
open scoped Topology Real ComplexConjugate ContDiff

namespace Tesi.Bounded

/-! ### The potential of a slice -/

theorem integrableOn_log_one_sub_norm :
    IntegrableOn (fun ζ : ℂ ↦ Real.log (1 - ‖ζ‖)) (ball 0 1) := by
  set f : ℝ → ℝ := (Iio 1).indicator fun r ↦ Real.log (1 - r) with hf
  have h : Integrable (fun ζ : ℂ ↦ f ‖ζ‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure ℂ), Complex.finrank_real_complex]
    have h1 : IntegrableOn (fun y : ℝ ↦ y * Real.log (1 - y)) (Ioo 0 1) := by
      have h2 : IntervalIntegrable (fun y : ℝ ↦ Real.log (1 - y)) volume 0 1 := by
        have := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
        simpa using this
      have h3 := h2.continuousOn_mul (g := fun y ↦ y) continuousOn_id
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h3).mono_set
        Ioo_subset_Ioc_self
    have e : (fun y : ℝ ↦ y ^ (2 - 1) • f y)
        = (Iio 1).indicator fun y ↦ y * Real.log (1 - y) := by
      funext y
      simp only [hf, indicator]
      split_ifs <;> simp
    rw [e, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact h1
  refine h.integrableOn.congr_fun (fun ζ hζ ↦ ?_) measurableSet_ball
  rw [mem_ball_zero_iff] at hζ
  simp only [hf]
  rw [indicator_of_mem (mem_Iio.2 hζ)]

/-- `∫_D log |1 - ζ̄ e^{ix}|² g(ζ, y) dm(ζ)`. -/
noncomputable def logPot (g : ℂ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ ζ in ball (0 : ℂ) 1, 2 * Real.log ‖1 - conj ζ * cis x‖ * g (ζ, y)

theorem norm_one_sub_conj_mul_cis {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (x : ℝ) :
    0 < ‖1 - conj ζ * cis x‖ ∧
      |2 * Real.log ‖1 - conj ζ * cis x‖| ≤ 2 * (|Real.log (1 - ‖ζ‖)| + Real.log 2) := by
  rw [mem_ball_zero_iff] at hζ
  have hn : ‖conj ζ * cis x‖ = ‖ζ‖ := by rw [norm_mul, Complex.norm_conj, norm_cis, mul_one]
  have h1 : 1 - ‖ζ‖ ≤ ‖1 - conj ζ * cis x‖ := by
    have := norm_sub_norm_le 1 (conj ζ * cis x)
    rwa [norm_one, hn] at this
  have h2 : ‖1 - conj ζ * cis x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, hn]; linarith
  have h3 : 0 < 1 - ‖ζ‖ := by linarith
  refine ⟨h3.trans_le h1, ?_⟩
  rw [abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have h4 := Real.log_le_log h3 h1
  have h5 := Real.log_le_log (h3.trans_le h1) h2
  have h6 := neg_abs_le (Real.log (1 - ‖ζ‖))
  have h7 := abs_nonneg (Real.log (1 - ‖ζ‖))
  have h8 := Real.log_nonneg (one_le_two (α := ℝ))
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem exists_bound_logPot {g : ℂ × ℝ → ℝ} (hg : Continuous g) {s : Set ℝ}
    (hs : IsCompact s) : ∃ C, ∀ ζ ∈ ball (0 : ℂ) 1, ∀ y ∈ s, ‖g (ζ, y)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod hs).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨C, fun ζ hζ y hy ↦ hC (ζ, y) ⟨ball_subset_closedBall hζ, hy⟩⟩

private theorem integrable_logBound (C : ℝ) : IntegrableOn
    (fun ζ : ℂ ↦ 2 * (|Real.log (1 - ‖ζ‖)| + Real.log 2) * C) (ball 0 1) := by
  have h : IntegrableOn (fun _ : ℂ ↦ Real.log 2) (ball (0 : ℂ) 1) :=
    integrableOn_const measure_ball_lt_top.ne
  exact ((integrableOn_log_one_sub_norm.abs.add h).const_mul 2).mul_const C

theorem continuous_logPot {g : ℂ × ℝ → ℝ} (hg : Continuous g) :
    Continuous (Function.uncurry (logPot g)) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  obtain ⟨C, hC⟩ := exists_bound_logPot hg (isCompact_Icc (a := p₀.2 - 1) (b := p₀.2 + 1))
  refine continuousAt_of_dominated (bound := fun ζ ↦
    2 * (|Real.log (1 - ‖ζ‖)| + Real.log 2) * C) (Eventually.of_forall fun p ↦ ?_) ?_
    (integrable_logBound C) ?_
  · refine (Measurable.mul (by fun_prop) ?_).aestronglyMeasurable
    exact (hg.comp (continuous_id.prodMk continuous_const)).measurable
  · have : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, p.2 ∈ Icc (p₀.2 - 1) (p₀.2 + 1) :=
      continuous_snd.continuousAt.eventually (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [this] with p hp
    refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun ζ hζ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (norm_one_sub_conj_mul_cis hζ _).2 (hC ζ hζ _ hp) (norm_nonneg _)
      (by have := Real.log_nonneg (one_le_two (α := ℝ)); positivity)
  · refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun ζ hζ ↦ ?_)
    refine ContinuousAt.mul (continuousAt_const.mul (ContinuousAt.log ?_ ?_))
      (hg.comp (continuous_const.prodMk continuous_snd)).continuousAt
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ ‖1 - conj ζ * cis p.1‖).continuousAt
    · exact (norm_one_sub_conj_mul_cis hζ _).1.ne'

private theorem cf_two_log {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (m : ℤ) :
    cf (fun x ↦ ((2 * Real.log ‖1 - conj ζ * cis x‖ : ℝ) : ℂ)) m
      = (if 1 ≤ m then -(conj ζ ^ m.toNat / m) else 0)
        + (if 1 ≤ -m then -(ζ ^ (-m).toNat / (-m : ℤ)) else 0) := by
  set L : ℝ → ℂ := fun x ↦ Complex.log (1 - conj ζ * cis x) with hL
  have hζ1 : ‖conj ζ‖ ≤ 1 := by
    rw [Complex.norm_conj]; exact (mem_ball_zero_iff.1 hζ).le
  have hLc : Continuous L := by
    refine Continuous.clog (by fun_prop) fun x ↦ ?_
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h : ‖conj ζ * cis x‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, norm_cis, mul_one]; exact mem_ball_zero_iff.1 hζ
    have := (Complex.re_le_norm _).trans_lt h
    rw [Complex.sub_re, Complex.one_re]; linarith
  have e : (fun x ↦ ((2 * Real.log ‖1 - conj ζ * cis x‖ : ℝ) : ℂ))
      = fun x ↦ L x + conj (L x) := by
    funext x
    rw [Complex.add_conj, hL]
    simp only [Complex.log_re]
  have hlog : ∀ k : ℤ, cf L k = if 1 ≤ k then -(conj ζ ^ k.toNat / k) else 0 := by
    intro k
    have h := cf_log hζ1 k
    simpa only [ex_neg_one] using h
  rw [e, cf_add (f := L) (g := fun x ↦ conj (L x)) (hLc.intervalIntegrable _ _)
    ((Complex.continuous_conj.comp hLc).intervalIntegrable _ _), cf_conj, hlog, hlog]
  congr 1
  split_ifs <;> simp

theorem conj_cf_ofReal (f : ℝ → ℝ) (k : ℤ) :
    conj (cf (fun θ ↦ (f θ : ℂ)) k) = cf (fun θ ↦ (f θ : ℂ)) (-k) := by
  have h := cf_conj (fun θ ↦ (f θ : ℂ)) (-k)
  simp only [Complex.conj_ofReal, neg_neg] at h
  exact h.symm

/-- Fubini for the coefficients of the logarithmic potential. -/
private theorem cf_logPot_fubini {g : ℂ × ℝ → ℝ} (hg : Continuous g) (y : ℝ) (m : ℤ) :
    cf (fun x ↦ (logPot g x y : ℂ)) m = ∫ ζ in ball (0 : ℂ) 1,
      cf (fun x ↦ ((2 * Real.log ‖1 - conj ζ * cis x‖ : ℝ) : ℂ)) m * (g (ζ, y) : ℂ) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨C, hC⟩ := exists_bound_logPot hg (isCompact_singleton (x := y))
  set F : ℝ → ℂ → ℂ := fun x ζ ↦
    ((2 * Real.log ‖1 - conj ζ * cis x‖ : ℝ) : ℂ) * (g (ζ, y) : ℂ) * ex m x with hF
  have hFm : Measurable (Function.uncurry F) := by
    have hgm : Measurable fun p : ℝ × ℂ ↦ g (p.2, y) :=
      (hg.comp (continuous_snd.prodMk continuous_const)).measurable
    have h1 : Measurable fun p : ℝ × ℂ ↦ 2 * Real.log ‖1 - conj p.2 * cis p.1‖ := by fun_prop
    exact ((Complex.measurable_ofReal.comp h1).mul (Complex.measurable_ofReal.comp hgm)).mul
      ((continuous_ex m).comp continuous_fst).measurable
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (ball (0 : ℂ) 1))) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod (integrable_logBound C))
      hFm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_ball)).2 (ae_of_all _ ?_)
    intro p hp
    simp only [Function.uncurry, hF, one_mul]
    rw [norm_mul, norm_mul, norm_ex, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul (norm_one_sub_conj_mul_cis hp.2 _).2 (hC _ hp.2 _ rfl) (norm_nonneg _)
      (by have := Real.log_nonneg (one_le_two (α := ℝ)); positivity)
  have hsw : ∫ x in (0)..(2 * π), ∫ ζ in ball (0 : ℂ) 1, F x ζ
      = ∫ ζ in ball (0 : ℂ) 1, ∫ x in (0)..(2 * π), F x ζ := by
    simp only [intervalIntegral.integral_of_le h2π]
    exact integral_integral_swap hi
  have e1 : ∀ x, (logPot g x y : ℂ) * ex m x = ∫ ζ in ball (0 : ℂ) 1, F x ζ := fun x ↦ by
    rw [logPot, ← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    simp only [hF]; push_cast; ring
  have e2 : ∀ ζ, cf (fun x ↦ ((2 * Real.log ‖1 - conj ζ * cis x‖ : ℝ) : ℂ)) m * (g (ζ, y) : ℂ)
      = (2 * (π : ℂ))⁻¹ * ∫ x in (0)..(2 * π), F x ζ := fun ζ ↦ by
    rw [cf, avg, mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hF]; ring
  rw [integral_congr_ae (ae_of_all _ e2), integral_const_mul, ← hsw]
  simp only [cf, avg, e1]

/-- The coefficients of the logarithmic potential of `Δv`. -/
theorem cf_logPot {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) {g : ℂ × ℝ → ℝ} (hg : Continuous g)
    (y : ℝ) (hgv : ∀ ζ, g (ζ, y) = Δ v ζ) (m : ℤ) :
    cf (fun x ↦ (((2 * π)⁻¹ * logPot g x y : ℝ) : ℂ)) m
      = if m = 0 then 0 else cf (fun x ↦ (v (cis x) : ℂ)) m
        - cf (fun x ↦ (fderiv ℝ v (cis x) (cis x) : ℂ)) m / (m.natAbs : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e0 : (fun x ↦ (((2 * π)⁻¹ * logPot g x y : ℝ) : ℂ))
      = fun x ↦ (2 * (π : ℂ))⁻¹ * (logPot g x y : ℂ) := by
    funext x; push_cast; ring
  rw [e0, cf_const_mul, cf_logPot_fubini hg]
  simp only [hgv]
  rw [setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ by rw [cf_two_log hζ m]]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ m = -(k : ℤ) := ⟨(-m).toNat, by omega, by omega⟩
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h := integral_conj_pow_mul_laplacian hv hk
    have h' := congrArg conj h
    rw [← integral_conj] at h'
    simp only [map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal, map_sub, map_natCast,
      map_ofNat] at h'
    rw [conj_cf_ofReal (fun θ ↦ fderiv ℝ v (cis θ) (cis θ)), conj_cf_ofReal (fun θ ↦ v (cis θ))]
      at h'
    rw [ite_eq_right (by omega), Int.natAbs_neg, Int.natAbs_natCast]
    have e : ∀ ζ : ℂ, ((if 1 ≤ -(k : ℤ) then -(conj ζ ^ (-(k : ℤ)).toNat / (-(k : ℤ) : ℤ)) else 0)
          + (if 1 ≤ - -(k : ℤ) then -(ζ ^ (- -(k : ℤ)).toNat / (- -(k : ℤ) : ℤ)) else 0))
        * (Δ v ζ : ℂ) = -(k : ℂ)⁻¹ * (ζ ^ k * (Δ v ζ : ℂ)) := fun ζ ↦ by
      rw [ite_eq_right (by omega), ite_eq_left (by omega), neg_neg, Int.toNat_natCast, zero_add]
      push_cast; ring
    simp only [e, integral_const_mul]
    rw [h']
    field_simp
    ring
  · have e : ∀ ζ : ℂ, ((if 1 ≤ (0 : ℤ) then -(conj ζ ^ (0 : ℤ).toNat / (0 : ℤ)) else 0)
          + (if 1 ≤ -(0 : ℤ) then -(ζ ^ (-(0 : ℤ)).toNat / (-(0 : ℤ) : ℤ)) else 0))
        * (Δ v ζ : ℂ) = 0 := fun ζ ↦ by simp
    simp only [e, integral_zero, mul_zero, ite_true]
  · obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ m = (k : ℤ) := ⟨m.toNat, by omega, by omega⟩
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h := integral_conj_pow_mul_laplacian hv hk
    rw [ite_eq_right (by omega), Int.natAbs_natCast]
    have e : ∀ ζ : ℂ, ((if 1 ≤ (k : ℤ) then -(conj ζ ^ (k : ℤ).toNat / (k : ℤ)) else 0)
          + (if 1 ≤ -(k : ℤ) then -(ζ ^ (-(k : ℤ)).toNat / (-(k : ℤ) : ℤ)) else 0))
        * (Δ v ζ : ℂ) = -(k : ℂ)⁻¹ * (conj ζ ^ k * (Δ v ζ : ℂ)) := fun ζ ↦ by
      rw [ite_eq_left (by omega), ite_eq_right (by omega), Int.toNat_natCast, add_zero]
      push_cast; ring
    simp only [e, integral_const_mul]
    rw [h]
    field_simp
    ring

end Tesi.Bounded
