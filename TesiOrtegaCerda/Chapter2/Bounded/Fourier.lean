/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Fourier coefficients of `2π`-periodic functions

Elementary facts used in Lemma 2.5: integration by parts, convolution, uniqueness for continuous
functions, and the coefficients of `log (1 - w e^{iθ})`, `|w| ≤ 1`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Tesi.Bounded

/-- The mean over a period. -/
noncomputable def avg (f : ℝ → ℂ) : ℂ := (2 * (π : ℂ))⁻¹ * ∫ θ in (0)..(2 * π), f θ

/-- The exponential `e^{-imθ}`. -/
noncomputable def ex (m : ℤ) (θ : ℝ) : ℂ := Complex.exp (-(m * θ * Complex.I))

/-- The Fourier coefficient of `f` of order `m`. -/
noncomputable def cf (f : ℝ → ℂ) (m : ℤ) : ℂ := avg fun θ ↦ f θ * ex m θ

variable {f g : ℝ → ℂ} {m : ℤ}

@[fun_prop]
theorem continuous_ex (m : ℤ) : Continuous (ex m) := by unfold ex; fun_prop

theorem norm_ex (m : ℤ) (θ : ℝ) : ‖ex m θ‖ = 1 := by
  rw [ex, Complex.norm_exp]; simp

theorem ex_add (m : ℤ) (a b : ℝ) : ex m (a + b) = ex m a * ex m b := by
  rw [ex, ex, ex, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ex_periodic (m : ℤ) : Function.Periodic (ex m) (2 * π) := by
  intro θ
  rw [ex_add]
  have : ex m (2 * π) = 1 := by
    rw [ex, ← Complex.exp_int_mul_two_pi_mul_I (-m)]; congr 1; push_cast; ring
  rw [this, mul_one]

theorem conj_ex (m : ℤ) (θ : ℝ) : conj (ex m θ) = ex (-m) θ := by
  rw [ex, ex, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

theorem ex_mul_ex (m n : ℤ) (θ : ℝ) : ex m θ * ex n θ = ex (m + n) θ := by
  rw [ex, ex, ex, ← Complex.exp_add]; congr 1; push_cast; ring

theorem hasDerivAt_ex (m : ℤ) (θ : ℝ) :
    HasDerivAt (ex m) (-(m * Complex.I) * ex m θ) θ := by
  have h : HasDerivAt (fun θ : ℝ ↦ -(m * θ * Complex.I)) (-(m * Complex.I)) θ := by
    simpa using (((hasDerivAt_id θ).ofReal_comp.const_mul (m : ℂ)).mul_const Complex.I).fun_neg
  exact h.cexp.congr_deriv (mul_comm _ _)

theorem avg_add (hf : IntervalIntegrable f volume 0 (2 * π))
    (hg : IntervalIntegrable g volume 0 (2 * π)) :
    avg (fun θ ↦ f θ + g θ) = avg f + avg g := by
  simp only [avg, intervalIntegral.integral_add hf hg, mul_add]

theorem avg_sub (hf : IntervalIntegrable f volume 0 (2 * π))
    (hg : IntervalIntegrable g volume 0 (2 * π)) :
    avg (fun θ ↦ f θ - g θ) = avg f - avg g := by
  simp only [avg, intervalIntegral.integral_sub hf hg, mul_sub]

theorem avg_const_mul (c : ℂ) (f : ℝ → ℂ) : avg (fun θ ↦ c * f θ) = c * avg f := by
  simp only [avg, intervalIntegral.integral_const_mul]; ring

theorem avg_mul_const (c : ℂ) (f : ℝ → ℂ) : avg (fun θ ↦ f θ * c) = avg f * c := by
  simp only [avg, intervalIntegral.integral_mul_const]; ring

theorem conj_avg (f : ℝ → ℂ) : conj (avg f) = avg fun θ ↦ conj (f θ) := by
  have h : ∫ θ in (0)..(2 * π), conj (f θ) = conj (∫ θ in (0)..(2 * π), f θ) := by
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * π by positivity)]
    exact integral_conj
  have e : conj ((2 * (π : ℂ))⁻¹) = (2 * (π : ℂ))⁻¹ := by
    rw [map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]
  simp only [avg, h, map_mul, e]

theorem cf_conj (f : ℝ → ℂ) (m : ℤ) : cf (fun θ ↦ conj (f θ)) m = conj (cf f (-m)) := by
  rw [cf, cf, conj_avg]
  congr 1; funext θ
  rw [map_mul, conj_ex, neg_neg]

theorem cf_add (hf : IntervalIntegrable f volume 0 (2 * π))
    (hg : IntervalIntegrable g volume 0 (2 * π)) (m : ℤ) :
    cf (fun θ ↦ f θ + g θ) m = cf f m + cf g m := by
  simp only [cf, add_mul]
  exact avg_add (hf.mul_continuousOn (continuous_ex m).continuousOn)
    (hg.mul_continuousOn (continuous_ex m).continuousOn)

theorem cf_sub (hf : IntervalIntegrable f volume 0 (2 * π))
    (hg : IntervalIntegrable g volume 0 (2 * π)) (m : ℤ) :
    cf (fun θ ↦ f θ - g θ) m = cf f m - cf g m := by
  simp only [cf, sub_mul]
  exact avg_sub (hf.mul_continuousOn (continuous_ex m).continuousOn)
    (hg.mul_continuousOn (continuous_ex m).continuousOn)

theorem cf_const_mul (c : ℂ) (f : ℝ → ℂ) (m : ℤ) : cf (fun θ ↦ c * f θ) m = c * cf f m := by
  simp only [cf, mul_assoc]; exact avg_const_mul c _

theorem cf_mul_const (c : ℂ) (f : ℝ → ℂ) (m : ℤ) : cf (fun θ ↦ f θ * c) m = cf f m * c := by
  simp only [mul_comm _ c]; exact cf_const_mul c f m

theorem norm_cf_le {C : ℝ} (h : ∀ θ, ‖f θ‖ ≤ C) (m : ℤ) : ‖cf f m‖ ≤ C := by
  have h1 : ‖∫ θ in (0)..(2 * π), f θ * ex m θ‖ ≤ C * |2 * π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ by
      rw [norm_mul, norm_ex, mul_one]; exact h θ
  rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * π)] at h1
  have e : ‖((2 * π : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  rw [cf, avg, norm_mul, e, inv_mul_le_iff₀ (by positivity), mul_comm _ C]
  exact h1

/-- Integration by parts. -/
theorem cf_deriv {f' : ℝ → ℂ} (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hc : Continuous f')
    (hp : Function.Periodic f (2 * π)) (m : ℤ) : cf f' m = m * Complex.I * cf f m := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun θ ↦ (hf θ).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun θ _ ↦ (hf θ).mul (hasDerivAt_ex m θ))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have e1 : f (2 * π) = f 0 := by simpa using hp 0
  have e2 : ex m (2 * π) = ex m 0 := by simpa using ex_periodic m 0
  simp only [Pi.mul_apply, e1, e2, sub_self] at h
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  have e3 : ∫ θ in (0)..(2 * π), f θ * (-(m * Complex.I) * ex m θ)
      = -(m * Complex.I) * ∫ θ in (0)..(2 * π), f θ * ex m θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [e3] at h
  simp only [cf, avg]
  linear_combination (2 * π : ℂ)⁻¹ * h

/-- A continuous periodic function with vanishing Fourier coefficients is zero. -/
theorem eq_zero_of_cf_eq_zero (hc : Continuous f) (hp : Function.Periodic f (2 * π))
    (h : ∀ m, cf f m = 0) (θ : ℝ) : f θ = 0 := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  set F : C(AddCircle (2 * π), ℂ) := ⟨hp.lift, hc.quotient_liftOn' _⟩
  have h0 : AddCircle.fourierCoeff F = 0 := by
    funext n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral F n 0, zero_add]
    have e : ∫ x in (0)..(2 * π), AddCircle.fourier (-n) (x : AddCircle (2 * π)) • F x
        = ∫ x in (0)..(2 * π), f x * ex n x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have e1 : F (x : AddCircle (2 * π)) = f x := hp.lift_coe x
      have e2 : AddCircle.fourier (-n) (x : AddCircle (2 * π)) = ex n x := by
        rw [AddCircle.fourier_coe_apply, ex]
        congr 1
        push_cast
        field_simp
      simp only [e1, e2, smul_eq_mul, mul_comm]
    have h' := h n
    rw [cf, avg, mul_eq_zero] at h'
    rcases h' with h' | h'
    · exact absurd h' (inv_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)))
    · rw [e, h', smul_zero]; rfl
  have hs : Summable (AddCircle.fourierCoeff F) := by rw [h0]; exact summable_zero
  have := AddCircle.hasSum_fourier_series_apply_of_summable hs (θ : AddCircle (2 * π))
  simp only [h0, Pi.zero_apply, zero_smul] at this
  have e1 : F (θ : AddCircle (2 * π)) = f θ := hp.lift_coe θ
  rw [e1] at this
  exact this.unique hasSum_zero

/-! ### The coefficients of the logarithm -/

theorem avg_ex (m : ℤ) : avg (ex m) = if m = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    have e : ex 0 = fun _ ↦ 1 := by funext θ; simp [ex]
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [avg, e, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    field_simp
  · have := cf_deriv (f := fun _ ↦ (1 : ℂ)) (f' := fun _ ↦ 0) (fun θ ↦ hasDerivAt_const θ 1)
      continuous_const (fun _ ↦ rfl) m
    simp only [cf, zero_mul, one_mul] at this
    have h0 : avg (fun _ ↦ (0 : ℂ)) = 0 := by simp [avg]
    rw [h0, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (mul_ne_zero (Int.cast_ne_zero.2 h) Complex.I_ne_zero)

private theorem cf_log_of_lt {w : ℂ} (hw : ‖w‖ < 1) (m : ℤ) :
    cf (fun θ ↦ Complex.log (1 - w * ex (-1) θ)) m = if 1 ≤ m then -(w ^ m.toNat / m) else 0 := by
  have hn : ∀ θ, ‖w * ex (-1) θ‖ = ‖w‖ := fun θ ↦ by rw [norm_mul, norm_ex, mul_one]
  have hser : ∀ θ, HasSum (fun j : ℕ ↦ (w * ex (-1) θ) ^ j / j * ex m θ)
      (-Complex.log (1 - w * ex (-1) θ) * ex m θ) := fun θ ↦
    (Complex.hasSum_taylorSeries_neg_log ((hn θ).trans_lt hw)).mul_right _
  have h1 := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 2 * π) (μ := volume)
    (F := fun (j : ℕ) θ ↦ (w * ex (-1) θ) ^ j / j * ex m θ)
    (fun (j : ℕ) _ ↦ ‖w‖ ^ j)
    (fun j ↦ (by fun_prop : Continuous fun θ ↦
      (w * ex (-1) θ) ^ j / j * ex m θ).aestronglyMeasurable)
    (fun j ↦ ae_of_all _ fun θ _ ↦ by
      rw [norm_mul, norm_div, norm_pow, hn, norm_ex, mul_one, Complex.norm_natCast]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · exact div_le_self (by positivity) (by exact_mod_cast hj))
    (ae_of_all _ fun _ _ ↦ summable_geometric_of_lt_one (norm_nonneg _) hw)
    intervalIntegrable_const (ae_of_all _ fun θ _ ↦ hser θ)
  have h2 : HasSum (fun j : ℕ ↦ w ^ j / j * (if (j : ℤ) = m then 1 else 0))
      (-cf (fun θ ↦ Complex.log (1 - w * ex (-1) θ)) m) := by
    have h3 := h1.mul_left ((2 * π : ℂ)⁻¹)
    have e : -cf (fun θ ↦ Complex.log (1 - w * ex (-1) θ)) m
        = (2 * π : ℂ)⁻¹ * ∫ θ in (0)..(2 * π), -Complex.log (1 - w * ex (-1) θ) * ex m θ := by
      simp only [cf, avg, neg_mul, intervalIntegral.integral_neg, mul_neg]
    rw [e]
    refine h3.congr_fun fun j ↦ ?_
    have e1 : ∀ θ, (w * ex (-1) θ) ^ j / j * ex m θ = w ^ j / j * ex (m - j) θ := by
      intro θ
      have e2 : ex (-1) θ ^ j = ex (-j) θ := by
        rw [ex, ex, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
      rw [mul_pow, e2, sub_eq_neg_add, ← ex_mul_ex]
      ring
    have h4 := avg_ex (m - j)
    rw [avg] at h4
    simp only [e1, intervalIntegral.integral_const_mul]
    rw [mul_left_comm, h4]
    simp only [sub_eq_zero, eq_comm]
  split_ifs with hm
  · have hmn : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by lia)
    have h5 := h2.unique (hasSum_single m.toNat fun j hj ↦ by
      rw [ite_eq_right (fun h ↦ hj (by lia)), mul_zero])
    rw [ite_eq_left hmn, mul_one] at h5
    have e : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast congrArg (Int.cast (R := ℂ)) hmn
    rw [e] at h5
    linear_combination -h5
  · have h5 : -cf (fun θ ↦ Complex.log (1 - w * ex (-1) θ)) m = 0 := by
      refine h2.unique (hasSum_zero.congr_fun fun j ↦ ?_)
      split_ifs with h
      · have : j = 0 := by lia
        simp [this]
      · rw [mul_zero]
    linear_combination -h5

theorem norm_one_sub_le_two_mul {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    ‖1 - w‖ ≤ 2 * ‖1 - r * w‖ := by
  have h1 : 1 - r ≤ ‖1 - r * w‖ := by
    have := norm_sub_norm_le 1 ((r : ℂ) * w)
    rwa [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hw, mul_one] at this
  have h2 : ‖(r : ℂ) * w - w‖ = 1 - r := by
    rw [show (r : ℂ) * w - w = -((1 - r : ℝ) : ℂ) * w by push_cast; ring, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), hw, mul_one]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (r * w) w
  linarith

theorem intervalIntegrable_log_norm_one_sub :
    IntervalIntegrable (fun θ ↦ Real.log ‖1 - ex (-1) θ‖) volume 0 (2 * π) := by
  have h : CircleIntegrable (fun z : ℂ ↦ Real.log ‖1 - z‖) 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun z : ℂ ↦ 1 - z)
      (fun z _ ↦ (analyticAt_const.sub analyticAt_id).meromorphicAt)
  refine h.congr fun θ _ ↦ ?_
  have e : circleMap 0 1 θ = ex (-1) θ := by
    rw [circleMap_zero, ex]; push_cast; rw [one_mul]; congr 1; ring
  simp only [e]

private theorem norm_log_le {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1) : ‖Complex.log (1 - r * w)‖ ≤ |Real.log ‖1 - w‖| + Real.log 2 + π := by
  have hpos : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw1.symm)
  have h2 := norm_one_sub_le_two_mul hw hr0 hr
  have hpos' : 0 < ‖1 - r * w‖ := by linarith
  have hle : ‖1 - r * w‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hw, mul_one]; linarith
  have h3 : |Real.log ‖1 - r * w‖| ≤ |Real.log ‖1 - w‖| + Real.log 2 := by
    have := Real.log_nonneg (one_le_two (α := ℝ))
    have h4 : Real.log ‖1 - w‖ ≤ Real.log 2 + Real.log ‖1 - r * w‖ := by
      rw [← Real.log_mul two_ne_zero hpos'.ne']; exact Real.log_le_log hpos h2
    have h5 := Real.log_le_log hpos' hle
    have h6 := neg_abs_le (Real.log ‖1 - w‖)
    have h7 := abs_nonneg (Real.log ‖1 - w‖)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  exact add_le_add h3 (Complex.abs_arg_le_pi _)

theorem intervalIntegrable_log_one_sub_ex :
    IntervalIntegrable (fun θ ↦ Complex.log (1 - ex (-1) θ)) volume 0 (2 * π) := by
  have hb : IntervalIntegrable
      (fun θ ↦ |Real.log ‖1 - ex (-1) θ‖| + Real.log 2 + π) volume 0 (2 * π) :=
    (intervalIntegrable_log_norm_one_sub.abs.add intervalIntegrable_const).add
      intervalIntegrable_const
  refine hb.mono_fun' (Complex.measurable_log.comp
    (measurable_const.sub (continuous_ex _).measurable)).aestronglyMeasurable ?_
  have hne : ∀ᵐ θ ∂volume.restrict (uIoc (0 : ℝ) (2 * π)), ex (-1) θ ≠ 1 := by
    rw [uIoc_of_le (by positivity), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ h
    rw [ex, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h1 : θ = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have h2 : (0 : ℝ) < n := by
      have := hθ.1; rw [h1] at this; exact pos_of_mul_pos_left this (by positivity)
    have h3 : (n : ℝ) < 1 := by
      have := hθ.2; rw [h1] at this
      exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (by positivity)
    have h4 : 0 < n := by exact_mod_cast h2
    have h5 : n < 1 := by exact_mod_cast h3
    lia
  filter_upwards [hne] with θ hθ
  simpa using norm_log_le (norm_ex _ _) hθ zero_le_one le_rfl

/-- The Fourier coefficients of `log (1 - w e^{iθ})`, `|w| ≤ 1`. -/
theorem cf_log {w : ℂ} (hw : ‖w‖ ≤ 1) (m : ℤ) :
    cf (fun θ ↦ Complex.log (1 - w * ex (-1) θ)) m = if 1 ≤ m then -(w ^ m.toNat / m) else 0 := by
  rcases hw.lt_or_eq with hw | hw
  · exact cf_log_of_lt hw m
  -- reduce to `w = 1` by a translation, then let the radius tend to `1`
  have key : cf (fun θ ↦ Complex.log (1 - ex (-1) θ)) m
      = if 1 ≤ m then -(1 / (m : ℂ)) else 0 := by
    set r : ℕ → ℝ := fun k ↦ 1 - 1 / (k + 1) with hr
    have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by
      have : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      simp only [hr]; linarith
    have hr1 : ∀ k, r k < 1 := fun k ↦ by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      simp only [hr]; linarith
    have hrt : Tendsto r atTop (𝓝 1) := by
      simpa [hr] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
    have hlim : Tendsto (fun k ↦ cf (fun θ ↦ Complex.log (1 - (r k : ℂ) * ex (-1) θ)) m) atTop
        (𝓝 (cf (fun θ ↦ Complex.log (1 - ex (-1) θ)) m)) := by
      refine (Tendsto.const_mul _ ?_)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun θ ↦ |Real.log ‖1 - ex (-1) θ‖| + Real.log 2 + π) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun k ↦ ((Complex.measurable_log.comp
          (measurable_const.sub (measurable_const.mul (continuous_ex _).measurable))).mul
          (continuous_ex _).measurable).aestronglyMeasurable
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards [Measure.ae_ne volume (2 * π)] with θ hθ hθm
        rw [uIoc_of_le (by positivity)] at hθm
        have hne : ex (-1) θ ≠ 1 := by
          intro h
          rw [ex, Complex.exp_eq_one_iff] at h
          obtain ⟨n, hn⟩ := h
          have h1 : θ = n * (2 * π) := by simpa using congrArg Complex.im hn
          have h2 : (0 : ℝ) < n := by
            have := hθm.1; rw [h1] at this; exact pos_of_mul_pos_left this (by positivity)
          have h3 : (n : ℝ) < 1 := by
            have := lt_of_le_of_ne hθm.2 hθ; rw [h1] at this
            exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (by positivity)
          have h4 : 0 < n := by exact_mod_cast h2
          have h5 : n < 1 := by exact_mod_cast h3
          lia
        rw [norm_mul, norm_ex, mul_one]
        exact norm_log_le (norm_ex _ _) hne (hr0 k) (hr1 k).le
      · exact (intervalIntegrable_log_norm_one_sub.abs.add intervalIntegrable_const).add
          intervalIntegrable_const
      · filter_upwards [Measure.ae_ne volume (2 * π)] with θ hθ hθm
        rw [uIoc_of_le (by positivity)] at hθm
        have hne : 1 - ex (-1) θ ∈ Complex.slitPlane := by
          have hn1 : ex (-1) θ ≠ 1 := by
            intro h
            rw [ex, Complex.exp_eq_one_iff] at h
            obtain ⟨n, hn⟩ := h
            have h1 : θ = n * (2 * π) := by simpa using congrArg Complex.im hn
            have h2 : (0 : ℝ) < n := by
              have := hθm.1; rw [h1] at this; exact pos_of_mul_pos_left this (by positivity)
            have h3 : (n : ℝ) < 1 := by
              have := lt_of_le_of_ne hθm.2 hθ; rw [h1] at this
              exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (by positivity)
            have h4 : 0 < n := by exact_mod_cast h2
            have h5 : n < 1 := by exact_mod_cast h3
            lia
          refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
          rw [Complex.sub_re, Complex.one_re, sub_pos]
          have hn := norm_ex (-1) θ
          refine lt_of_le_of_ne ((Complex.re_le_norm _).trans hn.le) fun h ↦ hn1 ?_
          have h2 := Complex.sq_norm (ex (-1) θ)
          rw [hn, Complex.normSq_apply, h] at h2
          have h3 : (ex (-1) θ).im = 0 := mul_self_eq_zero.1 (by linarith)
          exact Complex.ext h h3
        have ht : Tendsto (fun k ↦ 1 - (r k : ℂ) * ex (-1) θ) atTop (𝓝 (1 - ex (-1) θ)) := by
          have := ((Complex.continuous_ofReal.tendsto 1).comp hrt).mul_const (ex (-1) θ)
          simpa using this.const_sub (1 : ℂ)
        exact (((continuousAt_clog hne).tendsto.comp ht).mul_const _)
    refine tendsto_nhds_unique hlim ?_
    have e : ∀ k, cf (fun θ ↦ Complex.log (1 - (r k : ℂ) * ex (-1) θ)) m
        = if 1 ≤ m then -((r k : ℂ) ^ m.toNat / m) else 0 := fun k ↦ by
      refine cf_log_of_lt ?_ m
      rw [Complex.norm_real, Real.norm_of_nonneg (hr0 k)]; exact hr1 k
    simp only [e]
    split_ifs
    · have := (((Complex.continuous_ofReal.tendsto 1).comp hrt).pow m.toNat).div_const (m : ℂ)
      simpa using this.neg
    · exact tendsto_const_nhds
  obtain ⟨α, rfl⟩ : ∃ α : ℝ, w = ex (-1) α := by
    obtain ⟨α, hα⟩ := (Complex.norm_eq_one_iff w).1 hw
    exact ⟨α, by rw [← hα, ex]; congr 1; push_cast; ring⟩
  have hper : Function.Periodic (fun θ ↦ Complex.log (1 - ex (-1) θ) * ex m θ) (2 * π) :=
    fun θ ↦ by simp only [ex_periodic (-1) θ, ex_periodic m θ]
  have e : (fun θ ↦ Complex.log (1 - ex (-1) α * ex (-1) θ) * ex m θ)
      = fun θ ↦ (Complex.log (1 - ex (-1) (α + θ)) * ex m (α + θ)) * ex (-m) α := by
    funext θ
    rw [ex_add, ex_add, mul_assoc, mul_right_comm (ex m α), ex_mul_ex, add_neg_cancel]
    simp [ex]
  have hshift : cf (fun θ ↦ Complex.log (1 - ex (-1) α * ex (-1) θ)) m
      = cf (fun θ ↦ Complex.log (1 - ex (-1) θ)) m * ex (-m) α := by
    rw [cf, cf, e, avg_mul_const]
    congr 1
    unfold avg
    congr 1
    rw [intervalIntegral.integral_comp_add_left
      (fun θ ↦ Complex.log (1 - ex (-1) θ) * ex m θ), add_zero]
    simpa using hper.intervalIntegral_add_eq α 0
  rw [hshift, key]
  split_ifs with hm
  · have hmn : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by lia)
    have e2 : ex (-1) α ^ m.toNat = ex (-m) α := by
      rw [ex, ex, ← Complex.exp_natCast_mul]
      congr 1
      have : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast congrArg (Int.cast (R := ℂ)) hmn
      rw [this]; push_cast; ring
    rw [e2]; ring
  · rw [zero_mul]

end Tesi.Bounded
