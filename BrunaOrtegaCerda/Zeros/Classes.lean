/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Zeros.Jensen
import BrunaOrtegaCerda.Basic

/-!
# The classes `𝒜_p ⊂ ℬ_p ⊂ 𝒲_p` and `𝒜_1 = 𝒲_1` (M15, §5, p. 586)

See `blueprint/M15_Theorem51.md`, §2.

* `MemA.memB`, `MemB.memW` (`p ≥ 1`): the "obvious inclusions".
* `memW_iff_abs_log`: "`log⁺ |f|` can be replaced by `|log |f||` in the definition of `𝒲_p`"
  (Jensen's lower bound `⨍_{|z|=r} log |f| ≥ m log r + C` and `∫₀¹ log(1/r)^p dr < ∞`).
* `memA_one_iff_memW_one`: `𝒜_1 = 𝒲_1` (the case `p = 1` and polar coordinates).
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace BrOC

variable {p : ℝ} {f : ℂ → ℂ}

/-! ## Helpers -/

namespace Zeros

theorem sphere_subset_disc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : sphere (0 : ℂ) |r| ⊆ disc := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  rw [mem_ball_zero_iff, hz, abs_of_pos hr.1]
  exact hr.2

theorem circleMap_mem_disc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) : circleMap 0 r t ∈ disc :=
  sphere_subset_disc hr (circleMap_mem_sphere' 0 r t)

theorem meromorphicOn_sphere (hf : DifferentiableOn ℂ f disc) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    MeromorphicOn f (sphere 0 |r|) :=
  ((hf.analyticOnNhd isOpen_ball).mono (sphere_subset_disc hr)).meromorphicOn

theorem circleIntegrable_posLog (hf : DifferentiableOn ℂ f disc) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : CircleIntegrable (fun z ↦ Real.posLog ‖f z‖) 0 r :=
  (meromorphicOn_sphere hf hr).circleIntegrable_posLog_norm

theorem circleIntegrable_log (hf : DifferentiableOn ℂ f disc) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : CircleIntegrable (fun z ↦ Real.log ‖f z‖) 0 r :=
  (meromorphicOn_sphere hf hr).circleIntegrable_log_norm

theorem circleIntegrable_abs_log (hf : DifferentiableOn ℂ f disc) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : CircleIntegrable (fun z ↦ |Real.log ‖f z‖|) 0 r :=
  (circleIntegrable_log hf hr).abs

/-- Polar coordinates for `Φ ∘ f` on `𝔻`, `Φ` measurable. -/
theorem lintegral_disc_comp_eq (hf : DifferentiableOn ℂ f disc) {Φ : ℂ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ z in disc, Φ (f z) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ t in Ioc 0 (2 * Real.pi), Φ (f (circleMap 0 r t)) := by
  classical
  set f' : ℂ → ℂ := disc.piecewise f (fun _ ↦ 0) with hf'
  have hmeas : Measurable f' :=
    ContinuousOn.measurable_piecewise hf.continuousOn continuousOn_const measurableSet_ball
  calc ∫⁻ z in disc, Φ (f z) = ∫⁻ z in disc, Φ (f' z) :=
        setLIntegral_congr_fun measurableSet_ball fun z hz ↦ by simp [hf', hz]
    _ = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ t in Ioc 0 (2 * Real.pi), Φ (f' (circleMap 0 r t)) :=
        OC.lintegral_ball_eq_lintegral_circle 0 1 (hΦ.comp hmeas)
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        congr 1
        refine lintegral_congr fun t ↦ ?_
        simp [hf', circleMap_mem_disc hr t]

theorem continuous_comp_circleMap (hf : DifferentiableOn ℂ f disc) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : Continuous fun t : ℝ ↦ f (circleMap 0 r t) :=
  hf.continuousOn.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_disc hr)

end Zeros

open Zeros

/-- `𝒜_p ⊂ ℬ_p`. -/
theorem MemA.memB (h : MemA p f) : MemB p f := by
  obtain ⟨hd, hz, hL⟩ := h
  refine ⟨hd, hz, ?_⟩
  have hm : AEStronglyMeasurable (fun z ↦ Real.posLog ‖f z‖) (volume.restrict disc) :=
    (Real.continuous_posLog.measurable.comp_aemeasurable
      (hd.continuousOn.aemeasurable measurableSet_ball).norm).aestronglyMeasurable
  refine hL.mono hm (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg Real.posLog_nonneg, Real.norm_eq_abs]
  exact max_le (abs_nonneg _) (le_abs_self _)

/-- `ℬ_p ⊂ 𝒲_p` for `p ≥ 1`. -/
theorem MemB.memW (hp : 1 ≤ p) (h : MemB p f) : MemW p f := by
  obtain ⟨hd, hz, hL⟩ := h
  refine ⟨hd, hz, ?_⟩
  have hp0 : 0 < p := by linarith
  -- finiteness of `∫⁻_𝔻 (log⁺|f|)^p`
  have hT : ∫⁻ z in disc, ENNReal.ofReal (Real.posLog ‖f z‖) ^ p < ∞ := by
    have h1 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hL.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    simpa [Real.eNorm_eq_ofReal Real.posLog_nonneg] using h1
  have hΦ : Measurable fun w : ℂ ↦ ENNReal.ofReal (Real.posLog ‖w‖) ^ p :=
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_posLog.measurable.comp measurable_norm)).pow_const p
  rw [lintegral_disc_comp_eq hd hΦ] at hT
  -- bound on the small disc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), Real.posLog ‖f z‖ ≤ M := by
    have hc : ContinuousOn (fun z ↦ Real.posLog ‖f z‖) (closedBall (0 : ℂ) (1 / 2)) :=
      Real.continuous_posLog.comp_continuousOn
        ((hd.continuousOn.mono (closedBall_subset_ball (by norm_num))).norm)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hc
    exact ⟨C, fun z hz ↦ (le_abs_self _).trans (by simpa using hC z hz)⟩
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi * M) ^ p
  set B : ℝ≥0∞ := 2 * ENNReal.ofReal (2 * Real.pi) ^ (p - 1) with hB
  have hBtop : B ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  have hpt : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖) ^ p ≤
        A + B * (ENNReal.ofReal r * ∫⁻ t in Ioc 0 (2 * Real.pi),
          (fun w : ℂ ↦ ENNReal.ofReal (Real.posLog ‖w‖) ^ p) (f (circleMap 0 r t))) := by
    intro r hr
    have hbr := ofReal_intervalIntegral_eq_lintegral_circle (g := fun z ↦ Real.posLog ‖f z‖)
      (circleIntegrable_posLog hd hr) (fun _ _ ↦ Real.posLog_nonneg)
    have hφ : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.posLog ‖f (circleMap 0 r t)‖) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_posLog.comp (continuous_comp_circleMap hd hr).norm).measurable
    by_cases hr2 : r ≤ 1 / 2
    · have hI : ∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖ ≤
          2 * Real.pi * M := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
          (f := fun t : ℝ ↦ Real.posLog ‖f (r * exp (t * I))‖) (C := M) (fun t _ ↦ by
            rw [Real.norm_of_nonneg Real.posLog_nonneg]
            refine hM _ ?_
            simpa [abs_of_pos hr.1] using hr2)
        rw [abs_of_pos (by linarith [Real.pi_pos]), sub_zero] at this
        calc _ ≤ ‖∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖‖ :=
              le_abs_self _
          _ ≤ _ := by linarith
      exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hI) hp0.le).trans le_self_add
    · push Not at hr2
      rw [hbr]
      have hμ : volume (Ioc 0 (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
        simp [Real.volume_Ioc]
      have h1 := lintegral_rpow_le_measure_mul volume (Ioc 0 (2 * Real.pi)) hφ.aemeasurable hp
      rw [hμ] at h1
      refine h1.trans (le_add_left ?_)
      have h2 : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal r := by
        have : ENNReal.ofReal (2 * r) = 2 * ENNReal.ofReal r := by
          rw [ENNReal.ofReal_mul (by norm_num)]; simp
        rw [← this, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal (2 * Real.pi) ^ (p - 1) *
            ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (Real.posLog ‖f (circleMap 0 r t)‖) ^ p
          = ENNReal.ofReal (2 * Real.pi) ^ (p - 1) * 1 *
            ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (Real.posLog ‖f (circleMap 0 r t)‖) ^ p :=
            by rw [mul_one]
        _ ≤ ENNReal.ofReal (2 * Real.pi) ^ (p - 1) * (2 * ENNReal.ofReal r) *
            ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (Real.posLog ‖f (circleMap 0 r t)‖) ^ p :=
            by gcongr
        _ = _ := by simp only [hB]; ring
  calc _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, (A + B * (ENNReal.ofReal r * ∫⁻ t in Ioc 0 (2 * Real.pi),
          (fun w : ℂ ↦ ENNReal.ofReal (Real.posLog ‖w‖) ^ p) (f (circleMap 0 r t)))) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = A * volume (Ioo (0 : ℝ) 1) + B * ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ t in Ioc 0 (2 * Real.pi),
            (fun w : ℂ ↦ ENNReal.ofReal (Real.posLog ‖w‖) ^ p) (f (circleMap 0 r t)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ hBtop]
    _ < ∞ := by
        refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top hBtop.lt_top hT⟩
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) ?_
        simp

/-- `𝒲_p ⊂ 𝒲_1` for `p ≥ 1` (Hölder on `(0, 1)`). -/
theorem MemW.memW_one (hp : 1 ≤ p) (h : MemW p f) : MemW 1 f := by
  obtain ⟨hd, hz, hI⟩ := h
  refine ⟨hd, hz, ?_⟩
  have hle : ∀ x : ℝ≥0∞, x ^ (1 : ℝ) ≤ x ^ p + 1 := fun x ↦ by
    rw [ENNReal.rpow_one]
    by_cases hx : x ≤ 1
    · exact hx.trans le_add_self
    · push Not at hx
      exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le hp).trans' (by rw [ENNReal.rpow_one])
        |>.trans le_self_add
  calc _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1,
        (ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖) ^ p
          + 1) := lintegral_mono fun r ↦ hle _
    _ = (∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖) ^ p)
        + 1 := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        simp
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hI, ENNReal.one_lt_top⟩

namespace Zeros

/-- Circle integrals in the `r e^{it}` and `circleMap` forms agree. -/
theorem integral_circle_eq (g : ℂ → ℝ) (r : ℝ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, g (r * exp (t * I)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, g (circleMap 0 r t) := by
  congr 1
  funext t
  simp [circleMap]

/-- `(a + b)^p ≤ 2^p (a^p + b^p)` in `ℝ≥0∞`, `p ≥ 0`. -/
theorem rpow_add_le_two_mul {p : ℝ} (hp : 0 ≤ p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow h hp
    _ = 2 ^ p * max a b ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ _ := by
        gcongr
        rcases le_total a b with hab | hab
        · rw [max_eq_right hab]; exact le_add_self
        · rw [max_eq_left hab]; exact le_self_add

theorem integral_posLog_le_abs_log (hf : DifferentiableOn ℂ f disc) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖ ≤
      ∫ t in (0 : ℝ)..2 * Real.pi, |Real.log ‖f (r * exp (t * I))‖| := by
  rw [integral_circle_eq (fun z ↦ Real.posLog ‖f z‖),
    integral_circle_eq (fun z ↦ |Real.log ‖f z‖|)]
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (circleIntegrable_posLog hf hr)
    (circleIntegrable_abs_log hf hr) fun t _ ↦ ?_
  exact max_le (abs_nonneg _) (le_abs_self _)

/-- The upper bound for `∫ |log |f||` by Jensen's lower bound. -/
theorem integral_abs_log_le (hf : DifferentiableOn ℂ f disc) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {m : ℕ} {C : ℝ}
    (hmC : m * Real.log r + C ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 r) :
    ∫ t in (0 : ℝ)..2 * Real.pi, |Real.log ‖f (r * exp (t * I))‖| ≤
      2 * (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖) +
        2 * Real.pi * (-(m * Real.log r) + |C|) := by
  rw [integral_circle_eq (fun z ↦ Real.posLog ‖f z‖),
    integral_circle_eq (fun z ↦ |Real.log ‖f z‖|)]
  have e : ∀ t : ℝ, |Real.log ‖f (circleMap 0 r t)‖| =
      2 * Real.posLog ‖f (circleMap 0 r t)‖ - Real.log ‖f (circleMap 0 r t)‖ := fun t ↦ by
    have h1 := Real.abs_log_eq_posLog_add_posLog_inv ‖f (circleMap 0 r t)‖
    have h2 := Real.posLog_sub_posLog_inv (x := ‖f (circleMap 0 r t)‖)
    linarith
  simp_rw [e]
  rw [intervalIntegral.integral_sub
    (((circleIntegrable_posLog hf hr).const_mul 2)) (circleIntegrable_log hf hr),
    intervalIntegral.integral_const_mul]
  rw [Real.circleAverage_def, smul_eq_mul] at hmC
  have h3 : 2 * Real.pi * (m * Real.log r + C) ≤
      ∫ t in (0 : ℝ)..2 * Real.pi, Real.log ‖f (circleMap 0 r t)‖ := by
    have := mul_le_mul_of_nonneg_left hmC (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  have h4 : -C ≤ |C| := neg_le_abs C
  nlinarith [Real.pi_pos]

/-- `∫₀¹ (|C| − m log r)^p dr < ∞` for `p > 0`. -/
theorem lintegral_neg_log_rpow_lt_top {p : ℝ} (hp : 0 < p) (m : ℕ) (C : ℝ) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (-(m * Real.log r) + |C|) ^ p < ∞ := by
  set ε : ℝ := 1 / (2 * p) with hε
  have hε0 : 0 < ε := by positivity
  have hεp : ε * p = 1 / 2 := by rw [hε]; field_simp
  set c₁ : ℝ≥0∞ := 2 ^ p * ENNReal.ofReal (m * (2 * p)) ^ p with hc₁
  set c₂ : ℝ≥0∞ := 2 ^ p * ENNReal.ofReal |C| ^ p with hc₂
  have hpt : ∀ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (-(m * Real.log r) + |C|) ^ p ≤
      c₁ * ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) + c₂ := by
    intro r hr
    have hlog : -Real.log r ≤ r ^ (-ε) / ε := by
      have := Real.log_le_rpow_div (inv_nonneg.2 hr.1.le) hε0
      rwa [Real.log_inv, Real.inv_rpow hr.1.le, ← Real.rpow_neg hr.1.le] at this
    have hx : -(m * Real.log r) + |C| ≤ m * (2 * p) * r ^ (-ε) + |C| := by
      have h1 : (m : ℝ) * (-Real.log r) ≤ m * (r ^ (-ε) / ε) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
      have h2 : (m : ℝ) * (r ^ (-ε) / ε) = m * (2 * p) * r ^ (-ε) := by
        rw [hε]; field_simp
      linarith
    calc ENNReal.ofReal (-(m * Real.log r) + |C|) ^ p
        ≤ ENNReal.ofReal (m * (2 * p) * r ^ (-ε) + |C|) ^ p :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hp.le
      _ ≤ (ENNReal.ofReal (m * (2 * p) * r ^ (-ε)) + ENNReal.ofReal |C|) ^ p :=
          ENNReal.rpow_le_rpow ENNReal.ofReal_add_le hp.le
      _ ≤ 2 ^ p * (ENNReal.ofReal (m * (2 * p) * r ^ (-ε)) ^ p + ENNReal.ofReal |C| ^ p) :=
          rpow_add_le_two_mul hp.le _ _
      _ = c₁ * ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) + c₂ := by
          have key : ENNReal.ofReal (m * (2 * p) * r ^ (-ε)) ^ p =
              ENNReal.ofReal (m * (2 * p)) ^ p * ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp.le,
              ENNReal.ofReal_rpow_of_nonneg (x := r ^ (-ε)) (Real.rpow_nonneg hr.1.le _) hp.le,
              ← Real.rpow_mul hr.1.le, neg_mul, hεp]
          rw [key, hc₁, hc₂, mul_add, mul_assoc]
  have hint : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) < ∞ := by
    have : IntegrableOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)
    exact this.lintegral_lt_top
  have hc₁top : c₁ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (by simp))
      (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
  have hc₂top : c₂ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (by simp))
      (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
  calc _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, (c₁ * ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) + c₂) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = (c₁ * ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)))) + c₂ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hc₁top,
          setLIntegral_const]
        simp
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hc₁top.lt_top hint, hc₂top.lt_top⟩

end Zeros

/-- **`log⁺ |f|` can be replaced by `|log |f||` in the definition of `𝒲_p`** (p. 586). -/
theorem memW_iff_abs_log (hp : 0 ≤ p) :
    MemW p f ↔ DifferentiableOn ℂ f disc ∧ (∃ z ∈ disc, f z ≠ 0) ∧
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, |Real.log ‖f (r * exp (t * I))‖|) ^ p < ∞ := by
  refine ⟨fun ⟨hd, hz, hI⟩ ↦ ⟨hd, hz, ?_⟩, fun ⟨hd, hz, hJ⟩ ↦ ⟨hd, hz, ?_⟩⟩
  · rcases hp.eq_or_lt with rfl | hp0
    · simp
    obtain ⟨m, C, hmC⟩ := exists_circleAverage_log_norm_ge hd hz
    set c : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) ^ p
    have hpt : ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi, |Real.log ‖f (r * exp (t * I))‖|) ^ p ≤
          2 ^ p * (2 ^ p * ENNReal.ofReal
            (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖) ^ p
            + c * ENNReal.ofReal (-(m * Real.log r) + |C|) ^ p) := by
      intro r hr
      refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (integral_abs_log_le hd hr (hmC r hr))) hp0.le).trans ?_
      refine (ENNReal.rpow_le_rpow ENNReal.ofReal_add_le hp0.le).trans ?_
      refine (rpow_add_le_two_mul hp0.le _ _).trans ?_
      gcongr
      · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        simp
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    have hmeasK : Measurable fun r : ℝ ↦ c * ENNReal.ofReal (-(m * Real.log r) + |C|) ^ p := by
      refine measurable_const.mul ?_
      exact (ENNReal.measurable_ofReal.comp
        (((measurable_const.mul Real.measurable_log).neg).add_const _)).pow_const p
    have hcK : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    have h2p : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp)
    calc _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, 2 ^ p * (2 ^ p * ENNReal.ofReal
            (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖) ^ p
            + c * ENNReal.ofReal (-(m * Real.log r) + |C|) ^ p) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = 2 ^ p * (2 ^ p * (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal
            (∫ t in (0 : ℝ)..2 * Real.pi, Real.posLog ‖f (r * exp (t * I))‖) ^ p)
            + c * ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (-(m * Real.log r) + |C|) ^ p) := by
          rw [lintegral_const_mul' _ _ h2p, lintegral_add_right _ hmeasK,
            lintegral_const_mul' _ _ h2p, lintegral_const_mul' _ _ hcK]
      _ < ∞ := by
          refine ENNReal.mul_lt_top h2p.lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
          · exact ENNReal.mul_lt_top h2p.lt_top hI
          · exact ENNReal.mul_lt_top hcK.lt_top (lintegral_neg_log_rpow_lt_top hp0 m C)
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) hJ
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr ↦ ?_)
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (integral_posLog_le_abs_log hd hr)) hp

/-- `𝒲_1 ⊂ 𝒜_1`. -/
theorem MemW.memA_one (h : MemW 1 f) : MemA 1 f := by
  have h' := (memW_iff_abs_log (p := 1) zero_le_one).1 h
  obtain ⟨hd, hz, hJ⟩ := h'
  refine ⟨hd, hz, ?_⟩
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have hm : AEStronglyMeasurable (fun z ↦ Real.log ‖f z‖) (volume.restrict disc) :=
    (Real.measurable_log.comp_aemeasurable
      (hd.continuousOn.aemeasurable measurableSet_ball).norm).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hΦ : Measurable fun w : ℂ ↦ ENNReal.ofReal |Real.log ‖w‖| :=
    ENNReal.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm).abs
  have e : ∀ z : ℂ, ‖Real.log ‖f z‖‖ₑ = (fun w : ℂ ↦ ENNReal.ofReal |Real.log ‖w‖|) (f z) :=
    fun z ↦ by simp [Real.eNorm_eq_ofReal_abs]
  simp_rw [e]
  rw [lintegral_disc_comp_eq hd hΦ]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_) (by simpa using hJ)
  have hbr := ofReal_intervalIntegral_eq_lintegral_circle (g := fun z ↦ |Real.log ‖f z‖|)
    (circleIntegrable_abs_log hd hr) (fun _ _ ↦ abs_nonneg _)
  rw [hbr]
  calc ENNReal.ofReal r * ∫⁻ t in Ioc 0 (2 * Real.pi),
        (fun w : ℂ ↦ ENNReal.ofReal |Real.log ‖w‖|) (f (circleMap 0 r t))
      ≤ 1 * ∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal |Real.log ‖f (circleMap 0 r t)‖| := by
        gcongr
        exact ENNReal.ofReal_le_one.2 hr.2.le
    _ = _ := one_mul _

/-- **`𝒜_1 = 𝒲_1`** (p. 586). -/
theorem memA_one_iff_memW_one : MemA 1 f ↔ MemW 1 f :=
  ⟨fun h ↦ h.memB.memW le_rfl, MemW.memA_one⟩

end BrOC
