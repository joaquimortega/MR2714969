/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Complex.Polar

/-!
# Gauss' formula on discs

For a `C²` function `v` near the closed disc of radius `r`:
`r ∫₀^{2π} ∂_r v(r e^{iθ}) dθ = ∫_{D_r} Δv`, the derivative of the integrals over circles, and
`∫_{D_r} v = (r²/2) ∫₀^{2π} v(r e^{iθ}) dθ - ¼ ∫_{D_r} (r² - |ζ|²) Δv`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Laplacian
open scoped ENNReal Topology Real

namespace Tesi.Bounded

/-- Differentiation under the integral sign over a compact set. -/
theorem hasDerivAt_integral_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] [SecondCountableTopology X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K) {F F' : ℝ → X → ℝ} {a b t₀ : ℝ}
    (ht : t₀ ∈ Ioo a b) (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ K))
    (hF' : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ K))
    (hd : ∀ x ∈ K, ∀ t ∈ Ioo a b, HasDerivAt (F · x) (F' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in K, F t x ∂μ) (∫ x in K, F' t₀ x ∂μ) t₀ := by
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have slice : ∀ {G : ℝ → X → ℝ}, ContinuousOn (Function.uncurry G) (Icc a b ×ˢ K) →
      ∀ t ∈ Icc a b, ContinuousOn (G t) K := fun hG t htm ↦
    hG.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨htm, hx⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hF'
  have hn : Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K) (bound := fun _ ↦ C)
    (F' := F') hn ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
  · filter_upwards [hn] with t htm
    exact (slice hF t (Ioo_subset_Icc_self htm)).aestronglyMeasurable hK.measurableSet
  · exact (slice hF t₀ (Ioo_subset_Icc_self ht)).integrableOn_compact hK
  · exact (slice hF' t₀ (Ioo_subset_Icc_self ht)).aestronglyMeasurable hK.measurableSet
  · refine (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx t htm ↦ ?_)
    exact hC (t, x) ⟨Ioo_subset_Icc_self htm, hx⟩
  · exact (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx t htm ↦ hd x hx t htm)

/-- Continuity of an integral over a compact set with respect to a parameter. -/
theorem continuousOn_integral_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] [SecondCountableTopology X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K) {F : ℝ → X → ℝ} {T : Set ℝ}
    (hT : IsCompact T) (hF : ContinuousOn (Function.uncurry F) (T ×ˢ K)) :
    ContinuousOn (fun t ↦ ∫ x in K, F t x ∂μ) T := by
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := (hT.prod hK).exists_bound_of_continuousOn hF
  refine continuousOn_of_dominated (bound := fun _ ↦ C) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    (integrable_const C) ?_
  · exact (hF.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
      ⟨ht, hx⟩).aestronglyMeasurable hK.measurableSet
  · exact (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx ↦ hC (t, x) ⟨ht, hx⟩)
  · exact (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx ↦
      hF.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hx⟩)

/-- Exchange of two interval integrals of a continuous function. -/
theorem intervalIntegral_swap_of_continuousOn {g : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, g x y = ∫ y in c..d, ∫ x in a..b, g x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem circleMap_zero_eq_smul (r θ : ℝ) : circleMap 0 r θ = r • circleMap 0 1 θ := by
  simp [circleMap, Complex.real_smul]

theorem hasDerivAt_circleMap_radius (θ s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ circleMap 0 s θ) (circleMap 0 1 θ) s := by
  have h : (fun s : ℝ ↦ circleMap 0 s θ) = fun s : ℝ ↦ s • circleMap 0 1 θ :=
    funext fun s ↦ circleMap_zero_eq_smul s θ
  rw [h]
  simpa using (hasDerivAt_id s).smul_const (circleMap 0 1 θ)

theorem norm_circleMap_one (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp

theorem circleMap_mem_ball_of_lt {s R : ℝ} (hs : |s| < R) (θ : ℝ) : circleMap 0 s θ ∈ ball 0 R := by
  simpa [mem_ball_zero_iff] using hs

/-- The Laplacian in an arbitrary orthonormal frame. -/
theorem bilin_frame (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    B e e + B (Complex.I * e) (Complex.I * e) = B 1 1 + B Complex.I Complex.I := by
  have h1 : e = e.re • (1 : ℂ) + e.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have h2 : Complex.I * e = (-e.im) • (1 : ℂ) + e.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have h3 : e.re * e.re + e.im * e.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, he, one_pow]
  rw [h2]
  conv_lhs => arg 1; rw [h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  linear_combination (B 1 1 + B Complex.I Complex.I) * h3

theorem laplacian_eq_fderiv_fderiv (v : ℂ → ℝ) (x : ℂ) :
    Δ v x = fderiv ℝ (fderiv ℝ v) x 1 1 + fderiv ℝ (fderiv ℝ v) x Complex.I Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

theorem laplacian_eq_frame (v : ℂ → ℝ) (x : ℂ) {e : ℂ} (he : ‖e‖ = 1) :
    Δ v x = fderiv ℝ (fderiv ℝ v) x e e
      + fderiv ℝ (fderiv ℝ v) x (Complex.I * e) (Complex.I * e) := by
  rw [bilin_frame _ he, laplacian_eq_fderiv_fderiv]

variable {v : ℂ → ℝ} {R r : ℝ}

theorem hasDerivAt_circle_radius (hv : ContDiffOn ℝ 2 v (ball 0 R)) {s : ℝ} (hs : |s| < R)
    (θ : ℝ) : HasDerivAt (fun s ↦ v (circleMap 0 s θ))
      (fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ)) s := by
  have h1 := hasDerivAt_circleMap_radius θ s
  have h2 : DifferentiableAt ℝ v (circleMap 0 s θ) :=
    (hv.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (circleMap_mem_ball_of_lt hs θ))
  exact h2.hasFDerivAt.comp_hasDerivAt s h1

/-- Continuity of `(s, θ) ↦ g (s e^{iθ})` for `g` continuous on the ball. -/
theorem continuousOn_polar {E : Type*} [TopologicalSpace E] {g : ℂ → E}
    (hg : ContinuousOn g (ball 0 R)) {a b : ℝ} (ha : -R < a) (hb : b < R) (K : Set ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g (circleMap 0 p.1 p.2)) (Icc a b ×ˢ K) := by
  refine hg.comp (by unfold circleMap; fun_prop) fun p hp ↦ circleMap_mem_ball_of_lt ?_ _
  exact abs_lt.2 ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb⟩

theorem continuousOn_circle_of_ball {E : Type*} [TopologicalSpace E] {g : ℂ → E}
    (hg : ContinuousOn g (ball 0 R)) {s : ℝ} (hs : |s| < R) :
    Continuous fun θ ↦ g (circleMap 0 s θ) :=
  hg.comp_continuous (continuous_circleMap 0 s) fun θ ↦ circleMap_mem_ball_of_lt hs θ

theorem integral_Icc_eq_interval {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) :
    ∫ x in Icc a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]

/-- Derivative with respect to the radius of the integral over the circle. -/
theorem hasDerivAt_integral_circle (hv : ContDiffOn ℝ 2 v (ball 0 R)) {s : ℝ} (hs : |s| < R) :
    HasDerivAt (fun s ↦ ∫ θ in (0)..(2 * π), v (circleMap 0 s θ))
      (∫ θ in (0)..(2 * π), fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ)) s := by
  obtain ⟨c, hsc, hcR⟩ := exists_between hs
  have hc : -R < -c := by linarith
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [← integral_Icc_eq_interval h2π]
  refine hasDerivAt_integral_compact (F := fun s θ ↦ v (circleMap 0 s θ))
    (F' := fun s θ ↦ fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ)) isCompact_Icc
    (abs_lt.1 hsc) (continuousOn_polar hv.continuousOn hc hcR _)
    ((continuousOn_polar (hv.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)) hc hcR
      _).clm_apply ((continuous_circleMap 0 1).comp continuous_snd).continuousOn) ?_
  intro θ _ t ht
  exact hasDerivAt_circle_radius hv ((abs_lt.2 ht).trans hcR) θ

private theorem hasDerivAt_circle_angle (hv : ContDiffOn ℝ 2 v (ball 0 R)) {s : ℝ} (hs : |s| < R)
    (θ : ℝ) : HasDerivAt
      (fun θ ↦ fderiv ℝ v (circleMap 0 s θ) (Complex.I * circleMap 0 1 θ))
      (s * fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (Complex.I * circleMap 0 1 θ)
          (Complex.I * circleMap 0 1 θ)
        - fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ)) θ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) (circleMap 0 s θ) :=
    ((hv.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (circleMap_mem_ball_of_lt hs θ))
  have h1 := hd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 s θ)
  have h2 := (hasDerivAt_circleMap 0 1 θ).const_mul Complex.I
  refine (h1.clm_apply h2).congr_deriv ?_
  have e1 : circleMap 0 s θ * Complex.I = s • (Complex.I * circleMap 0 1 θ) := by
    rw [circleMap_zero_eq_smul s θ, smul_mul_assoc, mul_comm]
  have e2 : Complex.I * (circleMap 0 1 θ * Complex.I) = -circleMap 0 1 θ := by
    linear_combination circleMap 0 1 θ * Complex.I_mul_I
  rw [e1, e2, map_smul, map_neg, Function.comp_apply]
  simp [sub_eq_add_neg]

private theorem hasDerivAt_fderiv_radius (hv : ContDiffOn ℝ 2 v (ball 0 R)) {t : ℝ}
    (ht : |t| < R) (θ : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ))
      (fderiv ℝ (fderiv ℝ v) (circleMap 0 t θ) (circleMap 0 1 θ) (circleMap 0 1 θ)) t := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) (circleMap 0 t θ) :=
    ((hv.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (circleMap_mem_ball_of_lt ht θ))
  have h := hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap_radius θ t)
  exact (ContinuousLinearMap.apply ℝ ℝ (circleMap 0 1 θ)).hasFDerivAt.comp_hasDerivAt t h

private theorem integral_fderiv_radial (hv : ContDiffOn ℝ 2 v (ball 0 R)) {s : ℝ} (hs : |s| < R) :
    ∫ θ in (0)..(2 * π), fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ)
      = ∫ θ in (0)..(2 * π), s * fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ)
          (Complex.I * circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ) := by
  have c1 : Continuous fun θ ↦ fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ) :=
    (continuousOn_circle_of_ball (hv.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))
      hs).clm_apply (continuous_circleMap 0 1)
  have c2 : Continuous fun θ ↦ s * fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ)
      (Complex.I * circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ) := by
    have h : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball 0 R) :=
      (hv.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
        isOpen_ball le_rfl
    have hc := continuousOn_circle_of_ball h hs
    have hI : Continuous fun θ ↦ Complex.I * circleMap 0 1 θ :=
      continuous_const.mul (continuous_circleMap 0 1)
    exact continuous_const.mul ((hc.clm_apply hI).clm_apply hI)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun θ _ ↦ hasDerivAt_circle_angle hv hs θ) ((c2.sub c1).intervalIntegrable _ _)
  have hp : ∀ x : ℝ, circleMap 0 x (2 * π) = circleMap 0 x 0 := fun x ↦ by
    simpa using periodic_circleMap 0 x 0
  rw [intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
    hp, hp, sub_self, sub_eq_zero] at h
  exact h.symm

/-- **Gauss' formula** on the disc of radius `r`. -/
theorem gauss_disc (hv : ContDiffOn ℝ 2 v (ball 0 R)) (hr : 0 ≤ r) (hrR : r < R) :
    r * ∫ θ in (0)..(2 * π), fderiv ℝ v (circleMap 0 r θ) (circleMap 0 1 θ)
      = ∫ z in ball (0 : ℂ) r, Δ v z := by
  have h2 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball 0 R) :=
    hv.fderiv_of_isOpen isOpen_ball (by norm_num)
  have h2c : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball 0 R) :=
    h2.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hΔ : ContinuousOn (Δ v) (ball 0 R) := by
    rw [funext (laplacian_eq_fderiv_fderiv v)]
    exact ((h2c.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((h2c.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  set P : ℝ → ℝ := fun s ↦ s * ∫ θ in (0)..(2 * π),
    fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ) with hP
  have key : ∀ s, |s| < R → HasDerivAt P (s * ∫ θ in (0)..(2 * π), Δ v (circleMap 0 s θ)) s := by
    intro s hs
    obtain ⟨c, hsc, hcR⟩ := exists_between hs
    have hc : -R < -c := by linarith
    have hE : Continuous fun p : ℝ × ℝ ↦ circleMap 0 1 p.2 :=
      (continuous_circleMap 0 1).comp continuous_snd
    have d : HasDerivAt (fun s ↦ ∫ θ in (0)..(2 * π),
        fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ))
        (∫ θ in (0)..(2 * π), fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (circleMap 0 1 θ)
          (circleMap 0 1 θ)) s := by
      simp only [← integral_Icc_eq_interval h2π]
      refine hasDerivAt_integral_compact
        (F := fun s θ ↦ fderiv ℝ v (circleMap 0 s θ) (circleMap 0 1 θ))
        (F' := fun s θ ↦ fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (circleMap 0 1 θ)
          (circleMap 0 1 θ)) isCompact_Icc (abs_lt.1 hsc)
        ((continuousOn_polar h2.continuousOn hc hcR _).clm_apply hE.continuousOn)
        (((continuousOn_polar h2c hc hcR _).clm_apply hE.continuousOn).clm_apply
          hE.continuousOn) ?_
      intro θ _ t ht
      exact hasDerivAt_fderiv_radius hv ((abs_lt.2 ht).trans hcR) θ
    have hc1 : Continuous fun θ ↦ fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (circleMap 0 1 θ)
        (circleMap 0 1 θ) :=
      ((continuousOn_circle_of_ball h2c hs).clm_apply (continuous_circleMap 0 1)).clm_apply
        (continuous_circleMap 0 1)
    have hc2 : Continuous fun θ ↦ fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ)
        (Complex.I * circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ) := by
      have hI : Continuous fun θ ↦ Complex.I * circleMap 0 1 θ :=
        continuous_const.mul (continuous_circleMap 0 1)
      exact ((continuousOn_circle_of_ball h2c hs).clm_apply hI).clm_apply hI
    have e : (∫ θ in (0)..(2 * π), Δ v (circleMap 0 s θ))
        = (∫ θ in (0)..(2 * π), fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (circleMap 0 1 θ)
            (circleMap 0 1 θ))
          + ∫ θ in (0)..(2 * π), fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ)
            (Complex.I * circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ) := by
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun θ _ ↦
        laplacian_eq_frame v _ (norm_circleMap_one θ)
    refine ((hasDerivAt_id s).mul d).congr_deriv ?_
    rw [id, one_mul, integral_fderiv_radial hv hs, intervalIntegral.integral_const_mul, e]
    ring
  have hsub : ∀ s ∈ uIcc 0 r, |s| < R := by
    intro s hs
    rw [uIcc_of_le hr] at hs
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt hrR
  have hint : IntervalIntegrable (fun s ↦ s * ∫ θ in (0)..(2 * π), Δ v (circleMap 0 s θ))
      volume 0 r := by
    refine (ContinuousOn.intervalIntegrable ?_)
    refine continuousOn_id.mul ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    exact hΔ.comp_continuous (f := fun p : uIcc 0 r × ℝ ↦ circleMap 0 (p.1 : ℝ) p.2)
      (by unfold circleMap; fun_prop) fun p ↦ circleMap_mem_ball_of_lt (hsub _ p.1.property) _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ key s (hsub s hs)) hint
  have h0 : P 0 = 0 := by simp [hP]
  rw [h0, sub_zero] at h
  have hi : IntegrableOn (Δ v) (ball (0 : ℂ) r) :=
    ((hΔ.mono (closedBall_subset_ball hrR)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage 0 hr hi]
  change P r = _
  rw [← h]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [Real.circleAverage, smul_eq_mul]
  field_simp

end Tesi.Bounded
