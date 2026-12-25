/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma25Main
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma27
public import CharpentierOrtegaCerda.Osgood

/-!
# Lemma 2.6 for smooth potentials

The solution of Lemma 2.5 of a smooth potential `w`, whose current has `θ₁₂ = 0` on the torus and
bounded slice masses there, is bounded above by `C₀ M`, and the integral of `C₀ M - v` is bounded
by the slice masses and by the Blaschke mass.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open scoped Topology Real ENNReal NNReal ComplexConjugate ContDiff

namespace Tesi.Bounded

/-- Lebesgue measure of `ℂ²` is a Haar measure. -/
local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ### One variable -/

/-- At a local maximum the Laplacian is nonpositive. -/
theorem laplacian_nonpos_of_isLocalMax {g : ℂ → ℝ} {a : ℂ} (hg : ContDiffAt ℝ 2 g a)
    (hmax : IsLocalMax g a) : Δ g a ≤ 0 := by
  have key : ∀ e : ℂ, fderiv ℝ (fderiv ℝ g) a e e ≤ 0 := by
    intro e
    set L : ℝ → ℂ := fun t ↦ a + t • e with hL
    have hL0 : L 0 = a := by simp [hL]
    have hLd : ∀ t, HasDerivAt L e t := fun t ↦ by
      simpa [hL] using ((hasDerivAt_id t).smul_const e).const_add a
    have hLc : Tendsto L (𝓝 0) (𝓝 a) := hL0 ▸ (hLd 0).continuousAt.tendsto
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 g (L t) :=
      hLc.eventually (hg.eventually (by simp))
    have hd1 : deriv (g ∘ L) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ g (L t) e := by
      filter_upwards [hev] with t ht
      exact ((ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hLd t)).deriv
    have hd2 : HasDerivAt (fun t ↦ fderiv ℝ g (L t) e) (fderiv ℝ (fderiv ℝ g) a e e) 0 := by
      have h1 : DifferentiableAt ℝ (fderiv ℝ g) (L 0) := by
        rw [hL0]
        exact (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have h2 := (h1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hLd 0)).clm_apply
        (hasDerivAt_const (0 : ℝ) e)
      simpa [hL0] using h2
    have hmax' : IsLocalMax (g ∘ L) 0 := by
      have h := hmax
      rw [← hL0] at h
      exact h.comp_continuous (hLd 0).continuousAt
    by_contra hc
    rw [not_le] at hc
    have h2 : deriv (deriv (g ∘ L)) 0 = fderiv ℝ (fderiv ℝ g) a e e :=
      (hd2.congr_of_eventuallyEq hd1).deriv
    have hcont : ContinuousAt (g ∘ L) 0 :=
      ContinuousAt.comp (by rw [hL0]; exact hg.continuousAt) (hLd 0).continuousAt
    have hmin : IsLocalMin (g ∘ L) 0 :=
      isLocalMin_of_deriv_deriv_pos (h2 ▸ hc) hmax'.deriv_eq_zero hcont
    have hconst : g ∘ L =ᶠ[𝓝 0] fun _ ↦ (g ∘ L) 0 := by
      filter_upwards [hmin, hmax'] with t ht ht'
      exact le_antisymm ht' ht
    have h3 : deriv (deriv (g ∘ L)) 0 = 0 := by
      rw [hconst.deriv.deriv_eq]; simp
    linarith [h2.symm.trans h3]
  rw [laplacian_eq_fderiv_fderiv]
  linarith [key 1, key Complex.I]

/-- The mean over a disc of a superharmonic function is bounded by the mean over the circle and
the mass of its Laplacian. -/
theorem setIntegral_ball_le_circle {g : ℂ → ℝ} {s : ℝ} (hg : ContDiffOn ℝ 2 g (ball 0 1))
    (hsuper : ∀ z ∈ ball (0 : ℂ) 1, Δ g z ≤ 0) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∫ z in ball (0 : ℂ) s, g z
      ≤ s ^ 2 / 2 * (∫ θ in (0)..(2 * π), g (circleMap 0 s θ))
        + s ^ 2 / 4 * ∫ z in ball (0 : ℂ) s, -Δ g z := by
  set h : ℝ → ℝ := fun r ↦ ∫ θ in (0)..(2 * π), g (circleMap 0 r θ) with hh
  set N := ∫ z in ball (0 : ℂ) s, -Δ g z
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  have hgc : ContinuousOn g (closedBall 0 s) := hg.continuousOn.mono hsub
  have hlapc : ContinuousOn (Δ g) (ball (0 : ℂ) 1) := by
    have h1 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) (ball (0 : ℂ) 1) :=
      (hg.fderiv_of_isOpen (m := 1) isOpen_ball (by norm_num)).continuousOn_fderiv_of_isOpen
        isOpen_ball le_rfl
    exact (((h1.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((h1.clm_apply continuousOn_const).clm_apply continuousOn_const)).congr
      fun z _ ↦ laplacian_eq_fderiv_fderiv g z
  have hint : IntegrableOn (fun z ↦ -Δ g z) (ball (0 : ℂ) s) :=
    (((hlapc.mono hsub).neg.integrableOn_compact (isCompact_closedBall _ _))).mono_set
      ball_subset_closedBall
  -- the integral over the disc in polar coordinates
  have hpolar : ∀ r ∈ Icc (0 : ℝ) s, ∫ z in ball (0 : ℂ) r, g z = ∫ ρ in (0)..r, ρ * h ρ := by
    intro r hr
    rw [setIntegral_ball_eq_scaled hr.1 (hgc.mono (closedBall_subset_closedBall hr.2))]
    have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun ρ ↦ ρ * h ρ) r
    rw [mul_zero, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    simp only [hh, intervalIntegral.integral_const_mul]
    ring
  have hhc : ContinuousOn h (Icc 0 s) := by
    have h1 : ContinuousOn (fun r ↦ ∫ θ in Icc (0 : ℝ) (2 * π), g (circleMap 0 r θ)) (Icc 0 s) :=
      continuousOn_integral_compact isCompact_Icc isCompact_Icc
        (continuousOn_polar hg.continuousOn (by linarith) hs1 _)
    exact h1.congr fun r _ ↦ (integral_Icc_eq_interval Real.two_pi_pos.le).symm
  set φ : ℝ → ℝ := fun r ↦ r ^ 2 / 2 * h r - (∫ ρ in (0)..r, ρ * h ρ) + N * r ^ 2 / 4 with hφ
  have hρh : ContinuousOn (fun ρ ↦ ρ * h ρ) (Icc 0 s) := continuousOn_id.mul hhc
  have hφc : ContinuousOn φ (Icc 0 s) := by
    refine ((((continuousOn_id.pow 2).div_const 2).mul hhc).sub ?_).add (by fun_prop)
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := s)
      (f := fun ρ ↦ ρ * h ρ) (by rw [uIcc_of_le hs0]; exact hρh.integrableOn_compact isCompact_Icc)
    rwa [uIcc_of_le hs0] at this
  have hφd : ∀ r ∈ Ioo (0 : ℝ) s, HasDerivAt φ
      (r / 2 * (r * (∫ θ in (0)..(2 * π), fderiv ℝ g (circleMap 0 r θ) (circleMap 0 1 θ)) + N))
      r := by
    intro r hr
    have hrabs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2.trans hs1
    have hhd := hasDerivAt_integral_circle hg hrabs
    have hint' : HasDerivAt (fun r ↦ ∫ ρ in (0)..r, ρ * h ρ) (r * h r) r := by
      have hca : ContinuousAt (fun ρ ↦ ρ * h ρ) r :=
        hρh.continuousAt (Icc_mem_nhds hr.1 hr.2)
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hca
      · refine (hρh.mono ?_).intervalIntegrable
        rw [uIcc_of_le hr.1.le]
        exact Icc_subset_Icc_right hr.2.le
      · exact (hρh.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    have h1 := (((hasDerivAt_pow 2 r).div_const 2).mul hhd).sub hint'
    have h2 := h1.add (((hasDerivAt_pow 2 r).const_mul N).div_const 4)
    refine h2.congr_deriv ?_
    simp only [hh]
    push_cast
    ring
  have hmono : MonotoneOn φ (Icc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hφc
      (f' := fun r ↦ r / 2 * (r * (∫ θ in (0)..(2 * π),
        fderiv ℝ g (circleMap 0 r θ) (circleMap 0 1 θ)) + N))
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr ⊢
      exact (hφd r hr).hasDerivWithinAt
    · rw [interior_Icc] at hr
      have hG := gauss_disc hg hr.1.le (hr.2.trans hs1)
      have hle : ∫ z in ball (0 : ℂ) r, -Δ g z ≤ N := by
        refine setIntegral_mono_set hint ?_
          (Eventually.of_forall fun z hz ↦ ball_subset_ball hr.2.le hz)
        refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz ↦ ?_)
        exact neg_nonneg.2 (hsuper z (ball_subset_ball hs1.le hz))
      rw [integral_neg] at hle
      rw [hG]
      exact mul_nonneg (by linarith [hr.1]) (by linarith)
  have h0 := hmono (left_mem_Icc.2 hs0) (right_mem_Icc.2 hs0) hs0
  have h00 : φ 0 = 0 := by simp [hφ]
  rw [h00] at h0
  rw [hpolar s (right_mem_Icc.2 hs0)]
  simp only [hφ] at h0
  change _ ≤ s ^ 2 / 2 * h s + s ^ 2 / 4 * N
  linarith

/-- The mean of `log |1 - ζ̄ z|` over the unit circle vanishes. -/
theorem integral_log_one_sub_conj_mul_cis {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ∫ x in (0)..(2 * π), Real.log ‖1 - conj ζ * cis x‖ = 0 := by
  have h := AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (g := fun z ↦ 1 - conj ζ * z) (c := 0)
    (R := 1) (fun z _ ↦ analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (fun z hz h ↦ by
      rw [abs_one, mem_closedBall_zero_iff] at hz
      have h1 : ‖conj ζ * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [norm_nonneg ζ, norm_nonneg z])
  simp only [mul_zero, sub_zero, norm_one, Real.log_one, Real.circleAverage_def,
    smul_eq_mul, mul_eq_zero, inv_eq_zero] at h
  exact h.resolve_left (not_or_intro two_ne_zero Real.pi_ne_zero)

theorem integral_logPot_eq_zero {g : ℂ × ℝ → ℝ} (hg : Continuous g) (y : ℝ) :
    ∫ x in (0)..(2 * π), logPot g x y = 0 := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := y))).exists_bound_of_continuousOn hg.continuousOn
  have hint : Integrable (Function.uncurry fun (x : ℝ) (ζ : ℂ) ↦
      2 * Real.log ‖1 - conj ζ * cis x‖ * g (ζ, y))
      ((volume.restrict (uIoc 0 (2 * π))).prod (volume.restrict (ball (0 : ℂ) 1))) := by
    have hlog : IntegrableOn (fun ζ : ℂ ↦ 2 * (|Real.log (1 - ‖ζ‖)| + Real.log 2) * C)
        (ball 0 1) :=
      ((integrableOn_log_one_sub_norm.abs.add (integrableOn_const
        measure_ball_lt_top.ne)).const_mul 2).mul_const C
    have : IsFiniteMeasure (volume.restrict (uIoc 0 (2 * π))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine (hlog.comp_snd (volume.restrict (uIoc 0 (2 * π)))).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have h1 : Measurable fun p : ℝ × ℂ ↦ ‖1 - conj p.2 * cis p.1‖ :=
        (continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul
          (continuous_cis.comp continuous_fst))).norm.measurable
      exact (measurable_const.mul (Real.measurable_log.comp h1)).mul
        (hg.comp (continuous_snd.prodMk continuous_const)).measurable
    · have hae : ∀ᵐ p : ℝ × ℂ ∂(volume.restrict (uIoc 0 (2 * π))).prod
          (volume.restrict (ball (0 : ℂ) 1)), p.2 ∈ ball (0 : ℂ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)
      filter_upwards [hae] with p hp
      rw [Function.uncurry, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (norm_one_sub_conj_mul_cis hp p.1).2
        (hC (p.2, y) ⟨ball_subset_closedBall hp, rfl⟩) (norm_nonneg _)
        (mul_nonneg zero_le_two (add_nonneg (abs_nonneg _) (Real.log_nonneg one_le_two)))
  simp only [logPot]
  rw [uIoc_of_le Real.two_pi_pos.le] at hint
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_integral_swap hint]
  refine integral_eq_zero_of_ae
    ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun ζ hζ ↦ ?_))
  simp only [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_log_one_sub_conj_mul_cis (mem_ball_zero_iff.1 hζ), mul_zero, zero_mul,
    Pi.zero_apply]

/-! ### Two variables -/

variable {w : ℂ × ℂ → ℝ}

theorem laplacian_slice_fst {a b : ℂ} {s : Set (ℂ × ℂ)} {u : ℂ × ℂ → ℝ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (h : (a, b) ∈ s) : Δ (fun a ↦ u (a, b)) a = lap₁ u (a, b) := by
  have hs' : IsOpen (Prod.swap ⁻¹' s) := hs.preimage continuous_swap
  have hu' : ContDiffOn ℝ 2 (u ∘ Prod.swap) (Prod.swap ⁻¹' s) :=
    hu.comp (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).contDiff.contDiffOn (mapsTo_preimage _ _)
  have h1 := laplacian_slice_snd (u := u ∘ Prod.swap) (a := b) (w := a) hs' hu' h
  rw [lap₂_comp_swap hs hu (z := (b, a)) h] at h1
  exact h1

theorem continuous_lap₁_lap₂ (hw : ContDiff ℝ ∞ w) : Continuous (lap₁ w) ∧ Continuous (lap₂ w) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨?_, continuousOn_univ.1 (continuousOn_lap₂ isOpen_univ hw2.contDiffOn)⟩
  have h : Continuous (lap₂ (w ∘ Prod.swap)) := continuousOn_univ.1 (continuousOn_lap₂ isOpen_univ
    (hw2.comp (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).contDiff).contDiffOn)
  refine (h.comp continuous_swap).congr fun z ↦ ?_
  simp only [Function.comp_apply]
  rw [lap₂_comp_swap isOpen_univ hw2.contDiffOn (mem_univ _), Prod.swap_swap]

/-- The Laplacians in each variable do not change if the real part of a holomorphic function is
added. -/
theorem lap_eq_of_eq_add_re {v : ℂ × ℂ → ℝ} {G : ℂ × ℂ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hv : ContDiffOn ℝ 2 v (ball 0 1)) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hvG : ∀ z ∈ ball (0 : ℂ × ℂ) 1, v z = w z + (G z).re) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ × ℂ) 1) : lap₁ v z = lap₁ w z ∧ lap₂ v z = lap₂ w z := by
  have han := COC.analyticOnNhd_of_differentiableOn isOpen_ball hG
  have hw2 : ContDiff ℝ 2 w := hw.of_le (WithTop.coe_le_coe.2 le_top)
  have key : ∀ (ι : ℂ → ℂ × ℂ) (a : ℂ), ContDiff ℝ 2 ι → AnalyticAt ℂ ι a → ι a = z →
      Δ (v ∘ ι) a = Δ (w ∘ ι) a := by
    intro ι a hι hιa ha
    have hev : v ∘ ι =ᶠ[𝓝 a] w ∘ ι + fun x ↦ (G (ι x)).re := by
      filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds
        (ha ▸ isOpen_ball.mem_nhds hz)] with x hx using hvG _ hx
    have hh : HarmonicAt (fun x ↦ (G (ι x)).re) a :=
      ((han z hz).comp_of_eq hιa ha).harmonicAt_re
    rw [(laplacian_congr_nhds hev).self_of_nhds,
      ContDiffAt.laplacian_add (hw2.comp hι).contDiffAt hh.1, hh.2.self_of_nhds]
    simp
  constructor
  · rw [← laplacian_slice_fst isOpen_ball hv (a := z.1) (b := z.2) hz,
      ← laplacian_slice_fst isOpen_univ hw2.contDiffOn (a := z.1) (b := z.2) (mem_univ _)]
    exact key (fun a ↦ (a, z.2)) z.1 (contDiff_id.prodMk contDiff_const)
      (analyticAt_id.prod analyticAt_const) rfl
  · rw [← laplacian_slice_snd isOpen_ball hv (a := z.1) (w := z.2) hz,
      ← laplacian_slice_snd isOpen_univ hw2.contDiffOn (a := z.1) (w := z.2) (mem_univ _)]
    exact key (fun b ↦ (z.1, b)) z.2 (contDiff_const.prodMk contDiff_id)
      (analyticAt_const.prod analyticAt_id) rfl

/-- The maximum principle on a closed bidisc for a function which is subharmonic in each variable:
the maximum is attained on the torus. -/
theorem le_of_le_on_torus {v : ℂ × ℂ → ℝ} {ρ c : ℝ} (hρ : ρ < 1)
    (hv : ContDiffOn ℝ 2 v (ball 0 1))
    (h1 : ∀ z ∈ ball (0 : ℂ × ℂ) 1, 0 ≤ lap₁ v z) (h2 : ∀ z ∈ ball (0 : ℂ × ℂ) 1, 0 ≤ lap₂ v z)
    (hc : ∀ p : ℂ × ℂ, ‖p.1‖ = ρ → ‖p.2‖ = ρ → v p ≤ c) {z : ℂ × ℂ} (hz : ‖z‖ ≤ ρ) :
    v z ≤ c := by
  have hsub : closedBall (0 : ℂ × ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  have key : ∀ ε > (0 : ℝ), v z ≤ c + ε * (ρ ^ 2 + ρ ^ 2) := by
    intro ε hε
    set f : ℂ × ℂ → ℝ := fun p ↦ v p + ε * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) with hf
    obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall (0 : ℂ × ℂ) ρ).exists_isMaxOn
      ⟨z, mem_closedBall_zero_iff.2 hz⟩
      ((hv.continuousOn.mono hsub).add (by fun_prop : Continuous fun p : ℂ × ℂ ↦
        ε * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)).continuousOn)
    have hpb := hsub hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hp
    have hq : ∀ a : ℂ, Δ (fun x : ℂ ↦ ε * ‖x‖ ^ 2) a = 4 * ε := by
      intro a
      have h1 : fderiv ℝ (fun x : ℂ ↦ ε * ‖x‖ ^ 2) = ((2 * ε) • innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := by
        funext x
        refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ε).fderiv).trans ?_
        ext v
        simp
        ring
      rw [laplacian_eq_fderiv_fderiv, h1, ContinuousLinearMap.fderiv]
      have h2 : ∀ e : ℂ, innerSL ℝ e e = ‖e‖ ^ 2 := fun e ↦ real_inner_self_eq_norm_sq e
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h2, norm_one, Complex.norm_I]
      ring
    have edge : ∀ (ι : ℂ → ℂ × ℂ) (a : ℂ) (d : ℝ), ContDiff ℝ 2 ι → ι a = p → ‖a‖ < ρ →
        (∀ x : ℂ, ‖x‖ ≤ ρ → ι x ∈ closedBall (0 : ℂ × ℂ) ρ) →
        (∀ x, f (ι x) = v (ι x) + (ε * ‖x‖ ^ 2 + d)) → 0 ≤ Δ (v ∘ ι) a → False := by
      intro ι a d hι ha haρ hmem hfι hlap
      have hvι : ContDiffAt ℝ 2 (v ∘ ι) a := by
        refine ContDiffAt.comp a ?_ hι.contDiffAt
        rw [ha]; exact hv.contDiffAt (isOpen_ball.mem_nhds hpb)
      have hqc : ContDiffAt ℝ 2 (fun x : ℂ ↦ ε * ‖x‖ ^ 2) a :=
        (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
      have hsum : ContDiffAt ℝ 2 (v ∘ ι + fun x : ℂ ↦ ε * ‖x‖ ^ 2) a := hvι.add hqc
      have hloc : IsLocalMax (v ∘ ι + fun x : ℂ ↦ ε * ‖x‖ ^ 2) a := by
        have hn : ∀ᶠ x in 𝓝 a, ‖x‖ < ρ := continuous_norm.continuousAt.eventually_lt_const haρ
        filter_upwards [hn] with x hx
        have h := isMaxOn_iff.1 hmax (ι x) (hmem x hx.le)
        have h' : f (ι x) ≤ f (ι a) := by rw [ha]; exact h
        rw [hfι, hfι] at h'
        simp only [Pi.add_apply, Function.comp_apply]
        linarith
      have h := laplacian_nonpos_of_isLocalMax hsum hloc
      rw [ContDiffAt.laplacian_add hvι hqc, hq] at h
      linarith
    have e1 : ‖p.1‖ = ρ := by
      refine le_antisymm hp.1 (not_lt.1 fun hlt ↦ ?_)
      refine edge (fun a ↦ (a, p.2)) p.1 (ε * ‖p.2‖ ^ 2) (contDiff_id.prodMk contDiff_const) rfl
        hlt (fun x hx ↦ ?_) (fun x ↦ by simp only [hf]; ring) ?_
      · rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le hx hp.2
      · change 0 ≤ Δ (fun a ↦ v (a, p.2)) p.1
        rw [laplacian_slice_fst isOpen_ball hv hpb]
        exact h1 p hpb
    have e2 : ‖p.2‖ = ρ := by
      refine le_antisymm hp.2 (not_lt.1 fun hlt ↦ ?_)
      refine edge (fun b ↦ (p.1, b)) p.2 (ε * ‖p.1‖ ^ 2) (contDiff_const.prodMk contDiff_id) rfl
        hlt (fun x hx ↦ ?_) (fun x ↦ by simp only [hf]; ring) ?_
      · rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le hp.1 hx
      · change 0 ≤ Δ (fun b ↦ v (p.1, b)) p.2
        rw [laplacian_slice_snd isOpen_ball hv hpb]
        exact h2 p hpb
    have h := isMaxOn_iff.1 hmax z (mem_closedBall_zero_iff.2 hz)
    simp only [Pi.add_apply, e1, e2] at h
    have h0 : 0 ≤ ε * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by positivity
    have := hc p e1 e2
    linarith
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have h := key (η / (ρ ^ 2 + ρ ^ 2 + 1)) (by positivity)
  refine h.trans (by
    have : η / (ρ ^ 2 + ρ ^ 2 + 1) * (ρ ^ 2 + ρ ^ 2) ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith)

/-! ### Integrals over the bidisc -/

/-- Polar coordinates in the larger variable. -/
private theorem setIntegral_norm_lt {U : ℂ × ℂ → ℝ} (hU : ContinuousOn U (closedBall 0 1)) :
    ∫ b in ball (0 : ℂ) 1, ∫ a in ball (0 : ℂ) ‖b‖, U (a, b)
      = ∫ t in (0 : ℝ)..1, t * ∫ s in (0)..(2 * π), ∫ a in ball (0 : ℂ) t,
          U (a, circleMap 0 t s) := by
  -- a continuous function which agrees with `U` on the closed bidisc
  obtain ⟨V, hV, hVU⟩ : ∃ V : ℂ × ℂ → ℝ, Continuous V ∧ EqOn V U (closedBall 0 1) := by
    obtain ⟨V, hV⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) isClosed_closedBall
      ⟨_, continuousOn_iff_continuous_domRestrict.1 hU⟩
    exact ⟨V, V.continuous, fun z hz ↦ congrArg (fun f : C(closedBall (0 : ℂ × ℂ) 1, ℝ) ↦
      f ⟨z, hz⟩) hV⟩
  have hmem : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → U (a, b) = V (a, b) := fun a b ha hb ↦
    (hVU (mem_closedBall_zero_iff.2 (by rw [Prod.norm_def]; exact max_le ha hb))).symm
  set k : ℂ → ℝ := fun b ↦ ∫ a in ball (0 : ℂ) ‖b‖, V (a, b) with hk
  have hkc : Continuous k := by
    have e : k = fun b ↦ ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π),
        ‖b‖ ^ 2 * p.1 * V (circleMap 0 (‖b‖ * p.1) p.2, b) := by
      funext b
      have hc : Continuous fun p : ℝ × ℝ ↦
          ‖b‖ ^ 2 * p.1 * V (circleMap 0 (‖b‖ * p.1) p.2, b) := by
        unfold circleMap; fun_prop
      change (∫ a in ball (0 : ℂ) ‖b‖, V (a, b)) = _
      rw [setIntegral_ball_eq_scaled (norm_nonneg b)
        (f := fun a ↦ V (a, b))
        (hV.comp (continuous_id.prodMk continuous_const)).continuousOn,
        Measure.volume_eq_prod, setIntegral_prod _ (hc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)), integral_Icc_eq_interval zero_le_one]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [integral_Icc_eq_interval Real.two_pi_pos.le]
    rw [e]
    refine continuous_parametric_integral_of_continuous ?_ (isCompact_Icc.prod isCompact_Icc)
    unfold circleMap
    fun_prop
  have h1 : ∫ b in ball (0 : ℂ) 1, ∫ a in ball (0 : ℂ) ‖b‖, U (a, b)
      = ∫ b in ball (0 : ℂ) 1, k b := by
    refine setIntegral_congr_fun measurableSet_ball fun b hb ↦ ?_
    rw [mem_ball_zero_iff] at hb
    refine setIntegral_congr_fun measurableSet_ball fun a ha ↦ ?_
    rw [mem_ball_zero_iff] at ha
    exact hmem a b (ha.trans hb).le hb.le
  rw [h1, setIntegral_ball_eq_scaled zero_le_one hkc.continuousOn]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [one_pow, one_mul, intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hn : ‖circleMap 0 t s‖ = t := by rw [norm_circleMap_zero, abs_of_nonneg ht.1]
  simp only [hk, hn]
  refine setIntegral_congr_fun measurableSet_ball fun a ha ↦ ?_
  rw [mem_ball_zero_iff] at ha
  exact (hmem a _ (ha.le.trans ht.2) (hn.le.trans ht.2)).symm

private theorem indicator_norm_lt_integrable {U : ℂ × ℂ → ℝ}
    (hU : ContinuousOn U (closedBall 0 1)) :
    IntegrableOn U (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
  refine (hU.integrableOn_compact (isCompact_closedBall _ _)).mono_set ?_
  rw [ball_prod_same]; exact ball_subset_closedBall

/-- The integral over the bidisc as an integral of the cross integrals. -/
theorem setIntegral_bidisc_eq_crossIntegral {U : ℂ × ℂ → ℝ}
    (hU : ContinuousOn U (closedBall 0 1)) :
    ∫ z in ball (0 : ℂ × ℂ) 1, U z = (∫ t in (0 : ℝ)..1, t * ∫ s in (0)..(2 * π),
        ∫ a in ball (0 : ℂ) t, U (a, circleMap 0 t s))
      + ∫ t in (0 : ℝ)..1, t * ∫ s in (0)..(2 * π), ∫ a in ball (0 : ℂ) t,
          U (circleMap 0 t s, a) := by
  have hsw : ContinuousOn (U ∘ Prod.swap) (closedBall 0 1) := by
    refine hU.comp continuous_swap.continuousOn fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def] at hz ⊢
    rwa [max_comm]
  have h1 := setIntegral_norm_lt hU
  have h2 := setIntegral_norm_lt hsw
  simp only [Function.comp_apply, Prod.swap_prod_mk] at h2
  rw [← h1, ← h2]
  set E : Set (ℂ × ℂ) := {z | ‖z.1‖ < ‖z.2‖}
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_fst.norm measurable_snd.norm
  have hEm' : MeasurableSet {z : ℂ × ℂ | ‖z.2‖ < ‖z.1‖} :=
    measurableSet_lt measurable_snd.norm measurable_fst.norm
  have hnull : volume {z : ℂ × ℂ | ‖z.1‖ = ‖z.2‖} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm
      (measurableSet_eq_fun measurable_fst.norm measurable_snd.norm)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun b ↦ ?_)
    have : (fun a : ℂ ↦ (a, b)) ⁻¹' {z : ℂ × ℂ | ‖z.1‖ = ‖z.2‖} = sphere 0 ‖b‖ := by
      ext a; simp
    simp only [this, Measure.addHaar_sphere, Pi.zero_apply]
  have hUi := indicator_norm_lt_integrable hU
  rw [← ball_prod_same]
  change ∫ z in ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, U z = _
  have hsplit : ∫ z in ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, U z
      = (∫ z in ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, E.indicator U z)
        + ∫ z in ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, {z : ℂ × ℂ | ‖z.2‖ < ‖z.1‖}.indicator U z := by
    rw [← integral_add (hUi.indicator hEm) (hUi.indicator hEm')]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 hnull] with z hz
    rcases lt_or_gt_of_ne (show ‖z.1‖ ≠ ‖z.2‖ from hz) with h | h
    · rw [indicator_of_mem (show z ∈ E from h), indicator_of_notMem
        (show z ∉ {z : ℂ × ℂ | ‖z.2‖ < ‖z.1‖} from not_lt.2 h.le), add_zero]
    · rw [indicator_of_notMem (show z ∉ E from not_lt.2 h.le),
        indicator_of_mem (show z ∈ {z : ℂ × ℂ | ‖z.2‖ < ‖z.1‖} from h), zero_add]
  have hball : ∀ (b : ℂ), ‖b‖ < 1 → ∀ f : ℂ → ℝ,
      ∫ a in ball (0 : ℂ) 1, (ball (0 : ℂ) ‖b‖).indicator f a = ∫ a in ball (0 : ℂ) ‖b‖, f a := by
    intro b hb f
    rw [setIntegral_indicator measurableSet_ball,
      inter_eq_right.2 (ball_subset_ball hb.le)]
  rw [hsplit]
  congr 1
  · have hi := hUi.indicator hEm
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [IntegrableOn, ← Measure.prod_restrict] at hi
    rw [← Measure.prod_restrict, integral_prod_symm _ hi]
    refine setIntegral_congr_fun measurableSet_ball fun b hb ↦ ?_
    rw [← hball b (mem_ball_zero_iff.1 hb)]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    change E.indicator U (a, b) = (ball 0 ‖b‖).indicator (fun a ↦ U (a, b)) a
    by_cases h : ‖a‖ < ‖b‖
    · rw [indicator_of_mem (show (a, b) ∈ E from h), indicator_of_mem (mem_ball_zero_iff.2 h)]
    · rw [indicator_of_notMem (show (a, b) ∉ E from h),
        indicator_of_notMem (mt mem_ball_zero_iff.1 h)]
  · have hi := hUi.indicator hEm'
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [IntegrableOn, ← Measure.prod_restrict] at hi
    rw [← Measure.prod_restrict, integral_prod _ hi]
    refine setIntegral_congr_fun measurableSet_ball fun a ha ↦ ?_
    rw [← hball a (mem_ball_zero_iff.1 ha)]
    refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
    change {z : ℂ × ℂ | ‖z.2‖ < ‖z.1‖}.indicator U (a, b)
      = (ball 0 ‖a‖).indicator (fun b ↦ U (a, b)) b
    by_cases h : ‖b‖ < ‖a‖
    · rw [indicator_of_mem (show (a, b) ∈ {z : ℂ × ℂ | ‖z.2‖ < ‖z.1‖} from h),
        indicator_of_mem (mem_ball_zero_iff.2 h)]
    · rw [indicator_of_notMem (show (a, b) ∉ {z : ℂ × ℂ | ‖z.2‖ < ‖z.1‖} from h),
        indicator_of_notMem (mt mem_ball_zero_iff.1 h)]

/-- The integral in `t` of the masses of the bidiscs of radius `t` is the mass weighted by the
distance to the boundary. -/
theorem integral_mass_eq {f : ℂ × ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    ∫ t in (0 : ℝ)..1, ∫ z in ball (0 : ℂ × ℂ) t, f z
      = ∫ z in ball (0 : ℂ × ℂ) 1, (1 - ‖z‖) * f z := by
  have hfi : IntegrableOn f (ball (0 : ℂ × ℂ) 1) :=
    (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  set F : ℝ → ℂ × ℂ → ℝ := fun t z ↦ (ball (0 : ℂ × ℂ) t).indicator f z with hF
  have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict (ball (0 : ℂ × ℂ) 1))) := by
    have hm : MeasurableSet {p : ℝ × (ℂ × ℂ) | ‖p.2‖ < p.1} :=
      measurableSet_lt measurable_snd.norm measurable_fst
    have e : Function.uncurry F = {p : ℝ × (ℂ × ℂ) | ‖p.2‖ < p.1}.indicator fun p ↦ f p.2 := by
      funext p
      by_cases h : ‖p.2‖ < p.1
      · rw [indicator_of_mem (show p ∈ {p : ℝ × (ℂ × ℂ) | ‖p.2‖ < p.1} from h)]
        exact indicator_of_mem (mem_ball_zero_iff.2 h) _
      · rw [indicator_of_notMem (show p ∉ {p : ℝ × (ℂ × ℂ) | ‖p.2‖ < p.1} from h)]
        exact indicator_of_notMem (mt mem_ball_zero_iff.1 h) _
    rw [e]
    exact (hfi.comp_snd (volume.restrict (uIoc (0 : ℝ) 1))).indicator hm
  have h1 : ∫ t in (0 : ℝ)..1, ∫ z in ball (0 : ℂ × ℂ) t, f z
      = ∫ t in (0 : ℝ)..1, ∫ z in ball (0 : ℂ × ℂ) 1, F t z := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hF]
    rw [setIntegral_indicator measurableSet_ball, inter_eq_right.2 (ball_subset_ball ht.2)]
  rw [uIoc_of_le zero_le_one] at hint
  rw [h1, intervalIntegral.integral_of_le zero_le_one, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  rw [mem_ball_zero_iff] at hz
  have e : ∀ t, F t z = (Ioi ‖z‖).indicator (fun _ ↦ f z) t := fun t ↦ by
    by_cases h : ‖z‖ < t
    · rw [indicator_of_mem (show t ∈ Ioi ‖z‖ from h)]
      exact indicator_of_mem (mem_ball_zero_iff.2 h) _
    · rw [indicator_of_notMem (show t ∉ Ioi ‖z‖ from h)]
      exact indicator_of_notMem (mt mem_ball_zero_iff.1 h) _
  simp only [e]
  rw [setIntegral_indicator measurableSet_Ioi]
  have : Ioc (0 : ℝ) 1 ∩ Ioi ‖z‖ = Ioc ‖z‖ 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨(norm_nonneg z).trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [this, setIntegral_const, Real.volume_real_Ioc_of_le hz.le, smul_eq_mul]

end Tesi.Bounded
