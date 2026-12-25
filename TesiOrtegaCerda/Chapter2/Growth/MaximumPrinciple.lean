/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Defs
public import AnalysisToolkit.Weights.Mollifier
public import AnalysisToolkit.Weights.Averages
public import AnalysisToolkit.Weights.Subharmonic
public import AnalysisToolkit.Complex.Wirtinger.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Mollification of a solution of `i∂∂̄u = Θ` and the maximum principle

For `u` locally integrable on the bidisc, `mollify η u` is the mean of `u` against the product of
two radial mollifiers of radius `η`.  If `i∂∂̄u = Θ ≥ 0` then `mollify η u` is smooth and
subharmonic in each variable, increases with `η`, tends to `u` almost everywhere, and satisfies the
maximum principle in each variable.

## Implementation notes, Part D

* SIMPLIFICATION. The regularisation is used only through `SliceSubharmonic`, the positivity of
  `∂₁∂̄₁u` against the product mollifiers; the second variable is treated by exchanging the
  variables.
-/

public section

open MeasureTheory Metric Set Filter AnalysisToolkit InnerProductSpace
open scoped ENNReal Topology ComplexOrder Distributions Convolution Laplacian Real

namespace Tesi.Growth

/-- The regularisation of `u` by the product of two radial mollifiers of radius `η`. -/
noncomputable def mollify (η : ℝ) (u : ℂ × ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  ∫ w, mollifierKernel η (w.1 - z.1) * mollifierKernel η (w.2 - z.2) * u w

/-- `∂₁∂̄₁u ≥ 0`, tested on the product mollifiers. -/
def SliceSubharmonic (u : ℂ × ℂ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ z : ℂ × ℂ, ‖z‖ + η < 1 →
    0 ≤ ∫ w, Δ (mollifierKernel η) (w.1 - z.1) * mollifierKernel η (w.2 - z.2) * u w

variable {η ε : ℝ} {u : ℂ × ℂ → ℝ}

/-! ### The kernel -/

private theorem kernel_neg (η : ℝ) (x : ℂ) : mollifierKernel η (-x) = mollifierKernel η x := by
  simp only [mollifierKernel, averagingKernel, radialKernel, norm_neg]

private theorem kernel_sub_comm (η : ℝ) (x y : ℂ) :
    mollifierKernel η (x - y) = mollifierKernel η (y - x) := by
  rw [← kernel_neg, neg_sub]

private theorem kernel_le (hη : 0 < η) (x : ℂ) : mollifierKernel η x ≤ 4 / (π * η ^ 2) := by
  refine (mollifierKernel_le_indicator hη x).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact indicator_le_self' (fun _ _ ↦ zero_le_one) x

private theorem norm_kernel_le (hη : 0 < η) (x : ℂ) :
    ‖mollifierKernel η x‖ ≤ 4 / (π * η ^ 2) := by
  rw [Real.norm_of_nonneg (mollifierKernel_nonneg hη x)]
  exact kernel_le hη x

private theorem mem_closedBall_of_kernel_ne (hη : 0 < η) {x c : ℂ}
    (h : mollifierKernel η (x - c) ≠ 0) : x ∈ closedBall c η := by
  rw [mem_closedBall, dist_eq_norm]
  by_contra hc
  exact h (mollifierKernel_eq_zero hη (not_le.1 hc).le)

private theorem tsupport_kernel_subset (hη : 0 < η) :
    tsupport (mollifierKernel η) ⊆ closedBall (0 : ℂ) η :=
  closure_minimal (fun x hx ↦ mem_closedBall_of_kernel_ne hη (by rwa [sub_zero]))
    isClosed_closedBall

private theorem continuous_laplacian_kernel (η : ℝ) : Continuous (Δ (mollifierKernel η)) := by
  have h : ContDiff ℝ 2 (mollifierKernel η) :=
    (contDiff_mollifierKernel η).of_le (WithTop.coe_le_coe.2 le_top)
  exact continuousOn_univ.1 (h.contDiffOn.continuousOn_laplacian isOpen_univ)

private theorem laplacian_kernel_eq_zero (hη : 0 < η) {x : ℂ} (hx : η < ‖x‖) :
    Δ (mollifierKernel η) x = 0 := by
  have h : mollifierKernel η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact mollifierKernel_eq_zero hη (le_of_lt hy)
  rw [(laplacian_congr_nhds h).eq_of_nhds, laplacian_eq_four_mul_ddbar, ddbar_const, mul_zero]

private theorem laplacian_kernel_neg (η : ℝ) (x : ℂ) :
    Δ (mollifierKernel η) (-x) = Δ (mollifierKernel η) x := by
  have h : mollifierKernel η ∘ (-ContinuousLinearMap.id ℝ ℂ) = mollifierKernel η :=
    funext (kernel_neg η)
  have h2 := (-ContinuousLinearMap.id ℝ ℂ).iteratedFDeriv_comp_right
    (contDiff_mollifierKernel η) x (i := 2) (WithTop.coe_le_coe.2 le_top)
  rw [h] at h2
  have h3 : (-ContinuousLinearMap.id ℝ ℂ) x = -x := rfl
  rw [h3] at h2
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, h2,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  simp

/-! ### The product of two kernels -/

private theorem bidisc_of_closedBall {z : ℂ × ℂ} (hz : ‖z‖ + η < 1) :
    closedBall z η ⊆ (ZB.bidisc : Set (ℂ × ℂ)) := by
  intro w hw
  have h : ‖w‖ < 1 := by
    have := norm_le_norm_add_norm_sub' w z
    rw [mem_closedBall, dist_eq_norm] at hw
    linarith
  exact ⟨mem_ball_zero_iff.2 ((norm_fst_le w).trans_lt h),
    mem_ball_zero_iff.2 ((norm_snd_le w).trans_lt h)⟩

private theorem integrable_mul_of_eq_zero (hu : LocallyIntegrableOn u ZB.bidisc)
    {g : ℂ × ℂ → ℝ} (hg : Continuous g) {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKb : K ⊆ ZB.bidisc) (h0 : ∀ w ∉ K, g w = 0) : Integrable fun w ↦ g w * u w := by
  have h := (hu.integrableOn_compact_subset hKb hK).continuousOn_mul hg.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun w hw ↦ ?_).1 h
  by_contra hc
  exact hw (by simp [h0 w hc])

private theorem prod_eq_zero (hη : 0 < η) {z w : ℂ × ℂ} (hw : w ∉ closedBall z η) :
    mollifierKernel η (w.1 - z.1) * mollifierKernel η (w.2 - z.2) = 0 := by
  by_contra h
  have h := mul_ne_zero_iff.1 h
  apply hw
  rw [← Prod.mk.eta (p := z), ← closedBall_prod_same]
  exact ⟨mem_closedBall_of_kernel_ne hη h.1, mem_closedBall_of_kernel_ne hη h.2⟩

private theorem continuous_prod_kernel (η : ℝ) (z : ℂ × ℂ) :
    Continuous fun w : ℂ × ℂ ↦
      mollifierKernel η (w.1 - z.1) * mollifierKernel η (w.2 - z.2) := by
  have h := (contDiff_mollifierKernel η).continuous
  fun_prop

private theorem integrable_prod_kernel_mul (hu : LocallyIntegrableOn u ZB.bidisc) (hη : 0 < η)
    {z : ℂ × ℂ} (hz : ‖z‖ + η < 1) : Integrable fun w ↦
      mollifierKernel η (w.1 - z.1) * mollifierKernel η (w.2 - z.2) * u w :=
  integrable_mul_of_eq_zero hu (continuous_prod_kernel η z) (isCompact_closedBall z η)
    (bidisc_of_closedBall hz) fun _ ↦ prod_eq_zero hη

private theorem integral_prod_kernel (hη : 0 < η) (z : ℂ × ℂ) :
    ∫ w : ℂ × ℂ, mollifierKernel η (w.1 - z.1) * mollifierKernel η (w.2 - z.2) = 1 := by
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x ↦ mollifierKernel η (x - z.1))
    (fun x ↦ mollifierKernel η (x - z.2)), integral_mollifierKernel_sub hη,
    integral_mollifierKernel_sub hη, mul_one]

private theorem integrable_prod_kernel (hη : 0 < η) (z : ℂ × ℂ) :
    Integrable fun w : ℂ × ℂ ↦
      mollifierKernel η (w.1 - z.1) * mollifierKernel η (w.2 - z.2) := by
  by_contra h
  have := integral_prod_kernel hη z
  rw [integral_undef h] at this
  exact zero_ne_one this

/-- The mean is bounded by the integral of `|u|` over any set containing the polydisc. -/
theorem ofReal_mollify_le (hη : 0 < η) {z : ℂ × ℂ} {S : Set (ℂ × ℂ)} (hS : closedBall z η ⊆ S) :
    ENNReal.ofReal (mollify η u z) ≤
      ENNReal.ofReal (4 / (π * η ^ 2)) ^ 2 * ∫⁻ w in S, ‖u w‖ₑ := by
  have hb : ∀ w : ℂ × ℂ,
      ‖mollifierKernel η (w.1 - z.1) * mollifierKernel η (w.2 - z.2) * u w‖ₑ ≤
        S.indicator (fun w ↦ ENNReal.ofReal (4 / (π * η ^ 2)) ^ 2 * ‖u w‖ₑ) w := by
    intro w
    by_cases hw : w ∈ closedBall z η
    · rw [indicator_of_mem (hS hw), eNorm_mul, eNorm_mul, sq]
      gcongr <;> rw [← ofReal_norm] <;>
        exact ENNReal.ofReal_le_ofReal (norm_kernel_le hη _)
    · rw [prod_eq_zero hη hw, zero_mul, eNorm_zero]
      exact zero_le
  calc ENNReal.ofReal (mollify η u z) ≤ ‖mollify η u z‖ₑ := Real.ofReal_le_eNorm _
    _ ≤ ∫⁻ w, ‖mollifierKernel η (w.1 - z.1) * mollifierKernel η (w.2 - z.2) * u w‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ w, S.indicator (fun w ↦ ENNReal.ofReal (4 / (π * η ^ 2)) ^ 2 * ‖u w‖ₑ) w :=
        lintegral_mono hb
    _ ≤ ∫⁻ w in S, ENNReal.ofReal (4 / (π * η ^ 2)) ^ 2 * ‖u w‖ₑ := lintegral_indicator_le _ _
    _ = _ := lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-! ### Slices -/

private theorem fderiv_convolution_apply {U g : ℂ → ℝ} (hU : LocallyIntegrable U)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x v : ℂ) :
    fderiv ℝ (U ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x v =
      (U ⋆[ContinuousLinearMap.mul ℝ ℝ] fun y ↦ fderiv ℝ g y v) x := by
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hU hg x).fderiv]
  exact convolution_precompR_apply _ hU (hc.fderiv ℝ) (hg.continuous_fderiv one_ne_zero) x v

private theorem laplacian_convolution {U g : ℂ → ℝ} (hU : LocallyIntegrable U)
    (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) (x : ℂ) :
    Δ (U ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = (U ⋆[ContinuousLinearMap.mul ℝ ℝ] Δ g) x := by
  have hF : ContDiff ℝ 2 (U ⋆[ContinuousLinearMap.mul ℝ ℝ] g) :=
    hc.contDiff_convolution_right _ hU hg
  have hd : ∀ v : ℂ, ContDiff ℝ 1 fun y ↦ fderiv ℝ g y v := fun v ↦
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdc : ∀ v : ℂ, HasCompactSupport fun y ↦ fderiv ℝ g y v := fun v ↦ hc.fderiv_apply ℝ v
  have second : ∀ (f : ℂ → ℝ), ContDiff ℝ 2 f → ∀ y v : ℂ,
      iteratedFDeriv ℝ 2 f y ![v, v] = fderiv ℝ (fun t ↦ fderiv ℝ f t v) y v := by
    intro f hf y v
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply h1 (differentiableAt_const v)]
    simp
  have key : ∀ v : ℂ, iteratedFDeriv ℝ 2 (U ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x ![v, v] =
      (U ⋆[ContinuousLinearMap.mul ℝ ℝ]
        fun y ↦ fderiv ℝ (fun t ↦ fderiv ℝ g t v) y v) x := by
    intro v
    rw [second _ hF, show (fun t ↦ fderiv ℝ (U ⋆[ContinuousLinearMap.mul ℝ ℝ] g) t v) =
        U ⋆[ContinuousLinearMap.mul ℝ ℝ] fun y ↦ fderiv ℝ g y v from
      funext fun t ↦ fderiv_convolution_apply hU (hg.of_le one_le_two) hc t v]
    exact fderiv_convolution_apply hU (hd v) (hdc v) x v
  have hex : ∀ v : ℂ, ConvolutionExistsAt U (fun y ↦ fderiv ℝ (fun t ↦ fderiv ℝ g t v) y v) x
      (ContinuousLinearMap.mul ℝ ℝ) volume := fun v ↦
    ((hdc v).fderiv_apply ℝ v).convolutionExists_right _ hU
      (((hd v).continuous_fderiv one_ne_zero).clm_apply continuous_const) x
  have hL : Δ g = (fun y ↦ fderiv ℝ (fun t ↦ fderiv ℝ g t 1) y 1) +
      fun y ↦ fderiv ℝ (fun t ↦ fderiv ℝ g t Complex.I) y Complex.I := by
    funext y
    simp only [laplacian_eq_iteratedFDeriv_complexPlane, Pi.add_apply, second g hg]
  have hsum := (hex 1).distrib_add (hex Complex.I)
  simp only [laplacian_eq_iteratedFDeriv_complexPlane (U ⋆[ContinuousLinearMap.mul ℝ ℝ] g), key]
  rw [hL, hsum]

/-- The slice `x ↦ mollify η u (x, b)` is `C²`, with the expected Laplacian. -/
private theorem slice (hu : LocallyIntegrableOn u ZB.bidisc) (hη : 0 < η) {b : ℂ}
    (hb : ‖b‖ + η < 1) {x : ℂ} (hx : ‖x‖ + η < 1) :
    ContDiffAt ℝ 2 (fun x ↦ mollify η u (x, b)) x ∧
      Δ (fun x ↦ mollify η u (x, b)) x =
        ∫ w, Δ (mollifierKernel η) (w.1 - x) * mollifierKernel η (w.2 - b) * u w := by
  obtain ⟨r, hxr, hr⟩ := exists_between (show ‖x‖ < 1 - η by linarith)
  set Q : Set (ℂ × ℂ) := closedBall 0 (r + η) ×ˢ closedBall b η
  have hQc : IsCompact Q := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hQm : MeasurableSet Q := measurableSet_closedBall.prod measurableSet_closedBall
  have hQb : Q ⊆ ZB.bidisc := by
    rintro w ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_closedBall, dist_eq_norm] at h2
    refine ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 ?_⟩
    have := norm_le_norm_add_norm_sub' w.2 b
    linarith
  set F : ℂ × ℂ → ℝ := Q.indicator fun w ↦ mollifierKernel η (w.2 - b) * u w with hF
  have hkc : Continuous (mollifierKernel η) := (contDiff_mollifierKernel η).continuous
  have hFi : Integrable F :=
    ((hu.integrableOn_compact_subset hQb hQc).continuousOn_mul
      (by fun_prop : Continuous fun w : ℂ × ℂ ↦ mollifierKernel η (w.2 - b)).continuousOn
      hQc).integrable_indicator hQm
  set U : ℂ → ℝ := fun t ↦ ∫ s, F (t, s) with hU
  have hUi : Integrable U := by
    rw [Measure.volume_eq_prod] at hFi
    exact hFi.integral_prod_left
  -- the integrals against `g (w₁ - y)` factor through `U`
  have fac : ∀ g : ℂ → ℝ, Continuous g → (∀ y, η < ‖y‖ → g y = 0) → (∀ y, g (-y) = g y) →
      ∀ C : ℝ, (∀ y, ‖g y‖ ≤ C) → ∀ y ∈ ball (0 : ℂ) r,
      ∫ w, g (w.1 - y) * mollifierKernel η (w.2 - b) * u w =
        (U ⋆[ContinuousLinearMap.mul ℝ ℝ] g) y := by
    intro g hg hg0 hge C hgC y hy
    rw [mem_ball_zero_iff] at hy
    have h1 : (fun w : ℂ × ℂ ↦ g (w.1 - y) * mollifierKernel η (w.2 - b) * u w) =
        fun w ↦ g (w.1 - y) * F w := by
      funext w
      by_cases hw : w ∈ Q
      · rw [hF, indicator_of_mem hw, mul_assoc]
      · rw [hF, indicator_of_notMem hw, mul_zero]
        by_cases h2 : w.2 ∈ closedBall b η
        · have : η < ‖w.1 - y‖ := by
            have h3 : r + η < ‖w.1‖ := not_le.1 fun h ↦ hw ⟨mem_closedBall_zero_iff.2 h, h2⟩
            have := norm_le_norm_add_norm_sub' w.1 y
            linarith
          rw [hg0 _ this, zero_mul, zero_mul]
        · have : mollifierKernel η (w.2 - b) = 0 := by
            by_contra h
            exact h2 (mem_closedBall_of_kernel_ne hη h)
          rw [this, mul_zero, zero_mul]
    have h4 : Integrable fun w : ℂ × ℂ ↦ g (w.1 - y) * F w :=
      hFi.bdd_mul (c := C) (hg.comp (continuous_fst.sub continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ hgC _)
    rw [h1, Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [integral_const_mul, ContinuousLinearMap.mul_apply', mul_comm,
      show g (t - y) = g (y - t) by rw [← hge, neg_sub]]
  have hk2 : ContDiff ℝ 2 (mollifierKernel η) :=
    (contDiff_mollifierKernel η).of_le (WithTop.coe_le_coe.2 le_top)
  have heq : (fun x ↦ mollify η u (x, b)) =ᶠ[𝓝 x]
      (U ⋆[ContinuousLinearMap.mul ℝ ℝ] mollifierKernel η) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxr)] with y hy
    exact fac _ hkc (fun t ht ↦ mollifierKernel_eq_zero hη ht.le) (kernel_neg η) _
      (norm_kernel_le hη) y hy
  have hc := hasCompactSupport_mollifierKernel hη
  have hcd := hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    hUi.locallyIntegrable hk2
  refine ⟨hcd.contDiffAt.congr_of_eventuallyEq heq, ?_⟩
  obtain ⟨C, hC⟩ := (continuous_laplacian_kernel η).bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) η) fun y hy ↦
      laplacian_kernel_eq_zero hη (by simpa using hy))
  rw [(laplacian_congr_nhds heq).eq_of_nhds, laplacian_convolution hUi.locallyIntegrable hk2 hc]
  exact (fac _ (continuous_laplacian_kernel η) (fun t ht ↦ laplacian_kernel_eq_zero hη ht)
    (laplacian_kernel_neg η) C hC x (mem_ball_zero_iff.2 hxr)).symm

private theorem slice_subharmonic (hu : LocallyIntegrableOn u ZB.bidisc) (hs : SliceSubharmonic u)
    (hη : 0 < η) {b : ℂ} (hb : ‖b‖ + η < 1) :
    ContDiffOn ℝ 2 (fun x ↦ mollify η u (x, b)) (ball 0 (1 - η)) ∧
      ∀ x ∈ ball (0 : ℂ) (1 - η), 0 ≤ Δ (fun x ↦ mollify η u (x, b)) x := by
  have h : ∀ x ∈ ball (0 : ℂ) (1 - η), ‖x‖ + η < 1 := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx; linarith
  refine ⟨fun x hx ↦ (slice hu hη hb (h x hx)).1.contDiffWithinAt, fun x hx ↦ ?_⟩
  rw [(slice hu hη hb (h x hx)).2]
  refine hs η hη (x, b) ?_
  have := max_lt (show ‖x‖ < 1 - η by have := h x hx; linarith) (show ‖b‖ < 1 - η by linarith)
  rw [Prod.norm_def]
  linarith

/-! ### Exchange of the variables -/

/-- The mean commutes with the exchange of the variables. -/
theorem mollify_swap (η : ℝ) (u : ℂ × ℂ → ℝ) (z : ℂ × ℂ) :
    mollify η (u ∘ Prod.swap) z = mollify η u z.swap := by
  rw [mollify, mollify, Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [Function.comp_apply, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
  ring

/-- Local integrability on the bidisc is invariant under the exchange of the variables. -/
theorem locallyIntegrableOn_swap (hu : LocallyIntegrableOn u ZB.bidisc) :
    LocallyIntegrableOn (u ∘ Prod.swap) ZB.bidisc := by
  rw [locallyIntegrableOn_iff ZB.bidisc.isOpen.isLocallyClosed]
  intro K hK hKc
  have h1 : IntegrableOn u (Prod.swap '' K) := by
    refine hu.integrableOn_compact_subset ?_ (hKc.image continuous_swap)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hK hw).2, (hK hw).1⟩
  have h2 : MeasurePreserving (Prod.swap : ℂ × ℂ → ℂ × ℂ) volume volume :=
    Measure.measurePreserving_swap
  have h3 := (h2.integrableOn_comp_preimage
    (MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).measurableEmbedding).2 h1
  rwa [preimage_image_eq K Prod.swap_injective] at h3

/-! ### The maximum principle -/

/-- **Maximum principle** in the second variable. -/
theorem mollify_le_of_sphere (hu : LocallyIntegrableOn u ZB.bidisc)
    (hs : SliceSubharmonic (u ∘ Prod.swap)) (hη : 0 < η) {a : ℂ} (ha : ‖a‖ + η < 1) {R M : ℝ}
    (hR : 0 < R) (hRη : R + η < 1) (h : ∀ x ∈ sphere (0 : ℂ) R, mollify η u (a, x) ≤ M) :
    ∀ x ∈ closedBall (0 : ℂ) R, mollify η u (a, x) ≤ M := by
  obtain ⟨h2, hpos⟩ := slice_subharmonic (locallyIntegrableOn_swap hu) hs hη ha
  have e : (fun x ↦ mollify η (u ∘ Prod.swap) (x, a)) = fun x ↦ mollify η u (a, x) :=
    funext fun x ↦ mollify_swap η u (x, a)
  rw [e] at h2 hpos
  have hsub : ball (0 : ℂ) R ⊆ ball 0 (1 - η) := ball_subset_ball (by linarith)
  have hsh := (h2.mono hsub).subharmonicOn_of_laplacian_nonneg isOpen_ball
    fun x hx ↦ hpos x (hsub hx)
  have hcl : closure (ball (0 : ℂ) R) = closedBall 0 R := closure_ball _ hR.ne'
  have hhc : HarmonicOnNhd (fun _ : ℂ ↦ M) (ball 0 R) := fun x _ ↦
    ⟨contDiffAt_const, Eventually.of_forall fun y ↦ by
      rw [laplacian_eq_four_mul_ddbar, ddbar_const, mul_zero, Pi.zero_apply]⟩
  have := hsh.le_of_le_frontier isOpen_ball isBounded_ball
    (h2.continuousOn.mono (hcl ▸ closedBall_subset_ball (by linarith))) hhc continuousOn_const
    (by rwa [frontier_ball _ hR.ne'])
  rwa [hcl] at this

/-! ### Monotonicity in the radius -/

private theorem mono_one {h : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (h2 : ContDiffOn ℝ 2 h Ω)
    (hpos : ∀ z ∈ Ω, 0 ≤ Δ h z) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {a : ℂ}
    (ha : closedBall a t ⊆ Ω) :
    ∫ w, mollifierKernel s (w - a) * h w ≤ ∫ w, mollifierKernel t (w - a) * h w := by
  have ht : 0 < t := hs.trans_le hst
  have hW := isSubharmonicWeight_of_contDiffOn hΩ h2 hpos
  have ps := isRadialProfile_mollifier hs
  have pt := isRadialProfile_mollifier ht
  have hsqs : √(s ^ 2) = s := Real.sqrt_sq hs.le
  have hsqt : √(t ^ 2) = t := Real.sqrt_sq ht.le
  have has : closedBall a √(s ^ 2) ⊆ Ω := by
    rw [hsqs]; exact (closedBall_subset_closedBall hst).trans ha
  have hat : closedBall a √(t ^ 2) ⊆ Ω := by rwa [hsqt]
  have es := hW.integral_radialKernel_mul_sub hΩ ps has
  have et := hW.integral_radialKernel_mul_sub hΩ pt hat
  have key : (∫ ζ, radialPotential (averagingProfile (s ^ 2 / 4) (s ^ 2)) (s ^ 2) (ζ - a)
      ∂(volume.restrict Ω).withDensity fun z ↦ ENNReal.ofReal (Δ h z)) ≤
      ∫ ζ, radialPotential (averagingProfile (t ^ 2 / 4) (t ^ 2)) (t ^ 2) (ζ - a)
      ∂(volume.restrict Ω).withDensity fun z ↦ ENNReal.ofReal (Δ h z) := by
    refine integral_mono_ae (hW.integrable_radialPotential_sub hΩ ps has)
      (hW.integrable_radialPotential_sub hΩ pt hat) ?_
    filter_upwards [compl_mem_ae_iff.2 (hW.measure_singleton hΩ a)] with ζ hζ
    have hτ : 0 < ‖ζ - a‖ ^ 2 := by
      have : ζ - a ≠ 0 := sub_ne_zero.2 hζ
      positivity
    have hL := IsRadialProfile.regularizedNegLog_le_of_profileMean_le ps pt
      (t := ‖ζ - a‖ ^ 2) fun τ hτ' ↦ by
        have hτ0 : 0 < τ := hτ.trans_le hτ'
        -- the profile of radius `r` is the dilate of the profile of radius `1`
        have scale : ∀ r : ℝ, 0 < r → profileMean (averagingProfile (r ^ 2 / 4) (r ^ 2)) τ =
            τ⁻¹ * ∫ σ in (0 : ℝ)..τ / r ^ 2, averagingProfile (1 ^ 2 / 4) (1 ^ 2) σ := by
          intro r hr
          have hp : ∀ σ : ℝ, 0 ≤ σ → averagingProfile (r ^ 2 / 4) (r ^ 2) σ =
              averagingProfile (1 ^ 2 / 4) (1 ^ 2) (σ / r ^ 2) / r ^ 2 := by
            intro σ hσ
            have h1 := mollifierKernel_scale 1 hr ((√σ : ℝ) : ℂ)
            simp only [mul_one, mollifierKernel, averagingKernel, radialKernel, norm_div,
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg σ),
              Real.norm_of_nonneg hr.le, div_pow, Real.sq_sqrt hσ] at h1
            have hπ := Real.pi_ne_zero
            field_simp at h1 ⊢
            exact h1
          have h3 : profileMean (averagingProfile (r ^ 2 / 4) (r ^ 2)) τ =
              τ⁻¹ * ∫ σ in (0 : ℝ)..τ, averagingProfile (r ^ 2 / 4) (r ^ 2) σ := by
            have := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
              (averagingProfile (r ^ 2 / 4) (r ^ 2)) hτ0.ne'
            simpa [profileMean] using this
          rw [h3, intervalIntegral.integral_congr (g := fun σ ↦
              averagingProfile (1 ^ 2 / 4) (1 ^ 2) (σ / r ^ 2) / r ^ 2),
            intervalIntegral.integral_div,
            intervalIntegral.integral_comp_div _ (pow_ne_zero 2 hr.ne'),
            zero_div, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
          intro σ hσ
          rw [uIcc_of_le hτ0.le] at hσ
          exact hp σ hσ.1
        have p1 := isRadialProfile_mollifier one_pos
        rw [scale s hs, scale t ht]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hτ0.le)
        exact intervalIntegral.integral_mono_interval le_rfl (by positivity)
          (div_le_div_of_nonneg_left hτ0.le (by positivity) (pow_le_pow_left₀ hs.le hst 2))
          (ae_of_all _ p1.nonneg) (p1.continuous.intervalIntegrable _ _)
    exact mul_le_mul_of_nonpos_left (by linarith)
      (neg_nonpos.2 (inv_nonneg.2 (by positivity)))
  exact sub_le_sub_iff_right (h a) |>.1 (es.le.trans (key.trans et.ge))

private theorem mollify_eq_iterated {v : ℂ × ℂ → ℝ} {s : ℝ} {z : ℂ × ℂ}
    (hi : Integrable fun w ↦
      mollifierKernel s (w.1 - z.1) * mollifierKernel η (w.2 - z.2) * v w) :
    ∫ w, mollifierKernel s (w.1 - z.1) * mollifierKernel η (w.2 - z.2) * v w =
      ∫ x, mollifierKernel s (x - z.1) * ∫ y, mollifierKernel η (y - z.2) * v (x, y) := by
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  simp only [mul_assoc, integral_const_mul]

/-- `mollify η (mollify ε u)` increases with `η`. -/
private theorem mono_mollify (hu : LocallyIntegrableOn u ZB.bidisc) (hs : SliceSubharmonic u)
    (hs' : SliceSubharmonic (u ∘ Prod.swap)) (hε : 0 < ε) {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t)
    {z : ℂ × ℂ} (hz : ‖z‖ + t + ε < 1) :
    mollify s (mollify ε u) z ≤ mollify t (mollify ε u) z := by
  have ht : 0 < t := hs0.trans_le hst
  set v := mollify ε u
  have z1 := norm_fst_le z
  have z2 := norm_snd_le z
  have hcv : ContinuousOn v (ball 0 (1 - ε)) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [mem_ball_zero_iff] at hx
    obtain ⟨r, hxr, hr⟩ := exists_between (show ‖x‖ < 1 - ε by linarith)
    set Q : Set (ℂ × ℂ) := closedBall 0 (r + ε) with hQ
    have hQb : Q ⊆ ZB.bidisc := bidisc_of_closedBall (z := 0) (by simp; linarith)
    have hui : IntegrableOn u Q := hu.integrableOn_compact_subset hQb (isCompact_closedBall _ _)
    have hkc : Continuous (mollifierKernel ε) := (contDiff_mollifierKernel ε).continuous
    have : ContinuousAt (fun y : ℂ × ℂ ↦ ∫ w in Q,
        mollifierKernel ε (w.1 - y.1) * mollifierKernel ε (w.2 - y.2) * u w) x := by
      refine continuousAt_of_dominated (bound := fun w ↦ (4 / (π * ε ^ 2)) ^ 2 * ‖u w‖)
        (Eventually.of_forall fun y ↦
          (continuous_prod_kernel ε y).aestronglyMeasurable.mul hui.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ae_of_all _ fun w ↦ ?_)
        (hui.norm.const_mul _) (ae_of_all _ fun w ↦ by fun_prop)
      rw [norm_mul, norm_mul, sq]
      gcongr <;> exact norm_kernel_le hε _
    refine this.congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxr)] with y hy
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
    rw [prod_eq_zero hε, zero_mul]
    intro h
    apply hw
    rw [hQ, mem_closedBall_zero_iff]
    rw [mem_ball_zero_iff] at hy
    rw [mem_closedBall, dist_eq_norm] at h
    have := norm_le_norm_add_norm_sub' w y
    linarith
  have hvl : LocallyIntegrableOn v (ball 0 (1 - ε)) := hcv.locallyIntegrableOn measurableSet_ball
  have hint : ∀ a b : ℝ, 0 < a → a ≤ t → 0 < b → b ≤ t → Integrable fun w ↦
      mollifierKernel a (w.1 - z.1) * mollifierKernel b (w.2 - z.2) * v w := by
    intro a b ha hat hb hbt
    set K : Set (ℂ × ℂ) := closedBall z t with hK
    have hKb : K ⊆ ball (0 : ℂ × ℂ) (1 - ε) := fun w hw ↦ by
      rw [hK, mem_closedBall, dist_eq_norm] at hw
      have := norm_le_norm_add_norm_sub' w z
      rw [mem_ball_zero_iff]; linarith
    have hka : Continuous (mollifierKernel a) := (contDiff_mollifierKernel a).continuous
    have hkb : Continuous (mollifierKernel b) := (contDiff_mollifierKernel b).continuous
    have h := (hvl.integrableOn_compact_subset hKb (isCompact_closedBall _ _)).continuousOn_mul
      (by fun_prop : Continuous fun w : ℂ × ℂ ↦
        mollifierKernel a (w.1 - z.1) * mollifierKernel b (w.2 - z.2)).continuousOn
      (isCompact_closedBall _ _)
    refine (integrableOn_iff_integrable_of_support_subset fun w hw ↦ ?_).1 h
    have h1 := mul_ne_zero_iff.1 (left_ne_zero_of_mul hw)
    rw [hK, ← Prod.mk.eta (p := z), ← closedBall_prod_same]
    exact ⟨closedBall_subset_closedBall hat (mem_closedBall_of_kernel_ne ha h1.1),
      closedBall_subset_closedBall hbt (mem_closedBall_of_kernel_ne hb h1.2)⟩
  have hball : ∀ c : ℂ, ‖c‖ ≤ ‖z‖ → closedBall c t ⊆ ball 0 (1 - ε) := fun c hc ↦
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have near : ∀ c x : ℂ, ‖c‖ ≤ ‖z‖ → x ∈ closedBall c t → ‖x‖ + ε < 1 := fun c x hc hx ↦ by
    have := mem_ball_zero_iff.1 (hball c hc hx)
    linarith
  -- one variable at a time
  have step1 : mollify s v z ≤
      ∫ w, mollifierKernel s (w.1 - z.1) * mollifierKernel t (w.2 - z.2) * v w := by
    have i1 := hint s s hs0 hst hs0 hst
    have i2 := hint s t hs0 hst ht le_rfl
    rw [mollify, mollify_eq_iterated i1, mollify_eq_iterated i2]
    rw [Measure.volume_eq_prod] at i1 i2
    refine integral_mono (by simpa only [mul_assoc, integral_const_mul] using i1.integral_prod_left)
      (by simpa only [mul_assoc, integral_const_mul] using i2.integral_prod_left) fun x ↦ ?_
    dsimp only
    by_cases hx : mollifierKernel s (x - z.1) = 0
    · rw [hx, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mollifierKernel_nonneg hs0 _)
    have hxε := near _ _ z1 (closedBall_subset_closedBall hst (mem_closedBall_of_kernel_ne hs0 hx))
    obtain ⟨h2, hpos⟩ := slice_subharmonic (locallyIntegrableOn_swap hu) hs' hε hxε
    have e : (fun y ↦ mollify ε (u ∘ Prod.swap) (y, x)) = fun y ↦ v (x, y) :=
      funext fun y ↦ mollify_swap ε u (y, x)
    rw [e] at h2 hpos
    exact mono_one isOpen_ball h2 hpos hs0 hst (hball _ z2)
  have step2 : ∫ w, mollifierKernel s (w.1 - z.1) * mollifierKernel t (w.2 - z.2) * v w ≤
      mollify t v z := by
    have i1 := hint s t hs0 hst ht le_rfl
    have i2 := hint t t ht le_rfl ht le_rfl
    have flip : ∀ a : ℝ, Integrable (fun w ↦
        mollifierKernel a (w.1 - z.1) * mollifierKernel t (w.2 - z.2) * v w) →
        ∫ w, mollifierKernel a (w.1 - z.1) * mollifierKernel t (w.2 - z.2) * v w =
          ∫ y, mollifierKernel t (y - z.2) * ∫ x, mollifierKernel a (x - z.1) * v (x, y) := by
      intro a ha
      rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring
    have out : ∀ a : ℝ, Integrable (fun w ↦
        mollifierKernel a (w.1 - z.1) * mollifierKernel t (w.2 - z.2) * v w) →
        Integrable fun y ↦
          mollifierKernel t (y - z.2) * ∫ x, mollifierKernel a (x - z.1) * v (x, y) := by
      intro a ha
      rw [Measure.volume_eq_prod] at ha
      refine ha.integral_prod_right.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring
    rw [mollify, flip s i1, flip t i2]
    refine integral_mono (out s i1) (out t i2) fun y ↦ ?_
    dsimp only
    by_cases hy : mollifierKernel t (y - z.2) = 0
    · rw [hy, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mollifierKernel_nonneg ht _)
    have hyε := near _ _ z2 (mem_closedBall_of_kernel_ne ht hy)
    obtain ⟨h2, hpos⟩ := slice_subharmonic hu hs hε hyε
    exact mono_one isOpen_ball h2 hpos hs0 hst (hball _ z1)
  exact step1.trans step2

/-- The two regularisations commute. -/
private theorem mollify_comm (hu : LocallyIntegrableOn u ZB.bidisc) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) {z : ℂ × ℂ} (hz : ‖z‖ + s + t < 1) :
    mollify s (mollify t u) z = mollify t (mollify s u) z := by
  set K : ℝ → ℂ × ℂ → ℝ := fun a w ↦ mollifierKernel a w.1 * mollifierKernel a w.2
  have hm : ∀ a f y, mollify a f y = ∫ w, K a (w - y) * f w := fun a f y ↦ rfl
  have hKc : ∀ a, Continuous (K a) := fun a ↦ by
    have h := (contDiff_mollifierKernel a).continuous
    exact (h.comp continuous_fst).mul (h.comp continuous_snd)
  have hK0 : ∀ a, 0 < a → ∀ y w : ℂ × ℂ, K a (w - y) ≠ 0 → w ∈ closedBall y a := by
    intro a ha y w h
    by_contra hc
    exact h (prod_eq_zero ha hc)
  have hKb : ∀ a, 0 < a → ∀ w, ‖K a w‖ ≤ (4 / (π * a ^ 2)) ^ 2 := fun a ha w ↦ by
    rw [norm_mul, sq]
    gcongr <;> exact norm_kernel_le ha _
  have swap : ∀ a b : ℝ, 0 < a → 0 < b → ‖z‖ + a + b < 1 →
      mollify a (mollify b u) z = ∫ v, (∫ w, K a (w - z) * K b (v - w)) * u v := by
    intro a b ha hb hab
    set Q : Set (ℂ × ℂ) := closedBall z (a + b)
    have hQb : Q ⊆ ZB.bidisc := bidisc_of_closedBall (by linarith)
    have hui : Integrable (Q.indicator u) :=
      (hu.integrableOn_compact_subset hQb (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall
    have hfull : ∀ w v, K a (w - z) * K b (v - w) * u v =
        K a (w - z) * K b (v - w) * Q.indicator u v := by
      intro w v
      by_cases hv : v ∈ Q
      · rw [indicator_of_mem hv]
      rcases eq_or_ne (K a (w - z)) 0 with h1 | h1
      · simp [h1]
      rcases eq_or_ne (K b (v - w)) 0 with h2 | h2
      · simp [h2]
      refine absurd ?_ hv
      have e1 := mem_closedBall.1 (hK0 a ha z w h1)
      have e2 := mem_closedBall.1 (hK0 b hb w v h2)
      exact mem_closedBall.2 ((dist_triangle v w z).trans (by linarith))
    have hi : Integrable (Function.uncurry fun w v ↦ K a (w - z) * K b (v - w) * u v)
        (volume.prod volume) := by
      have h1 : Integrable (fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ K a (p.1 - z) * Q.indicator u p.2)
          (volume.prod volume) :=
        Integrable.mul_prod
          (f := fun w ↦ K a (w - z)) (integrable_prod_kernel ha z) hui
      have h2 := h1.bdd_mul (c := (4 / (π * b ^ 2)) ^ 2)
        (f := fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ K b (p.2 - p.1))
        ((hKc b).comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ hKb b hb _)
      refine h2.congr (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [hfull p.1 p.2]
      ring
    calc mollify a (mollify b u) z = ∫ w, ∫ v, K a (w - z) * K b (v - w) * u v := by
          rw [hm]
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only
          rw [hm, ← integral_const_mul]
          simp only [mul_assoc]
      _ = ∫ v, ∫ w, K a (w - z) * K b (v - w) * u v := integral_integral_swap hi
      _ = _ := by simp only [integral_mul_const]
  rw [swap s t hs ht hz, swap t s ht hs (by linarith)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  congr 1
  rw [Measure.volume_eq_prod,
    ← integral_sub_left_eq_self (fun w ↦ K t (w - z) * K s (v - w)) _ (v + z)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [show v + z - w - z = v - w by abel, show v - (v + z - w) = w - z by abel, mul_comm]

/-! ### The approximate identity -/

private theorem abs_mollify_sub_le (hu : LocallyIntegrableOn u ZB.bidisc) (hε : 0 < ε)
    {z : ℂ × ℂ} (hz : ‖z‖ + ε < 1) (c : ℝ) :
    |mollify ε u z - c| ≤ (4 / (π * ε ^ 2)) ^ 2 * ∫ w in closedBall z ε, ‖u w - c‖ := by
  have h1 := integrable_prod_kernel_mul hu hε hz
  have h2 := (integrable_prod_kernel hε z).mul_const c
  have h3 : mollify ε u z - c =
      ∫ w, mollifierKernel ε (w.1 - z.1) * mollifierKernel ε (w.2 - z.2) * (u w - c) := by
    simp only [mul_sub]
    rw [integral_sub h1 h2, integral_mul_const, integral_prod_kernel hε, one_mul, mollify]
  have h4 : IntegrableOn (fun w ↦ ‖u w - c‖) (closedBall z ε) :=
    ((hu.integrableOn_compact_subset (bidisc_of_closedBall hz) (isCompact_closedBall _ _)).sub
      (integrableOn_const (measure_closedBall_lt_top.ne))).norm
  rw [h3, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (IntegrableOn.integrable_indicator (h4.const_mul _) measurableSet_closedBall)
    (ae_of_all _ fun w ↦ ?_)
  dsimp only
  by_cases hw : w ∈ closedBall z ε
  · rw [indicator_of_mem hw, norm_mul, norm_mul, sq]
    gcongr <;> exact norm_kernel_le hε _
  · rw [indicator_of_notMem hw, prod_eq_zero hε hw, zero_mul, norm_zero]

private theorem volume_real_closedBall (z : ℂ × ℂ) (hε : 0 < ε) :
    volume.real (closedBall z ε) = (π * ε ^ 2) ^ 2 := by
  rw [← Prod.mk.eta (p := z), ← closedBall_prod_same, Measure.volume_eq_prod, measureReal_prod_prod,
    measureReal_def, Complex.volume_closedBall, measureReal_def, Complex.volume_closedBall]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε.le,
    ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

private theorem tendsto_mollify_of_continuousAt (hu : LocallyIntegrableOn u ZB.bidisc)
    {z : ℂ × ℂ} (hz : ‖z‖ < 1) (hc : ContinuousAt u z) :
    Tendsto (fun ε ↦ mollify ε u z) (𝓝[>] 0) (𝓝 (u z)) := by
  rw [Metric.tendsto_nhds]
  intro d hd
  obtain ⟨r, hr, hru⟩ := Metric.continuousAt_iff.1 hc (d / 32) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr (show (0 : ℝ) < 1 - ‖z‖ by linarith))] with ε hε
  have h1 : ε < r := hε.2.trans_le (min_le_left _ _)
  have h2 : ‖z‖ + ε < 1 := by have := hε.2.trans_le (min_le_right _ _); linarith
  have h3 : ‖∫ w in closedBall z ε, ‖u w - u z‖‖ ≤ d / 32 * volume.real (closedBall z ε) := by
    refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun w hw ↦ ?_
    rw [norm_norm, ← dist_eq_norm]
    exact (hru ((mem_closedBall.1 hw).trans_lt h1)).le
  rw [volume_real_closedBall z hε.1] at h3
  have h4 := abs_mollify_sub_le hu hε.1 h2 (u z)
  rw [Real.dist_eq]
  refine h4.trans_lt ?_
  calc _ ≤ (4 / (π * ε ^ 2)) ^ 2 * (d / 32 * (π * ε ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans h3) (by positivity)
    _ = d / 2 := by
        have := hε.1.ne'
        have := Real.pi_ne_zero
        field_simp
        ring
    _ < d := by linarith

/-- The regularisations tend to `u` almost everywhere. -/
theorem ae_tendsto_mollify (hu : LocallyIntegrableOn u ZB.bidisc) :
    ∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)),
      Tendsto (fun ε ↦ mollify ε u z) (𝓝[>] 0) (𝓝 (u z)) := by
  have main : ∀ n : ℕ, ∀ᵐ z : ℂ × ℂ, ‖z‖ < 1 - 1 / (n + 1) →
      Tendsto (fun ε ↦ mollify ε u z) (𝓝[>] 0) (𝓝 (u z)) := by
    intro n
    set r : ℝ := 1 - 1 / (n + 1)
    have hr1 : r < 1 := by
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
    set v := (closedBall (0 : ℂ × ℂ) r).indicator u with hv
    have hvi : Integrable v := (hu.integrableOn_compact_subset
      (bidisc_of_closedBall (z := 0) (by simpa using hr1))
      (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
    filter_upwards [(Besicovitch.vitaliFamily
      (volume : Measure (ℂ × ℂ))).ae_tendsto_average_norm_sub
      hvi.locallyIntegrable] with z hz hzr
    have h1 := hz.comp (Besicovitch.tendsto_filterAt volume z)
    have h2 : Tendsto (fun ε ↦ 16 * ⨍ w in closedBall z ε, ‖v w - v z‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using h1.const_mul 16
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h2
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r - ‖z‖ by linarith)] with ε hε
    have h3 : ‖z‖ + ε < 1 := by linarith [hε.2]
    have h4 : ∫ w in closedBall z ε, ‖u w - u z‖ = ∫ w in closedBall z ε, ‖v w - v z‖ := by
      refine setIntegral_congr_fun measurableSet_closedBall fun w hw ↦ ?_
      have hw' : w ∈ closedBall (0 : ℂ × ℂ) r := by
        rw [mem_closedBall_zero_iff]
        rw [mem_closedBall, dist_eq_norm] at hw
        have := norm_le_norm_add_norm_sub' w z
        linarith [hε.2]
      rw [hv, indicator_of_mem hw', indicator_of_mem (mem_closedBall_zero_iff.2 hzr.le)]
    rw [Real.dist_eq]
    refine (abs_mollify_sub_le hu hε.1 h3 (u z)).trans_eq ?_
    rw [h4, setAverage_eq, volume_real_closedBall z hε.1, smul_eq_mul]
    have := hε.1.ne'
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [ae_restrict_iff' ZB.bidisc.isOpen.measurableSet]
  filter_upwards [ae_all_iff.2 main] with z hz hzb
  have h1 : ‖z‖ < 1 := max_lt (mem_ball_zero_iff.1 hzb.1) (mem_ball_zero_iff.1 hzb.2)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 - ‖z‖ by linarith)
  exact hz n (by linarith)

/-! ### Monotonicity of the regularisations of `u` -/

/-- The regularisations of a plurisubharmonic function increase with the radius. -/
theorem mollify_mono (hu : LocallyIntegrableOn u ZB.bidisc) (hs : SliceSubharmonic u)
    (hs' : SliceSubharmonic (u ∘ Prod.swap)) {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) {z : ℂ × ℂ}
    (hz : ‖z‖ + t < 1) : mollify s u z ≤ mollify t u z := by
  have ht : 0 < t := hs0.trans_le hst
  have lim : ∀ a : ℝ, 0 < a → a ≤ t →
      Tendsto (fun ε ↦ mollify a (mollify ε u) z) (𝓝[>] 0) (𝓝 (mollify a u z)) := by
    intro a ha hat
    have hcont : ContinuousOn (mollify a u) (ball 0 (1 - a)) := by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      rw [mem_ball_zero_iff] at hx
      obtain ⟨r, hxr, hr⟩ := exists_between (show ‖x‖ < 1 - a by linarith)
      set Q : Set (ℂ × ℂ) := closedBall 0 (r + a) with hQ
      have hQb : Q ⊆ ZB.bidisc := bidisc_of_closedBall (z := 0) (by simp; linarith)
      have hui : IntegrableOn u Q := hu.integrableOn_compact_subset hQb (isCompact_closedBall _ _)
      have hkc : Continuous (mollifierKernel a) := (contDiff_mollifierKernel a).continuous
      have : ContinuousAt (fun y : ℂ × ℂ ↦ ∫ w in Q,
          mollifierKernel a (w.1 - y.1) * mollifierKernel a (w.2 - y.2) * u w) x := by
        refine continuousAt_of_dominated (bound := fun w ↦ (4 / (π * a ^ 2)) ^ 2 * ‖u w‖)
          (Eventually.of_forall fun y ↦
            (continuous_prod_kernel a y).aestronglyMeasurable.mul hui.aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ ae_of_all _ fun w ↦ ?_)
          (hui.norm.const_mul _) (ae_of_all _ fun w ↦ by fun_prop)
        rw [norm_mul, norm_mul, sq]
        gcongr <;> exact norm_kernel_le ha _
      refine this.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxr)] with y hy
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
      rw [prod_eq_zero ha, zero_mul]
      intro h
      apply hw
      rw [hQ, mem_closedBall_zero_iff]
      rw [mem_ball_zero_iff] at hy
      rw [mem_closedBall, dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub' w y
      linarith
    -- `mollify a u`, cut to the bidisc, is locally integrable near `z`
    set r : ℝ := (‖z‖ + (1 - a)) / 2 with hr
    have hzr : ‖z‖ < r := by rw [hr]; linarith
    have hra : r < 1 - a := by rw [hr]; linarith
    set f := (closedBall (0 : ℂ × ℂ) r).indicator (mollify a u) with hf
    have hfi : Integrable f := ((hcont.mono (closedBall_subset_ball hra)).integrableOn_compact
      (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
    have hfz : f z = mollify a u z := indicator_of_mem (mem_closedBall_zero_iff.2 hzr.le) _
    have hfc : ContinuousAt f z := by
      refine (hcont.continuousAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (hzr.trans hra)))).congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzr)] with y hy
      exact (indicator_of_mem (ball_subset_closedBall hy) _).symm
    have h := tendsto_mollify_of_continuousAt (hfi.locallyIntegrable.locallyIntegrableOn _)
      (show ‖z‖ < 1 by linarith) hfc
    rw [hfz] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (show (0 : ℝ) < r - ‖z‖ by linarith)
      (show (0 : ℝ) < 1 - ‖z‖ - a by linarith))] with ε hε
    have h1 : ε < r - ‖z‖ := hε.2.trans_le (min_le_left _ _)
    have h2 : ε < 1 - ‖z‖ - a := hε.2.trans_le (min_le_right _ _)
    rw [mollify_comm hu ha hε.1 (by linarith only [h2])]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    by_cases hw : w ∈ closedBall z ε
    · have hw' : w ∈ closedBall (0 : ℂ × ℂ) r := by
        rw [mem_closedBall_zero_iff]
        rw [mem_closedBall, dist_eq_norm] at hw
        have := norm_le_norm_add_norm_sub' w z
        linarith
      rw [hf, indicator_of_mem hw']
    · rw [prod_eq_zero hε.1 hw, zero_mul, zero_mul]
  refine le_of_tendsto_of_tendsto (lim s hs0 hst) (lim t ht le_rfl) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - ‖z‖ - t by linarith)] with ε hε
  exact mono_mollify hu hs hs' hε.1 hs0 hst (by linarith [hε.2])

/-! ### Solutions of `i∂∂̄u = Θ` -/

private theorem dz_dzbar_prod {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (w : ℂ × ℂ) :
    ZB.dz 0 (ZB.dzbar 0 fun w ↦ (f w.1 : ℂ) * (g w.2 : ℂ)) w = (Δ f w.1 / 4 : ℝ) * (g w.2 : ℂ) ∧
    ZB.dz 1 (ZB.dzbar 1 fun w ↦ (f w.1 : ℂ) * (g w.2 : ℂ)) w =
      (f w.1 : ℂ) * (Δ g w.2 / 4 : ℝ) := by
  have d : ∀ F G : ℂ → ℂ, Differentiable ℝ F → Differentiable ℝ G → ∀ (x v : ℂ × ℂ),
      fderiv ℝ (fun w : ℂ × ℂ ↦ F w.1 * G w.2) x v =
        F x.1 * fderiv ℝ G x.2 v.2 + G x.2 * fderiv ℝ F x.1 v.1 := by
    intro F G hF hG x v
    have h1 : HasFDerivAt (fun w : ℂ × ℂ ↦ F w.1)
        ((fderiv ℝ F x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) x :=
      (hF x.1).hasFDerivAt.comp x hasFDerivAt_fst
    have h2 : HasFDerivAt (fun w : ℂ × ℂ ↦ G w.2)
        ((fderiv ℝ G x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x :=
      (hG x.2).hasFDerivAt.comp x hasFDerivAt_snd
    have h := h1.mul h2
    rw [show (fun w : ℂ × ℂ ↦ F w.1 * G w.2) = (fun w ↦ F w.1) * fun w ↦ G w.2 from rfl,
      h.fderiv]
    simp
  have hF : ContDiff ℝ 2 (cplx f) := contDiff_cplx hf
  have hG : ContDiff ℝ 2 (cplx g) := contDiff_cplx hg
  have hFd := hF.differentiable two_ne_zero
  have hGd := hG.differentiable two_ne_zero
  have dF : Differentiable ℝ (dbar (cplx f)) := fun x ↦
    differentiableAt_dbar ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
  have dG : Differentiable ℝ (dbar (cplx g)) := fun x ↦
    differentiableAt_dbar ((hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
  have e0 : (ZB.dzbar 0 fun w ↦ cplx f w.1 * cplx g w.2) =
      fun w ↦ dbar (cplx f) w.1 * cplx g w.2 := by
    funext x
    simp only [ZB.dzbar, ZB.dir, reduceIte, Prod.smul_mk, d _ _ hFd hGd, map_zero,
      mul_zero, zero_add, smul_eq_mul, mul_one, dbar]
    ring
  have e1 : (ZB.dzbar 1 fun w ↦ cplx f w.1 * cplx g w.2) =
      fun w ↦ cplx f w.1 * dbar (cplx g) w.2 := by
    funext x
    simp only [ZB.dzbar, ZB.dir, one_ne_zero, reduceIte, Prod.smul_mk, d _ _ hFd hGd,
      map_zero, mul_zero, add_zero, smul_eq_mul, mul_one, dbar]
    ring
  have lap : ∀ h : ℂ → ℝ, ContDiff ℝ 2 h → ∀ x : ℂ, dz (dbar (cplx h)) x = (Δ h x / 4 : ℝ) := by
    intro h hh x
    rw [dz_dbar_cplx hh.contDiffAt, laplacian_eq_four_mul_ddbar]
    push_cast
    ring
  constructor
  · change ZB.dz 0 (ZB.dzbar 0 fun w ↦ cplx f w.1 * cplx g w.2) w = _
    rw [e0, ← cplx_apply g, ← lap f hf]
    simp only [ZB.dz, ZB.dir, reduceIte, Prod.smul_mk, d _ _ dF hGd, map_zero,
      mul_zero, zero_add, smul_eq_mul, mul_one, dz]
    ring
  · change ZB.dz 1 (ZB.dzbar 1 fun w ↦ cplx f w.1 * cplx g w.2) w = _
    rw [e1, ← cplx_apply f, ← lap g hg]
    simp only [ZB.dz, ZB.dir, one_ne_zero, reduceIte, Prod.smul_mk, d _ _ hFd dG,
      map_zero, mul_zero, add_zero, smul_eq_mul, mul_one, dz]
    ring

/-- A solution of `i∂∂̄u = Θ`, `Θ ≥ 0`, is subharmonic in each variable, in the sense of
`SliceSubharmonic`. -/
theorem sliceSubharmonic_of_isSolution {Θ : ZB.ClosedPositiveCurrent} (hu : ZB.IsSolution Θ u) :
    SliceSubharmonic u ∧ SliceSubharmonic (u ∘ Prod.swap) := by
  have main : ∀ η : ℝ, 0 < η → ∀ z : ℂ × ℂ, ‖z‖ + η < 1 →
      0 ≤ (∫ w, Δ (mollifierKernel η) (w.1 - z.1) * mollifierKernel η (w.2 - z.2) * u w) ∧
      0 ≤ ∫ w, mollifierKernel η (w.1 - z.1) * Δ (mollifierKernel η) (w.2 - z.2) * u w := by
    intro η hη z hz
    set f : ℂ → ℝ := fun x ↦ mollifierKernel η (x - z.1) with hf
    set g : ℂ → ℝ := fun x ↦ mollifierKernel η (x - z.2) with hg
    have hfs : ContDiff ℝ (⊤ : ℕ∞) f :=
      (contDiff_mollifierKernel η).comp (contDiff_id.sub contDiff_const)
    have hgs : ContDiff ℝ (⊤ : ℕ∞) g :=
      (contDiff_mollifierKernel η).comp (contDiff_id.sub contDiff_const)
    have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have hsupp : Function.support (fun w : ℂ × ℂ ↦ (f w.1 : ℂ) * (g w.2 : ℂ)) ⊆ closedBall z η := by
      intro w hw
      by_contra hc
      apply hw
      dsimp only
      rw [← Complex.ofReal_mul, hf, hg, prod_eq_zero hη hc, Complex.ofReal_zero]
    let φ : 𝓓(ZB.bidisc, ℂ) :=
      { toFun := fun w ↦ (f w.1 : ℂ) * (g w.2 : ℂ)
        contDiff' := (Complex.ofRealCLM.contDiff.comp (hfs.comp contDiff_fst)).mul
          (Complex.ofRealCLM.contDiff.comp (hgs.comp contDiff_snd))
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall _ _) hsupp
        tsupport_subset' := (closure_minimal hsupp isClosed_closedBall).trans
          (bidisc_of_closedBall hz) }
    have hφ : ∀ w, (0 : ℂ) ≤ φ w := by
      intro w
      change (0 : ℂ) ≤ (f w.1 : ℂ) * (g w.2 : ℂ)
      rw [← Complex.ofReal_mul]
      exact Complex.zero_le_real.2
        (mul_nonneg (mollifierKernel_nonneg hη _) (mollifierKernel_nonneg hη _))
    have hlf : ∀ x, Δ f x = Δ (mollifierKernel η) (x - z.1) := fun x ↦ by
      rw [laplacian_eq_four_mul_ddbar, laplacian_eq_four_mul_ddbar, hf, ddbar_comp_sub]
    have hlg : ∀ x, Δ g x = Δ (mollifierKernel η) (x - z.2) := fun x ↦ by
      rw [laplacian_eq_four_mul_ddbar, laplacian_eq_four_mul_ddbar, hg, ddbar_comp_sub]
    have val : ∀ (j : Fin 2) (F : ℂ × ℂ → ℝ), (∀ w, ZB.dz j (ZB.dzbar j φ) w = (F w / 4 : ℝ)) →
        (∀ w ∉ closedBall z η, F w = 0) → 0 ≤ ∫ w, F w * u w := by
      intro j F hF hF0
      have h0 := Θ.nonneg φ hφ (Pi.single j 1)
      have hs : ∑ a, ∑ b, (Pi.single j (1 : ℂ) : Fin 2 → ℂ) a *
          (starRingEnd ℂ) ((Pi.single j (1 : ℂ) : Fin 2 → ℂ) b) * Θ.coeff a b φ =
          Θ.coeff j j φ := by
        fin_cases j <;> simp [Fin.sum_univ_two]
      rw [hs, hu.coeff_eq] at h0
      have h1 : ∫ w in (ZB.bidisc : Set (ℂ × ℂ)), (u w : ℂ) * ZB.dz j (ZB.dzbar j φ) w =
          ((∫ w, F w * u w) / 4 : ℝ) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_div,
          ← integral_complex_ofReal]
        · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only
          rw [hF]
          push_cast
          ring
        · intro w hw
          rw [hF, hF0 w fun h ↦ hw (bidisc_of_closedBall hz h)]
          simp
      rw [h1, Complex.zero_le_real] at h0
      linarith
    have mem : ∀ w : ℂ × ℂ, w ∉ closedBall z η → η < ‖w.1 - z.1‖ ∨ η < ‖w.2 - z.2‖ := by
      intro w hw
      by_contra h
      push Not at h
      apply hw
      rw [← Prod.mk.eta (p := z), ← closedBall_prod_same]
      exact ⟨mem_closedBall_iff_norm.2 h.1, mem_closedBall_iff_norm.2 h.2⟩
    constructor
    · refine val 0 _ (fun w ↦ ?_) fun w hw ↦ ?_
      · refine ((dz_dzbar_prod (hfs.of_le h2) (hgs.of_le h2) w).1).trans ?_
        rw [hlf]
        simp only [hg]
        push_cast
        ring
      · rcases mem w hw with h | h
        · rw [laplacian_kernel_eq_zero hη h, zero_mul]
        · rw [mollifierKernel_eq_zero hη h.le, mul_zero]
    · refine val 1 _ (fun w ↦ ?_) fun w hw ↦ ?_
      · refine ((dz_dzbar_prod (hfs.of_le h2) (hgs.of_le h2) w).2).trans ?_
        rw [hlg]
        simp only [hf]
        push_cast
        ring
      · rcases mem w hw with h | h
        · rw [mollifierKernel_eq_zero hη h.le, zero_mul]
        · rw [laplacian_kernel_eq_zero hη h, mul_zero]
  refine ⟨fun η hη z hz ↦ (main η hη z hz).1, fun η hη z hz ↦ ?_⟩
  have h := (main η hη z.swap (by
    rwa [show ‖z.swap‖ = ‖z‖ by simp [Prod.norm_def, max_comm]])).2
  refine h.trans_eq ?_
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  ring

end Tesi.Growth
