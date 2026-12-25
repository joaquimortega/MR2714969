/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma27
public import ZeroSetsBidisk.MainTheorem
public import AnalysisToolkit.Weights.Mollifier

/-!
# Lemma 2.6: smooth approximations of a potential

For `w` integrable on the bidisc with `i∂∂̄w = Θ`, the regularisations of `w`, composed with the
dilation by `1 - 2ε`, have smooth currents whose slices are averages of the slices of `Θ`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter AnalysisToolkit ProbabilityTheory
open scoped Topology Real ENNReal NNReal ComplexConjugate ContDiff Distributions Convolution

namespace Tesi.Bounded

/-- Lebesgue measure of `ℂ²` is a Haar measure. -/
local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The product of two radial mollifiers of radius `ε`. -/
noncomputable def bump (ε : ℝ) (y : ℂ × ℂ) : ℝ :=
  mollifierKernel ε y.1 * mollifierKernel ε y.2

/-- The regularisation of `F`. -/
noncomputable def smth (ε : ℝ) (F : ℂ × ℂ → ℝ) (x : ℂ × ℂ) : ℝ := ∫ t, F t * bump ε (t - x)

variable {ε : ℝ} {F : ℂ × ℂ → ℝ}

theorem bump_nonneg (hε : 0 < ε) (y : ℂ × ℂ) : 0 ≤ bump ε y :=
  mul_nonneg (mollifierKernel_nonneg hε _) (mollifierKernel_nonneg hε _)

theorem bump_neg (ε : ℝ) (y : ℂ × ℂ) : bump ε (-y) = bump ε y := by
  have h : ∀ x : ℂ, mollifierKernel ε (-x) = mollifierKernel ε x := fun x ↦ by
    simp only [mollifierKernel, averagingKernel, radialKernel, norm_neg]
  simp only [bump, Prod.fst_neg, Prod.snd_neg, h]

theorem contDiff_bump (ε : ℝ) : ContDiff ℝ ∞ (bump ε) :=
  ((contDiff_mollifierKernel ε).comp contDiff_fst).mul
    ((contDiff_mollifierKernel ε).comp contDiff_snd)

theorem bump_ne_zero (hε : 0 < ε) {y : ℂ × ℂ} (h : bump ε y ≠ 0) : ‖y‖ < ε := by
  have h' := mul_ne_zero_iff.1 h
  rw [Prod.norm_def]
  exact max_lt (not_le.1 fun hc ↦ h'.1 (mollifierKernel_eq_zero hε hc))
    (not_le.1 fun hc ↦ h'.2 (mollifierKernel_eq_zero hε hc))

theorem tsupport_bump_subset (hε : 0 < ε) (x : ℂ × ℂ) :
    tsupport (fun t ↦ bump ε (t - x)) ⊆ closedBall x ε := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  exact (bump_ne_zero hε ht).le

theorem hasCompactSupport_bump (hε : 0 < ε) : HasCompactSupport (bump ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ × ℂ) ε)
    fun y hy ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact (bump_ne_zero hε hy).le

theorem continuous_bump (ε : ℝ) : Continuous (bump ε) := (contDiff_bump ε).continuous

theorem integrable_bump_sub (hε : 0 < ε) (x : ℂ × ℂ) : Integrable fun t ↦ bump ε (t - x) := by
  refine ((continuous_bump ε).comp
    (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun t ht ↦ ?_)
  exact tsupport_bump_subset hε x (subset_tsupport _ ht)

theorem integral_bump_sub (hε : 0 < ε) (x : ℂ × ℂ) : ∫ t, bump ε (t - x) = 1 := by
  simp only [bump, Prod.fst_sub, Prod.snd_sub]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun a ↦ mollifierKernel ε (a - x.1))
    (fun b ↦ mollifierKernel ε (b - x.2)), integral_mollifierKernel_sub hε,
    integral_mollifierKernel_sub hε, one_mul]

/-! ### Smoothness and derivatives -/

private theorem smth_eq_conv (ε : ℝ) (F : ℂ × ℂ → ℝ) :
    smth ε F = F ⋆[ContinuousLinearMap.mul ℝ ℝ] bump ε := by
  funext x
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change F t * bump ε (t - x) = F t * bump ε (x - t)
  rw [← bump_neg, neg_sub]

theorem contDiff_smth (hε : 0 < ε) (hF : Integrable F) : ContDiff ℝ ∞ (smth ε F) := by
  rw [smth_eq_conv]
  exact (hasCompactSupport_bump hε).contDiff_convolution_right _ hF.locallyIntegrable
    (contDiff_bump ε)

private theorem fderiv_conv_apply (hF : Integrable F) {g : ℂ × ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (x v : ℂ × ℂ) :
    fderiv ℝ (F ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x v
      = (F ⋆[ContinuousLinearMap.mul ℝ ℝ] fun y ↦ fderiv ℝ g y v) x := by
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hF.locallyIntegrable hg x
  rw [h.fderiv]
  exact convolution_precompR_apply _ hF.locallyIntegrable (hc.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero) x v

private theorem fderiv_neg_arg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℂ × ℂ → G) (x : ℂ × ℂ) : fderiv ℝ (fun y ↦ f (-y)) x = -fderiv ℝ f (-x) := by
  have h := (ContinuousLinearEquiv.neg ℝ (M := ℂ × ℂ)).comp_right_fderiv (f := f) (x := x)
  refine h.trans (ContinuousLinearMap.ext fun v ↦ ?_)
  simp

private theorem fderiv_fderiv_smth (hε : 0 < ε) (hF : Integrable F) (x a b : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ (smth ε F)) x a b
      = ∫ t, F t * fderiv ℝ (fderiv ℝ (bump ε)) (t - x) a b := by
  have hb : ContDiff ℝ ∞ (bump ε) := contDiff_bump ε
  have hc := hasCompactSupport_bump hε
  have hd : ContDiff ℝ 1 fun y ↦ fderiv ℝ (bump ε) y b :=
    (hb.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply contDiff_const
  have h1 : (fun x ↦ fderiv ℝ (smth ε F) x b)
      = F ⋆[ContinuousLinearMap.mul ℝ ℝ] fun y ↦ fderiv ℝ (bump ε) y b := by
    funext y
    rw [smth_eq_conv]
    exact fderiv_conv_apply hF (hb.of_le (WithTop.coe_le_coe.2 le_top)) hc y b
  have hs : DifferentiableAt ℝ (fderiv ℝ (smth ε F)) x :=
    (((contDiff_smth hε hF).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      one_ne_zero).differentiableAt
  have h2 : fderiv ℝ (fderiv ℝ (smth ε F)) x a b
      = fderiv ℝ (fun x ↦ fderiv ℝ (smth ε F) x b) x a := by
    exact (congrArg (fun L ↦ L a) ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x
      hs.hasFDerivAt).fderiv).symm
  rw [h2, h1, fderiv_conv_apply hF hd (hc.fderiv_apply ℝ b)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have h3 : ∀ y, fderiv ℝ (fun y ↦ fderiv ℝ (bump ε) y b) y a
      = fderiv ℝ (fderiv ℝ (bump ε)) y a b := by
    intro y
    have hd' : DifferentiableAt ℝ (fderiv ℝ (bump ε)) y :=
      ((hb.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
        one_ne_zero).differentiableAt
    exact congrArg (fun L ↦ L a) ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp y
      hd'.hasFDerivAt).fderiv
  have h4 : fderiv ℝ (fderiv ℝ (bump ε)) (x - t)
      = fderiv ℝ (fderiv ℝ (bump ε)) (t - x) := by
    have e1 : (fun y ↦ bump ε (-y)) = bump ε := funext (bump_neg ε)
    have e2 : ∀ y, fderiv ℝ (bump ε) (-y) = -fderiv ℝ (bump ε) y := by
      intro y
      have h := fderiv_neg_arg (bump ε) y
      rw [e1] at h
      rw [h, neg_neg]
    have e3 : (fun y ↦ fderiv ℝ (bump ε) (-y)) = -fderiv ℝ (bump ε) := funext e2
    have h := fderiv_neg_arg (fderiv ℝ (bump ε)) (t - x)
    rw [e3, fderiv_neg, neg_sub] at h
    exact (neg_injective h).symm
  change F t * fderiv ℝ (fun y ↦ fderiv ℝ (bump ε) y b) (x - t) a = _
  rw [h3, h4]

/-- The coefficients of `i∂∂̄f` in terms of the second derivative of the real function `f`. -/
theorem leviCoeff_eq_fderiv {f : ℂ × ℂ → ℝ} (hf : ContDiff ℝ 2 f) (j k : Fin 2) (x : ℂ × ℂ) :
    leviCoeff f j k x
      = ((fderiv ℝ (fderiv ℝ f) x (ZB.dir j) (ZB.dir k) : ℂ)
        + Complex.I * (fderiv ℝ (fderiv ℝ f) x (ZB.dir j) (Complex.I • ZB.dir k) : ℂ)
        - Complex.I * (fderiv ℝ (fderiv ℝ f) x (Complex.I • ZB.dir j) (ZB.dir k) : ℂ)
        + (fderiv ℝ (fderiv ℝ f) x (Complex.I • ZB.dir j) (Complex.I • ZB.dir k) : ℂ)) / 4 := by
  have hat : ContDiffAt ℝ 2 (fun z ↦ (f z : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.comp hf).contDiffAt
  have hh : ∀ a b, ZB.hess (fun z ↦ (f z : ℂ)) x a b = (fderiv ℝ (fderiv ℝ f) x a b : ℂ) := by
    intro a b
    have h1 : fderiv ℝ (fun z ↦ (f z : ℂ)) = fun z ↦ Complex.ofRealCLM.comp (fderiv ℝ f z) := by
      funext z
      exact (Complex.ofRealCLM.hasFDerivAt.comp z
        (hf.differentiable two_ne_zero).differentiableAt.hasFDerivAt).fderiv
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
    have h := (ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp
      x hdf.hasFDerivAt
    rw [ZB.hess, h1]
    exact congrArg (fun L ↦ L a b) h.fderiv
  rw [leviCoeff, ZB.dz_dzbar_eq hat, hh, hh, hh, hh]

private theorem integrable_mul_fderiv (hε : 0 < ε) (hF : Integrable F) (x a b : ℂ × ℂ) :
    Integrable fun t ↦ (F t : ℂ) * (fderiv ℝ (fderiv ℝ (bump ε)) (t - x) a b : ℂ) := by
  have hb : ContDiff ℝ ∞ (bump ε) := contDiff_bump ε
  have hc : Continuous fun y ↦ fderiv ℝ (fderiv ℝ (bump ε)) y a b :=
    (((hb.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hs : HasCompactSupport fun y ↦ fderiv ℝ (fderiv ℝ (bump ε)) y a b :=
    (((hasCompactSupport_bump hε).fderiv ℝ).fderiv ℝ).comp_left
      (g := fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ ↦ L a b) rfl
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  refine hF.ofReal.mul_bdd (c := C)
    (Complex.continuous_ofReal.comp (hc.comp (continuous_id.sub
      continuous_const))).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Complex.norm_real]
  exact hC _

theorem leviCoeff_smth (hε : 0 < ε) (hF : Integrable F) (j k : Fin 2) (x : ℂ × ℂ) :
    leviCoeff (smth ε F) j k x = ∫ t, (F t : ℂ) * leviCoeff (bump ε) j k (t - x) := by
  have h2 : ContDiff ℝ 2 (smth ε F) := (contDiff_smth hε hF).of_le (WithTop.coe_le_coe.2 le_top)
  have hb2 : ContDiff ℝ 2 (bump ε) := (contDiff_bump ε).of_le (WithTop.coe_le_coe.2 le_top)
  have e : ∀ a b, (fderiv ℝ (fderiv ℝ (smth ε F)) x a b : ℂ)
      = ∫ t, (F t : ℂ) * (fderiv ℝ (fderiv ℝ (bump ε)) (t - x) a b : ℂ) := by
    intro a b
    rw [fderiv_fderiv_smth hε hF, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun t ↦ Complex.ofReal_mul _ _)
  rw [leviCoeff_eq_fderiv h2, e, e, e, e]
  set g : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → ℂ := fun a b t ↦
    (F t : ℂ) * (fderiv ℝ (fderiv ℝ (bump ε)) (t - x) a b : ℂ)
  have i : ∀ a b, Integrable (g a b) := integrable_mul_fderiv hε hF x
  have i2 : ∀ a b, Integrable fun t ↦ Complex.I * g a b t := fun a b ↦ (i a b).const_mul _
  have i12 : ∀ a b c d, Integrable fun t ↦ g a b t + Complex.I * g c d t :=
    fun a b c d ↦ (i a b).add (i2 c d)
  have i123 : ∀ a b c d e f, Integrable fun t ↦
      g a b t + Complex.I * g c d t - Complex.I * g e f t :=
    fun a b c d e f ↦ (i12 a b c d).sub (i2 e f)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i _ _) (i2 _ _),
    ← integral_sub (i12 _ _ _ _) (i2 _ _), ← integral_add (i123 _ _ _ _ _ _) (i _ _),
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [leviCoeff_eq_fderiv hb2]
  ring

/-! ### The test function -/

/-- The product mollifier at `x`, as a test function of the bidisc. -/
noncomputable def bumpTest (hε : 0 < ε) (x : ℂ × ℂ) (hx : ‖x‖ + ε < 1) : 𝓓(ZB.bidisc, ℂ) where
  toFun t := (bump ε (t - x) : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp
    ((contDiff_bump ε).comp (contDiff_id.sub contDiff_const))
  hasCompactSupport' := by
    refine (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
      ((subset_tsupport _).trans (tsupport_bump_subset hε x))).comp_left
      (g := Complex.ofReal) Complex.ofReal_zero
  tsupport_subset' := by
    have h1 : tsupport (fun t ↦ (bump ε (t - x) : ℂ)) ⊆ closedBall x ε :=
      (tsupport_comp_subset Complex.ofReal_zero _).trans (tsupport_bump_subset hε x)
    refine h1.trans fun t ht ↦ ?_
    rw [mem_closedBall, dist_eq_norm] at ht
    have h2 : ‖t‖ < 1 := by
      have := norm_le_norm_add_norm_sub' t x
      linarith
    rw [Prod.norm_def, max_lt_iff] at h2
    exact ⟨mem_ball_zero_iff.2 h2.1, mem_ball_zero_iff.2 h2.2⟩

theorem dz_dzbar_bumpTest (hε : 0 < ε) (x : ℂ × ℂ) (hx : ‖x‖ + ε < 1) (j k : Fin 2) (t : ℂ × ℂ) :
    ZB.dz j (ZB.dzbar k (bumpTest hε x hx)) t = leviCoeff (bump ε) j k (t - x) := by
  have e : (bumpTest hε x hx : ℂ × ℂ → ℂ) = fun t ↦ ((bump ε (t - x) : ℝ) : ℂ) := rfl
  have h1 : ∀ (f : ℂ × ℂ → ℂ) (l : Fin 2),
      (ZB.dzbar l fun t ↦ f (t - x)) = fun t ↦ ZB.dzbar l f (t - x) := by
    intro f l
    funext s
    simp only [ZB.dzbar, fderiv_comp_sub]
  have h2 : ∀ (f : ℂ × ℂ → ℂ) (l : Fin 2) (s : ℂ × ℂ),
      ZB.dz l (fun t ↦ f (t - x)) s = ZB.dz l f (s - x) := by
    intro f l s
    simp only [ZB.dz, fderiv_comp_sub]
  rw [e, h1 (fun y ↦ (bump ε y : ℂ)), h2]
  rfl

/-- The derivatives of the regularisation are the coefficients of the current. -/
theorem leviCoeff_smth_eq_coeff {Θ : ZB.ClosedPositiveCurrent} {w : ℂ × ℂ → ℝ}
    (hw : ZB.IsSolution Θ w) (hi : IntegrableOn w (ZB.bidisc : Set (ℂ × ℂ))) (hε : 0 < ε)
    (x : ℂ × ℂ) (hx : ‖x‖ + ε < 1) (j k : Fin 2) :
    leviCoeff (smth ε ((ZB.bidisc : Set (ℂ × ℂ)).indicator w)) j k x
      = Θ.coeff j k (bumpTest hε x hx) := by
  have hF : Integrable ((ZB.bidisc : Set (ℂ × ℂ)).indicator w) :=
    (integrable_indicator_iff ZB.measurableSet_bidisc).2 hi
  rw [leviCoeff_smth hε hF, hw.coeff_eq, ← integral_indicator ZB.measurableSet_bidisc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ (ZB.bidisc : Set (ℂ × ℂ))
  · simp only [indicator_of_mem ht, dz_dzbar_bumpTest]
  · simp [indicator_of_notMem ht]

end Tesi.Bounded
