/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Complements.GaussBasic
public import TesiOrtegaCerda.Chapter2.Complements.GaussRadial
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution

/-!
# Theorem 2.8 of chapter 2 (Gauss) for every subharmonic function

## Implementation notes

SIMPLIFICATION. The thesis (and `blueprint/M40_Complements.md`, C1) mollify `u`. Here radial test
functions give `M' = μ(D_t) / t` in the sense of distributions, `M` being the circle integral; lower
semicontinuity of `-u` and the sub-mean value inequality over discs give it on every circle.
-/

public noncomputable section

open MeasureTheory Metric Set Filter Laplacian
open scoped ENNReal Topology ContDiff

namespace Tesi.Chapter2

namespace Gauss

variable {u : ℂ → EReal} {μ : Measure ℂ}

/-- The integral of `u` over the circle of radius `s`. -/
def circleInt (u : ℂ → EReal) (s : ℝ) : ℝ :=
  ∫ t in Ioc 0 (2 * Real.pi), (u (circleMap 0 s t)).toReal

/-- The distributional derivative of the circle integrals is `μ(D_s) / s`. -/
lemma integral_circleInt_mul_deriv (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → μ K < ⊤)
    (hΔ : BrOC.IsWeakLaplacian (ball 0 1) (fun z ↦ (u z).toReal) μ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (hsupp : ∀ s, s ∉ Icc α β → h s = 0) :
    ∫ s in Ioo 0 1, circleInt u s * deriv h s =
      -∫ s in Ioo 0 1, h s * (μ.real (ball 0 s) / s) := by
  obtain ⟨φ, hφ, hΔφ, hφ0, hφ1⟩ := exists_radialTest hh hα hαβ hβ hsupp
  have h1 := hΔ.2 φ hφ
  rw [integral_radialTest hμ hh.continuous hα hβ hsupp hφ0 hφ1,
    integral_Ioc_eq_integral_Ioo] at h1
  rw [← h1]
  have hsup : ∀ z ∉ tsupport φ, (u z).toReal * Δ φ z = 0 := fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (TauCeti.tsupport_laplacian_subset φ h),
      mul_zero]
  have hint : IntegrableOn (fun z ↦ (u z).toReal * Δ φ z) (ball 0 1) := by
    have hK : IntegrableOn (fun z ↦ (u z).toReal) (tsupport φ) :=
      (locallyIntegrableOn_toReal hu hne).integrableOn_compact_subset hφ.2.2 hφ.2.1
    have hc : Continuous (Δ φ) :=
      (hφ.1.of_le (by norm_cast) : ContDiff ℝ 2 φ).continuous_laplacian
    have := hK.mul_continuousOn hc.continuousOn hφ.2.1
    exact (this.integrable_of_forall_notMem_eq_zero hsup).integrableOn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) 1)
      fun z hz ↦ hsup z fun h ↦ hz (hφ.2.2 h),
    AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage 0 zero_le_one hint,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs0 : (0 : ℝ) < s := hs.1
  have e : (fun t ↦ (u (circleMap 0 s t)).toReal * Δ φ (circleMap 0 s t)) =
      fun t ↦ (u (circleMap 0 s t)).toReal * -(deriv h s / s) := by
    funext t
    rw [hΔφ, norm_circleMap_zero, abs_of_pos hs0]
  simp only [Real.circleAverage, e, smul_eq_mul]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by positivity),
    circleInt]
  field_simp [Real.pi_ne_zero]

/-- A locally integrable function whose distributional derivative vanishes is constant. -/
lemma ae_eq_const_of_integral_mul_deriv_eq_zero {D : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hD : LocallyIntegrableOn D (Ioo 0 R))
    (h : ∀ k : ℝ → ℝ, ContDiff ℝ ∞ k → ∀ α β : ℝ, 0 < α → α ≤ β → β < R →
      (∀ s, s ∉ Icc α β → k s = 0) → ∫ s in Ioo 0 R, D s * deriv k s = 0) :
    ∃ C : ℝ, ∀ᵐ s, s ∈ Ioo 0 R → D s = C := by
  let ρ : ContDiffBump (R / 2) := ⟨R / 8, R / 4, by positivity, by linarith⟩
  have hρt : tsupport (ρ.normed volume) ⊆ Ioo 0 R := by
    rw [ρ.tsupport_normed_eq]
    intro x hx
    rw [mem_closedBall, Real.dist_eq, abs_le] at hx
    have h1 : ρ.rOut = R / 4 := rfl
    constructor <;> linarith [hx.1, hx.2]
  have hDint : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo 0 R →
      IntegrableOn (fun s ↦ D s * g s) (Ioo 0 R) := fun g hg hgc hgs ↦ by
    have hK := hD.integrableOn_compact_subset hgs hgc
    exact ((hK.mul_continuousOn hg.continuousOn hgc).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).integrableOn
  set C := ∫ s in Ioo 0 R, D s * ρ.normed volume s with hC
  refine ⟨C, ?_⟩
  have key : ∀ᵐ s, s ∈ Ioo 0 R → D s - C = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hD.sub (locallyIntegrableOn_const C)) fun g hg hgc hgs ↦ ?_
    set k : ℝ → ℝ := fun s ↦ g s - (∫ x, g x) * ρ.normed volume s with hk
    have hks : ContDiff ℝ ∞ k := hg.sub (contDiff_const.mul ρ.contDiff_normed)
    have hkc : HasCompactSupport k := hgc.sub (ρ.hasCompactSupport_normed.mul_left)
    have hkt : tsupport k ⊆ Ioo 0 R := by
      refine (closure_minimal ?_ ((isClosed_tsupport g).union
        (isClosed_tsupport (ρ.normed volume)))).trans (union_subset hgs hρt)
      intro x hx
      by_contra hn
      rw [mem_union, not_or] at hn
      exact hx (by simp [hk, image_eq_zero_of_notMem_tsupport hn.1,
        image_eq_zero_of_notMem_tsupport hn.2])
    have hk0 : ∫ x, k x = 0 := by
      have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
      rw [hk, integral_sub hgi ((ρ.integrable_normed).const_mul _), integral_const_mul,
        ρ.integral_normed, mul_one, sub_self]
    obtain ⟨α, β, hα, hαβ, hβ, hsub⟩ :
        ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ β < R ∧ tsupport k ⊆ Ioo α β := by
      rcases (tsupport k).eq_empty_or_nonempty with he | he
      · exact ⟨R / 2, R / 2, by positivity, le_rfl, by linarith, by simp [he]⟩
      obtain ⟨a, ha, hamin⟩ := hkc.exists_isMinOn he continuousOn_id
      obtain ⟨b, hb, hbmax⟩ := hkc.exists_isMaxOn he continuousOn_id
      have ha' := hkt ha
      have hb' := hkt hb
      have hab : a ≤ b := hamin hb
      refine ⟨a / 2, (b + R) / 2, by linarith [ha'.1], by linarith [hb'.2], by linarith [hb'.2],
        fun x hx ↦ ?_⟩
      have h1 : a ≤ x := hamin hx
      have h2 : x ≤ b := hbmax hx
      exact ⟨by linarith [ha'.1], by linarith [hb'.2]⟩
    set H : ℝ → ℝ := fun s ↦ ∫ x in α..s, k x
    have hHd : ∀ s, HasDerivAt H (k s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hks.continuous.intervalIntegrable _ _)
        (hks.continuous.stronglyMeasurableAtFilter _ _) hks.continuous.continuousAt
    have hH' : deriv H = k := funext fun s ↦ (hHd s).deriv
    have hHs : ContDiff ℝ ∞ H := by
      refine contDiff_infty_iff_deriv.2 ⟨fun s ↦ (hHd s).differentiableAt, ?_⟩
      rwa [hH']
    have hk00 : ∀ x, x ∉ Ioo α β → k x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h)
    have hH0 : ∀ s, s ∉ Icc α β → H s = 0 := fun s hs ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · refine intervalIntegral.integral_zero_ae (.of_forall fun x hx ↦ hk00 x fun h ↦ ?_)
        rw [uIoc_of_ge hs.le] at hx
        exact (not_lt.2 hx.2) h.1
      · have hsup : Function.support k ⊆ Ioc α s := fun x hx ↦ by
          have : x ∈ Ioo α β := by_contra fun h ↦ hx (hk00 x h)
          exact ⟨this.1, (this.2.trans hs).le⟩
        change ∫ x in α..s, k x = 0
        rw [intervalIntegral.integral_eq_integral_of_support_subset hsup, hk0]
    have h2 := h H hHs α β hα hαβ hβ hH0
    rw [hH'] at h2
    have h3 : ∫ s in Ioo 0 R, D s * g s = C * ∫ x, g x := by
      have e : ∫ s in Ioo 0 R, D s * k s =
          (∫ s in Ioo 0 R, D s * g s) - (∫ x, g x) * C := by
        rw [hC, ← integral_const_mul, ← integral_sub (hDint g hg.continuous hgc hgs)
          ((hDint _ (ρ.contDiff_normed (n := 0)).continuous ρ.hasCompactSupport_normed
          hρt).const_mul _)]
        congr 1
        funext s
        simp only [hk]
        ring
      rw [h2] at e
      linear_combination -e
    have hg0 : ∀ x ∉ Ioo 0 R, g x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgs h)
    have h4 : ∫ x, g x • (D x - C) = ∫ s in Ioo 0 R, (D s * g s - C * g s) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 R)
        fun x hx ↦ by rw [hg0 x hx, zero_smul]]
      congr 1
      funext s
      rw [smul_eq_mul]
      ring
    have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
    rw [h4, integral_sub (hDint g hg.continuous hgc hgs) (hgi.const_mul C).integrableOn,
      integral_const_mul, h3, setIntegral_eq_integral_of_forall_compl_eq_zero hg0, sub_self]
  filter_upwards [key] with s hs hsR using sub_eq_zero.1 (hs hsR)

/-- The integral of the defect over the circle of radius `s`. -/
def circleDefect (u : ℂ → EReal) (M s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 (2 * Real.pi), defect u M (circleMap 0 s t)

/-- The circle integral of the defect is measurable in the radius. -/
lemma measurable_circleDefect (hu : IsSubharmonicOn (ball 0 1) u) (M : ℝ) :
    Measurable (circleDefect u M) := by
  have h := measurable_defect hu M
  refine Measurable.lintegral_prod_right'
    (f := fun p : ℝ × ℝ ↦ defect u M (circleMap 0 p.1 p.2)) (h.comp ?_)
  unfold circleMap
  fun_prop

/-- The defect is measurable along each circle. -/
lemma measurable_defect_circleMap (hu : IsSubharmonicOn (ball 0 1) u) (M s : ℝ) :
    Measurable fun t ↦ defect u M (circleMap 0 s t) :=
  (measurable_defect hu M).comp (continuous_circleMap 0 s).measurable

/-- A finite circle integral of the defect gives the circle integral of `u`. -/
lemma intervalIntegrable_and_circleInt_eq (hu : IsSubharmonicOn (ball 0 1) u) {M R s : ℝ}
    (hR : R < 1) (hM : ∀ w ∈ closedBall (0 : ℂ) R, u w ≤ M) (hs : s ∈ Ioo 0 R)
    (hfin : circleDefect u M s ≠ ⊤) :
    IntegrableOn (fun t ↦ (u (circleMap 0 s t)).toReal) (Ioc 0 (2 * Real.pi)) ∧
      circleInt u s = 2 * Real.pi * M - (circleDefect u M s).toReal := by
  have hm := measurable_defect_circleMap hu M s
  have hmem : ∀ t, circleMap 0 s t ∈ closedBall (0 : ℂ) R := fun t ↦
    closedBall_subset_closedBall hs.2.le (circleMap_mem_closedBall 0 hs.1.le t)
  have hae : ∀ᵐ t ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      (u (circleMap 0 s t)).toReal = M - (defect u M (circleMap 0 s t)).toReal := by
    filter_upwards [ae_lt_top hm hfin] with t ht
    exact toReal_eq_of_defect_ne_top (closedBall_subset_ball hR (hmem t)) (hM _ (hmem t)) ht.ne
  have hi : IntegrableOn (fun t ↦ (defect u M (circleMap 0 s t)).toReal)
      (Ioc 0 (2 * Real.pi)) := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have hc : IntegrableOn (fun _ : ℝ ↦ M) (Ioc 0 (2 * Real.pi)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨(hc.sub hi).congr (hae.mono fun t ht ↦ ht.symm), ?_⟩
  rw [circleInt, integral_congr_ae hae, integral_sub hc hi, integral_toReal hm.aemeasurable
    (ae_lt_top hm hfin), setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le,
    smul_eq_mul, sub_zero, circleDefect]

/-- The integral of the circle integrals of the defect against `s ds` is finite. -/
lemma lintegral_mul_circleDefect_ne_top (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) (M : ℝ) {R : ℝ} (hR : R < 1) :
    ∫⁻ s in Ioo 0 R, ENNReal.ofReal s * circleDefect u M s ≠ ⊤ := by
  unfold circleDefect
  rw [← AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap 0 R (measurable_defect hu M)]
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun w ↦ defect_le_negPart_add M w) ?_)
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩
  exact (lintegral_mono_set ball_subset_closedBall).trans_lt (lintegral_negPart_lt_top hu hne
    (isCompact_closedBall 0 R) (closedBall_subset_ball hR))

/-- Integrals of periodic functions over a period. -/
lemma setLIntegral_Ioc_add {g : ℝ → ℝ≥0∞} {T : ℝ} (hT : 0 < T) (hg : Function.Periodic g T)
    (a : ℝ) : ∫⁻ t in Ioc 0 T, g (t + a) = ∫⁻ t in Ioc 0 T, g t := by
  have h1 : ∫⁻ t in Ioc 0 T, g (t + a) = ∫⁻ t in Ioc a (a + T), g t := by
    have h := (measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight a).measurableEmbedding g (Ioc a (a + T))
    rw [preimage_add_const_Ioc, sub_self, add_sub_cancel_left] at h
    exact h
  have h2 := (isAddFundamentalDomain_Ioc hT a).setLIntegral_eq
    (isAddFundamentalDomain_Ioc hT 0) g fun γ x ↦ by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 γ.property
      rw [AddSubgroup.vadd_def, vadd_eq_add, ← hn, add_comm]
      exact hg.zsmul n x
  rw [zero_add] at h2
  rw [h1, h2]

/-- The circle integral of the defect, along a circle given by one of its points. -/
lemma lintegral_defect_exp_mul (u : ℂ → EReal) (M : ℝ) (w : ℂ) :
    ∫⁻ t in Ioc 0 (2 * Real.pi), defect u M (Complex.exp (t * Complex.I) * w) =
      circleDefect u M ‖w‖ := by
  have e : ∀ t : ℝ, Complex.exp (t * Complex.I) * w = circleMap 0 ‖w‖ (t + w.arg) := fun t ↦ by
    rw [circleMap_zero]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  simp_rw [e]
  exact setLIntegral_Ioc_add Real.two_pi_pos
    (g := fun t ↦ defect u M (circleMap 0 ‖w‖ t))
    (fun t ↦ by simp only [periodic_circleMap 0 ‖w‖ t]) w.arg

/-- The area sub-mean value inequality, integrated over a circle. -/
lemma lintegral_circleDefect_norm_le (hu : IsSubharmonicOn (ball 0 1) u) {M R s ε : ℝ}
    (hR : R < 1) (hM : ∀ w ∈ closedBall (0 : ℂ) R, u w ≤ M) (hs : 0 ≤ s) (hsR : s + ε ≤ R) :
    ∫⁻ v in ball (0 : ℂ) ε, circleDefect u M ‖(s : ℂ) + v‖ ≤
      volume (ball (0 : ℂ) ε) * circleDefect u M s := by
  have hm := measurable_defect hu M
  have hrot : ∀ t : ℝ, ∫⁻ v in ball (0 : ℂ) ε,
      defect u M (Complex.exp (t * Complex.I) * ((s : ℂ) + v)) =
        ∫⁻ w in ball (circleMap 0 s t) ε, defect u M w := by
    intro t
    set c := circleMap 0 s t with hc
    have h1 : ∫⁻ w in ball c ε, defect u M w = ∫⁻ v in ball (0 : ℂ) ε, defect u M (c + v) := by
      have h := (measurePreserving_add_left (volume : Measure ℂ) c).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.addLeft c).measurableEmbedding (defect u M) (ball c ε)
      rw [preimage_add_ball, sub_self] at h
      exact h.symm
    have h2 := (rotation (Circle.exp t)).measurePreserving.setLIntegral_comp_preimage_emb
      (rotation (Circle.exp t)).toHomeomorph.measurableEmbedding
      (fun v ↦ defect u M (c + v)) (ball 0 ε)
    have h3 : rotation (Circle.exp t) ⁻¹' ball (0 : ℂ) ε = ball 0 ε := by
      ext v
      rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    rw [h3] at h2
    rw [h1, ← h2]
    refine lintegral_congr fun v ↦ ?_
    rw [rotation_apply, Circle.coe_exp, hc, circleMap_zero]
    ring_nf
  have hjm : Measurable (Function.uncurry fun (v : ℂ) (t : ℝ) ↦
      defect u M (Complex.exp (t * Complex.I) * ((s : ℂ) + v))) :=
    hm.comp (by fun_prop)
  calc ∫⁻ v in ball (0 : ℂ) ε, circleDefect u M ‖(s : ℂ) + v‖
      = ∫⁻ v in ball (0 : ℂ) ε, ∫⁻ t in Ioc 0 (2 * Real.pi),
          defect u M (Complex.exp (t * Complex.I) * ((s : ℂ) + v)) := by
        simp_rw [lintegral_defect_exp_mul]
    _ = ∫⁻ t in Ioc 0 (2 * Real.pi), ∫⁻ w in ball (circleMap 0 s t) ε, defect u M w := by
        rw [lintegral_lintegral_swap hjm.aemeasurable]
        exact lintegral_congr hrot
    _ ≤ ∫⁻ t in Ioc 0 (2 * Real.pi),
          volume (ball (0 : ℂ) ε) * defect u M (circleMap 0 s t) := by
        refine lintegral_mono fun t ↦ ?_
        have hsub : closedBall (circleMap 0 s t) ε ⊆ closedBall 0 R := by
          refine closedBall_subset_closedBall' ?_
          rw [dist_zero_right, norm_circleMap_zero, abs_of_nonneg hs, add_comm]
          exact hsR
        refine (lintegral_ball_defect_le hu hR hM hsub).trans_eq ?_
        rw [Complex.volume_ball, Complex.volume_ball]
    _ = volume (ball (0 : ℂ) ε) * circleDefect u M s :=
        lintegral_const_mul _ (measurable_defect_circleMap hu M s)

/-- A circle integral of the defect that agrees a.e. with a continuous function agrees with it on
every circle. -/
lemma circleDefect_eq_of_ae (hu : IsSubharmonicOn (ball 0 1) u) {M R : ℝ} (hR : R < 1)
    (hM : ∀ w ∈ closedBall (0 : ℂ) R, u w ≤ M) {G : ℝ → ℝ} (hG : ContinuousOn G (Ioo 0 R))
    (hae : ∀ᵐ s, s ∈ Ioo 0 R → circleDefect u M s = ENNReal.ofReal (G s)) {s : ℝ}
    (hs : s ∈ Ioo 0 R) : circleDefect u M s = ENNReal.ofReal (G s) := by
  have hGs : ContinuousAt G s := hG.continuousAt (isOpen_Ioo.mem_nhds hs)
  refine le_antisymm ?_ ?_
  · have hcl : s ∈ closure (Ioo 0 R ∩
        {x | x ∈ Ioo 0 R → circleDefect u M x = ENNReal.ofReal (G x)}) :=
      (Measure.dense_of_ae hae).open_subset_closure_inter isOpen_Ioo hs
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
    have hF : Tendsto (fun n ↦ circleDefect u M (x n)) atTop (𝓝 (ENNReal.ofReal (G s))) := by
      refine (ENNReal.tendsto_ofReal (hGs.tendsto.comp hlim)).congr fun n ↦ ?_
      exact ((hx n).2 (hx n).1).symm
    have hpt : ∀ t, defect u M (circleMap 0 s t) ≤
        liminf (fun n ↦ defect u M (circleMap 0 (x n) t)) atTop := by
      intro t
      have hmem : ∀ r ∈ Ioo 0 R, circleMap 0 r t ∈ ball (0 : ℂ) 1 := fun r hr ↦
        closedBall_subset_ball (hr.2.trans hR) (circleMap_mem_closedBall 0 hr.1.le t)
      have hc : Tendsto (fun n ↦ circleMap 0 (x n) t) atTop (𝓝 (circleMap 0 s t)) := by
        have : Continuous fun r : ℝ ↦ circleMap 0 r t := by
          unfold circleMap
          fun_prop
        exact (this.tendsto s).comp hlim
      refine le_of_forall_lt fun a ha ↦ ?_
      obtain ⟨b, hab, hb⟩ := exists_between ha
      have h := lowerSemicontinuousOn_defect hu M _ (hmem s hs) b hb
      rw [isOpen_ball.nhdsWithin_eq (hmem s hs)] at h
      exact hab.trans_le (le_liminf_of_le (by isBoundedDefault)
        ((hc.eventually h).mono fun _ hn ↦ hn.le))
    calc circleDefect u M s
        ≤ ∫⁻ t in Ioc 0 (2 * Real.pi),
            liminf (fun n ↦ defect u M (circleMap 0 (x n) t)) atTop := lintegral_mono hpt
      _ ≤ liminf (fun n ↦ circleDefect u M (x n)) atTop :=
          lintegral_liminf_le fun n ↦ measurable_defect_circleMap hu M (x n)
      _ = ENNReal.ofReal (G s) := hF.liminf_eq
  · have key : ∀ δ > 0, ENNReal.ofReal (G s - δ) ≤ circleDefect u M s := by
      intro δ hδ
      obtain ⟨η, hη, hGη⟩ := Metric.continuousAt_iff.1 hGs δ hδ
      set ε := min η (min s (R - s)) / 2
      have hmin : 0 < min η (min s (R - s)) :=
        lt_min hη (lt_min hs.1 (sub_pos.2 hs.2))
      have hε0 : 0 < ε := half_pos hmin
      have hεη : ε < η := (half_lt_self hmin).trans_le (min_le_left _ _)
      have hεs : ε < s :=
        (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hεR : ε < R - s :=
        (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hgood : ∀ᵐ v : ℂ, ‖(s : ℂ) + v‖ ∈ Ioo 0 R →
          circleDefect u M ‖(s : ℂ) + v‖ = ENNReal.ofReal (G ‖(s : ℂ) + v‖) := by
        obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
        have h0 : ∫⁻ z : ℂ, T.indicator 1 ‖z - (-s : ℂ)‖ = 0 := by
          rw [AnalysisToolkit.lintegral_comp_norm_sub _ (measurable_one.indicator hTm)]
          refine mul_eq_zero_of_right _ (lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae ?_))
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT0] with x hx
          simp [hx]
        have hn : Measurable fun z : ℂ ↦ ‖z - (-s : ℂ)‖ := by fun_prop
        have hTi : Measurable fun z : ℂ ↦ T.indicator (1 : ℝ → ℝ≥0∞) ‖z - (-s : ℂ)‖ :=
          (measurable_one.indicator hTm).comp hn
        filter_upwards [(lintegral_eq_zero_iff hTi).1 h0] with v hv hmem
        by_contra hne
        have hvT : ‖(s : ℂ) + v‖ ∈ T := hT fun h ↦ hne (h hmem)
        rw [sub_neg_eq_add, add_comm v] at hv
        rw [indicator_of_mem hvT] at hv
        exact one_ne_zero hv
      have hlow : volume (ball (0 : ℂ) ε) * ENNReal.ofReal (G s - δ) ≤
          ∫⁻ v in ball (0 : ℂ) ε, circleDefect u M ‖(s : ℂ) + v‖ := by
        rw [mul_comm, ← setLIntegral_const]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem measurableSet_ball] with v hv hvb
        rw [mem_ball_zero_iff] at hvb
        have hns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        have hd : |‖(s : ℂ) + v‖ - s| ≤ ‖v‖ := by
          have := abs_norm_sub_norm_le ((s : ℂ) + v) (s : ℂ)
          rwa [add_sub_cancel_left, hns] at this
        have hd' := abs_le.1 hd
        have hmem : ‖(s : ℂ) + v‖ ∈ Ioo 0 R :=
          ⟨by linarith [hd'.1], by linarith [hd'.2]⟩
        rw [hv hmem]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := hGη (x := ‖(s : ℂ) + v‖) (by rw [Real.dist_eq]; exact hd.trans_lt (hvb.trans hεη))
        rw [Real.dist_eq, abs_lt] at h
        linarith [h.1]
      have h := hlow.trans (lintegral_circleDefect_norm_le hu hR hM hs.1.le (ε := ε)
        (by linarith))
      exact (ENNReal.mul_le_mul_iff_right (measure_ball_pos volume (0 : ℂ) hε0).ne'
        measure_ball_lt_top.ne).1 h
    have hlim : Tendsto (fun δ ↦ ENNReal.ofReal (G s - δ)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (G s))) := by
      refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      simpa using (tendsto_const_nhds (x := G s)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

/-- `t ↦ μ(D_t) / t` is integrable on the compact intervals of `(0, 1)`. -/
private theorem intervalIntegrable_measureReal_ball_div
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → μ K < ⊤) {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ μ.real (ball 0 t) / t) volume a b := by
  have hsub : uIcc a b ⊆ Ioo 0 1 := ordConnected_Ioo.uIcc_subset ha hb
  have hmono : MonotoneOn (fun t ↦ μ.real (ball 0 t)) (uIcc a b) := fun x _ y hy hxy ↦
    measureReal_mono (ball_subset_ball hxy) (ne_of_lt <|
      (measure_mono ball_subset_closedBall).trans_lt
        (hμ _ (isCompact_closedBall _ _) (closedBall_subset_ball (hsub hy).2)))
  refine hmono.intervalIntegrable.mul_continuousOn (g := fun t ↦ t⁻¹) ?_
  exact continuousOn_inv₀.mono fun x hx ↦ (hsub hx).1.ne'

/-- The primitive of `μ(D_t) / t` is continuous on `(0, R)`. -/
private theorem continuousOn_primitive_measureReal_ball_div
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → μ K < ⊤) {R : ℝ} (hR0 : 0 < R)
    (hR : R < 1) : ContinuousOn (fun s ↦ ∫ t in (R / 2)..s, μ.real (ball 0 t) / t) (Ioo 0 R) := by
  have hgi : ∀ a b : ℝ, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
      IntervalIntegrable (fun t ↦ μ.real (ball 0 t) / t) volume a b := fun _ _ ↦
    intervalIntegrable_measureReal_ball_div hμ
  have hR2 : R / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  intro x hx
  have ha : x / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have hb : (x + R) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h := intervalIntegral.continuousOn_primitive_interval'
    (a := R / 2) (b₁ := min (x / 2) (R / 2)) (b₂ := max ((x + R) / 2) (R / 2)) 
    (f := fun t ↦ μ.real (ball 0 t) / t)
    (μ := volume) (hgi _ _ (by
      rcases min_choice (x / 2) (R / 2) with h | h <;> rw [h]
      exacts [ha, hR2]) (by
      rcases max_choice ((x + R) / 2) (R / 2) with h | h <;> rw [h]
      exacts [hb, hR2]))
    (mem_uIcc_of_le (min_le_right _ _) (le_max_right _ _))
  refine (h.continuousAt ?_).continuousWithinAt
  refine Filter.mem_of_superset (Ioo_mem_nhds (a := x / 2) (b := (x + R) / 2)
    (by linarith [hx.1]) (by linarith [hx.2])) fun y hy ↦ ?_
  exact mem_uIcc_of_le ((min_le_left _ _).trans hy.1.le) (hy.2.le.trans (le_max_left _ _))

/-- The defect of `u` on the circles is finite almost everywhere. -/
private theorem ae_circleDefect_ne_top (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) (M : ℝ) {R : ℝ} (hR : R < 1) :
    ∀ᵐ s, s ∈ Ioo 0 R → circleDefect u M s ≠ ⊤ := by
  have h := lintegral_mul_circleDefect_ne_top hu hne M hR
  have h' := ae_lt_top ((ENNReal.measurable_ofReal.comp measurable_id).mul
    (measurable_circleDefect hu M)) h
  rw [ae_restrict_iff' measurableSet_Ioo] at h'
  filter_upwards [h'] with s hs hsR htop
  have := hs hsR
  simp [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hsR.1).ne'] at this

/-- The circle integrals of `u` are locally integrable on `(0, R)`. -/
private theorem locallyIntegrableOn_circleInt (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) {R : ℝ} (hR : R < 1) :
    LocallyIntegrableOn (circleInt u) (Ioo 0 R) := by
  obtain ⟨M, -, hM⟩ := exists_bound hu hR
  have hfin := ae_circleDefect_ne_top hu hne M hR
  rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
  intro K hKR hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact integrableOn_empty
  obtain ⟨α, hα, hmin⟩ := hK.exists_isMinOn hKne continuousOn_id
  have hα0 : 0 < α := (hKR hα).1
  have hFi : IntegrableOn (fun s ↦ (circleDefect u M s).toReal) K := by
    refine integrable_toReal_of_lintegral_ne_top (measurable_circleDefect hu M).aemeasurable ?_
    have h1 : ENNReal.ofReal α * ∫⁻ s in K, circleDefect u M s ≤
        ∫⁻ s in Ioo 0 R, ENNReal.ofReal s * circleDefect u M s := by
      rw [← lintegral_const_mul _ (measurable_circleDefect hu M)]
      refine le_trans (setLIntegral_mono' hK.measurableSet fun s hs ↦ ?_)
        (lintegral_mono_set hKR)
      gcongr
      exact hmin hs
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hα0).ne', top_le_iff] at h1
    exact lintegral_mul_circleDefect_ne_top hu hne M hR h1
  refine ((integrableOn_const (C := 2 * Real.pi * M) hK.measure_lt_top.ne).sub hFi).congr ?_
  filter_upwards [ae_restrict_of_ae hfin, ae_restrict_mem hK.measurableSet] with s hs hsK
  exact (intervalIntegrable_and_circleInt_eq hu hR hM (hKR hsK) (hs (hKR hsK))).2.symm

/-- The circle integrals of `u` and the primitive of `μ(D_t) / t` have the same derivative, in the
sense of distributions. -/
private theorem integral_circleInt_sub_primitive_mul_deriv (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → μ K < ⊤)
    (hΔ : BrOC.IsWeakLaplacian (ball 0 1) (fun z ↦ (u z).toReal) μ) {R : ℝ} (hR0 : 0 < R)
    (hR : R < 1) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < R) (hsupp : ∀ s, s ∉ Icc α β → k s = 0) :
    ∫ s in Ioo 0 R, (circleInt u s - ∫ t in (R / 2)..s, μ.real (ball 0 t) / t) * deriv k s
      = 0 := by
  set g : ℝ → ℝ := fun t ↦ μ.real (ball 0 t) / t with hg
  set N : ℝ → ℝ := fun s ↦ ∫ t in (R / 2)..s, g t
  have hgi : ∀ a b : ℝ, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 → IntervalIntegrable g volume a b :=
    fun _ _ ↦ intervalIntegrable_measureReal_ball_div hμ
  have hR2 : R / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hNc : ContinuousOn N (Ioo 0 R) := continuousOn_primitive_measureReal_ball_div hμ hR0 hR
  set a := min (α / 2) (R / 2)
  set b := max ((β + R) / 2) (R / 2)
  have haI : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt hR2.2⟩
  have hbI : b ∈ Ioo (0 : ℝ) 1 :=
    ⟨hR2.1.trans_le (le_max_right _ _), max_lt (by linarith) hR2.2⟩
  have haα : a < α := (min_le_left _ _).trans_lt (by linarith)
  have hβb : β < b := (by linarith : β < (β + R) / 2).trans_le (le_max_left _ _)
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
  have hk0 : ∀ s, s ∉ Ioo a b → k s = 0 := fun s hs ↦
    hsupp s fun h ↦ hs ⟨haα.trans_le h.1, h.2.trans_lt hβb⟩
  have hk' : ∀ s, s ∉ Icc α β → deriv k s = 0 := fun s hs ↦ by
    have : k =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with x hx using hsupp x hx
    rw [this.deriv_eq, deriv_const]
  -- the part of `u`
  have h1 := integral_circleInt_mul_deriv hu hne hμ hΔ hk hα hαβ (hβ.trans hR) hsupp
  -- the part of `N`, by parts
  have hNac : AbsolutelyContinuousOnInterval N a b :=
    (hgi a b haI hbI).absolutelyContinuousOnInterval_intervalIntegral
      (mem_uIcc_of_le (min_le_right _ _) (le_max_right _ _))
  have hkac : AbsolutelyContinuousOnInterval k a b :=
    (contDiff_infty.1 hk 1).contDiffOn.absolutelyContinuousOnInterval
  have h2 := hNac.integral_mul_deriv_eq_deriv_mul hkac
  rw [hk0 a (fun h ↦ lt_irrefl _ h.1), hk0 b (fun h ↦ lt_irrefl _ h.2), mul_zero, mul_zero,
    sub_zero, zero_sub] at h2
  have h3 : ∫ x in a..b, deriv N x * k x = ∫ x in a..b, g x * k x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(hgi a b haI hbI).ae_hasDerivAt_integral] with x hx hxm
    rw [(hx (uIoc_subset_uIcc hxm) (R / 2)
      (mem_uIcc_of_le (min_le_right _ _) (le_max_right _ _))).deriv]
  rw [h3, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab] at h2
  have hsubR : Ioc a b ⊆ Ioo 0 1 := fun x hx ↦
    ⟨haI.1.trans hx.1, hx.2.trans_lt hbI.2⟩
  have hin : ∀ s ∈ Icc α β, s ∈ Ioc a b ∧ s ∈ Ioo 0 R ∧ s ∈ Ioo (0 : ℝ) 1 := fun s h ↦
    ⟨⟨haα.trans_le h.1, h.2.trans hβb.le⟩, ⟨hα.trans_le h.1, h.2.trans_lt hβ⟩,
      ⟨hα.trans_le h.1, h.2.trans_lt (hβ.trans hR)⟩⟩
  have hred : ∀ (f : ℝ → ℝ) (S : Set ℝ), (∀ s ∈ Icc α β, s ∈ S) →
      ∫ s in S, f s * deriv k s = ∫ s, f s * deriv k s := fun f S hS ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
      rw [hk' s fun h ↦ hs (hS s h), mul_zero]
  have e1 : ∫ s in Ioo 0 R, N s * deriv k s = ∫ s in Ioc a b, N s * deriv k s := by
    rw [hred N _ fun s h ↦ (hin s h).2.1, hred N _ fun s h ↦ (hin s h).1]
  have e2 : ∫ s in Ioo 0 1, k s * (μ.real (ball 0 s) / s) = ∫ s in Ioc a b, g s * k s := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        rw [hk0 s fun h ↦ hs (hsubR (Ioo_subset_Ioc_self h)), zero_mul],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        rw [hk0 s fun h ↦ hs (Ioo_subset_Ioc_self h), mul_zero]]
    simp only [hg, mul_comm]
  have e3 : ∫ s in Ioo 0 R, circleInt u s * deriv k s =
      ∫ s in Ioo 0 1, circleInt u s * deriv k s := by
    rw [hred _ _ fun s h ↦ (hin s h).2.1, hred _ _ fun s h ↦ (hin s h).2.2]
  -- integrability
  have hk'c : Continuous (deriv k) := hk.continuous_deriv (by norm_cast)
  have hk'cs : HasCompactSupport (deriv k) :=
    HasCompactSupport.intro (isCompact_Icc (a := α) (b := β)) hk'
  have hk't : tsupport (deriv k) ⊆ Ioo 0 R :=
    (closure_minimal (fun s hs ↦ by_contra fun h ↦ Function.mem_support.1 hs (hk' s h))
      isClosed_Icc).trans fun s h ↦ (hin s h).2.1
  have hmul : ∀ f : ℝ → ℝ, LocallyIntegrableOn f (Ioo 0 R) →
      IntegrableOn (fun s ↦ f s * deriv k s) (Ioo 0 R) := fun f hf ↦ by
    have hK := hf.integrableOn_compact_subset hk't hk'cs
    exact ((hK.mul_continuousOn hk'c.continuousOn hk'cs).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).integrableOn
  have hNl : LocallyIntegrableOn N (Ioo 0 R) := hNc.locallyIntegrableOn measurableSet_Ioo
  have hcl := locallyIntegrableOn_circleInt hu hne hR
  simp only [sub_mul]
  rw [integral_sub (hmul _ hcl) (hmul _ hNl), e1, e3, h1, h2, e2, sub_self]

/-- An almost everywhere nonnegativity on `(0, R)` holds everywhere for a continuous function. -/
private theorem nonneg_of_ae_nonneg {G : ℝ → ℝ} {R s : ℝ} (hG : ContinuousOn G (Ioo 0 R))
    (h : ∀ᵐ x, x ∈ Ioo 0 R → 0 ≤ G x) (hs : s ∈ Ioo 0 R) : 0 ≤ G s := by
  have hcl : s ∈ closure (Ioo 0 R ∩ {x | x ∈ Ioo 0 R → 0 ≤ G x}) :=
    (Measure.dense_of_ae h).open_subset_closure_inter isOpen_Ioo hs
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  exact ge_of_tendsto' (((hG.continuousAt (isOpen_Ioo.mem_nhds hs)).tendsto).comp hlim)
    fun n ↦ (hx n).2 (hx n).1

/-- **The circle integrals of `u`**: on `(0, R)` they are the primitive of `μ(D_t) / t`, up to a
constant. -/
lemma exists_circleInt_eq (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → μ K < ⊤)
    (hΔ : BrOC.IsWeakLaplacian (ball 0 1) (fun z ↦ (u z).toReal) μ) {R : ℝ} (hR0 : 0 < R)
    (hR : R < 1) :
    ∃ C : ℝ, ∀ s ∈ Ioo 0 R,
      IntegrableOn (fun t ↦ (u (circleMap 0 s t)).toReal) (Ioc 0 (2 * Real.pi)) ∧
        circleInt u s = C + ∫ t in (R / 2)..s, μ.real (ball 0 t) / t := by
  obtain ⟨M, -, hM⟩ := exists_bound hu hR
  set N : ℝ → ℝ := fun s ↦ ∫ t in (R / 2)..s, μ.real (ball 0 t) / t
  have hNc : ContinuousOn N (Ioo 0 R) := continuousOn_primitive_measureReal_ball_div hμ hR0 hR
  -- the circle integrals are a.e. given by the defect
  have hfin := ae_circleDefect_ne_top hu hne M hR
  have hDloc : LocallyIntegrableOn (fun s ↦ circleInt u s - N s) (Ioo 0 R) :=
    (locallyIntegrableOn_circleInt hu hne hR).sub (hNc.locallyIntegrableOn measurableSet_Ioo)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᵐ s, s ∈ Ioo 0 R → circleInt u s - N s = C :=
    ae_eq_const_of_integral_mul_deriv_eq_zero hR0 hDloc fun k hk α β hα hαβ hβ hsupp ↦
      integral_circleInt_sub_primitive_mul_deriv hu hne hμ hΔ hR0 hR hk hα hαβ hβ hsupp
  have hGc : ContinuousOn (fun s ↦ 2 * Real.pi * M - C - N s) (Ioo 0 R) :=
    continuousOn_const.sub hNc
  have hae : ∀ᵐ s, s ∈ Ioo 0 R →
      circleDefect u M s = ENNReal.ofReal (2 * Real.pi * M - C - N s) := by
    filter_upwards [hC, hfin] with s h1 h2 hs
    have h3 := (intervalIntegrable_and_circleInt_eq hu hR hM hs (h2 hs)).2
    rw [show 2 * Real.pi * M - C - N s = (circleDefect u M s).toReal by
      linear_combination h1 hs - h3, ENNReal.ofReal_toReal (h2 hs)]
  refine ⟨C, fun s hs ↦ ?_⟩
  have hF := circleDefect_eq_of_ae hu hR hM hGc hae hs
  have hne' : circleDefect u M s ≠ ⊤ := hF ▸ ENNReal.ofReal_ne_top
  obtain ⟨hi, hval⟩ := intervalIntegrable_and_circleInt_eq hu hR hM hs hne'
  refine ⟨hi, ?_⟩
  -- the value of the constant, at every point
  have hG0 : 0 ≤ 2 * Real.pi * M - C - N s := by
    refine nonneg_of_ae_nonneg (G := fun x ↦ 2 * Real.pi * M - C - N x) hGc ?_ hs
    filter_upwards [hC, hfin] with x h1 h2 hx
    have h3 := (intervalIntegrable_and_circleInt_eq hu hR hM hx (h2 hx)).2
    have h4 : 0 ≤ (circleDefect u M x).toReal := ENNReal.toReal_nonneg
    linarith [h1 hx]
  have hval' : (circleDefect u M s).toReal = 2 * Real.pi * M - C - N s := by
    rw [hF, ENNReal.toReal_ofReal hG0]
  change circleInt u s = C + N s
  linear_combination hval - hval'

end Gauss

open Gauss in
/-- **Theorem 2.8** (Gauss). -/
theorem theorem2_8 {u : ℂ → EReal} (hu : IsSubharmonicOn (ball 0 1) u)
    (hne : ∃ z ∈ ball (0 : ℂ) 1, u z ≠ ⊥) {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → μ K < ⊤)
    (hΔ : BrOC.IsWeakLaplacian (ball 0 1) (fun z ↦ (u z).toReal) μ) {r₀ r : ℝ} (h0 : 0 < r₀)
    (hr : r₀ < r) (hr1 : r < 1) :
    (∀ s ∈ Ioo (0 : ℝ) 1, IntervalIntegrable (fun t ↦ (u (circleMap 0 s t)).toReal) volume 0
        (2 * Real.pi)) ∧
      (∫ t in (0 : ℝ)..2 * Real.pi, (u (circleMap 0 r t)).toReal) -
          (∫ t in (0 : ℝ)..2 * Real.pi, (u (circleMap 0 r₀ t)).toReal) =
        ∫ t in r₀..r, μ.real (ball 0 t) / t ∧
      ∫ t in r₀..r, μ.real (ball 0 t) / t = Real.log (r / r₀) * μ.real (ball 0 r₀) +
        ∫ ζ in ball (0 : ℂ) r \ ball 0 r₀, Real.log (r / ‖ζ‖) ∂μ := by
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  refine ⟨fun s hs ↦ ?_, ?_, integral_measure_ball_div hμ h0 hr hr1⟩
  · obtain ⟨C, hC⟩ := exists_circleInt_eq hu hne hμ hΔ (R := (s + 1) / 2)
      (by linarith [hs.1]) (by linarith [hs.2])
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2π]
    exact (hC s ⟨hs.1, by linarith [hs.2]⟩).1
  · have hr0 : 0 < r := h0.trans hr
    set R := (r + 1) / 2 with hR
    have hR1 : R < 1 := by rw [hR]; linarith
    have hrR : r < R := by rw [hR]; linarith
    obtain ⟨C, hC⟩ := exists_circleInt_eq hu hne hμ hΔ (R := R) (hr0.trans hrR) hR1
    have hmem : ∀ a, 0 < a → a ≤ r → a ∈ Ioo 0 R := fun a ha har ↦ ⟨ha, har.trans_lt hrR⟩
    have hgi : ∀ a ∈ Ioo 0 R, IntervalIntegrable (fun t ↦ μ.real (ball 0 t) / t) volume
        (R / 2) a := by
      intro a ha
      have hsub : uIcc (R / 2) a ⊆ Ioo 0 R :=
        ordConnected_Ioo.uIcc_subset ⟨by linarith, by linarith⟩ ha
      have hmono : MonotoneOn (fun t ↦ μ.real (ball 0 t)) (uIcc (R / 2) a) := fun x _ y hy hxy ↦
        measureReal_mono (ball_subset_ball hxy) (ne_of_lt <|
          (measure_mono ball_subset_closedBall).trans_lt (hμ _ (isCompact_closedBall _ _)
            (closedBall_subset_ball ((hsub hy).2.trans hR1))))
      refine hmono.intervalIntegrable.mul_continuousOn (g := fun t ↦ t⁻¹) ?_
      exact continuousOn_inv₀.mono fun x hx ↦ (hsub hx).1.ne'
    have e : ∀ s, ∫ t in (0 : ℝ)..2 * Real.pi, (u (circleMap 0 s t)).toReal = circleInt u s :=
      fun s ↦ intervalIntegral.integral_of_le h2π
    rw [e, e, (hC r (hmem r hr0 le_rfl)).2, (hC r₀ (hmem r₀ h0 hr.le)).2,
      add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hgi r (hmem r hr0 le_rfl))
        (hgi r₀ (hmem r₀ h0 hr.le))]

end Tesi.Chapter2
