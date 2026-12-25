/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.Lemma26Smooth
public import CharpentierOrtegaCerda.Osgood
public import ZeroSetsBidisk.ZeroVarieties.Weyl

/-!
# Compactness of pluriharmonic functions bounded in `L¹`

The mean value property with the product of radial mollifiers for the real part of a holomorphic
function on the bidisc, the resulting compactness of such functions bounded in `L¹` (Lemma K'),
and the fact that they are weakly pluriharmonic.
-/

@[expose] public section

open MeasureTheory Metric Set Filter AnalysisToolkit InnerProductSpace
open scoped Topology Real ENNReal NNReal ComplexConjugate ContDiff Distributions Laplacian

namespace Tesi.Bounded

/-- Lebesgue measure of `ℂ²` is a Haar measure. -/
local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

theorem ball_eq_bidisc : ball (0 : ℂ × ℂ) 1 = (ZB.bidisc : Set (ℂ × ℂ)) :=
  (ball_prod_same 0 0 1).symm

/-! ### The mean value property -/

/-- The mean value property with the radial mollifier, for a harmonic function of one variable. -/
theorem integral_harmonic_mul_mollifier {h : ℂ → ℝ} (hh : HarmonicOnNhd h (ball 0 1)) {x : ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hx : ‖x‖ + δ < 1) :
    ∫ a, mollifierKernel δ (a - x) * h a = h x := by
  set d : ℝ := (1 - ‖x‖ - δ) / 3 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  let χ : ContDiffBump x := ⟨δ + d, δ + 2 * d, by linarith, by linarith⟩
  have hsub : closedBall x (δ + 2 * d) ⊆ ball (0 : ℂ) 1 := by
    intro a ha
    rw [mem_closedBall, dist_eq_norm] at ha
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' a x
    linarith
  set V : ℂ → ℝ := fun a ↦ χ a * h a with hV
  have hV2 : ContDiff ℝ 2 V := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ tsupport χ
    · rw [χ.tsupport_eq] at hz
      exact χ.contDiffAt.mul (hh z (hsub hz)).1
    · have h0 : V =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
        simp [hV, hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hVc : HasCompactSupport V := χ.hasCompactSupport.mul_right
  have hVh : ∀ z ∈ ball x (δ + d), V =ᶠ[𝓝 z] h := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    simp [hV, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hz : ∀ z, mollifierPotential δ (z - x) * Δ V z = 0 := by
    intro z
    by_cases hzx : δ ≤ ‖z - x‖
    · rw [mollifierPotential_eq_zero hδ hzx, zero_mul]
    have hzb : z ∈ ball x (δ + d) := by
      rw [mem_ball, dist_eq_norm]; linarith [not_le.1 hzx]
    have h1 : Δ h z = 0 := by
      have := (hh z (hsub ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))) hzb))).2.self_of_nhds
      simpa using this
    rw [(laplacian_congr_nhds (hVh z hzb)).self_of_nhds, h1, mul_zero]
  have key := integral_mollifierPotential_mul_laplacian hδ hV2 hVc x
  rw [integral_congr_ae (ae_of_all _ hz), integral_zero] at key
  have hVx : V x = h x := (hVh x (mem_ball_self (by linarith))).self_of_nhds
  rw [hVx, eq_comm, sub_eq_zero] at key
  rw [← key]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  change _ = mollifierKernel δ (a - x) * V a
  by_cases hax : δ ≤ ‖a - x‖
  · simp [mollifierKernel_eq_zero hδ hax]
  · rw [(hVh a (by rw [mem_ball, dist_eq_norm]; linarith [not_le.1 hax])).self_of_nhds]

/-- A function continuous on the bidisc times the mollifier at `x` is integrable. -/
theorem integrable_mul_bump {f : ℂ × ℂ → ℝ} (hf : ContinuousOn f (ball 0 1)) {δ : ℝ}
    (hδ : 0 < δ) {x : ℂ × ℂ} (hx : ‖x‖ + δ < 1) :
    Integrable fun t ↦ f t * bump δ (t - x) := by
  have hsub : closedBall x δ ⊆ ball (0 : ℂ × ℂ) 1 := by
    intro a ha
    rw [mem_closedBall, dist_eq_norm] at ha
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' a x
    linarith
  have h1 : IntegrableOn (fun t ↦ f t * bump δ (t - x)) (closedBall x δ) :=
    ((hf.mono hsub).mul ((continuous_bump δ).comp
      (continuous_id.sub continuous_const)).continuousOn).integrableOn_compact
      (isCompact_closedBall x δ)
  refine h1.integrable_of_forall_notMem_eq_zero fun t ht ↦ ?_
  have : bump δ (t - x) = 0 := by
    by_contra h0
    exact ht (mem_closedBall.2 (by rw [dist_eq_norm]; exact (bump_ne_zero hδ h0).le))
  rw [this, mul_zero]

/-- The mean value property of the real part of a holomorphic function in the bidisc. -/
theorem re_eq_integral_bump {G : ℂ × ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {δ : ℝ}
    (hδ : 0 < δ) {x : ℂ × ℂ} (hx : ‖x‖ + δ < 1) :
    (G x).re = ∫ t, (G t).re * bump δ (t - x) := by
  have han := COC.analyticOnNhd_of_differentiableOn isOpen_ball hG
  have hx1 : ‖x.1‖ + δ < 1 := lt_of_le_of_lt (by gcongr; exact norm_fst_le x) hx
  have hx2 : ‖x.2‖ + δ < 1 := lt_of_le_of_lt (by gcongr; exact norm_snd_le x) hx
  have hmem : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → (a, b) ∈ ball (0 : ℂ × ℂ) 1 := fun a b ha hb ↦ by
    rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt ha hb
  have hx1' : ‖x.1‖ < 1 := by linarith
  have h1 : ∀ b : ℂ, ‖b‖ < 1 → ∫ a, mollifierKernel δ (a - x.1) * (G (a, b)).re
      = (G (x.1, b)).re := by
    intro b hb
    refine integral_harmonic_mul_mollifier (h := fun a ↦ (G (a, b)).re) (fun a ha ↦ ?_) hδ hx1
    have hab := han (a, b) (hmem a b (mem_ball_zero_iff.1 ha) hb)
    exact (hab.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).harmonicAt_re
  have h2 : ∫ b, mollifierKernel δ (b - x.2) * (G (x.1, b)).re = (G (x.1, x.2)).re := by
    refine integral_harmonic_mul_mollifier (h := fun b ↦ (G (x.1, b)).re) (fun b hb ↦ ?_) hδ hx2
    have hab := han (x.1, b) (hmem x.1 b hx1' (mem_ball_zero_iff.1 hb))
    exact (hab.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).harmonicAt_re
  have hi : Integrable fun t ↦ (G t).re * bump δ (t - x) :=
    integrable_mul_bump (f := fun t ↦ (G t).re)
      (Complex.continuous_re.comp_continuousOn hG.continuousOn) hδ hx
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi, show x = (x.1, x.2) from rfl, ← h2]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  change mollifierKernel δ (b - x.2) * (G (x.1, b)).re
    = ∫ a, (G (a, b)).re * (mollifierKernel δ (a - x.1) * mollifierKernel δ (b - x.2))
  by_cases hb : δ ≤ ‖b - x.2‖
  · simp [mollifierKernel_eq_zero hδ hb]
  have hb1 : ‖b‖ < 1 := by
    have := norm_le_norm_add_norm_sub' b x.2
    linarith [not_le.1 hb]
  rw [← h1 b hb1, mul_comm, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  ring

/-! ### Lemma K' -/

/-- **Lemma K'**: functions on the bidisc which have the mean value property and are bounded in
`L¹` converge locally uniformly along any ultrafilter. -/
theorem exists_tendstoUniformlyOn_ultrafilter (𝒰 : Ultrafilter ℕ) {F : ℕ → ℂ × ℂ → ℝ} {K : ℝ}
    (hmv : ∀ n (δ : ℝ) (x : ℂ × ℂ), 0 < δ → ‖x‖ + δ < 1 → F n x = ∫ t, F n t * bump δ (t - x))
    (hi : ∀ n, IntegrableOn (F n) (ball 0 1)) (hK : ∀ n, ∫ t in ball 0 1, |F n t| ≤ K) :
    ∃ h : ℂ × ℂ → ℝ, ∀ ρ < (1 : ℝ), TendstoUniformlyOn F h (𝒰 : Filter ℕ) (closedBall 0 ρ) := by
  have hK0 : 0 ≤ K := le_trans (integral_nonneg fun _ ↦ abs_nonneg _) (hK 0)
  -- bounds on a compact polydisc
  have est : ∀ ρ < (1 : ℝ), ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      (∀ n, ∀ x ∈ closedBall (0 : ℂ × ℂ) ρ, |F n x| ≤ B) ∧
      ∀ n, ∀ x ∈ closedBall (0 : ℂ × ℂ) ρ, ∀ y ∈ closedBall (0 : ℂ × ℂ) ρ,
        |F n x - F n y| ≤ L * ‖x - y‖ := by
    intro ρ hρ
    set δ : ℝ := (1 - ρ) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hb1 : ContDiff ℝ 1 (bump δ) := (contDiff_bump δ).of_le (WithTop.coe_le_coe.2 le_top)
    obtain ⟨C, hC⟩ := (continuous_bump δ).bounded_above_of_compact_support
      (hasCompactSupport_bump hδ0)
    obtain ⟨L, hL⟩ := hb1.lipschitzWith_of_hasCompactSupport (hasCompactSupport_bump hδ0)
      one_ne_zero
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
    have hmem : ∀ x ∈ closedBall (0 : ℂ × ℂ) ρ, ‖x‖ + δ < 1 := fun x hx ↦ by
      rw [mem_closedBall_zero_iff] at hx; rw [hδ]; linarith
    have hrep : ∀ n, ∀ x ∈ closedBall (0 : ℂ × ℂ) ρ,
        F n x = ∫ t in ball 0 1, F n t * bump δ (t - x) := by
      intro n x hx
      rw [hmv n δ x hδ0 (hmem x hx), setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro t ht
      have : bump δ (t - x) = 0 := by
        by_contra h0
        refine ht (mem_ball_zero_iff.2 ?_)
        have := norm_le_norm_add_norm_sub' t x
        linarith [bump_ne_zero hδ0 h0, hmem x hx]
      rw [this, mul_zero]
    have hint : ∀ n (x : ℂ × ℂ), IntegrableOn (fun t ↦ F n t * bump δ (t - x)) (ball 0 1) := by
      intro n x
      exact (hi n).mul_bdd (c := C) ((continuous_bump δ).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable (ae_of_all _ fun t ↦ hC _)
    have hbound : ∀ n (g : ℂ × ℂ → ℝ) (c : ℝ), 0 ≤ c → (∀ t, |g t| ≤ c) →
        |∫ t in ball 0 1, F n t * g t| ≤ c * K := by
      intro n g c hc hg
      have h1 : ‖∫ t in ball 0 1, F n t * g t‖ ≤ ∫ t in ball 0 1, c * |F n t| := by
        refine norm_integral_le_of_norm_le ((hi n).abs.const_mul c) (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg t) (abs_nonneg _)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hK n) hc)
    refine ⟨C * K, L * K, mul_nonneg hC0 hK0, mul_nonneg L.coe_nonneg hK0, fun n x hx ↦ ?_,
      fun n x hx y hy ↦ ?_⟩
    · rw [hrep n x hx]
      exact hbound n _ C hC0 fun t ↦ hC _
    · rw [hrep n x hx, hrep n y hy, ← integral_sub (hint n x) (hint n y)]
      simp only [← mul_sub]
      refine (hbound n _ (L * ‖x - y‖) (mul_nonneg L.coe_nonneg (norm_nonneg _)) 
        fun t ↦ ?_).trans_eq
        (by ring)
      have := hL.dist_le_mul (t - x) (t - y)
      rwa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] at this
  -- pointwise limits along the ultrafilter
  have hlim : ∀ x ∈ ball (0 : ℂ × ℂ) 1, ∃ a : ℝ, Tendsto (fun n ↦ F n x) 𝒰 (𝓝 a) := by
    intro x hx
    obtain ⟨B, -, -, -, hB, -⟩ := est ‖x‖ (mem_ball_zero_iff.1 hx)
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds'
      (𝒰.map fun n ↦ F n x) (Ultrafilter.mem_map.2 (univ_mem' fun n ↦
        abs_le.1 (hB n x (mem_closedBall_zero_iff.2 le_rfl))))
    exact ⟨a, ha⟩
  choose! h hh using hlim
  have hunif : ∀ ρ < (1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in (𝒰 : Filter ℕ),
      ∀ x ∈ closedBall (0 : ℂ × ℂ) ρ, dist (h x) (F n x) < ε := by
    intro ρ hρ ε hε
    obtain ⟨-, L, -, hL0, -, hL⟩ := est ρ hρ
    have hsub : closedBall (0 : ℂ × ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
    have hη : 0 < ε / (3 * (L + 1)) := by positivity
    obtain ⟨s, hsρ, hsf, hcov⟩ := finite_cover_balls_of_compact
      (isCompact_closedBall (0 : ℂ × ℂ) ρ) hη
    have hnet : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ y ∈ s, dist (F n y) (h y) < ε / 3 :=
      (eventually_all_finite hsf).2 fun y hy ↦
        Metric.tendsto_nhds.1 (hh y (hsub (hsρ hy))) _ (by positivity)
    filter_upwards [hnet] with n hn x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    have hLx : ∀ m, |F m x - F m y| ≤ ε / 3 := by
      intro m
      refine (hL m x hx y (hsρ hy)).trans ?_
      rw [mem_ball, dist_eq_norm] at hxy
      calc L * ‖x - y‖ ≤ (L + 1) * (ε / (3 * (L + 1))) :=
            mul_le_mul (by linarith) hxy.le (norm_nonneg _) (by linarith)
        _ = ε / 3 := by field_simp
    have hhx : |h x - h y| ≤ ε / 3 :=
      le_of_tendsto ((hh x (hsub hx)).sub (hh y (hsub (hsρ hy)))).abs
        (Eventually.of_forall hLx)
    have h1 := hn y hy
    rw [Real.dist_eq] at h1 ⊢
    have h2 := hLx n
    rw [abs_lt] at h1 ⊢
    rw [abs_le] at h2 hhx
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hhx.1, hhx.2]
  exact ⟨h, fun ρ hρ ↦ Metric.tendstoUniformlyOn_iff.2 (hunif ρ hρ)⟩

/-- **Lemma K'**, with a subsequence. -/
theorem exists_subseq_tendstoUniformlyOn {F : ℕ → ℂ × ℂ → ℝ} {K : ℝ}
    (hmv : ∀ n (δ : ℝ) (x : ℂ × ℂ), 0 < δ → ‖x‖ + δ < 1 → F n x = ∫ t, F n t * bump δ (t - x))
    (hi : ∀ n, IntegrableOn (F n) (ball 0 1)) (hK : ∀ n, ∫ t in ball 0 1, |F n t| ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℂ × ℂ → ℝ,
      ∀ ρ < 1, TendstoUniformlyOn (fun k ↦ F (φ k)) h atTop (closedBall 0 ρ) := by
  obtain ⟨h, hunif⟩ := exists_tendstoUniformlyOn_ultrafilter (Ultrafilter.of atTop) hmv hi hK
  have hρk : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 1) < 1 := fun k ↦ by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ∀ x ∈ closedBall (0 : ℂ × ℂ) (1 - 1 / ((k : ℝ) + 1)),
      dist (h x) (F n x) < 1 / ((k : ℝ) + 1) := fun k ↦
    (Metric.tendstoUniformlyOn_iff.1 (hunif _ (hρk k)) _
      (by positivity)).frequently.filter_mono (Ultrafilter.of_le atTop)
  obtain ⟨φ, hφ, hφk⟩ := extraction_forall_of_frequently hfreq
  refine ⟨φ, hφ, h, fun ρ hρ ↦ Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h0.eventually_lt_const hε, h0.eventually_lt_const (sub_pos.2 hρ)]
    with k hk hk' x hx
  exact (hφk k x (closedBall_subset_closedBall (by linarith) hx)).trans hk

/-! ### Weak pluriharmonicity -/

theorem dzbar_eq_zero_of_differentiableAt {G : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hG : DifferentiableAt ℂ G z) (j : Fin 2) : ZB.dzbar j G z = 0 := by
  rw [ZB.dzbar, hG.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul, ← mul_assoc,
    Complex.I_mul_I]
  ring

theorem dz_conj_eq_zero_of_differentiableAt {G : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hG : DifferentiableAt ℂ G z) (j : Fin 2) : ZB.dz j (fun w ↦ conj (G w)) z = 0 := by
  have h : fderiv ℝ (fun w ↦ conj (G w)) z
      = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G z) :=
    Complex.conjCLE.comp_fderiv
  rw [ZB.dz, h, hG.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul,
    smul_eq_mul, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_I,
    neg_mul, mul_neg, ← mul_assoc, Complex.I_mul_I]
  ring

/-- `∂∂̄φ` vanishes outside the support of `φ`. -/
theorem dz_dzbar_eq_zero_of_notMem_tsupport {φ : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (j k : Fin 2)
    (hz : z ∉ tsupport φ) : ZB.dz j (ZB.dzbar k φ) z = 0 := by
  have h1 : tsupport (ZB.dzbar k φ) ⊆ tsupport φ :=
    closure_minimal (fun w hw ↦ by
      by_contra hc
      apply hw
      have := (notMem_tsupport_iff_eventuallyEq.1 hc).fderiv_eq (𝕜 := ℝ)
      simp [ZB.dzbar, this, Pi.zero_def]) (isClosed_tsupport _)
  have h2 : tsupport (ZB.dz j (ZB.dzbar k φ)) ⊆ tsupport (ZB.dzbar k φ) :=
    closure_minimal (fun w hw ↦ by
      by_contra hc
      apply hw
      have := (notMem_tsupport_iff_eventuallyEq.1 hc).fderiv_eq (𝕜 := ℝ)
      simp [ZB.dz, this, Pi.zero_def]) (isClosed_tsupport _)
  exact image_eq_zero_of_notMem_tsupport fun h ↦ hz (h1 (h2 h))

/-- The real part of a holomorphic function is pluriharmonic in the sense of distributions. -/
theorem integral_re_mul_dz_dzbar_eq_zero {G : ℂ × ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (j k : Fin 2) (φ : 𝓓(ZB.bidisc, ℂ)) :
    ∫ z, ((G z).re : ℂ) * ZB.dz j (ZB.dzbar k φ) z = 0 := by
  have hGan := COC.analyticOnNhd_of_differentiableOn isOpen_ball hG
  have hGc : ContDiffOn ℝ ∞ G (ball 0 1) :=
    (hGan.contDiffOn isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
  have hs : tsupport φ ⊆ ball (0 : ℂ × ℂ) 1 := ball_eq_bidisc ▸ φ.tsupport_subset
  obtain ⟨r, ⟨-, hr1⟩, hr⟩ := exists_pos_lt_subset_ball one_pos
    φ.hasCompactSupport.isCompact.isClosed hs
  set r' : ℝ := (max r 0 + 1) / 2 with hr'
  have hr'1 : max r 0 < 1 := max_lt hr1 one_pos
  have hrr : max r 0 < r' := by rw [hr']; linarith
  have h0r : 0 < r' := lt_of_le_of_lt (le_max_right _ _) hrr
  let χ : ContDiffBump (0 : ℂ × ℂ) := ⟨r', (r' + 1) / 2, h0r, by rw [hr']; linarith⟩
  have hχs : tsupport χ ⊆ ball (0 : ℂ × ℂ) 1 := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (show (r' + 1) / 2 < 1 by rw [hr']; linarith)
  set V : ℂ × ℂ → ℂ := fun z ↦ (χ z : ℂ) * G z with hV
  have hVc : ContDiff ℝ 2 V := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ tsupport χ
    · exact ((Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt).mul
        ((hGc.contDiffAt (isOpen_ball.mem_nhds (hχs hz))).of_le (WithTop.coe_le_coe.2 le_top))
    · have h0 : V =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
        simp [hV, hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hVG : ∀ z ∈ tsupport φ, ∀ᶠ y in 𝓝 z, V y = G y ∧ DifferentiableAt ℂ G y := by
    intro z hz
    have hz' : z ∈ ball (0 : ℂ × ℂ) r' := ball_subset_ball ((le_max_left _ _).trans hrr.le) (hr hz)
    filter_upwards [isOpen_ball.mem_nhds hz', isOpen_ball.mem_nhds (hs hz)] with y hy hy1
    refine ⟨?_, hG.differentiableAt (isOpen_ball.mem_nhds hy1)⟩
    simp [hV, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hφc : ContDiff ℝ 2 φ := φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hdc : ContDiff ℝ 1 (ZB.dzbar k φ) := ZB.contDiff_dzbar hφc (by norm_num) k
  have hdcs : HasCompactSupport (ZB.dzbar k φ) := (ZB.testDzbar k φ).hasCompactSupport
  -- integration by parts, twice
  have ibp : ∀ W : ℂ × ℂ → ℂ, ContDiff ℝ 2 W →
      ∫ z, W z * ZB.dz j (ZB.dzbar k φ) z = ∫ z, ZB.dzbar k (ZB.dz j W) z * φ z := by
    intro W hW
    have h1 : ContDiff ℝ 1 (ZB.dz j W) := ZB.contDiff_dz hW (by norm_num) j
    rw [ZB.integral_mul_dz_eq (hW.of_le one_le_two) hdc hdcs,
      ZB.integral_mul_dzbar_eq h1 (hφc.of_le one_le_two) φ.hasCompactSupport, neg_neg]
  have hzero : ∀ W : ℂ × ℂ → ℂ, ContDiff ℝ 2 W →
      (∀ z ∈ tsupport φ, ZB.dzbar k (ZB.dz j W) z = 0) →
      ∫ z, W z * ZB.dz j (ZB.dzbar k φ) z = 0 := by
    intro W hW h
    rw [ibp W hW]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ tsupport φ
    · simp [h z hz]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hz1 : ∫ z, V z * ZB.dz j (ZB.dzbar k φ) z = 0 := by
    refine hzero V hVc fun z hz ↦ ?_
    rw [← ZB.dz_dzbar_comm hVc.contDiffAt]
    have h0 : ZB.dzbar k V =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(hVG z hz).eventually_nhds] with y hy
      have h1 : V =ᶠ[𝓝 y] G := hy.mono fun w hw ↦ hw.1
      have h2 : ZB.dzbar k V y = ZB.dzbar k G y := by simp only [ZB.dzbar, h1.fderiv_eq]
      rw [h2, dzbar_eq_zero_of_differentiableAt hy.self_of_nhds.2]
    simp [ZB.dz, h0.fderiv_eq]
  have hVc' : ContDiff ℝ 2 fun z ↦ conj (V z) := Complex.conjCLE.contDiff.comp hVc
  have hz2 : ∫ z, conj (V z) * ZB.dz j (ZB.dzbar k φ) z = 0 := by
    refine hzero _ hVc' fun z hz ↦ ?_
    have h0 : ZB.dz j (fun z ↦ conj (V z)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(hVG z hz).eventually_nhds] with y hy
      have h1 : (fun w ↦ conj (V w)) =ᶠ[𝓝 y] fun w ↦ conj (G w) :=
        hy.mono fun w hw ↦ congrArg _ hw.1
      have h2 : ZB.dz j (fun w ↦ conj (V w)) y = ZB.dz j (fun w ↦ conj (G w)) y := by
        simp only [ZB.dz, h1.fderiv_eq]
      rw [h2, dz_conj_eq_zero_of_differentiableAt hy.self_of_nhds.2]
    simp [ZB.dzbar, h0.fderiv_eq]
  have hcont : Continuous (ZB.dz j (ZB.dzbar k φ)) := (ZB.testDz j (ZB.testDzbar k φ)).continuous
  have hcs : HasCompactSupport (ZB.dz j (ZB.dzbar k φ)) :=
    (ZB.testDz j (ZB.testDzbar k φ)).hasCompactSupport
  have hi : ∀ W : ℂ × ℂ → ℂ, Continuous W →
      Integrable fun z ↦ W z * ZB.dz j (ZB.dzbar k φ) z := fun W hW ↦
    (hW.mul hcont).integrable_of_hasCompactSupport hcs.mul_left
  calc ∫ z, ((G z).re : ℂ) * ZB.dz j (ZB.dzbar k φ) z
      = ∫ z, (V z * ZB.dz j (ZB.dzbar k φ) z
          + conj (V z) * ZB.dz j (ZB.dzbar k φ) z) / 2 := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        by_cases hz : z ∈ tsupport φ
        · rw [(hVG z hz).self_of_nhds.1, Complex.re_eq_add_conj]; ring
        · have h0 := dz_dzbar_eq_zero_of_notMem_tsupport j k hz
          simp [h0]
    _ = 0 := by
        rw [integral_div, integral_add (hi V hVc.continuous) (hi _ hVc'.continuous), hz1, hz2]
        simp

end Tesi.Bounded
