/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SuffKernel

/-!
# Interpolation in the disc: the averaged potential (blueprint M13, C4 and C5)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex InnerProductSpace AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate Laplacian Real

namespace FRS.Disc

/-- The potential of a radial profile depends only on the modulus. -/
private theorem radialPotential_congr_norm (p : ℝ → ℝ) (b : ℝ) {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    radialPotential p b x = radialPotential p b y := by
  rw [radialPotential, radialPotential, h]

/-- The distance `‖φ_w z‖` is symmetric in `z` and `w`. -/
theorem norm_discInvolution_comm (z w : ℂ) :
    ‖discInvolution w z‖ = ‖discInvolution z w‖ := by
  rw [norm_discInvolution, norm_discInvolution, TauCeti.pseudoHyperbolicExpr_comm]

/-- The kernel of C1 in terms of the automorphisms of the disc. -/
theorem qk_eq (q : ℝ → ℝ) {z w : ℂ} (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    qk q z w = q (‖discInvolution w z‖ ^ 2) := by
  rw [qk, norm_discInvolution_eq_tanh hz hw]

/-- The mass of the kernel does not depend on the centre. -/
theorem integral_qk (q : ℝ → ℝ) {z : ℂ} (hz : z ∈ 𝔻) :
    ∫ w, qk q z w ∂areaDisc = ∫ w, q (‖w‖ ^ 2) ∂areaDisc := by
  have hz1 := mem_ball_zero_iff.1 hz
  have h : ∫ w, qk q z w ∂hyperbolicArea = ∫ w, q (‖w‖ ^ 2) ∂hyperbolicArea := by
    rw [← integral_hyperbolicArea_comp_discInvolution hz1 (fun w ↦ q (‖w‖ ^ 2))]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_hyperbolicArea] with w hw
    rw [qk_eq q hz hw, norm_discInvolution_comm]
  rw [areaDisc, integral_smul_nnreal_measure, integral_smul_nnreal_measure, h]

/-- The normalizing constant of a radial profile does not vanish. -/
theorem integral_ne_zero_of_isRadialProfile_prof {q : ℝ → ℝ} {b : ℝ}
    (hp : IsRadialProfile (prof q) b) : ∫ w, q (‖w‖ ^ 2) ∂areaDisc ≠ 0 := by
  intro h
  have h1 := hp.integral_eq_one
  have : prof q = 0 := by
    funext x
    simp only [prof, h, mul_zero, div_zero, ite_self, Pi.zero_apply]
  simp [this] at h1

/-- The kernel is recovered from its profile. -/
theorem eq_prof_mul {q : ℝ → ℝ} {b x : ℝ} (hp : IsRadialProfile (prof q) b) (hx : x < 1) :
    q x = prof q x * ((1 - x) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) / (4 * π) := by
  have ha := integral_ne_zero_of_isRadialProfile_prof hp
  have h1 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  rw [prof, ite_eq_left hx, div_mul_cancel₀ _ (mul_ne_zero h1 ha), mul_div_cancel_left₀]
  positivity

/-- `log ρ(w, ·)` times a test function of the disc is integrable. -/
private theorem integrable_log_pseudo_mul {w : ℂ} (hw : w ∈ 𝔻) {g : ℂ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ 𝔻) :
    Integrable fun z ↦ Real.log (TauCeti.pseudoHyperbolicExpr w z) * g z := by
  have h1 : Integrable fun z ↦ Real.log ‖z - w‖ * g z := by
    have h := (TauCeti.locallyIntegrable_log_norm_sub
      (μ := volume) w).integrable_smul_right_of_hasCompactSupport hg hc
    simpa only [smul_eq_mul, norm_sub_rev w] using h
  have h2 : Integrable fun z ↦ Real.log ‖1 - conj w * z‖ * g z := by
    have hcont : ContinuousOn (fun z ↦ Real.log ‖1 - conj w * z‖) 𝔻 :=
      ContinuousOn.log (by fun_prop) fun z hz ↦ norm_ne_zero_iff.2
        (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hw)
    have h : Continuous fun z ↦ Real.log ‖1 - conj w * z‖ * g z := by
      refine continuous_of_tsupport fun z hz ↦ ?_
      have hz' : z ∈ 𝔻 := hs (tsupport_mul_subset_right hz)
      exact (hcont.continuousAt (isOpen_ball.mem_nhds hz')).mul hg.continuousAt
    exact h.integrable_of_hasCompactSupport hc.mul_left
  refine (h1.sub h2).congr ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton w)] with z hz
  by_cases hgz : g z = 0
  · simp [hgz]
  have hz' : z ∈ 𝔻 := hs (subset_tsupport _ hgz)
  have h3 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz' hw
  have h4 : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  rw [Pi.sub_apply, TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def,
    norm_div, Real.log_div h4 (norm_ne_zero_iff.2 h3), sub_mul]

/-- The smooth part of the transported potential is of class `C²` on the disc. -/
private theorem contDiffOn_regularizedNegLog_comp {p : ℝ → ℝ} {b : ℝ} (hp : IsRadialProfile p b)
    {w : ℂ} (hw : w ∈ 𝔻) :
    ContDiffOn ℝ 2 (fun z ↦ regularizedNegLog p b (‖discInvolution w z‖ ^ 2)) 𝔻 := by
  intro z hz
  have hm : ContDiffAt ℂ 2 (discInvolution w) z :=
    (((differentiableOn_discInvolution (mem_ball_zero_iff.1 hw)).analyticOnNhd
      isOpen_ball) z hz).contDiffAt
  have hf : ContDiff ℝ 2 fun ζ : ℂ ↦ regularizedNegLog p b (‖ζ‖ ^ 2) :=
    (hp.contDiff_regularizedNegLog.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_norm_sq ℝ)
  exact (hf.contDiffAt.comp z (hm.restrict_scalars ℝ)).contDiffWithinAt

/-- A continuous function on the disc times a continuous function with compact support in the
disc is integrable. -/
theorem integrable_mul_of_continuousOn_disc {f g : ℂ → ℝ} (hf : ContinuousOn f 𝔻)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ 𝔻) :
    Integrable fun z ↦ f z * g z := by
  have h : Continuous fun z ↦ f z * g z := by
    refine continuous_of_tsupport fun z hz ↦ ?_
    exact (hf.continuousAt (isOpen_ball.mem_nhds (hs (tsupport_mul_subset_right hz)))).mul
      hg.continuousAt
  exact h.integrable_of_hasCompactSupport hc.mul_left

/-- The transported potential is, away from the pole, the sum of a logarithm and a smooth
function. -/
private theorem radialPotential_discInvolution_eq (p : ℝ → ℝ) (b : ℝ) (w z : ℂ) :
    radialPotential p b (discInvolution w z) = -(4 * π)⁻¹ *
      (2 * Real.log (TauCeti.pseudoHyperbolicExpr w z) +
        regularizedNegLog p b (‖discInvolution w z‖ ^ 2)) := by
  rw [radialPotential, TauCeti.pseudoHyperbolicExpr_comm, ← norm_discInvolution, Real.log_pow]
  push_cast
  ring

/-- The transported potential times a test function of the disc is integrable. -/
theorem integrable_potential_mul {p : ℝ → ℝ} {b : ℝ} (hp : IsRadialProfile p b) {w : ℂ}
    (hw : w ∈ 𝔻) {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ 𝔻) :
    Integrable fun z ↦ radialPotential p b (discInvolution w z) * g z := by
  have h1 := (integrable_log_pseudo_mul hw hg hc hs).const_mul 2
  have h2 := integrable_mul_of_continuousOn_disc
    (contDiffOn_regularizedNegLog_comp hp hw).continuousOn hg hc hs
  refine ((h1.add h2).const_mul (-(4 * π)⁻¹)).congr (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, radialPotential_discInvolution_eq p b w z]
  ring

/-- The weak Laplacian of the transported potential. -/
theorem integral_radialPotential_laplacian {q : ℝ → ℝ} {b : ℝ}
    (hp : AnalysisToolkit.IsRadialProfile (prof q) b) {w : ℂ} (hw : w ∈ 𝔻) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝔻) :
    ∫ z, AnalysisToolkit.radialPotential (prof q) b (AnalysisToolkit.discInvolution w z) *
        Laplacian.laplacian χ z =
      (∫ z in 𝔻, 4 * qk q z w / ((1 - ‖z‖ ^ 2) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) * χ z) -
        χ w := by
  have hw1 := mem_ball_zero_iff.1 hw
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔc : Continuous (Δ χ) := hχ2.continuous_laplacian
  have hΔs : HasCompactSupport (Δ χ) := hc.laplacian
  have hΔt : tsupport (Δ χ) ⊆ 𝔻 := by
    refine (closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport χ)).trans hs
    by_contra h
    refine hz ?_
    rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 h)).eq_of_nhds,
      show (0 : ℂ → ℝ) = fun _ ↦ 0 from rfl, laplacian_const]
    rfl
  set R : ℂ → ℝ := fun z ↦ regularizedNegLog (prof q) b (‖discInvolution w z‖ ^ 2) with hR
  have hmC : ∀ z ∈ 𝔻, ContDiffAt ℂ 2 (discInvolution w) z := fun z hz ↦
    (((differentiableOn_discInvolution hw1).analyticOnNhd isOpen_ball) z hz).contDiffAt
  have hf : ContDiff ℝ 2 fun ζ : ℂ ↦ regularizedNegLog (prof q) b (‖ζ - 0‖ ^ 2) :=
    (hp.contDiff_regularizedNegLog.of_le (WithTop.coe_le_coe.2 le_top)).comp
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hRe : R = (fun ζ : ℂ ↦ regularizedNegLog (prof q) b (‖ζ - 0‖ ^ 2)) ∘ discInvolution w := by
    funext z
    simp only [hR, Function.comp, sub_zero]
  have hRc : ContDiffOn ℝ 2 R 𝔻 := contDiffOn_regularizedNegLog_comp hp hw
  have hRint : Integrable fun z ↦ R z * Δ χ z :=
    integrable_mul_of_continuousOn_disc hRc.continuousOn hΔc hΔs hΔt
  have hlog := integrable_log_pseudo_mul hw hΔc hΔs hΔt
  have e1 : ∫ z, radialPotential (prof q) b (discInvolution w z) * Δ χ z =
      ∫ z, -(4 * π)⁻¹ *
        (2 * (Real.log (TauCeti.pseudoHyperbolicExpr w z) * Δ χ z) + R z * Δ χ z) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [radialPotential_discInvolution_eq (prof q) b w z, hR]
    ring
  have e2 : ∫ z, R z * Δ χ z = ∫ z, Δ R z * χ z :=
    integral_mul_laplacian_eq_integral_laplacian_mul isOpen_ball hRc hχ2 hc hs
  have e3 : ∫ z, Δ R z * χ z = -(4 * π) * ∫ z in 𝔻,
      4 * qk q z w / ((1 - ‖z‖ ^ 2) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) * χ z := by
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := 𝔻) (f := fun z ↦ Δ R z * χ z)]
    · refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      have hz1 := mem_ball_zero_iff.1 hz
      have hφ1 : ‖discInvolution w z‖ < 1 :=
        mem_ball_zero_iff.1 (mapsTo_discInvolution hw1 hz)
      have hΔ : Δ R z = -(16 * π * qk q z w) /
          ((1 - ‖z‖ ^ 2) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) := by
        have h := TauCeti.laplacian_comp_eq_norm_deriv_sq_smul (m := discInvolution w) (z := z)
          (f := fun ζ : ℂ ↦ regularizedNegLog (prof q) b (‖ζ - 0‖ ^ 2)) hf.contDiffAt (hmC z hz)
        rw [hRe, h, hp.laplacian_regularizedNegLog_norm_sub_sq, sub_zero, smul_eq_mul,
          radialKernel, norm_deriv_discInvolution hw1 hz1, qk_eq q hz hw]
        have hx : ‖discInvolution w z‖ ^ 2 < 1 := by nlinarith [norm_nonneg (discInvolution w z)]
        rw [eq_prof_mul hp hx]
        have ha := integral_ne_zero_of_isRadialProfile_prof hp
        have h1 : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
        field_simp
        ring
      simp only [hΔ]
      ring
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h), mul_zero]
  rw [e1, integral_const_mul, integral_add (hlog.const_mul 2) hRint, integral_const_mul,
    integral_log_pseudoHyperbolicExpr_mul_laplacian hχ2 hc hs hw, e2, e3]
  generalize (∫ z in 𝔻,
    4 * qk q z w / ((1 - ‖z‖ ^ 2) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) * χ z) = J
  field_simp
  ring

/-- The averaged potential of C5. -/
noncomputable def Vq (q : ℝ → ℝ) (b : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ w in 𝔻, AnalysisToolkit.radialPotential (prof q) b (AnalysisToolkit.discInvolution w z) ∂μ

/-- The transported potential is measurable in both variables. -/
theorem measurable_radialPotential_discInvolution {p : ℝ → ℝ} {b : ℝ}
    (hp : IsRadialProfile p b) :
    Measurable fun x : ℂ × ℂ ↦ radialPotential p b (discInvolution x.2 x.1) := by
  have h : Measurable (radialPotential p b) := by
    have := hp.contDiff_regularizedNegLog.continuous.measurable
    unfold radialPotential
    fun_prop
  refine h.comp ?_
  unfold discInvolution
  fun_prop

/-- The potential is at most the truncated Green function. -/
theorem radialPotential_le_gR {q : ℝ → ℝ} {R : ℝ}
    (hp : IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) {z w : ℂ} (hz : z ∈ 𝔻)
    (hw : w ∈ 𝔻) :
    radialPotential (prof q) (Real.tanh ((R + 1) / 2) ^ 2) (discInvolution w z) ≤
      (2 * π)⁻¹ * gR (R + 1) (dd z w) := by
  set b := Real.tanh ((R + 1) / 2) ^ 2 with hb
  set t := ‖discInvolution w z‖ with ht
  have hgR : 0 ≤ (2 * π)⁻¹ * gR (R + 1) (dd z w) :=
    mul_nonneg (by positivity) (le_max_left _ _)
  rcases le_or_gt b (t ^ 2) with h | h
  · rwa [hp.radialPotential_eq_zero h]
  have hr : -Real.log b ≤ regularizedNegLog (prof q) b (t ^ 2) := by
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg h.le fun τ _ ↦ ?_)
    exact intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ hp.nonneg _
  have h1 : radialPotential (prof q) b (discInvolution w z) ≤
      (4 * π)⁻¹ * (Real.log b - Real.log (t ^ 2)) := by
    rw [radialPotential, ← ht, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine h1.trans ?_
  have h2 : (4 * π)⁻¹ * (Real.log b - Real.log (t ^ 2)) =
      (2 * π)⁻¹ * (Real.log (Real.tanh ((R + 1) / 2)) - Real.log t) := by
    rw [hb, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [h2, gR, ← norm_discInvolution_eq_tanh hz hw, ← ht]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- The transported potential is nonnegative and has a uniformly bounded integral. -/
private theorem lintegral_radialPotential_le {q : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp : IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) {c C : ℝ≥0} {φ : ℂ → ℝ}
    {μ : Measure ℂ} (h : IsDW c C φ μ) {z : ℂ} (hz : z ∈ 𝔻) :
    (∀ᵐ w ∂μ.restrict 𝔻, 0 ≤ radialPotential (prof q) (Real.tanh ((R + 1) / 2) ^ 2)
      (discInvolution w z)) ∧
    ∫⁻ w in 𝔻, ENNReal.ofReal (radialPotential (prof q) (Real.tanh ((R + 1) / 2) ^ 2)
      (discInvolution w z)) ∂μ ≤ ENNReal.ofReal (2 * C * Real.log (Real.cosh ((R + 1) / 2))) := by
  have hne : ∀ᵐ w ∂μ.restrict 𝔻, w ∈ 𝔻 ∧ w ≠ z := by
    refine (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae ?_)
    exact compl_mem_ae_iff.2 (h.weight.measure_singleton isOpen_ball z)
  refine ⟨?_, ?_⟩
  · filter_upwards [hne] with w hw
    refine hp.radialPotential_nonneg fun h0 ↦ hw.2 ?_
    have := discInvolution_discInvolution (mem_ball_zero_iff.1 hw.1) (mem_ball_zero_iff.1 hz).le
    rwa [h0, discInvolution_zero_right] at this
  have hlog : 0 < Real.log (Real.cosh ((R + 1) / 2)) :=
    Real.log_pos (Real.one_lt_cosh.2 (by positivity))
  have hA := integral_gR (show 0 < R + 1 by linarith) hz
  have hint : Integrable (fun w ↦ gR (R + 1) (dd z w)) areaDisc := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hA]
    positivity
  calc _ ≤ ∫⁻ w in 𝔻, ENNReal.ofReal ((2 * π)⁻¹ * gR (R + 1) (dd z w)) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hne] with w hw
        exact ENNReal.ofReal_le_ofReal (radialPotential_le_gR hp hz hw.1)
    _ ≤ ∫⁻ w, ENNReal.ofReal ((2 * π)⁻¹ * gR (R + 1) (dd z w)) ∂(C • areaDisc) :=
        lintegral_mono' (Measure.restrict_le_self.trans h.upper) le_rfl
    _ = _ := by
        rw [lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (.of_forall fun w ↦ mul_nonneg (by positivity) (le_max_left _ _)), integral_const_mul,
          hA, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul C.coe_nonneg]
        congr 1
        field_simp
        ring

/-- The transported potential is integrable for the Riesz measure. -/
private theorem integrable_radialPotential_discInvolution {q : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp : IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) {c C : ℝ≥0} {φ : ℂ → ℝ}
    {μ : Measure ℂ} (h : IsDW c C φ μ) {z : ℂ} (hz : z ∈ 𝔻) :
    Integrable (fun w ↦ radialPotential (prof q) (Real.tanh ((R + 1) / 2) ^ 2)
      (discInvolution w z)) (μ.restrict 𝔻) := by
  have hm := (measurable_radialPotential_discInvolution hp).comp (measurable_prodMk_left (x := z))
  have h1 := lintegral_radialPotential_le hR hp h hz
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable h1.1).1 ?_
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1.2

/-- The averaged potential is continuous, nonnegative and bounded on the disc. -/
theorem averagedPotential_bounds {q : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp : AnalysisToolkit.IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) {c C : ℝ≥0}
    {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) :
    ContinuousOn (Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ) 𝔻 ∧ ∀ z ∈ 𝔻,
      0 ≤ Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ z ∧
      Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ z ≤ 2 * C * Real.log (Real.cosh ((R + 1) / 2)) := by
  set b := Real.tanh ((R + 1) / 2) ^ 2 with hb
  have hlog : 0 ≤ Real.log (Real.cosh ((R + 1) / 2)) := Real.log_nonneg (Real.one_le_cosh _)
  refine ⟨?_, fun z hz ↦ ?_⟩
  swap
  · have h1 := lintegral_radialPotential_le hR hp h hz
    have hm := (measurable_radialPotential_discInvolution hp).comp (measurable_prodMk_left (x := z))
    refine ⟨integral_nonneg_of_ae h1.1, ?_⟩
    rw [Vq, integral_eq_lintegral_of_nonneg_ae h1.1 hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hlog) h1.2
  have hsb : √b < 1 := by
    rw [hb, Real.sqrt_sq_eq_abs]
    exact Real.abs_tanh_lt_one _
  have hball : closedBall (0 : ℂ) √b ⊆ 𝔻 := closedBall_subset_ball hsb
  set I : ℂ → ℝ := fun z ↦ ∫ y in closedBall (0 : ℂ) √b,
    radialKernel (prof q) y * φ (discInvolution z y)
  have hV : ∀ z ∈ 𝔻, Vq q b μ z = I z - φ z := by
    intro z hz
    have hD := isDW_comp h hz
    have h1 := hD.weight.integral_radialKernel_mul_sub isOpen_ball hp (z := 0) hball
    simp only [sub_zero, Function.comp, discInvolution_zero_right] at h1
    have hψm : Measurable (discInvolution z) := by
      unfold discInvolution
      fun_prop
    have hGm : Measurable (radialPotential (prof q) b) := by
      have := hp.contDiff_regularizedNegLog.continuous.measurable
      unfold radialPotential
      fun_prop
    rw [integral_map hψm.aemeasurable hGm.aestronglyMeasurable] at h1
    have h2 : I z = ∫ y, radialKernel (prof q) y * φ (discInvolution z y) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      rw [hp.radialKernel_eq_zero_of_sqrt_le (le_of_lt (by simpa using hy)), zero_mul]
    rw [h2, h1, Vq]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    exact radialPotential_congr_norm _ _ (norm_discInvolution_comm z w)
  have hIc : ∀ z₀ ∈ 𝔻, ContinuousAt I z₀ := by
    intro z₀ hz₀
    obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hz₀)
    have hjoint : ContinuousOn (fun x : ℂ × ℂ ↦ φ (discInvolution x.1 x.2))
        (closedBall z₀ r ×ˢ closedBall (0 : ℂ) √b) := by
      have h1 : ContinuousOn (fun x : ℂ × ℂ ↦ discInvolution x.1 x.2)
          (closedBall z₀ r ×ˢ closedBall (0 : ℂ) √b) := by
        unfold discInvolution
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
        exact TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hball hx.2) (hrD hx.1)
      exact h.weight.continuousOn.comp h1 fun x hx ↦
        mapsTo_discInvolution (mem_ball_zero_iff.1 (hrD hx.1)) (hball hx.2)
    obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ r).prod
      (isCompact_closedBall (0 : ℂ) √b)).exists_bound_of_continuousOn hjoint
    have hmem : ∀ z ∈ closedBall z₀ r, ∀ᵐ y ∂volume.restrict (closedBall (0 : ℂ) √b),
        (z, y) ∈ closedBall z₀ r ×ˢ closedBall (0 : ℂ) √b := fun z hz ↦ by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      exact ⟨hz, hy⟩
    have hk := hp.contDiff_radialKernel.continuous
    refine continuousAt_of_dominated (bound := fun y ↦ radialKernel (prof q) y * M) ?_ ?_ ?_ ?_
    · filter_upwards [closedBall_mem_nhds z₀ hr] with z hz
      refine (hk.continuousOn.mul ?_).aestronglyMeasurable measurableSet_closedBall
      exact hjoint.comp (by fun_prop : ContinuousOn (fun y : ℂ ↦ (z, y)) _) fun y hy ↦ ⟨hz, hy⟩
    · filter_upwards [closedBall_mem_nhds z₀ hr] with z hz
      filter_upwards [hmem z hz] with y hy
      rw [norm_mul, Real.norm_of_nonneg (hp.radialKernel_nonneg y)]
      exact mul_le_mul_of_nonneg_left (hM _ hy) (hp.radialKernel_nonneg y)
    · exact (hk.mul continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      refine continuousAt_const.mul ?_
      have h1 : ContinuousAt (fun z : ℂ ↦ discInvolution z y) z₀ := by
        unfold discInvolution
        exact ContinuousAt.div (by fun_prop) (by fun_prop)
          (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hball hy) hz₀)
      exact (h.weight.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (mapsTo_discInvolution (mem_ball_zero_iff.1 hz₀) (hball hy)))).comp
        (f := fun z : ℂ ↦ discInvolution z y) h1
  refine ContinuousOn.congr (fun z hz ↦ ?_) hV
  exact ((hIc z hz).sub (h.weight.continuousOn.continuousAt
    (isOpen_ball.mem_nhds hz))).continuousWithinAt

/-- The disc has finite area on compact sets. -/
theorem areaDisc_lt_top {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ 𝔻) : areaDisc K < ∞ := by
  obtain ⟨t, ht, hKt⟩ := exists_lt_subset_ball hK.isClosed hKD
  have h : hyperbolicArea K ≤ ENNReal.ofReal ((1 - t ^ 2)⁻¹ ^ 2) * volume K := by
    rw [hyperbolicArea, withDensity_apply _ hK.measurableSet,
      Measure.restrict_restrict_of_subset hKD, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
    have hw' := mem_ball_zero_iff.1 (hKt hw)
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [norm_nonneg w]
    have h1 : ‖w‖ ^ 2 ≤ t ^ 2 := by gcongr
    gcongr
    exact inv_nonneg.2 (by linarith)
  rw [areaDisc, smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top))

/-- The kernel is integrable for the area of the disc, with the same mass at every centre. -/
theorem lintegral_qk_areaDisc {q : ℝ → ℝ} {b : ℝ} (hp : IsRadialProfile (prof q) b)
    (h0 : ∀ x, 0 ≤ q x) {z : ℂ} (hz : z ∈ 𝔻) :
    Integrable (fun w ↦ qk q z w) areaDisc ∧ ∫⁻ w, ENNReal.ofReal (qk q z w) ∂areaDisc =
      ENNReal.ofReal (∫ w, q (‖w‖ ^ 2) ∂areaDisc) := by
  have h1 := integral_qk q hz
  have hint : Integrable (fun w ↦ qk q z w) areaDisc :=
    Integrable.of_integral_ne_zero
      (by rw [h1]; exact integral_ne_zero_of_isRadialProfile_prof hp)
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun w ↦ h0 _), h1]

/-- The mass of the kernel for the Riesz measure is at most `C` times its area. -/
theorem lintegral_qk_le {q : ℝ → ℝ} {b : ℝ} (hp : IsRadialProfile (prof q) b)
    (h0 : ∀ x, 0 ≤ q x) {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {z : ℂ}
    (hz : z ∈ 𝔻) : ∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ ≤
      C * ENNReal.ofReal (∫ y, q (‖y‖ ^ 2) ∂areaDisc) := by
  refine (lintegral_mono' (Measure.restrict_le_self.trans h.upper) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, (lintegral_qk_areaDisc hp h0 hz).2, ENNReal.smul_def, smul_eq_mul]

/-- C4, written with the area of the disc. -/
theorem integral_potential_mul_laplacian {q : ℝ → ℝ} {b : ℝ}
    (hp : IsRadialProfile (prof q) b) {w : ℂ} (hw : w ∈ 𝔻) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝔻) :
    ∫ z, radialPotential (prof q) b (discInvolution w z) * Δ χ z =
      (∫ z, χ z * qk q z w / (∫ y, q (‖y‖ ^ 2) ∂areaDisc) ∂areaDisc) - χ w := by
  rw [integral_radialPotential_laplacian hp hw hχ hc hs]
  congr 1
  have key : ∀ f : ℂ → ℝ, ∫ z, f z ∂areaDisc =
      ∫ z in 𝔻, 4 * ((1 - ‖z‖ ^ 2)⁻¹ ^ 2 * f z) := fun f ↦ by
    rw [areaDisc, integral_smul_nnreal_measure, integral_hyperbolicArea, NNReal.smul_def,
      smul_eq_mul, integral_const_mul]
    norm_num
  rw [key (fun z ↦ χ z * qk q z w / ∫ y, q (‖y‖ ^ 2) ∂areaDisc)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  generalize (∫ y, q (‖y‖ ^ 2) ∂areaDisc) = A
  dsimp only
  generalize 1 - ‖z‖ ^ 2 = B
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- The kernel is measurable in both variables on the disc. -/
theorem measurable_qk {q : ℝ → ℝ} (hq : Continuous q) :
    Measurable fun x : ℂ × ℂ ↦ qk q x.1 x.2 := by
  have h : Measurable fun x : ℂ × ℂ ↦ dd x.1 x.2 := by
    unfold dd
    simp only [TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def, Real.artanh]
    fun_prop
  have ht : Continuous Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  exact (hq.comp ((ht.comp (continuous_id.div_const 2)).pow 2)).measurable.comp h

/-- A test function of the disc times the kernel centred at a point is integrable. -/
theorem integrable_mul_qk {q : ℝ → ℝ} (hq : Continuous q) {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝔻) (l : ℂ) :
    Integrable (fun z ↦ χ z * qk q z l) areaDisc := by
  have hχint : Integrable χ areaDisc :=
    hχ.integrable_of_measure_tsupport_lt_top hc (areaDisc_lt_top hc hs)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hq.continuousOn
  refine hχint.mul_bdd (c := M)
    ((measurable_qk hq).comp (measurable_prodMk_right (y := l))).aestronglyMeasurable
    (.of_forall fun z ↦ hM _ ⟨sq_nonneg _, (Real.tanh_sq_lt_one _).le⟩)

/-- The kernel is jointly integrable against a test function and the Riesz measure. -/
private theorem integrable_prod_qk {q : ℝ → ℝ} {b : ℝ}
    (hp : IsRadialProfile (prof q) b) (hq : Continuous q) (h0 : ∀ x, 0 ≤ q x) {c C : ℝ≥0}
    {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝔻) :
    Integrable (fun x : ℂ × ℂ ↦ χ x.1 * qk q x.1 x.2 / ∫ y, q (‖y‖ ^ 2) ∂areaDisc)
      (areaDisc.prod (μ.restrict 𝔻)) := by
  set a := ∫ y, q (‖y‖ ^ 2) ∂areaDisc with ha
  have ha0 : 0 < a := lt_of_le_of_ne (integral_nonneg fun _ ↦ h0 _)
    (integral_ne_zero_of_isRadialProfile_prof hp).symm
  have := h.weight.sigmaFinite isOpen_ball
  have : SigmaFinite areaDisc := by
    unfold areaDisc
    infer_instance
  have hχint : Integrable χ areaDisc :=
    hχ.integrable_of_measure_tsupport_lt_top hc (areaDisc_lt_top hc hs)
  have hkm : Measurable fun x : ℂ × ℂ ↦ χ x.1 * qk q x.1 x.2 / a :=
    ((hχ.measurable.comp measurable_fst).mul (measurable_qk hq)).div_const _
  refine ⟨hkm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hkm.eNorm.aemeasurable]
  have hle : ∀ᵐ z ∂areaDisc, ∫⁻ w in 𝔻, ‖χ z * qk q z w / a‖ₑ ∂μ ≤ C * ‖χ z‖ₑ := by
    have hae : ∀ᵐ z ∂areaDisc, z ∈ 𝔻 := by
      rw [areaDisc]
      exact Measure.ae_smul_measure ae_mem_ball_hyperbolicArea _
    filter_upwards [hae] with z hz
    have e : ∀ w, ‖χ z * qk q z w / a‖ₑ = ‖χ z / a‖ₑ * ENNReal.ofReal (qk q z w) := by
      intro w
      have h0' : 0 ≤ qk q z w := h0 _
      rw [mul_div_right_comm, eNorm_mul, Real.eNorm_of_nonneg h0']
    simp only [e]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    refine (mul_le_mul_right (lintegral_qk_le hp h0 h hz) _).trans_eq ?_
    rw [← ha, div_eq_mul_inv, eNorm_mul, eNorm_inv ha0.ne', Real.eNorm_of_nonneg ha0.le,
      mul_assoc, mul_left_comm (ENNReal.ofReal a)⁻¹,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ha0).ne' ENNReal.ofReal_ne_top, mul_one,
      mul_comm]
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hχint.2

/-- A test function of the disc times the average of the kernel is integrable. -/
theorem integrable_mul_average {q : ℝ → ℝ} {R : ℝ}
    (hp : IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) (hq : Continuous q)
    (h0 : ∀ x, 0 ≤ q x) {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {χ : ℂ → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝔻) :
    Integrable (fun z ↦ χ z * ((∫ w in 𝔻, qk q z w ∂μ) / ∫ y, q (‖y‖ ^ 2) ∂areaDisc))
      areaDisc := by
  have := h.weight.sigmaFinite isOpen_ball
  refine (integrable_prod_qk hp hq h0 h hχ hc hs).integral_prod_left.congr
    (.of_forall fun z ↦ ?_)
  simp only [integral_div, integral_const_mul, mul_div_assoc]

/-- The weak Laplacian of the averaged potential. -/
theorem integral_Vq_mul_laplacian {q : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp : IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) (hq : Continuous q)
    (h0 : ∀ x, 0 ≤ q x) {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝔻) :
    ∫ z, Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ z * Δ χ z =
      (∫ z, χ z * ((∫ w in 𝔻, qk q z w ∂μ) / ∫ y, q (‖y‖ ^ 2) ∂areaDisc) ∂areaDisc) -
        ∫ w in 𝔻, χ w ∂μ := by
  set b := Real.tanh ((R + 1) / 2) ^ 2 with hb
  set a := ∫ y, q (‖y‖ ^ 2) ∂areaDisc with ha
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔc : Continuous (Δ χ) := hχ2.continuous_laplacian
  have hΔs : HasCompactSupport (Δ χ) := hc.laplacian
  have hΔt : tsupport (Δ χ) ⊆ 𝔻 := (TauCeti.tsupport_laplacian_subset χ).trans hs
  have := h.weight.sigmaFinite isOpen_ball
  have hV := averagedPotential_bounds hR hp h
  rw [← hb] at hV
  have hGm := measurable_radialPotential_discInvolution hp
  have hjoint : Integrable (fun x : ℂ × ℂ ↦
      radialPotential (prof q) b (discInvolution x.2 x.1) * Δ χ x.1)
      (volume.prod (μ.restrict 𝔻)) := by
    have hm : Measurable fun x : ℂ × ℂ ↦
        radialPotential (prof q) b (discInvolution x.2 x.1) * Δ χ x.1 :=
      hGm.mul (hΔc.measurable.comp measurable_fst)
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun z ↦ ?_, ?_⟩
    · by_cases hz : z ∈ 𝔻
      · exact (integrable_radialPotential_discInvolution hR hp h hz).mul_const (Δ χ z)
      · have h0z : Δ χ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hΔt h)
        simp [h0z]
    · refine (integrable_mul_of_continuousOn_disc hV.1 hΔc.norm hΔs.norm
        (by simpa only [tsupport, Function.support, norm_ne_zero_iff] using hΔt)).congr
        (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ 𝔻
      · simp only [Vq, ← integral_mul_const]
        refine integral_congr_ae ?_
        filter_upwards [(lintegral_radialPotential_le hR hp h hz).1] with w hw
        rw [norm_mul, Real.norm_of_nonneg hw]
      · have h0z : Δ χ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hΔt h)
        simp [h0z]
  have : SigmaFinite areaDisc := by
    unfold areaDisc
    infer_instance
  have hker := integrable_prod_qk hp hq h0 h hχ.continuous hc hs
  rw [← ha] at hker
  have h1 : ∫ z, Vq q b μ z * Δ χ z =
      ∫ w in 𝔻, (∫ z, radialPotential (prof q) b (discInvolution w z) * Δ χ z) ∂μ := by
    simp_rw [Vq, ← integral_mul_const]
    exact integral_integral_swap hjoint
  have h2 : ∫ w in 𝔻, (∫ z, radialPotential (prof q) b (discInvolution w z) * Δ χ z) ∂μ =
      ∫ w in 𝔻, ((∫ z, χ z * qk q z w / a ∂areaDisc) - χ w) ∂μ :=
    setIntegral_congr_fun measurableSet_ball fun w hw ↦
      integral_potential_mul_laplacian hp hw hχ hc hs
  have hχμ : Integrable χ (μ.restrict 𝔻) :=
    (h.weight.integrable_test hχ.continuous hc hs).mono_measure Measure.restrict_le_self
  rw [h1, h2, integral_sub hker.integral_prod_right hχμ,
    ← integral_integral_swap (f := fun z w ↦ χ z * qk q z w / a) hker]
  simp only [integral_div, integral_const_mul, mul_div_assoc]

end FRS.Disc
