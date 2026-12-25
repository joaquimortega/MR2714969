/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux
import BeurlingDensity.BergmanAndDbar.TheoremAAux
import BeurlingDensity.BergmanAndDbar.TheoremBAux

/-!
# M03 auxiliary: Bergman projection estimates

Boundedness of the Bergman projection `P_φ` on `L^p_φ`, the cutoff/`∂̄` argument showing
`P_φ f = f` on `𝓕^∞_φ`, and supporting lemmas.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate ZeroAtInfty

noncomputable section

namespace BD

/-- The Bergman projection `P_φ f(z) = ∫_ℂ f(ζ) K(z, ζ) e^{-2φ(ζ)} dσ(ζ)` (§3, p. 251). -/
def bergmanProj (φ : ℂ → ℝ) (K : ℂ → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)

lemma integrable_const_mul_exp_neg_dist (c : ℝ) (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ζ ↦ c * Real.exp (-ε * dist ζ z₀)) := by
  refine ⟨(Continuous.const_mul
    (continuous_const.mul (continuous_id.dist continuous_const)).rexp _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun ζ ↦ ‖c * Real.exp (-ε * dist ζ z₀)‖ₑ) =
      fun ζ ↦ ENNReal.ofReal |c| * ENNReal.ofReal (Real.exp (-ε * dist ζ z₀)) from funext fun ζ ↦ by
    rw [← ofReal_norm, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_mul (abs_nonneg _)],
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_mul_dist z₀ hε]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma norm_mul_bergmanKernel_exp_le {φ : ℂ → ℝ} {C_B ε : ℝ}
    {K : ℂ → ℂ → ℂ} (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    (f : ℂ → ℂ) (z ζ : ℂ) :
    ‖f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)‖ ≤
      C_B * Real.exp (φ z) * (‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (-ε * dist ζ z)) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hK0 := hK_bd z ζ; rw [dist_comm] at hK0
  have hexp : Real.exp (φ z + φ ζ - ε * dist ζ z) * Real.exp (-2 * φ ζ) =
      Real.exp (φ z) * Real.exp (-φ ζ) * Real.exp (-ε * dist ζ z) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc ‖f ζ‖ * ‖K z ζ‖ * Real.exp (-2 * φ ζ)
      ≤ ‖f ζ‖ * (C_B * Real.exp (φ z + φ ζ - ε * dist ζ z)) * Real.exp (-2 * φ ζ) := by gcongr
    _ = C_B * ‖f ζ‖ * (Real.exp (φ z + φ ζ - ε * dist ζ z) * Real.exp (-2 * φ ζ)) := by ring
    _ = C_B * ‖f ζ‖ * (Real.exp (φ z) * Real.exp (-φ ζ) * Real.exp (-ε * dist ζ z)) := by rw [hexp]
    _ = _ := by ring

lemma integrable_norm_mul_exp_neg_dist {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g volume) (hgp : eLpNorm g p volume < ∞)
    (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ζ ↦ ‖g ζ‖ * Real.exp (-ε * dist ζ z₀)) := by
  have hmE : Measurable (fun ζ ↦ ENNReal.ofReal (Real.exp (-ε * dist ζ z₀))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_id.dist continuous_const)).rexp.measurable
  refine ⟨hg.norm.mul (Continuous.aestronglyMeasurable
    (continuous_const.mul (continuous_id.dist continuous_const)).rexp), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun ζ ↦ ‖‖g ζ‖ * Real.exp (-ε * dist ζ z₀)‖ₑ) =
      fun ζ ↦ ‖g ζ‖ₑ * ENNReal.ofReal (Real.exp (-ε * dist ζ z₀)) from funext fun ζ ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]]
  by_cases hp_inf : p = ∞
  · subst hp_inf
    rw [eLpNorm_exponent_top hg, eLpNormEssSup_eq_essSup_eNorm] at hgp
    have hle : ∫⁻ ζ, ‖g ζ‖ₑ * ENNReal.ofReal (Real.exp (-ε * dist ζ z₀)) ≤
        ∫⁻ ζ, essSup (fun w ↦ ‖g w‖ₑ) volume * ENNReal.ofReal (Real.exp (-ε * dist ζ z₀)) :=
      lintegral_mono_ae (Filter.Eventually.mono (ae_le_essSup (f := fun w ↦ ‖g w‖ₑ))
        fun _ hζ ↦ mul_le_mul_of_nonneg_right hζ zero_le)
    rw [lintegral_const_mul _ (hf := hmE), lintegral_exp_neg_mul_dist z₀ hε] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top hgp ENNReal.ofReal_lt_top)
  · rcases eq_or_lt_of_le hp with rfl | hp1
    · rw [eLpNorm_one_eq_lintegral_eNorm hg] at hgp
      refine (lintegral_mono fun ζ ↦ ?_).trans_lt hgp
      have h1 : ENNReal.ofReal (Real.exp (-ε * dist ζ z₀)) ≤ 1 := ENNReal.ofReal_le_one.mpr
        (Real.exp_le_one_iff.mpr (by nlinarith [hε.le, (dist_nonneg : 0 ≤ dist ζ z₀)]))
      exact (mul_le_mul_of_nonneg_left h1 zero_le).trans_eq (mul_one _)
    · set q : ℝ := p.toReal
      have hq1 : 1 < q := ENNReal.toReal_strict_mono hp_inf hp1
      have hconj := Real.HolderConjugate.conjExponent hq1
      set q' : ℝ := q.conjExponent
      have hq'0 : 0 < q' := hconj.symm.pos
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hg.eNorm hmE.aemeasurable
      rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hp_inf hg] at hhold
      have hL2 : (∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist ζ z₀)) ^ q') ^ (1 / q') =
          ENNReal.ofReal (2 * Real.pi / (q' * ε) ^ 2) ^ (1 / q') := by
        congr 1; rw [← lintegral_exp_neg_mul_dist z₀ (mul_pos hq'0 hε)]
        refine lintegral_congr fun ζ ↦ ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq'0.le, ← Real.exp_mul]
        congr 2; ring
      rw [hL2] at hhold
      exact hhold.trans_lt (ENNReal.mul_lt_top hgp
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))

lemma bergmanKernel_deriv_aesm {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    (z₀ : ℂ) : AEStronglyMeasurable (fun ζ ↦ deriv (fun w ↦ K w ζ) z₀) volume := by
  have hKc : ∀ z : ℂ, Continuous (fun ζ ↦ K z ζ) := fun z ↦ by
    rw [show (fun ζ ↦ K z ζ) = fun ζ ↦ conj (K ζ z) from funext fun ζ ↦ hK.2.1 z ζ]
    exact Complex.continuous_conj.comp (hK.1 z).1.continuous
  let Q : ℕ → ℂ → ℂ := fun n ζ ↦ ((n : ℂ) + 1) * (K (z₀ + 1 / ((n : ℂ) + 1)) ζ - K z₀ ζ)
  have hQ_meas : ∀ n : ℕ, AEStronglyMeasurable (Q n) volume := fun n ↦
    (continuous_const.mul ((hKc _).sub (hKc z₀))).aestronglyMeasurable
  have hQ_lim : ∀ ζ : ℂ, Tendsto (fun n ↦ Q n ζ) atTop (𝓝 (deriv (fun w ↦ K w ζ) z₀)) := by
    intro ζ
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ one_div_ne_zero (Nat.cast_add_one_ne_zero n))
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0).congr fun n ↦ by simp
    refine (((hK.1 ζ).1 z₀).hasDerivAt.tendsto_slope_zero.comp hinv).congr fun n ↦ ?_
    simp only [Function.comp_def, smul_eq_mul, one_div, inv_inv, Q]
  exact aestronglyMeasurable_of_tendsto_ae atTop hQ_meas (ae_of_all _ hQ_lim)

lemma bergmanKernel_deriv_le {φ : ℂ → ℝ} (hφc : Continuous φ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C_B ε : ℝ} (hC_B : 0 < C_B) (hε : 0 < ε)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    (z₀ : ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ζ : ℂ, ∀ z ∈ ball z₀ 1,
      ‖deriv (fun w ↦ K w ζ) z‖ ≤ A * Real.exp (φ ζ - ε * dist ζ z₀) := by
  obtain ⟨B_φ, hB_φ⟩ := (isCompact_closedBall z₀ 2).exists_bound_of_continuousOn hφc.continuousOn
  refine ⟨C_B * Real.exp (B_φ + 2 * ε), by positivity, fun ζ z hz ↦ ?_⟩
  have hcb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1)
    (C := C_B * Real.exp (B_φ + 2 * ε) * Real.exp (φ ζ - ε * dist ζ z₀)) one_pos
    ((hK.1 ζ).1.differentiableOn.diffContOnCl_ball (subset_univ _)) fun w hw ↦ ?_
  · simpa only [div_one] using hcb
  · have hw_dist : dist w z = 1 := mem_sphere.mp hw
    have hz_dist : dist z z₀ < 1 := mem_ball.mp hz
    have hw2 : w ∈ closedBall z₀ 2 := by rw [mem_closedBall]; linarith [dist_triangle w z z₀]
    have hφw : φ w ≤ B_φ := (le_abs_self _).trans (hB_φ w hw2)
    have hdist_tri : dist ζ z₀ ≤ dist ζ w + 2 := by
      have h1 : dist w z₀ ≤ 2 := by simpa [mem_closedBall] using hw2
      linarith [dist_triangle ζ w z₀]
    have hexp_le : Real.exp (φ w + φ ζ - ε * dist w ζ) ≤
        Real.exp (B_φ + 2 * ε) * Real.exp (φ ζ - ε * dist ζ z₀) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [dist_comm w ζ]; nlinarith [hε.le]
    exact (hK_bd w ζ).trans ((mul_le_mul_of_nonneg_left hexp_le hC_B.le).trans_eq (by ring))

lemma bergmanProj_integrand_bound {φ : ℂ → ℝ} {C_B ε : ℝ} {K : ℂ → ℂ → ℂ}
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    {f : ℂ → ℂ} (z₀ : ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hε : 0 < ε)
    (hg_meas : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) volume)
    (hfp : eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p volume < ∞)
    (hF_meas : AEStronglyMeasurable (fun ζ ↦ f ζ * K z₀ ζ * (Real.exp (-2 * φ ζ) : ℂ)) volume) :
    Integrable (fun ζ ↦ f ζ * K z₀ ζ * (Real.exp (-2 * φ ζ) : ℂ)) volume := by
  refine ((integrable_norm_mul_exp_neg_dist hp hg_meas hfp z₀ hε).const_mul
    (C_B * Real.exp (φ z₀))).mono' hF_meas (ae_of_all _ fun ζ ↦ ?_)
  refine (norm_mul_bergmanKernel_exp_le hK_bd f z₀ ζ).trans_eq ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma bergmanProj_deriv_bound {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} {A ε : ℝ} (z₀ : ℂ)
    (hderiv_le : ∀ ζ : ℂ, ∀ z ∈ ball z₀ 1,
      ‖deriv (fun w ↦ K w ζ) z‖ ≤ A * Real.exp (φ ζ - ε * dist ζ z₀))
    (f : ℂ → ℂ) (ζ z : ℂ) (hz : z ∈ ball z₀ 1) :
    ‖f ζ * deriv (fun w ↦ K w ζ) z * (Real.exp (-2 * φ ζ) : ℂ)‖ ≤
      A * (‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ * Real.exp (-ε * dist ζ z₀)) := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (φ ζ - ε * dist ζ z₀) * Real.exp (-2 * φ ζ) =
      Real.exp (-φ ζ) * Real.exp (-ε * dist ζ z₀) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc ‖f ζ‖ * ‖deriv (fun w ↦ K w ζ) z‖ * Real.exp (-2 * φ ζ)
      ≤ ‖f ζ‖ * (A * Real.exp (φ ζ - ε * dist ζ z₀)) * Real.exp (-2 * φ ζ) := by
        gcongr; exact hderiv_le ζ z hz
    _ = A * (‖f ζ‖ * (Real.exp (φ ζ - ε * dist ζ z₀) * Real.exp (-2 * φ ζ))) := by ring
    _ = _ := by rw [hexp]; ring

lemma bergmanProj_differentiable {φ : ℂ → ℝ} (hφc : Continuous φ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {C_B ε : ℝ} (hC_B : 0 < C_B) (hε : 0 < ε)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hfp : eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞) :
    Differentiable ℂ (bergmanProj φ K f) := by
  intro z₀
  have hK_cont_snd : ∀ z : ℂ, Continuous (fun ζ ↦ K z ζ) := fun z ↦ by
    rw [show (fun ζ ↦ K z ζ) = fun ζ ↦ conj (K ζ z) from funext fun ζ ↦ hK.2.1 z ζ]
    exact Complex.continuous_conj.comp (hK.1 z).1.continuous
  have hexp_cont : Continuous (fun ζ ↦ (Real.exp (-φ ζ) : ℂ)) :=
    Complex.continuous_ofReal.comp hφc.neg.rexp
  have hexp2_cont : Continuous (fun ζ ↦ (Real.exp (-2 * φ ζ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hφc.const_mul (-2)).rexp
  have hg_meas : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) volume :=
    hf.mul hexp_cont.aestronglyMeasurable
  have hF_meas : ∀ z, AEStronglyMeasurable (fun ζ ↦ f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ))
      volume := fun z ↦
    (hf.mul (hK_cont_snd z).aestronglyMeasurable).mul hexp2_cont.aestronglyMeasurable
  have hF_int := bergmanProj_integrand_bound hK_bd z₀ hp hε hg_meas hfp (hF_meas z₀)
  obtain ⟨A, _, hderiv_le⟩ := bergmanKernel_deriv_le hφc hK hC_B hε hK_bd z₀
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z ζ ↦ f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ))
    (F' := fun z ζ ↦ f ζ * deriv (fun w ↦ K w ζ) z * (Real.exp (-2 * φ ζ) : ℂ))
    (bound := fun ζ ↦ A * (‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ * Real.exp (-ε * dist ζ z₀)))
    (ball_mem_nhds z₀ one_pos) (Eventually.of_forall hF_meas) hF_int
    ((hf.mul (bergmanKernel_deriv_aesm hK z₀)).mul hexp2_cont.aestronglyMeasurable)
    (ae_of_all _ fun ζ z hz ↦ bergmanProj_deriv_bound z₀ hderiv_le f ζ z hz)
    ((integrable_norm_mul_exp_neg_dist hp hg_meas hfp z₀ hε).const_mul A)
    (ae_of_all _ fun ζ z _ ↦
      (((hK.1 ζ).1 z).hasDerivAt.const_mul (f ζ)).mul_const _)).2.differentiableAt

lemma bergmanProj_pointwise_eNorm_le {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} {C_B ε : ℝ}
    (hC_B : 0 < C_B)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    (f : ℂ → ℂ) (z : ℂ) :
    ‖bergmanProj φ K f z * (Real.exp (-φ z) : ℂ)‖ₑ ≤ ENNReal.ofReal C_B *
      ∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := by
  have hm_int : ‖bergmanProj φ K f z * (Real.exp (-φ z) : ℂ)‖ₑ =
      ‖bergmanProj φ K f z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) := by
    rw [eNorm_mul, ← ofReal_norm (Real.exp (-φ z) : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hm_int]
  calc ‖∫ ζ, f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)‖ₑ * ENNReal.ofReal (Real.exp (-φ z))
      ≤ (∫⁻ ζ, ‖f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)‖ₑ) *
          ENNReal.ofReal (Real.exp (-φ z)) := by gcongr; exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ζ, ‖f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)‖ₑ *
          ENNReal.ofReal (Real.exp (-φ z)) := (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ ζ, ENNReal.ofReal C_B *
          (ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ) := by
        refine lintegral_mono fun ζ ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hC_B.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_right (norm_mul_bergmanKernel_exp_le hK_bd f z ζ)
          (Real.exp_pos (-φ z)).le
        refine h1.trans_eq ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, dist_comm ζ z]
        have h2 : Real.exp (φ z) * Real.exp (-φ z) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc C_B * Real.exp (φ z) * (‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (-ε * dist z ζ)) *
              Real.exp (-φ z)
            = C_B * (Real.exp (φ z) * Real.exp (-φ z)) *
                (Real.exp (-ε * dist z ζ) * (‖f ζ‖ * Real.exp (-φ ζ))) := by ring
          _ = _ := by rw [h2, mul_one]
    _ = ENNReal.ofReal C_B * ∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) *
          ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma lintegral_exp_conv_le {ε q : ℝ} (hε : 0 < ε) (hq : 1 ≤ q)
    {G₀ : ℂ → ℝ≥0∞} (hG₀_meas : Measurable G₀) :
    ∫⁻ z, (∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * G₀ ζ) ^ q ≤
      ENNReal.ofReal (2 * Real.pi / ε ^ 2) ^ q * ∫⁻ ζ, G₀ ζ ^ q := by
  have hE_meas : ∀ z : ℂ, Measurable (fun ζ : ℂ ↦ ENNReal.ofReal (Real.exp (-ε * dist z ζ))) :=
    fun _ ↦ ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_const.dist continuous_id)).rexp.measurable
  have hE_int : ∀ z : ℂ, ∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) =
      ENNReal.ofReal (2 * Real.pi / ε ^ 2) := fun z ↦ by
    simpa only [dist_comm] using lintegral_exp_neg_mul_dist z hε
  let I : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi / ε ^ 2)
  have hm_prod : Measurable fun p : ℂ × ℂ ↦
      ENNReal.ofReal (Real.exp (-ε * dist p.1 p.2)) * G₀ p.2 ^ q :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul continuous_dist).rexp.measurable).mul
      ((hG₀_meas.comp measurable_snd).pow_const q)
  have hstep1 : ∫⁻ z, (∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * G₀ ζ) ^ q ≤
      ∫⁻ z, I ^ (q - 1) * ∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * G₀ ζ ^ q := by
    refine lintegral_mono fun z ↦ ?_
    have h := lintegral_mul_rpow_le_of_one_le (ν := volume)
      (hE_meas z).aemeasurable hG₀_meas.aemeasurable hq
    rwa [hE_int z] at h
  have hstep2 : ∫⁻ z, I ^ (q - 1) * ∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * G₀ ζ ^ q =
      I ^ (q - 1) * ∫⁻ ζ, ∫⁻ z, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * G₀ ζ ^ q := by
    rw [lintegral_const_mul _ (hf := hm_prod.lintegral_prod_right'),
      lintegral_lintegral_swap hm_prod.aemeasurable]
  have hstep3 : ∫⁻ ζ, ∫⁻ z, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * G₀ ζ ^ q =
      I * ∫⁻ ζ, G₀ ζ ^ q := by
    have hin : ∀ ζ : ℂ, ∫⁻ z, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * G₀ ζ ^ q =
        I * G₀ ζ ^ q := fun ζ ↦ by
      have hm' : Measurable fun z : ℂ ↦ ENNReal.ofReal (Real.exp (-ε * dist z ζ)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (continuous_const.mul (continuous_id.dist continuous_const)).rexp.measurable
      rw [lintegral_mul_const _ hm']
      congr 1
      simpa only [dist_comm] using hE_int ζ
    simp_rw [hin]; exact lintegral_const_mul _ (hf := hG₀_meas.pow_const q)
  refine hstep1.trans_eq (hstep2.trans ?_)
  rw [hstep3, ← mul_assoc]; congr 1
  nth_rw 2 [← ENNReal.rpow_one I]
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one, sub_add_cancel]

lemma bergmanProj_fockNorm_le {φ : ℂ → ℝ} (hφc : Continuous φ)
    {K : ℂ → ℂ → ℂ} {C_B ε : ℝ} (hC_B : 0 < C_B) (hε : 0 < ε)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hPf_diff : Differentiable ℂ (bergmanProj φ K f)) :
    fockNorm φ p (bergmanProj φ K f) ≤
      ((C_B * (2 * Real.pi / ε ^ 2)).toNNReal : ℝ≥0∞) *
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  set C_proj : ℝ := C_B * (2 * Real.pi / ε ^ 2)
  rw [show ((C_proj.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal C_proj by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C_proj (by positivity)]]
  have hexp_cont : Continuous (fun ζ ↦ (Real.exp (-φ ζ) : ℂ)) :=
    Complex.continuous_ofReal.comp hφc.neg.rexp
  have hg_meas : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) volume :=
    hf.mul hexp_cont.aestronglyMeasurable
  have hE_meas : ∀ z : ℂ, Measurable (fun ζ : ℂ ↦ ENNReal.ofReal (Real.exp (-ε * dist z ζ))) :=
    fun _ ↦ ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_const.dist continuous_id)).rexp.measurable
  have hE_int : ∀ z : ℂ, ∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) =
      ENNReal.ofReal (2 * Real.pi / ε ^ 2) := fun z ↦ by
    simpa only [dist_comm] using lintegral_exp_neg_mul_dist z hε
  by_cases hp_inf : p = ∞
  · subst hp_inf; simp only [fockNorm, ↓reduceIte]
    rw [eLpNorm_exponent_top hg_meas, eLpNormEssSup_eq_essSup_eNorm]
    refine iSup_le fun z ↦ ?_
    rw [show ENNReal.ofReal (‖bergmanProj φ K f z‖ * Real.exp (-φ z)) =
        ‖bergmanProj φ K f z * (Real.exp (-φ z) : ℂ)‖ₑ by
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]]
    have hM_le : ∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) *
        ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ≤
        ENNReal.ofReal (2 * Real.pi / ε ^ 2) *
          essSup (fun w ↦ ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ) volume := by
      rw [← hE_int z, ← lintegral_mul_const _ (hf := hE_meas z)]
      exact lintegral_mono_ae
        (Filter.Eventually.mono (ae_le_essSup (f := fun w ↦ ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ))
          fun ζ hζ ↦ mul_le_mul_of_nonneg_left hζ zero_le)
    calc ‖bergmanProj φ K f z * (Real.exp (-φ z) : ℂ)‖ₑ
        ≤ ENNReal.ofReal C_B * (ENNReal.ofReal (2 * Real.pi / ε ^ 2) *
            essSup (fun w ↦ ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ) volume) :=
          (bergmanProj_pointwise_eNorm_le hC_B hK_bd f z).trans
            (mul_le_mul_of_nonneg_left hM_le zero_le)
      _ = ENNReal.ofReal C_proj * essSup (fun w ↦ ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ) volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_B.le]
  · simp only [fockNorm, hp_inf, ↓reduceIte]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    set q : ℝ := p.toReal
    have hq : 1 ≤ q := ENNReal.toReal_mono hp_inf hp
    have hq0 : 0 < q := by linarith
    have hPf_meas : AEStronglyMeasurable
        (fun z ↦ bergmanProj φ K f z * (Real.exp (-φ z) : ℂ)) volume :=
      (hPf_diff.continuous.mul hexp_cont).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hPf_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hg_meas]
    set G₀ : ℂ → ℝ≥0∞ := hg_meas.eNorm.mk (fun ζ ↦ ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ)
    have hG₀_meas : Measurable G₀ := hg_meas.eNorm.measurable_mk
    have hG₀_ae : (fun ζ ↦ ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ) =ᵐ[volume] G₀ :=
      hg_meas.eNorm.ae_eq_mk
    have hG_pow : ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q = ∫⁻ ζ, G₀ ζ ^ q :=
      lintegral_congr_ae (hG₀_ae.mono fun ζ hζ ↦ congrArg (· ^ q) hζ)
    have hpow : ∫⁻ z, ‖bergmanProj φ K f z * (Real.exp (-φ z) : ℂ)‖ₑ ^ q ≤
        ENNReal.ofReal C_proj ^ q * ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q := by
      calc ∫⁻ z, ‖bergmanProj φ K f z * (Real.exp (-φ z) : ℂ)‖ₑ ^ q
          ≤ ∫⁻ z, (ENNReal.ofReal C_B *
              ∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * G₀ ζ) ^ q := by
            refine lintegral_mono fun z ↦ ENNReal.rpow_le_rpow
              ((bergmanProj_pointwise_eNorm_le hC_B hK_bd f z).trans_eq ?_) hq0.le
            congr 1; exact lintegral_congr_ae (hG₀_ae.mono fun ζ hζ ↦
              congrArg (fun x ↦ ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * x) hζ)
        _ = ENNReal.ofReal C_B ^ q *
              ∫⁻ z, (∫⁻ ζ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) * G₀ ζ) ^ q := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
            exact lintegral_const_mul' _ _
              (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne
        _ ≤ ENNReal.ofReal C_B ^ q * (ENNReal.ofReal (2 * Real.pi / ε ^ 2) ^ q *
              ∫⁻ ζ, G₀ ζ ^ q) := by gcongr; exact lintegral_exp_conv_le hε hq hG₀_meas
        _ = ENNReal.ofReal C_proj ^ q * ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q := by
            rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
              ← ENNReal.ofReal_mul hC_B.le, hG_pow]
    have hr := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hq0.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hr

lemma memFock_top_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℂ → ℂ} (hf : MemFock φ p f) : MemFock φ ∞ f := by
  obtain ⟨C, _, hpt⟩ := lemma1_pointwise M (hφ.hm.trans_le hφ.hmM)
  refine ⟨hf.1, ?_⟩; simp only [fockNorm, ↓reduceIte]
  exact (iSup_le fun z ↦ hpt φ μ m hφ p hp f hf z).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)

lemma memFock_infty_pointwise_le {φ : ℂ → ℝ} {f : ℂ → ℂ} (hf : MemFock φ ∞ f) (w : ℂ) :
    ‖f w‖ * Real.exp (-φ w) ≤ (fockNorm φ ∞ f).toReal := by
  have h1 := le_iSup (fun u ↦ ENNReal.ofReal (‖f u‖ * Real.exp (-φ u))) w
  change ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ≤ fockNorm φ ∞ f at h1
  rw [← ENNReal.ofReal_toReal hf.2.ne] at h1
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1

/-- The half-open unit square `[k₁, k₁+1) × [k₂, k₂+1)` in `ℂ` indexed by `k ∈ ℤ²`. -/
def projSq (k : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (k.1 : ℝ) ≤ z.re ∧ z.re < k.1 + 1 ∧ (k.2 : ℝ) ≤ z.im ∧ z.im < k.2 + 1}

/-- The center of the unit square `projSq k`. -/
def projSqC (k : ℤ × ℤ) : ℂ := ⟨(k.1 : ℝ) + 1 / 2, (k.2 : ℝ) + 1 / 2⟩

lemma projSq_sub_ball (k : ℤ × ℤ) : projSq k ⊆ ball (projSqC k) 1 := by
  intro z hz
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.norm_def,
    Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
  have hre : |(z - projSqC k).re| ≤ 1 / 2 := by
    simpa [projSqC] using abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  have him : |(z - projSqC k).im| ≤ 1 / 2 := by
    simpa [projSqC] using abs_le.mpr ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  have h1 : (z - projSqC k).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have h2 : (z - projSqC k).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  nlinarith

lemma measurableSet_projSq (k : ℤ × ℤ) : MeasurableSet (projSq k) := by
  rw [show projSq k =
      (Complex.re ⁻¹' Ico (k.1 : ℝ) (k.1 + 1)) ∩ (Complex.im ⁻¹' Ico (k.2 : ℝ) (k.2 + 1)) by
    ext z; simp [projSq, mem_Ico, and_assoc]]
  exact (measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ico.preimage Complex.continuous_im.measurable)

lemma pairwise_disjoint_projSq : Pairwise fun k₁ k₂ ↦ Disjoint (projSq k₁) (projSq k₂) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂; apply hne
  exact Prod.ext
    ((Int.floor_eq_iff.mpr ⟨hz₁.1, hz₁.2.1⟩).symm.trans (Int.floor_eq_iff.mpr ⟨hz₂.1, hz₂.2.1⟩))
    ((Int.floor_eq_iff.mpr ⟨hz₁.2.2.1, hz₁.2.2.2⟩).symm.trans
      (Int.floor_eq_iff.mpr ⟨hz₂.2.2.1, hz₂.2.2.2⟩))

lemma dbar_bump_rescaled (χ₀ : ContDiffBump (0 : ℂ)) {R : ℝ} (w : ℂ) :
    dbar (fun u ↦ (χ₀ (u / (R : ℂ)) : ℂ)) w =
      (R⁻¹ : ℂ) * dbar (fun v ↦ (χ₀ v : ℂ)) (w / (R : ℂ)) := by
  let g : ℂ → ℂ := fun v ↦ (χ₀ v : ℂ)
  let L : ℂ →L[ℝ] ℂ := (R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hL : ∀ u : ℂ, u / (R : ℂ) = L u := fun u ↦ by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul,
      div_eq_mul_inv, Complex.ofReal_inv, mul_comm]
  have hg : DifferentiableAt ℝ g (L w) :=
    (Complex.ofRealCLM.contDiff.comp χ₀.contDiff).differentiable (n := 1) one_ne_zero (L w)
  have hfd : fderiv ℝ (fun u ↦ (χ₀ (u / (R : ℂ)) : ℂ)) w = (fderiv ℝ g (L w)).comp L :=
    ((hg.hasFDerivAt.comp w L.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [g, hL])).fderiv
  have h1 : fderiv ℝ (fun u ↦ (χ₀ (u / (R : ℂ)) : ℂ)) w 1 = (R⁻¹ : ℂ) * fderiv ℝ g (L w) 1 := by
    rw [hfd, ContinuousLinearMap.comp_apply, show L 1 = (R⁻¹ : ℝ) • (1 : ℂ) from rfl,
      map_smul, Complex.real_smul, Complex.ofReal_inv]
  have hI : fderiv ℝ (fun u ↦ (χ₀ (u / (R : ℂ)) : ℂ)) w I = (R⁻¹ : ℂ) * fderiv ℝ g (L w) I := by
    rw [hfd, ContinuousLinearMap.comp_apply, show L I = (R⁻¹ : ℝ) • I from rfl,
      map_smul, Complex.real_smul, Complex.ofReal_inv]
  rw [dbar, dbar, h1, hI, ← hL w]
  change (1 / 2 : ℂ) * ((R⁻¹ : ℂ) * fderiv ℝ g (w / R) 1 +
    I * ((R⁻¹ : ℂ) * fderiv ℝ g (w / R) I)) = _
  ring

lemma isWeakDbarSol_finset_sum {s : Finset (ℤ × ℤ)} (u g : ℤ × ℤ → ℂ → ℂ)
    (h : ∀ k ∈ s, IsWeakDbarSol univ (u k) (g k)) :
    IsWeakDbarSol univ (∑ k ∈ s, u k) (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact isWeakDbarSol_zero_of_differentiable (differentiable_const 0)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact isWeakDbarSol_add (h k (Finset.mem_insert_self k s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma proj_cutoff_unit_square_cover (g : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ w, g w ≠ 0 → R ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * R) :
    ∃ I_n : Finset (ℤ × ℤ),
      (I_n.card : ℝ) ≤ (4 * R + 5) ^ 2 ∧
      (∀ k ∈ I_n, ∀ z₀ : ℂ, R - 1 - ‖z₀‖ ≤ dist z₀ (projSqC k)) ∧
      (∀ w : ℂ, g w = ∑ k ∈ I_n, (projSq k).indicator g w) := by
  classical
  let N_n : ℤ := ⌈2 * R⌉ + 1
  let S_n : Finset (ℤ × ℤ) := Finset.Icc (-N_n) N_n ×ˢ Finset.Icc (-N_n) N_n
  let I_n : Finset (ℤ × ℤ) := S_n.filter fun k ↦ ∃ w ∈ projSq k, R ≤ ‖w‖
  refine ⟨I_n, ?_, ?_, ?_⟩
  · have hceil0 : (0 : ℤ) ≤ ⌈2 * R⌉ := Int.ceil_nonneg (by positivity)
    have hcard_Icc : ((Finset.Icc (-N_n) N_n).card : ℝ) ≤ 4 * R + 5 := by
      rw [Int.card_Icc, sub_neg_eq_add]
      have hceil : (⌈2 * R⌉ : ℝ) < 2 * R + 1 := Int.ceil_lt_add_one (2 * R)
      have hnonneg : 0 ≤ N_n + 1 + N_n := by omega
      have hcast : (((N_n + 1 + N_n).toNat : ℕ) : ℝ) = ((N_n + 1 + N_n : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [hcast]; push_cast [N_n]; linarith
    have hScard : (S_n.card : ℝ) ≤ (4 * R + 5) ^ 2 := by
      rw [Finset.card_product, Nat.cast_mul, ← sq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_Icc 2
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hScard
  · intro k hk z₀
    obtain ⟨w₀, hw₀_sq, hw₀_R⟩ := (Finset.mem_filter.mp hk).2
    have hw₀_ball : dist w₀ (projSqC k) < 1 := mem_ball.mp (projSq_sub_ball k hw₀_sq)
    have htri1 := dist_triangle w₀ (projSqC k) 0
    have htri2 := dist_triangle (projSqC k) z₀ 0
    simp only [dist_zero_right] at htri1 htri2
    rw [dist_comm (projSqC k) z₀] at htri2
    linarith
  · intro w
    by_cases hgw : g w = 0
    · rw [hgw]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Set.indicator_apply]; split_ifs <;> simp [hgw]
    · obtain ⟨hwR, hw2R⟩ := hsupp w hgw
      let k₀ : ℤ × ℤ := (⌊w.re⌋, ⌊w.im⌋)
      have hwk₀ : w ∈ projSq k₀ :=
        ⟨Int.floor_le w.re, Int.lt_floor_add_one w.re, Int.floor_le w.im, Int.lt_floor_add_one w.im⟩
      have hk₀_mem : k₀ ∈ I_n := by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have hre_bd : |w.re| ≤ 2 * R := (Complex.abs_re_le_norm w).trans hw2R
        have him_bd : |w.im| ≤ 2 * R := (Complex.abs_im_le_norm w).trans hw2R
        have hceil_ge : 2 * R ≤ (⌈2 * R⌉ : ℝ) := Int.le_ceil _
        have hk1_ub : (k₀.1 : ℝ) ≤ (N_n : ℝ) := by
          have := Int.floor_le w.re; have := (abs_le.mp hre_bd).2; push_cast [k₀, N_n]; linarith
        have hk1_lb : (-N_n : ℝ) ≤ (k₀.1 : ℝ) := by
          have := Int.lt_floor_add_one w.re; have := (abs_le.mp hre_bd).1
          push_cast [k₀, N_n]; linarith
        have hk2_ub : (k₀.2 : ℝ) ≤ (N_n : ℝ) := by
          have := Int.floor_le w.im; have := (abs_le.mp him_bd).2; push_cast [k₀, N_n]; linarith
        have hk2_lb : (-N_n : ℝ) ≤ (k₀.2 : ℝ) := by
          have := Int.lt_floor_add_one w.im; have := (abs_le.mp him_bd).1
          push_cast [k₀, N_n]; linarith
        exact ⟨⟨⟨by exact_mod_cast hk1_lb, by exact_mod_cast hk1_ub⟩,
          ⟨by exact_mod_cast hk2_lb, by exact_mod_cast hk2_ub⟩⟩, ⟨w, hwk₀, hwR⟩⟩
      symm
      exact (Finset.sum_eq_single k₀ (fun k _ hkne ↦ indicator_of_notMem
        (Set.disjoint_left.mp (pairwise_disjoint_projSq hkne.symm) hwk₀) g)
        (fun h ↦ absurd hk₀_mem h)).trans (indicator_of_mem hwk₀ g)

/-- `L²(e^{-2φ})`-membership of the solution on a piece, from its exponential decay bound. -/
private lemma proj_piece_memLp {φ : ℂ → ℝ} {ε₀ ε₁ C_root R : ℝ} {k : ℤ × ℤ} {u : ℂ → ℂ}
    (hφc : Continuous φ) (hu_meas : AEStronglyMeasurable u volume) (hε₀ : 0 < ε₀)
    (hε₀ε₁ : ε₀ ≤ ε₁)
    (hu_dec : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k))) ≤
      ENNReal.ofReal ((C_root * (1 / R)) ^ 2)) :
    MemLp (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 volume := by
  rw [memLp_two_mul_exp_iff hφc hu_meas]
  refine (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt
    (hu_dec.trans_lt ENNReal.ofReal_lt_top)
  have hε1 : 0 ≤ ε₁ := hε₀.le.trans hε₀ε₁
  gcongr; linarith [mul_nonneg (by positivity : 0 ≤ 2 * ε₁)
    (dist_nonneg (x := w) (y := projSqC k))]

/-- Local `L²` bound on the unit ball around `z₀` for a solution `u` with exponential decay
away from the square `projSqC k`. -/
private lemma proj_piece_local_L2_bound {φ : ℂ → ℝ} {ε₀ ε₁ C_root R : ℝ} {z₀ : ℂ} {k : ℤ × ℤ}
    {u : ℂ → ℂ} (hφc : Continuous φ) (hu_meas : AEStronglyMeasurable u volume)
    (hε₀ : 0 < ε₀) (hε₀ε₁ : ε₀ ≤ ε₁) (hC_root : 0 ≤ C_root) (hR : 0 < R)
    (hdist : R - 1 - ‖z₀‖ ≤ dist z₀ (projSqC k))
    (hu_dec : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k))) ≤
      ENNReal.ofReal ((C_root * (1 / R)) ^ 2)) :
    eLpNorm (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 (volume.restrict (ball z₀ 1)) ≤
      ENNReal.ofReal (Real.exp (ε₀ * (2 + ‖z₀‖ - R)) * (C_root * (1 / R))) := by
  have hu_w_meas : AEStronglyMeasurable (fun w ↦ u w * (Real.exp (-φ w) : ℂ))
      (volume.restrict (ball z₀ 1)) :=
    (hu_meas.mul (Complex.continuous_ofReal.comp hφc.neg.rexp).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have hexp2 : Real.exp (2 * ε₀ * (2 + ‖z₀‖ - R)) * (C_root * (1 / R)) ^ 2 =
      (Real.exp (ε₀ * (2 + ‖z₀‖ - R)) * (C_root * (1 / R))) ^ 2 := by
    calc Real.exp (2 * ε₀ * (2 + ‖z₀‖ - R)) * (C_root * (1 / R)) ^ 2
        = Real.exp (ε₀ * (2 + ‖z₀‖ - R)) ^ 2 * (C_root * (1 / R)) ^ 2 := by
          rw [← Real.exp_natCast_mul]; congr 2; ring
      _ = _ := (mul_pow _ _ 2).symm
  have hsq_le : ∫⁻ w in ball z₀ 1, ‖u w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((Real.exp (ε₀ * (2 + ‖z₀‖ - R)) * (C_root * (1 / R))) ^ 2) := by
    calc ∫⁻ w in ball z₀ 1, ‖u w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ)
        = ∫⁻ w in ball z₀ 1, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w)) :=
          setLIntegral_congr_fun measurableSet_ball fun w _ ↦ eNorm_mul_exp_sq w
      _ ≤ ∫⁻ w in ball z₀ 1, ENNReal.ofReal (Real.exp (2 * ε₀ * (2 + ‖z₀‖ - R))) *
            ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k))) := by
          refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun w hw ↦ ?_)
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; refine ENNReal.ofReal_le_ofReal ?_
          have hdw : dist w z₀ < 1 := hw
          have htri := dist_triangle z₀ w (projSqC k); rw [dist_comm z₀ w] at htri
          have _hdw_k : R - 2 - ‖z₀‖ ≤ dist w (projSqC k) := by linarith
          have hexp : Real.exp (-2 * φ w) ≤ Real.exp (2 * ε₀ * (2 + ‖z₀‖ - R)) *
              Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k)) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            nlinarith [hε₀.le, (dist_nonneg : 0 ≤ dist w (projSqC k))]
          exact (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)).trans_eq (by ring)
      _ = ENNReal.ofReal (Real.exp (2 * ε₀ * (2 + ‖z₀‖ - R))) * ∫⁻ w in ball z₀ 1,
            ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (2 * ε₀ * (2 + ‖z₀‖ - R))) *
            ENNReal.ofReal ((C_root * (1 / R)) ^ 2) := by
          gcongr; exact (setLIntegral_le_lintegral _ _).trans hu_dec
      _ = ENNReal.ofReal ((Real.exp (ε₀ * (2 + ‖z₀‖ - R)) * (C_root * (1 / R))) ^ 2) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp2]
  have hL2_le : eLpNorm (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2
      (volume.restrict (ball z₀ 1)) ≤
      ENNReal.ofReal (Real.exp (ε₀ * (2 + ‖z₀‖ - R)) * (C_root * (1 / R))) := by
    have h1 : eLpNorm (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2
        (volume.restrict (ball z₀ 1)) ^ 2 ≤
        ENNReal.ofReal ((Real.exp (ε₀ * (2 + ‖z₀‖ - R)) * (C_root * (1 / R))) ^ 2) := by
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hu_w_meas,
        ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
      mul_one_div_cancel (by norm_num), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)] at h2
  exact hL2_le

/-- Pointwise bound for the Bergman integrand `u K(z₀, ·) e^{-2φ}`. -/
private lemma proj_piece_kernel_pointwise_bound {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ}
    {C_B ε ε₀ R : ℝ} (hC_B : 0 < C_B) (hε₀ : 0 < ε₀) (hε₀ε : ε₀ ≤ ε)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    {z₀ : ℂ} {k : ℤ × ℤ} (hdist : R - 1 - ‖z₀‖ ≤ dist z₀ (projSqC k)) {u : ℂ → ℂ} (w : ℂ) :
    ‖u w * K z₀ w * (Real.exp (-2 * φ w) : ℂ)‖ₑ ≤
      ENNReal.ofReal (C_B * Real.exp (φ z₀) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) *
        (ENNReal.ofReal (‖u w‖ * Real.exp (-φ w + ε₀ * dist w (projSqC k))) *
          ENNReal.ofReal (Real.exp (-(ε₀ / 2) * dist z₀ w))) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have htri : R - 2 - ‖z₀‖ ≤ dist z₀ w + dist w (projSqC k) := by
    linarith [dist_triangle z₀ w (projSqC k)]
  have hexp1 : Real.exp (φ z₀ + φ w - ε * dist z₀ w) * Real.exp (-2 * φ w) ≤
      Real.exp (φ z₀) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖)) *
        Real.exp (-φ w + ε₀ * dist w (projSqC k)) * Real.exp (-(ε₀ / 2) * dist z₀ w) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hd1 : 0 ≤ dist z₀ w := dist_nonneg; have hd2 : 0 ≤ dist w (projSqC k) := dist_nonneg
    nlinarith [hε₀.le]
  calc ‖u w‖ * ‖K z₀ w‖ * Real.exp (-2 * φ w)
      ≤ ‖u w‖ * (C_B * Real.exp (φ z₀ + φ w - ε * dist z₀ w)) * Real.exp (-2 * φ w) := by
        gcongr; exact hK_bd z₀ w
    _ = C_B * ‖u w‖ * (Real.exp (φ z₀ + φ w - ε * dist z₀ w) * Real.exp (-2 * φ w)) := by ring
    _ ≤ C_B * ‖u w‖ * (Real.exp (φ z₀) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖)) *
          Real.exp (-φ w + ε₀ * dist w (projSqC k)) * Real.exp (-(ε₀ / 2) * dist z₀ w)) := by
        gcongr
    _ = _ := by ring

/-- The `L²` norm of the decaying factor `‖u‖ e^{-φ + ε₀ d(·, c)}`. -/
private lemma lintegral_sq_decay_factor_le {φ : ℂ → ℝ} {ε₀ ε₁ C_root R : ℝ} {k : ℤ × ℤ}
    {u : ℂ → ℂ} (hε₀ε₁ : ε₀ ≤ ε₁) (hC_root : 0 ≤ C_root) (hR : 0 < R)
    (hu_dec : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k))) ≤
      ENNReal.ofReal ((C_root * (1 / R)) ^ 2)) :
    (∫⁻ w, ENNReal.ofReal (‖u w‖ * Real.exp (-φ w + ε₀ * dist w (projSqC k))) ^ (2 : ℝ)) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (C_root * (1 / R)) := by
  have hle : ∫⁻ w, ENNReal.ofReal (‖u w‖ * Real.exp (-φ w + ε₀ * dist w (projSqC k))) ^
      (2 : ℝ) ≤ ENNReal.ofReal ((C_root * (1 / R)) ^ 2) := by
    refine (lintegral_mono fun w ↦ ?_).trans hu_dec
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    have hd : 0 ≤ dist w (projSqC k) := dist_nonneg
    gcongr; nlinarith [hε₀ε₁]
  have hr := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)] at hr

/-- The `L²` norm of the kernel decay factor `e^{-(ε₀/2) d(z₀, ·)}`. -/
private lemma lintegral_sq_kernel_decay {ε₀ : ℝ} (hε₀ : 0 < ε₀) (z₀ : ℂ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (-(ε₀ / 2) * dist z₀ w)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / ε₀ ^ 2)) := by
  have heq : ∫⁻ w, ENNReal.ofReal (Real.exp (-(ε₀ / 2) * dist z₀ w)) ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi / ε₀ ^ 2) := by
    calc ∫⁻ w, ENNReal.ofReal (Real.exp (-(ε₀ / 2) * dist z₀ w)) ^ (2 : ℝ)
        = ∫⁻ w, ENNReal.ofReal (Real.exp (-ε₀ * dist w z₀)) := by
          refine lintegral_congr fun w ↦ ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), Real.rpow_two,
            sq, ← Real.exp_add, dist_comm w z₀]; congr 2; ring
      _ = ENNReal.ofReal (2 * Real.pi / ε₀ ^ 2) := lintegral_exp_neg_mul_dist z₀ hε₀
  rw [heq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]

lemma proj_piece_loc_and_bergman_bd {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ}
    {C_B ε C_pt ε₁ ε₀ C_root R : ℝ}
    (hC_B : 0 < C_B) (hC_pt : 0 < C_pt) (hε₀ : 0 < ε₀) (hε₀ε : ε₀ ≤ ε) (hε₀ε₁ : ε₀ ≤ ε₁)
    (hC_root : 0 ≤ C_root) (hR : 0 < R)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    (hpt : ∀ (φ' : ℂ → ℝ) (μ' : Measure ℂ) (m' : ℝ), IsBoundedLapWeight φ' μ' m' M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 1) →
        ENNReal.ofReal (‖f a‖ * Real.exp (-φ' a)) ≤
          ENNReal.ofReal C_pt * eLpNorm (fun w ↦ f w * (Real.exp (-φ' w) : ℂ)) p
            (volume.restrict (ball a 1)))
    {z₀ : ℂ} {k : ℤ × ℤ} (hdist : R - 1 - ‖z₀‖ ≤ dist z₀ (projSqC k)) (hR_far : ‖z₀‖ + 4 < R)
    {g u : ℂ → ℂ} (hu_sol : IsWeakDbarSol univ u ((projSq k).indicator g))
    (hu_dec : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k))) ≤
      ENNReal.ofReal ((C_root * (1 / R)) ^ 2)) :
    MemLp (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 volume ∧
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball z₀ 1) ∧
      H =ᵐ[volume.restrict (ball z₀ 1)] u ∧
      ‖H z₀‖ ≤ Real.exp (φ z₀) * (C_pt * Real.exp ε₀ * C_root * (1 / R) *
        Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) ∧
      ‖bergmanProj φ K u z₀‖ ≤ Real.exp (φ z₀) *
        (C_B * Real.sqrt (2 * Real.pi / ε₀ ^ 2) * C_root * (1 / R) *
          Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) := by
  have hφc := hφ.subharmonic.continuous
  have hu_meas : AEStronglyMeasurable u volume := by
    have := hu_sol.1.aestronglyMeasurable; rwa [Measure.restrict_univ] at this
  have hu_lp := proj_piece_memLp hφc hu_meas hε₀ hε₀ε₁ hu_dec
  refine ⟨hu_lp, ?_⟩
  have hdisj : Disjoint (ball z₀ 1) (ball (projSqC k) 1) := by
    rw [Set.disjoint_left]; intro w hw1 hw2
    have htri := dist_triangle z₀ w (projSqC k); rw [dist_comm z₀ w] at htri
    linarith [mem_ball.mp hw1, mem_ball.mp hw2]
  have hu_ball : BOC.IsWeakDbarSol (ball z₀ 1) u 0 :=
    (((isWeakDbarSol_iff_boc _ _ _).mp hu_sol).mono (subset_univ _)).congr isOpen_ball fun w hw ↦
      indicator_of_notMem (fun hm' ↦ (Set.disjoint_left.mp hdisj hw) (projSq_sub_ball k hm')) g
  obtain ⟨H, hH_diff, hH_ae⟩ := hu_ball.exists_holomorphic isOpen_ball
  have hH_ae' : H =ᵐ[volume.restrict (ball z₀ 1)] u := hH_ae.mono fun _ hw ↦ hw.symm
  refine ⟨H, hH_diff, hH_ae', ?_, ?_⟩
  · have hpt_z := hpt φ μ m hφ 2 one_le_two (by norm_num) z₀ H hH_diff
    rw [eLpNorm_congr_ae (hH_ae'.mono fun w (hw : H w = u w) ↦
      congrArg (· * (Real.exp (-φ w) : ℂ)) hw)] at hpt_z
    have hL2_le := proj_piece_local_L2_bound hφc hu_meas hε₀ hε₀ε₁ hC_root hR hdist hu_dec
    have hpt' := hpt_z.trans (mul_le_mul_of_nonneg_left hL2_le zero_le)
    rw [← ENNReal.ofReal_mul hC_pt.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hpt'
    have hexp_half : Real.exp (ε₀ * (2 + ‖z₀‖ - R)) ≤
        Real.exp ε₀ * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ R - 2 - ‖z₀‖ := by linarith
      nlinarith [hε₀.le]
    calc ‖H z₀‖ = (‖H z₀‖ * Real.exp (-φ z₀)) * Real.exp (φ z₀) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (φ z₀) * (C_pt * (Real.exp (ε₀ * (2 + ‖z₀‖ - R)) * (C_root * (1 / R)))) := by
          rw [mul_comm _ (Real.exp (φ z₀))]; gcongr
      _ ≤ Real.exp (φ z₀) * (C_pt * ((Real.exp ε₀ * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) *
            (C_root * (1 / R)))) := by gcongr
      _ = _ := by ring
  · let A : ℂ → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (‖u w‖ * Real.exp (-φ w + ε₀ * dist w (projSqC k)))
    let B : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-(ε₀ / 2) * dist z₀ w))
    have hA_meas : AEMeasurable A volume :=
      (hu_meas.norm.mul (Continuous.aestronglyMeasurable
        (hφc.neg.add (continuous_const.mul
          (continuous_id.dist continuous_const))).rexp)).aemeasurable.ennreal_ofReal
    have hB_meas : AEMeasurable B volume :=
      (ENNReal.continuous_ofReal.measurable.comp
        (continuous_const.mul (continuous_const.dist continuous_id)).rexp.measurable).aemeasurable
    have hpt_int : ∀ w : ℂ, ‖u w * K z₀ w * (Real.exp (-2 * φ w) : ℂ)‖ₑ ≤
        ENNReal.ofReal (C_B * Real.exp (φ z₀) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) *
          (A w * B w) := fun w ↦
      proj_piece_kernel_pointwise_bound hC_B hε₀ hε₀ε hK_bd hdist w
    have hA_sq : (∫⁻ w, A w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C_root * (1 / R)) :=
      lintegral_sq_decay_factor_le hε₀ε₁ hC_root hR hu_dec
    have hB_sq : (∫⁻ w, B w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi / ε₀ ^ 2)) :=
      lintegral_sq_kernel_decay hε₀ z₀
    have hcs : ∫⁻ w, A w * B w ≤
        (∫⁻ w, A w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ w, B w ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa only [Pi.mul_apply] using ENNReal.lintegral_mul_le_Lp_mul_Lq volume
        Real.HolderConjugate.two_two hA_meas hB_meas
    have he_le : ‖bergmanProj φ K u z₀‖ₑ ≤
        ENNReal.ofReal (Real.exp (φ z₀) * (C_B * Real.sqrt (2 * Real.pi / ε₀ ^ 2) * C_root *
          (1 / R) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖)))) := by
      calc ‖bergmanProj φ K u z₀‖ₑ
          ≤ ∫⁻ w, ‖u w * K z₀ w * (Real.exp (-2 * φ w) : ℂ)‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ w, ENNReal.ofReal (C_B * Real.exp (φ z₀) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) *
              (A w * B w) := lintegral_mono hpt_int
        _ = ENNReal.ofReal (C_B * Real.exp (φ z₀) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) *
              ∫⁻ w, A w * B w := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (C_B * Real.exp (φ z₀) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) *
              (ENNReal.ofReal (C_root * (1 / R)) *
                ENNReal.ofReal (Real.sqrt (2 * Real.pi / ε₀ ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul hA_sq hB_sq.le zero_le zero_le)) zero_le
        _ = ENNReal.ofReal (Real.exp (φ z₀) *
              (C_B * Real.sqrt (2 * Real.pi / ε₀ ^ 2) * C_root * (1 / R) *
                Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖)))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at he_le

lemma bergmanProj_cutoff_db_solve {φ ψ : ℂ → ℝ} {m M C_DB ε₁ Bχ B_f R : ℝ}
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_lap : ∀ z, m ≤ paperLap ψ z ∧ paperLap ψ z ≤ M)
    (hψ_sub : ∀ z, 0 ≤ ψ z - φ z ∧ ψ z - φ z ≤ M)
    (hC_DB : 0 < C_DB) (hBχ : 0 ≤ Bχ) (hBf : 0 ≤ B_f) (hR0 : 0 < R)
    (hdb : ∀ (φ' : ℂ → ℝ), ContDiff ℝ 2 φ' → (∀ z, m ≤ paperLap φ' z ∧ paperLap φ' z ≤ M) →
      ∀ (ζ₀ : ℂ) (g : ℂ → ℂ), AEStronglyMeasurable g volume → (∀ z ∉ ball ζ₀ 1, g z = 0) →
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ' z))) < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u g ∧
          (∀ f : ℂ → ℂ, MemFock φ' 2 f →
            ∫ z, u z * conj (f z) * (Real.exp (-2 * φ' z) : ℂ) = 0) ∧
          ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ' z + 2 * ε₁ * dist z ζ₀)) ≤
            ENNReal.ofReal C_DB * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ' z)))
    {g : ℂ → ℂ} (hg_cont : Continuous g) (hg_bd : ∀ w, ‖g w‖ * Real.exp (-φ w) ≤ (Bχ / R) * B_f)
    (k : ℤ × ℤ) :
    ∃ u : ℂ → ℂ, IsWeakDbarSol univ u ((projSq k).indicator g) ∧
      ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k))) ≤
        ENNReal.ofReal
          ((Real.sqrt (Real.exp (2 * M) * C_DB * Real.pi) * (Bχ * B_f) * (1 / R)) ^ 2) := by
  let g_k := (projSq k).indicator g
  have hgk_supp : ∀ w ∉ ball (projSqC k) 1, g_k w = 0 := fun w hw ↦
    indicator_of_notMem (fun hm' ↦ hw (projSq_sub_ball k hm')) g
  have hgk_L2_φ : ∫⁻ w, ENNReal.ofReal (‖g_k w‖ ^ 2 * Real.exp (-2 * φ w)) ≤
      ENNReal.ofReal (Real.pi * (Bχ * B_f / R) ^ 2) := by
    have hsupp_l : Function.support (fun w ↦ ENNReal.ofReal (‖g_k w‖ ^ 2 * Real.exp (-2 * φ w))) ⊆
        ball (projSqC k) 1 := fun w hw ↦ by by_contra hnw; simp [hgk_supp w hnw] at hw
    rw [← setLIntegral_eq_of_support_subset hsupp_l]
    calc ∫⁻ w in ball (projSqC k) 1, ENNReal.ofReal (‖g_k w‖ ^ 2 * Real.exp (-2 * φ w))
        ≤ ∫⁻ _ in ball (projSqC k) 1, ENNReal.ofReal ((Bχ * B_f / R) ^ 2) := by
          refine setLIntegral_mono' measurableSet_ball fun w _ ↦ ENNReal.ofReal_le_ofReal ?_
          have h1 : ‖g_k w‖ * Real.exp (-φ w) ≤ Bχ * B_f / R := by
            by_cases hw : w ∈ projSq k
            · simp only [g_k, indicator_of_mem hw]; exact (hg_bd w).trans_eq (by ring)
            · simp only [g_k, indicator_of_notMem hw, norm_zero, zero_mul]; positivity
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          rwa [mul_pow, show Real.exp (-φ w) ^ 2 = Real.exp (-2 * φ w) by
            rw [sq, ← Real.exp_add]; congr 1; ring] at h2
      _ = ENNReal.ofReal ((Bχ * B_f / R) ^ 2) * volume (ball (projSqC k) 1) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal (Real.pi * (Bχ * B_f / R) ^ 2) := by
          rw [BOC.volume_ball_complex (projSqC k) zero_le_one, one_pow, mul_one,
            ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  have hgk_L2_ψ : ∫⁻ w, ENNReal.ofReal (‖g_k w‖ ^ 2 * Real.exp (-2 * ψ w)) ≤
      ENNReal.ofReal (Real.pi * (Bχ * B_f / R) ^ 2) :=
    (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [(hψ_sub w).1])) (sq_nonneg _))).trans hgk_L2_φ
  obtain ⟨u, hu_sol, _, hu_dec⟩ :=
    hdb ψ (hψ_cd.of_le (by simp)) hψ_lap (projSqC k) g_k
      (hg_cont.aestronglyMeasurable.indicator (measurableSet_projSq k)) hgk_supp
      (hgk_L2_ψ.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨u, hu_sol, ?_⟩
  have hle_φ : ∫⁻ w, ENNReal.ofReal
        (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k))) ≤
      ENNReal.ofReal (Real.exp (2 * M)) *
        ∫⁻ w, ENNReal.ofReal
          (‖u w‖ ^ 2 * Real.exp (-2 * ψ w + 2 * ε₁ * dist w (projSqC k))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k)) ≤
        Real.exp (2 * M) * Real.exp (-2 * ψ w + 2 * ε₁ * dist w (projSqC k)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(hψ_sub w).2])
    exact (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)).trans_eq (by ring)
  refine hle_φ.trans ((mul_le_mul_of_nonneg_left (hu_dec.trans
    (mul_le_mul_of_nonneg_left hgk_L2_ψ zero_le)) zero_le).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hC_DB.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hsq_rt : Real.sqrt (Real.exp (2 * M) * C_DB * Real.pi) ^ 2 =
      Real.exp (2 * M) * C_DB * Real.pi := Real.sq_sqrt (by positivity)
  calc Real.exp (2 * M) * (C_DB * (Real.pi * (Bχ * B_f / R) ^ 2))
      = Real.sqrt (Real.exp (2 * M) * C_DB * Real.pi) ^ 2 * (Bχ * B_f) ^ 2 * (1 / R) ^ 2 := by
        rw [hsq_rt]; ring
    _ = (Real.sqrt (Real.exp (2 * M) * C_DB * Real.pi) * (Bχ * B_f) * (1 / R)) ^ 2 := by ring

lemma integrable_mul_bergmanKernel_of_memLp2 {φ : ℂ → ℝ} (hφc : Continuous φ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (z₀ : ℂ) {v : ℂ → ℂ}
    (hv : MemLp (fun w ↦ v w * (Real.exp (-φ w) : ℂ)) 2 volume) :
    Integrable (fun w ↦ v w * K z₀ w * (Real.exp (-2 * φ w) : ℂ)) := by
  have hKc : Continuous (fun ζ ↦ K z₀ ζ) := by
    rw [show (fun ζ ↦ K z₀ ζ) = fun ζ ↦ conj (K ζ z₀) from funext fun ζ ↦ hK.2.1 z₀ ζ]
    exact Complex.continuous_conj.comp (hK.1 z₀).1.continuous
  have hK_lp : MemLp (fun w ↦ K z₀ w * (Real.exp (-φ w) : ℂ)) 2 volume := by
    rw [memLp_two_mul_exp_iff hφc hKc.aestronglyMeasurable,
      ← eLpNorm_two_sq_eq_lintegral hφc hKc.aestronglyMeasurable]
    have heq : eLpNorm (fun w ↦ K z₀ w * (Real.exp (-φ w) : ℂ)) 2 volume =
        fockNorm φ 2 (fun w ↦ K w z₀) := by
      simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]
      refine eLpNorm_congr_norm_ae
        (hKc.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp hφc.neg.rexp).aestronglyMeasurable)
        (((hK.1 z₀).1.continuous.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp hφc.neg.rexp).aestronglyMeasurable)
        (ae_of_all _ fun w ↦ ?_)
      rw [hK.2.1 z₀ w, norm_mul, norm_mul, Complex.norm_conj]
    rw [heq]; exact ENNReal.pow_lt_top (by simpa [fockNorm] using (hK.1 z₀).2)
  refine (hv.integrable_mul hK_lp).congr (.of_forall fun w ↦ ?_)
  dsimp only [Pi.mul_apply]
  have hexp : (Real.exp (-φ w) : ℂ) * (Real.exp (-φ w) : ℂ) = (Real.exp (-2 * φ w) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  calc v w * (Real.exp (-φ w) : ℂ) * (K z₀ w * (Real.exp (-φ w) : ℂ))
      = v w * K z₀ w * ((Real.exp (-φ w) : ℂ) * (Real.exp (-φ w) : ℂ)) := by ring
    _ = v w * K z₀ w * (Real.exp (-2 * φ w) : ℂ) := by rw [hexp]

/-- A smooth bump function on `ℂ` equal to `1` on the closed unit ball and supported in the
ball of radius `2`. -/
def projBump : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

lemma bergmanProj_cutoff_tendsto {φ : ℂ → ℝ} (hφc : Continuous φ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C_B ε : ℝ} (hC_B : 0 < C_B) (hε : 0 < ε)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    {f : ℂ → ℂ} (hf : MemFock φ ∞ f) (z₀ : ℂ) :
    Tendsto (fun n : ℕ ↦
        bergmanProj φ K (fun w ↦ (projBump (w / (((n : ℝ) + 1 : ℝ) : ℂ)) : ℂ) * f w) z₀)
      atTop (𝓝 (bergmanProj φ K f z₀)) := by
  have hKc : Continuous (fun ζ ↦ K z₀ ζ) := by
    rw [show (fun ζ ↦ K z₀ ζ) = fun ζ ↦ conj (K ζ z₀) from funext fun ζ ↦ hK.2.1 z₀ ζ]
    exact Complex.continuous_conj.comp (hK.1 z₀).1.continuous
  let B_f : ℝ := (fockNorm φ ∞ f).toReal
  let bound : ℂ → ℝ := fun ζ ↦ (C_B * Real.exp (φ z₀) * B_f) * Real.exp (-ε * dist ζ z₀)
  refine tendsto_integral_of_dominated_convergence bound
    (fun n ↦ ((((Complex.continuous_ofReal.comp (projBump.continuous.comp
      (continuous_id.div_const _))).mul hf.1.continuous).mul hKc).mul
      (Complex.continuous_ofReal.comp (hφc.const_mul (-2)).rexp)).aestronglyMeasurable)
    (integrable_const_mul_exp_neg_dist _ z₀ hε) (fun n ↦ ae_of_all _ fun ζ ↦ ?_)
    (ae_of_all _ fun ζ ↦ ?_)
  · have hχ1 : ‖(projBump (ζ / (((n : ℝ) + 1 : ℝ) : ℂ)) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg projBump.nonneg]; exact projBump.le_one
    have hpt := norm_mul_bergmanKernel_exp_le hK_bd
      (fun w ↦ (projBump (w / (((n : ℝ) + 1 : ℝ) : ℂ)) : ℂ) * f w) z₀ ζ
    have hfζ := memFock_infty_pointwise_le hf ζ
    have hexp_le : ‖(projBump (ζ / (((n : ℝ) + 1 : ℝ) : ℂ)) : ℂ) * f ζ‖ * Real.exp (-φ ζ) ≤
        B_f := by
      rw [norm_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_right hχ1 (by positivity)).trans (by simpa [B_f] using hfζ)
    refine hpt.trans ?_
    dsimp only [bound]
    calc C_B * Real.exp (φ z₀) *
          (‖(projBump (ζ / (((n : ℝ) + 1 : ℝ) : ℂ)) : ℂ) * f ζ‖ * Real.exp (-φ ζ) *
            Real.exp (-ε * dist ζ z₀))
        ≤ C_B * Real.exp (φ z₀) * (B_f * Real.exp (-ε * dist ζ z₀)) := by gcongr
      _ = _ := by ring
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖ζ‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hRn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnormR : ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ = (n : ℝ) + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hRn.le]
    have hle1 : dist (ζ / (((n : ℝ) + 1 : ℝ) : ℂ)) 0 ≤ projBump.rIn := by
      change dist (ζ / (((n : ℝ) + 1 : ℝ) : ℂ)) 0 ≤ 1
      rw [dist_zero_right, norm_div, hnormR, div_le_one hRn]
      linarith [le_trans hN.le (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]
    have hχeq : (projBump (ζ / (((n : ℝ) + 1 : ℝ) : ℂ)) : ℂ) = 1 := by
      rw [projBump.one_of_mem_closedBall hle1]; rfl
    beta_reduce
    rw [hχeq, one_mul]

lemma projBump_cutoff_prop {R : ℝ} (hR0 : 0 < R) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    let χ : ℂ → ℂ := fun w ↦ (projBump (w / (R : ℂ)) : ℂ)
    ContDiff ℝ 2 χ ∧ ContDiff ℝ 2 (fun w ↦ χ w * f w) ∧
    (∀ w, dbar (fun u ↦ χ u * f u) w = f w * dbar χ w) ∧
    (∀ w, f w * dbar χ w ≠ 0 → R ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * R) := by
  intro χ
  have hχ_cd : ContDiff ℝ 2 χ := ((Complex.ofRealCLM.contDiff.comp projBump.contDiff).comp
    (contDiff_id.div_const (R : ℂ))).of_le (by norm_cast)
  have hχf_cd : ContDiff ℝ 2 (fun w ↦ χ w * f w) :=
    hχ_cd.mul ((hf.contDiff (n := 2)).restrict_scalars ℝ)
  refine ⟨hχ_cd, hχf_cd, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · rw [dbar_eq_boc_dbar, BOC.dbar_mul (hχ_cd.differentiable (by simp) w)
      ((hf w).restrictScalars ℝ), BOC.dbar_eq_zero_of_differentiableAt (hf w),
      mul_zero, add_zero, ← dbar_eq_boc_dbar]; ring
  · have hdne : dbar χ w ≠ 0 := fun h0 ↦ hw (by simp [h0])
    constructor
    · by_contra hlt; rw [not_le] at hlt
      have hev : χ =ᶠ[𝓝 w] fun _ ↦ (1 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with u hu
        have hu1 : dist (u / (R : ℂ)) 0 ≤ projBump.rIn := by
          change dist (u / (R : ℂ)) 0 ≤ 1
          rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          div_le_one hR0]
          exact (mem_ball_zero_iff.mp hu).le
        dsimp only [χ]; rw [projBump.one_of_mem_closedBall hu1]; rfl
      rw [dbar_eq_boc_dbar, BOC.dbar_congr hev] at hdne; simp [BOC.dbar] at hdne
    · by_contra hgt; rw [not_le] at hgt
      have hev : χ =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
        filter_upwards [(isClosed_closedBall (x := (0 : ℂ)) (ε := 2 * R)).isOpen_compl.mem_nhds
          (by simpa [mem_closedBall, dist_zero_right] using hgt)] with u hu
        have hu2 : projBump.rOut ≤ dist (u / (R : ℂ)) 0 := by
          change 2 ≤ dist (u / (R : ℂ)) 0
          rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          le_div_iff₀ hR0]
          exact (by simpa [mem_closedBall, dist_zero_right] using hu : 2 * R < ‖u‖).le
        dsimp only [χ]; rw [projBump.zero_of_le_dist hu2]; rfl
      rw [dbar_eq_boc_dbar, BOC.dbar_congr hev] at hdne; simp [BOC.dbar] at hdne

/-- Pointwise weighted bound for `f ∂̄χ_R` where `χ_R` is the rescaled cutoff bump. -/
private lemma cutoff_dbar_mul_bound {φ : ℂ → ℝ} {Bχ R : ℝ} (hBχ : 0 ≤ Bχ) (hR0 : 0 < R)
    (hB_χ_bd : ∀ v : ℂ, ‖dbar (fun u ↦ (projBump u : ℂ)) v‖ ≤ Bχ) {f : ℂ → ℂ}
    (hf : MemFock φ ∞ f) (w : ℂ) :
    ‖f w * dbar (fun w ↦ (projBump (w / (R : ℂ)) : ℂ)) w‖ * Real.exp (-φ w) ≤
      (Bχ / R) * (fockNorm φ ∞ f).toReal := by
  have hd_le : ‖dbar (fun w ↦ (projBump (w / (R : ℂ)) : ℂ)) w‖ ≤ Bχ / R := by
    rw [show dbar (fun w ↦ (projBump (w / (R : ℂ)) : ℂ)) w =
        (R⁻¹ : ℂ) * dbar (fun v ↦ (projBump v : ℂ)) (w / (R : ℂ)) from
      dbar_bump_rescaled projBump w, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hR0.le]
    exact (mul_le_mul_of_nonneg_left (hB_χ_bd _) (inv_nonneg.mpr hR0.le)).trans_eq
      (by rw [div_eq_inv_mul])
  calc ‖f w * dbar (fun w ↦ (projBump (w / (R : ℂ)) : ℂ)) w‖ * Real.exp (-φ w) =
        ‖dbar (fun w ↦ (projBump (w / (R : ℂ)) : ℂ)) w‖ * (‖f w‖ * Real.exp (-φ w)) := by
        simp only [norm_mul]; ring
    _ ≤ (Bχ / R) * (fockNorm φ ∞ f).toReal :=
        mul_le_mul hd_le (memFock_infty_pointwise_le hf w) (by positivity) (by positivity)

/-- The rescaled cutoff `χ_R f e^{-φ}` is in `L²` (compact support, continuous). -/
private lemma memLp_cutoff_mul_exp {φ : ℂ → ℝ} {R : ℝ} (hR0 : 0 < R) (hφc : Continuous φ)
    {f : ℂ → ℂ} (hf : Continuous f) :
    MemLp (fun w ↦ ((projBump (w / (R : ℂ)) : ℂ) * f w) * (Real.exp (-φ w) : ℂ)) 2 volume := by
  have hts : tsupport (fun w ↦ ((projBump (w / (R : ℂ)) : ℂ) * f w) * (Real.exp (-φ w) : ℂ)) ⊆
      closedBall (0 : ℂ) (2 * R) := closure_minimal (fun w hw ↦ by
    by_contra hnw; apply hw
    have h2 : projBump.rOut ≤ dist (w / (R : ℂ)) 0 := by
      change 2 ≤ dist (w / (R : ℂ)) 0
      rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        le_div_iff₀ hR0]
      exact (by rw [mem_closedBall, not_le, dist_zero_right] at hnw; exact hnw.le)
    simp [projBump.zero_of_le_dist h2]) isClosed_closedBall
  exact (((Complex.continuous_ofReal.comp (projBump.continuous.comp
    (continuous_id.div_const _))).mul hf).mul
    (Complex.continuous_ofReal.comp hφc.neg.rexp)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      ((subset_tsupport _).trans hts))

/-- The rescaled cutoff equals `1` at points of norm at most `R`. -/
private lemma projBump_div_eq_one {R : ℝ} (hR0 : 0 < R) {z₀ : ℂ} (hz : ‖z₀‖ ≤ R) :
    (projBump (z₀ / (R : ℂ)) : ℂ) = 1 := by
  have hle1 : dist (z₀ / (R : ℂ)) 0 ≤ projBump.rIn := by
    change dist (z₀ / (R : ℂ)) 0 ≤ 1
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le,
      div_le_one hR0]
    exact hz
  rw [projBump.one_of_mem_closedBall hle1]; rfl

/-- A finite sum of norms each bounded by `c` is bounded by `card * c`. -/
private lemma norm_sum_le_card_mul_of_forall {ι : Type*} (I : Finset ι) (a : ι → ℂ) {c : ℝ}
    (h : ∀ k ∈ I, ‖a k‖ ≤ c) : ‖∑ k ∈ I, a k‖ ≤ (I.card : ℝ) * c :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))

/-- Bergman projection of `q - ∑ u_k`, when `F = q - ∑ u_k` a.e. and all pieces are in `L²`. -/
private lemma bergmanProj_sub_finsetSum {ι : Type*} (I : Finset ι) (u_fn : ι → ℂ → ℂ)
    {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} (hφc : Continuous φ) (hK : IsBergmanKernel φ K) (z₀ : ℂ)
    {q F : ℂ → ℂ} (hq_lp : MemLp (fun w ↦ q w * (Real.exp (-φ w) : ℂ)) 2 volume)
    (hF_ae : F =ᵐ[volume] (fun w ↦ q w) - ∑ k ∈ I, u_fn k)
    (hu_lp : ∀ k ∈ I, MemLp (fun w ↦ u_fn k w * (Real.exp (-φ w) : ℂ)) 2 volume) :
    bergmanProj φ K F z₀ = bergmanProj φ K q z₀ - ∑ k ∈ I, bergmanProj φ K (u_fn k) z₀ := by
  have hint_uk : ∀ k ∈ I,
      Integrable (fun w ↦ u_fn k w * K z₀ w * (Real.exp (-2 * φ w) : ℂ)) := fun k hk ↦
    integrable_mul_bergmanKernel_of_memLp2 hφc hK z₀ (hu_lp k hk)
  have hint_u : Integrable (fun w ↦ (∑ k ∈ I, u_fn k) w * K z₀ w * (Real.exp (-2 * φ w) : ℂ)) := by
    rw [show (fun w ↦ (∑ k ∈ I, u_fn k) w * K z₀ w * (Real.exp (-2 * φ w) : ℂ)) =
        fun w ↦ ∑ k ∈ I, u_fn k w * K z₀ w * (Real.exp (-2 * φ w) : ℂ) by
      ext w; simp [Finset.sum_apply, Finset.sum_mul]]
    exact integrable_finsetSum I hint_uk
  rw [show bergmanProj φ K F z₀ =
      bergmanProj φ K (fun w ↦ q w - (∑ k ∈ I, u_fn k) w) z₀ from
    integral_congr_ae (hF_ae.mono fun w hw ↦ by simp only [Pi.sub_apply] at hw ⊢; rw [hw])]
  dsimp only [bergmanProj]
  rw [show (fun w ↦ (q w - (∑ k ∈ I, u_fn k) w) * K z₀ w * (Real.exp (-2 * φ w) : ℂ)) =
      (fun w ↦ q w * K z₀ w * (Real.exp (-2 * φ w) : ℂ) -
        (∑ k ∈ I, u_fn k) w * K z₀ w * (Real.exp (-2 * φ w) : ℂ)) by ext w; ring,
    integral_sub (integrable_mul_bergmanKernel_of_memLp2 hφc hK z₀ hq_lp) hint_u]
  congr 1
  rw [show (fun w ↦ (∑ k ∈ I, u_fn k) w * K z₀ w * (Real.exp (-2 * φ w) : ℂ)) =
      fun w ↦ ∑ k ∈ I, u_fn k w * K z₀ w * (Real.exp (-2 * φ w) : ℂ) by
    ext w; simp [Finset.sum_apply, Finset.sum_mul], integral_finsetSum I hint_uk]

/-- Value at the center of the entire function `F = q - ∑ u_k`, when the `u_k` agree with
holomorphic `H_k` on the unit ball around `z₀`. -/
private lemma eq_sub_sum_at_center {ι : Type*} (I : Finset ι) (u_fn H_fn : ι → ℂ → ℂ)
    {q F : ℂ → ℂ} {z₀ : ℂ} (hq_cont : Continuous q) (hF_diff : DifferentiableOn ℂ F univ)
    (hF_ae : F =ᵐ[volume] (fun w ↦ q w) - ∑ k ∈ I, u_fn k)
    (hH_diff : ∀ k ∈ I, DifferentiableOn ℂ (H_fn k) (ball z₀ 1))
    (hH_ae : ∀ k ∈ I, u_fn k =ᵐ[volume.restrict (ball z₀ 1)] H_fn k) :
    F z₀ = q z₀ - ∑ k ∈ I, H_fn k z₀ := by
  have hdiff_cont : ContinuousOn (fun w ↦ q w - ∑ k ∈ I, H_fn k w) (ball z₀ 1) :=
    hq_cont.continuousOn.sub (continuousOn_finsetSum I fun k hk ↦ (hH_diff k hk).continuousOn)
  have hsum_ae : (∑ k ∈ I, u_fn k) =ᵐ[volume.restrict (ball z₀ 1)] ∑ k ∈ I, H_fn k := by
    filter_upwards [(Filter.eventually_all_finset I).mpr hH_ae] with w hw
    simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun k hk ↦ hw k hk
  have hae_ball : F =ᵐ[volume.restrict (ball z₀ 1)] fun w ↦ q w - ∑ k ∈ I, H_fn k w := by
    filter_upwards [ae_restrict_of_ae hF_ae, hsum_ae] with w hw1 hw2
    simp only [Pi.sub_apply] at hw1
    rw [hw1, hw2, Finset.sum_apply]
  exact Measure.eqOn_open_of_ae_eq hae_ball isOpen_ball
    (hF_diff.continuousOn.mono (subset_univ _)) hdiff_cont (mem_ball_self one_pos)

/-- Abstract error estimate for the truncated Bergman projection: if `F = q - ∑ u_k` is entire,
each `u_k` is in `L²(e^{-2φ})` and agrees near `z₀` with a holomorphic `H_k`, then
`|P q(z₀) - q(z₀)| ≤ #I (c₁ + c₂)` when `|P u_k(z₀)| ≤ c₁` and `|H_k(z₀)| ≤ c₂`. -/
private lemma bergmanProj_sub_self_le_of_pieces {ι : Type*} (I : Finset ι)
    (u_fn : ι → ℂ → ℂ) {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} (hφc : Continuous φ)
    (hK : IsBergmanKernel φ K) {q F : ℂ → ℂ} {z₀ : ℂ} {c₁ c₂ : ℝ} (hq_cont : Continuous q)
    (hq_lp : MemLp (fun w ↦ q w * (Real.exp (-φ w) : ℂ)) 2 volume)
    (hF_diff : DifferentiableOn ℂ F univ) (hF_ae : F =ᵐ[volume] (fun w ↦ q w) - ∑ k ∈ I, u_fn k)
    (hu_lp : ∀ k ∈ I, MemLp (fun w ↦ u_fn k w * (Real.exp (-φ w) : ℂ)) 2 volume)
    (hH : ∀ k ∈ I, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball z₀ 1) ∧
      u_fn k =ᵐ[volume.restrict (ball z₀ 1)] H ∧ ‖H z₀‖ ≤ c₂)
    (hP_bd : ∀ k ∈ I, ‖bergmanProj φ K (u_fn k) z₀‖ ≤ c₁) :
    ‖bergmanProj φ K q z₀ - q z₀‖ ≤ (I.card : ℝ) * (c₁ + c₂) := by
  choose! H_fn hH_diff hH_ae hH_bd using hH
  have hF_lp : MemLp (fun w ↦ F w * (Real.exp (-φ w) : ℂ)) 2 volume := by
    have hu_sum_lp : MemLp (fun w ↦ (∑ k ∈ I, u_fn k) w * (Real.exp (-φ w) : ℂ)) 2 volume := by
      rw [show (fun w ↦ (∑ k ∈ I, u_fn k) w * (Real.exp (-φ w) : ℂ)) =
          ∑ k ∈ I, fun w ↦ u_fn k w * (Real.exp (-φ w) : ℂ) by
        ext w; simp [Finset.sum_apply, Finset.sum_mul]]
      exact memLp_finsetSum' I hu_lp
    exact (hq_lp.sub hu_sum_lp).ae_eq (hF_ae.mono fun w hw ↦ by
      dsimp only [Pi.sub_apply] at hw ⊢; rw [hw, sub_mul])
  have hF_rep : F z₀ = bergmanProj φ K F z₀ := (hK.2.2 F
    ⟨differentiableOn_univ.mp hF_diff, by
      simp only [fockNorm, ENNReal.ofNat_ne_top, ↓reduceIte]; exact hF_lp.eLpNorm_lt_top⟩
    z₀).trans (integral_congr_ae (ae_of_all _ fun w ↦ by ring))
  have hP := bergmanProj_sub_finsetSum I u_fn hφc hK z₀ hq_lp hF_ae hu_lp
  have hz := eq_sub_sum_at_center I u_fn H_fn hq_cont hF_diff hF_ae hH_diff hH_ae
  have hdiff : bergmanProj φ K q z₀ - q z₀ =
      (∑ k ∈ I, bergmanProj φ K (u_fn k) z₀) - ∑ k ∈ I, H_fn k z₀ := by
    linear_combination hz - hF_rep - hP
  rw [hdiff]
  calc ‖(∑ k ∈ I, bergmanProj φ K (u_fn k) z₀) - ∑ k ∈ I, H_fn k z₀‖
      ≤ ‖∑ k ∈ I, bergmanProj φ K (u_fn k) z₀‖ + ‖∑ k ∈ I, H_fn k z₀‖ := norm_sub_le _ _
    _ ≤ (I.card : ℝ) * c₁ + (I.card : ℝ) * c₂ :=
        add_le_add (norm_sum_le_card_mul_of_forall I _ hP_bd)
          (norm_sum_le_card_mul_of_forall I _ hH_bd)
    _ = _ := by ring

lemma bergmanProj_cutoff_step_le {φ ψ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_lap : ∀ z, m ≤ paperLap ψ z ∧ paperLap ψ z ≤ M)
    (hψ_sub : ∀ z, 0 ≤ ψ z - φ z ∧ ψ z - φ z ≤ M)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {C_B ε C_DB ε₁ C_pt Bχ C_root C_tot : ℝ}
    (hC_B : 0 < C_B) (hε : 0 < ε) (hC_DB : 0 < C_DB) (hε₁ : 0 < ε₁)
    (hC_pt : 0 < C_pt) (hBχ : 0 < Bχ)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    (hdb : ∀ (φ' : ℂ → ℝ), ContDiff ℝ 2 φ' → (∀ z, m ≤ paperLap φ' z ∧ paperLap φ' z ≤ M) →
      ∀ (ζ₀ : ℂ) (g : ℂ → ℂ), AEStronglyMeasurable g volume → (∀ z ∉ ball ζ₀ 1, g z = 0) →
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ' z))) < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u g ∧
          (∀ f : ℂ → ℂ, MemFock φ' 2 f →
            ∫ z, u z * conj (f z) * (Real.exp (-2 * φ' z) : ℂ) = 0) ∧
          ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ' z + 2 * ε₁ * dist z ζ₀)) ≤
            ENNReal.ofReal C_DB * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ' z)))
    (hpt : ∀ (φ' : ℂ → ℝ) (μ' : Measure ℂ) (m' : ℝ), IsBoundedLapWeight φ' μ' m' M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 1) →
        ENNReal.ofReal (‖f a‖ * Real.exp (-φ' a)) ≤
          ENNReal.ofReal C_pt * eLpNorm (fun w ↦ f w * (Real.exp (-φ' w) : ℂ)) p
            (volume.restrict (ball a 1)))
    (hB_χ_bd : ∀ v : ℂ, ‖dbar (fun u ↦ (projBump u : ℂ)) v‖ ≤ Bχ)
    {f : ℂ → ℂ} (hf : MemFock φ ∞ f) (z₀ : ℂ)
    (hCr : C_root = Real.sqrt (Real.exp (2 * M) * C_DB * Real.pi) * (Bχ * (fockNorm φ ∞ f).toReal))
    (hCt : C_tot = Real.exp (φ z₀) * (C_pt * Real.exp (min ε ε₁) * C_root +
      C_B * Real.sqrt (2 * Real.pi / (min ε ε₁) ^ 2) * C_root))
    {R : ℝ} (hRn : ‖z₀‖ + 4 < R) :
    ‖bergmanProj φ K (fun w ↦ (projBump (w / (R : ℂ)) : ℂ) * f w) z₀ - f z₀‖ ≤
      C_tot * ((4 * R + 5) ^ 2 / R) * Real.exp (-(min ε ε₁ / 2) * (R - 2 - ‖z₀‖)) := by
  have hφc := hφ.subharmonic.continuous
  have hR0 : 0 < R := by linarith [norm_nonneg z₀]
  set B_f : ℝ := (fockNorm φ ∞ f).toReal
  set ε₀ : ℝ := min ε ε₁
  have hε₀ : 0 < ε₀ := lt_min hε hε₁
  have hCr0 : 0 ≤ C_root := by rw [hCr]; positivity
  let χ : ℂ → ℂ := fun w ↦ (projBump (w / (R : ℂ)) : ℂ)
  obtain ⟨hχ_cd, hχf_cd, hg_dbar, hg_supp⟩ := projBump_cutoff_prop hR0 f hf.1
  let g : ℂ → ℂ := fun w ↦ f w * dbar χ w
  have hg_cont : Continuous g := hf.1.continuous.mul (BOC.continuous_dbar (hχ_cd.of_le one_le_two))
  have hg_bd : ∀ w : ℂ, ‖g w‖ * Real.exp (-φ w) ≤ (Bχ / R) * B_f := fun w ↦
    cutoff_dbar_mul_bound hBχ.le hR0 hB_χ_bd hf w
  obtain ⟨I_n, hI_card, hI_dist, hI_cover⟩ := proj_cutoff_unit_square_cover g hR0 hg_supp
  have hdb_k : ∀ k ∈ I_n, ∃ u : ℂ → ℂ, IsWeakDbarSol univ u ((projSq k).indicator g) ∧
      ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ε₁ * dist w (projSqC k))) ≤
        ENNReal.ofReal ((C_root * (1 / R)) ^ 2) := fun k _ ↦ by
    rw [hCr]
    exact bergmanProj_cutoff_db_solve hψ_cd hψ_lap hψ_sub hC_DB hBχ.le ENNReal.toReal_nonneg hR0
      hdb hg_cont hg_bd k
  choose u_k hu_sol hu_dec using hdb_k
  let u_fn : (ℤ × ℤ) → ℂ → ℂ := fun k w ↦ if hk : k ∈ I_n then u_k k hk w else 0
  let u_sum : ℂ → ℂ := ∑ k ∈ I_n, u_fn k
  have hu_sum_sol : IsWeakDbarSol univ u_sum g := by
    rw [show g = ∑ k ∈ I_n, (projSq k).indicator g from
      funext fun w ↦ by simp only [Finset.sum_apply]; exact hI_cover w]
    exact isWeakDbarSol_finset_sum u_fn (fun k ↦ (projSq k).indicator g) fun k hk ↦ by
      rw [show u_fn k = u_k k hk by ext w; simp [u_fn, hk]]; exact hu_sol k hk
  have hχf_sol : IsWeakDbarSol univ (fun w ↦ χ w * f w) g :=
    (isWeakDbarSol_iff_boc _ _ _).mpr ((BOC.isWeakDbarSol_of_contDiffOn isOpen_univ
      (hχf_cd.of_le one_le_two).contDiffOn).congr isOpen_univ
      fun w _ ↦ by rw [← dbar_eq_boc_dbar, hg_dbar w])
  obtain ⟨F_n, hF_diff, hF_ae⟩ :=
    (((isWeakDbarSol_iff_boc _ _ _).mp hχf_sol).sub
      ((isWeakDbarSol_iff_boc _ _ _).mp hu_sum_sol)).congr isOpen_univ
      (fun w _ ↦ by simp) |>.exists_holomorphic isOpen_univ
  rw [Measure.restrict_univ] at hF_ae
  have hF_ae' : F_n =ᵐ[volume] (fun w ↦ χ w * f w) - u_sum := hF_ae.mono fun _ hw ↦ hw.symm
  have hpiece := fun k (hk : k ∈ I_n) ↦
    proj_piece_loc_and_bergman_bd hφ hC_B hC_pt hε₀ (min_le_left _ _) (min_le_right _ _)
      hCr0 hR0 hK_bd hpt (hI_dist k hk z₀) hRn (hu_sol k hk) (hu_dec k hk)
  have hχf_lp := memLp_cutoff_mul_exp (φ := φ) hR0 hφc hf.1.continuous
  have hu_fn_lp : ∀ k ∈ I_n, MemLp (fun w ↦ u_fn k w * (Real.exp (-φ w) : ℂ)) 2 volume :=
    fun k hk ↦ by
      rw [show (fun w ↦ u_fn k w * (Real.exp (-φ w) : ℂ)) =
          fun w ↦ u_k k hk w * (Real.exp (-φ w) : ℂ) by ext w; simp [u_fn, hk]]
      exact (hpiece k hk).1
  have hu_fn_eq : ∀ k (hk : k ∈ I_n), u_fn k = u_k k hk := fun k hk ↦ by
    ext w; simp [u_fn, hk]
  have hχz₀ : (projBump (z₀ / (R : ℂ)) : ℂ) = 1 :=
    projBump_div_eq_one hR0 (by linarith [norm_nonneg z₀])
  have hbd := bergmanProj_sub_self_le_of_pieces I_n u_fn hφc hK hχf_cd.continuous hχf_lp
    hF_diff hF_ae' hu_fn_lp
    (c₁ := Real.exp (φ z₀) * (C_B * Real.sqrt (2 * Real.pi / ε₀ ^ 2) * C_root *
        (1 / R) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))))
    (c₂ := Real.exp (φ z₀) * (C_pt * Real.exp ε₀ * C_root * (1 / R) *
        Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))))
    (fun k hk ↦ by
      obtain ⟨H, h1, h2, h3, _⟩ := (hpiece k hk).2
      exact ⟨H, h1, by rw [hu_fn_eq k hk]; exact h2.symm, h3⟩)
    (fun k hk ↦ by
      obtain ⟨H, _, _, _, h4⟩ := (hpiece k hk).2
      rw [hu_fn_eq k hk]; exact h4)
  simp only [hχz₀, one_mul] at hbd
  have hexp_nneg : 0 ≤ C_tot * (1 / R) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖)) := by
    rw [hCt]; positivity
  calc _ ≤ _ := hbd
    _ = (I_n.card : ℝ) * (C_tot * (1 / R) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) := by
        rw [hCt]; ring
    _ ≤ (4 * R + 5) ^ 2 * (C_tot * (1 / R) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))) := by gcongr
    _ = C_tot * ((4 * R + 5) ^ 2 / R) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖)) := by ring

lemma bergmanProj_eq_self_of_memFock_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    {C_B ε : ℝ} (hC_B : 0 < C_B) (hε : 0 < ε)
    (hK_bd : ∀ z ζ : ℂ, ‖K z ζ‖ ≤ C_B * Real.exp (φ z + φ ζ - ε * dist z ζ))
    {f : ℂ → ℂ} (hf : MemFock φ ∞ f) (z₀ : ℂ) :
    bergmanProj φ K f z₀ = f z₀ := by
  have hφc := hφ.subharmonic.continuous
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, _, _⟩ := exists_smooth_mollification hφ one_pos
  have hψ_sub' : ∀ z, 0 ≤ ψ z - φ z ∧ ψ z - φ z ≤ M := fun z ↦ by simpa using hψ_sub z
  obtain ⟨C_DB, ε₁, hC_DB, hε₁, hdb⟩ := delin_berndtsson_decay_aux m M 1 hφ.hm hφ.hmM one_pos
  obtain ⟨C_pt, hC_pt, hpt⟩ := exists_local_pointwise_bound M 1 (hφ.hm.trans_le hφ.hmM) one_pos
    le_rfl
  obtain ⟨B_χ, hB_χ⟩ := isCompact_closedBall (0 : ℂ) 2 |>.exists_bound_of_continuousOn
    (BOC.continuous_dbar ((Complex.ofRealCLM.contDiff.comp (projBump.contDiff (n := 1))).of_le
      (by norm_cast))).continuousOn
  have hB_χ_bd : ∀ v : ℂ, ‖dbar (fun u ↦ (projBump u : ℂ)) v‖ ≤ max B_χ 1 := fun v ↦ by
    by_cases hv : v ∈ closedBall (0 : ℂ) 2
    · exact (hB_χ v hv).trans (le_max_left _ _)
    · have hnot : v ∉ tsupport (fun u ↦ (projBump u : ℂ)) := fun h ↦ hv <|
        (tsupport_comp_subset Complex.ofReal_zero _).trans_eq projBump.tsupport_eq h
      rw [dbar_eq_boc_dbar, BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp hnot)]
      simp [BOC.dbar]
  set Bχ := max B_χ 1; have hBχ : 0 < Bχ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε₀ : ℝ := min ε ε₁; have hε₀ : 0 < ε₀ := lt_min hε hε₁
  have hP_lim := bergmanProj_cutoff_tendsto hφc hK hC_B hε hK_bd hf z₀
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖z₀‖ + 4)
  let C_root : ℝ := Real.sqrt (Real.exp (2 * M) * C_DB * Real.pi) * (Bχ * (fockNorm φ ∞ f).toReal)
  let C_tot : ℝ := Real.exp (φ z₀) * (C_pt * Real.exp ε₀ * C_root +
    C_B * Real.sqrt (2 * Real.pi / ε₀ ^ 2) * C_root)
  have hstep : ∀ n : ℕ, N₀ ≤ n →
      ‖bergmanProj φ K (fun w ↦ (projBump (w / (((n : ℝ) + 1 : ℝ) : ℂ)) : ℂ) * f w) z₀ - f z₀‖ ≤
        C_tot * ((4 * ((n : ℝ) + 1) + 5) ^ 2 / ((n : ℝ) + 1)) *
          Real.exp (-(ε₀ / 2) * (((n : ℝ) + 1) - 2 - ‖z₀‖)) := fun n hn ↦ by
    have hNn : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact bergmanProj_cutoff_step_le hφ hψ_cd hψ_lap hψ_sub' hK hC_B hε hC_DB hε₁ hC_pt hBχ
      hK_bd hdb hpt hB_χ_bd hf z₀ rfl rfl (by linarith)
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      C_tot * ((4 * ((n : ℝ) + 1) + 5) ^ 2 / ((n : ℝ) + 1)) *
        Real.exp (-(ε₀ / 2) * (((n : ℝ) + 1) - 2 - ‖z₀‖))) atTop (𝓝 0) := by
    let A_c : ℝ := 81 * C_tot * Real.exp ((ε₀ / 2) * (2 + ‖z₀‖)) / (ε₀ / 2)
    have hbound : ∀ n : ℕ, C_tot * ((4 * ((n : ℝ) + 1) + 5) ^ 2 / ((n : ℝ) + 1)) *
        Real.exp (-(ε₀ / 2) * (((n : ℝ) + 1) - 2 - ‖z₀‖)) ≤
        A_c * (((ε₀ / 2) * ((n : ℝ) + 1)) * Real.exp (-((ε₀ / 2) * ((n : ℝ) + 1)))) := fun n ↦ by
      set R : ℝ := (n : ℝ) + 1
      have hR1 : 1 ≤ R := by linarith [(Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
      have hsq_le : (4 * R + 5) ^ 2 / R ≤ 81 * R := by rw [div_le_iff₀ (by positivity)]; nlinarith
      have hexp_eq : Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖)) =
          Real.exp ((ε₀ / 2) * (2 + ‖z₀‖)) * Real.exp (-((ε₀ / 2) * R)) := by
        rw [← Real.exp_add]; congr 1; ring
      have _hCT : 0 ≤ C_tot := by positivity
      calc C_tot * ((4 * R + 5) ^ 2 / R) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖))
          ≤ C_tot * (81 * R) * Real.exp (-(ε₀ / 2) * (R - 2 - ‖z₀‖)) := by gcongr
        _ = A_c * (((ε₀ / 2) * R) * Real.exp (-((ε₀ / 2) * R))) := by
            rw [hexp_eq]; dsimp only [A_c]; field_simp [hε₀.ne']
    have hmul : Tendsto (fun n : ℕ ↦ (ε₀ / 2) * ((n : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
    exact squeeze_zero (fun _ ↦ by positivity) hbound (by
      simpa only [Function.comp_def, pow_one, mul_zero] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).const_mul A_c)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto (hP_lim.sub tendsto_const_nhds).norm hrhs_lim
      (eventually_atTop.mpr ⟨N₀, hstep⟩)))

end BD
