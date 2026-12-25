/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Geometry.Separated
import BeurlingDensity.LocalEstimates.HoloApproxAux

/-!
# M02 — Local holomorphic approximation, Lemma 1, Plancherel–Pólya, and completeness

Local holomorphic approximation with both value and derivative bounds, Lemma 1 (pointwise bound
and gradient/Lipschitz bound for `r ≥ 1`, plus a formal counterexample for `0 < r < 1` documenting
NOTEBOOK N-04), the complex local perturbation inequality (used in M09 to repair Lemma 6), the
Plancherel–Pólya inequalities (3.3)–(3.4), Banach completeness of `𝓕^p_φ`, and Montel normal
families.

See `blueprint/M02_LocalEstimates.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Local unweighted and weighted mean-value helpers -/

private theorem ofReal_two_pi_mul_norm_le_lintegral_circle {g : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {s : ℝ}
    (hg : DifferentiableOn ℂ g U) (hs : closedBall a |s| ⊆ U) :
    ENNReal.ofReal (2 * Real.pi * ‖g a‖) ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖g (circleMap a s θ)‖ := by
  have hmem : ∀ θ, circleMap a s θ ∈ U := fun θ ↦
    hs (sphere_subset_closedBall (circleMap_mem_sphere' a s θ))
  have hcont : Continuous fun θ ↦ ‖g (circleMap a s θ)‖ :=
    (hg.continuousOn.comp_continuous (continuous_circleMap a s) hmem).norm
  have hint : IntegrableOn (fun θ ↦ ‖g (circleMap a s θ)‖) (Ioc 0 (2 * Real.pi)) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hd : DiffContOnCl ℂ g (ball a |s|) := hg.diffContOnCl_ball hs
  have hle := Real.norm_circleAverage_le_circleAverage_norm (f := g) (c := a) (R := s)
  rw [hd.circleAverage, Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] at hle
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have := mul_le_mul_of_nonneg_left hle h2pi.le
  rwa [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul] at this

private theorem norm_le_lintegral_ball {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball a r)) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖) ≤ ∫⁻ z in ball a r, ENNReal.ofReal ‖g z‖ := by
  classical
  set f : ℂ → ℝ≥0∞ := (ball a r).indicator (fun z ↦ ENNReal.ofReal ‖g z‖)
  have hf : Measurable f := ContinuousOn.measurable_piecewise
    (ENNReal.continuous_ofReal.comp_continuousOn hg.continuousOn.norm)
    continuous_const.continuousOn measurableSet_ball
  have heq : ∫⁻ z in ball a r, ENNReal.ofReal ‖g z‖ = ∫⁻ z in ball a r, f z :=
    setLIntegral_congr_fun measurableSet_ball (fun z hz ↦ by simp [f, hz])
  rw [heq, BOC.lintegral_ball_eq_lintegral_circle a r hf]
  calc ENNReal.ofReal (Real.pi * r ^ 2 * ‖g a‖)
      = ENNReal.ofReal (r ^ 2 / 2 * (2 * Real.pi * ‖g a‖)) := by congr 1; ring
    _ = ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal s * ENNReal.ofReal (2 * Real.pi * ‖g a‖) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, BOC.lintegral_Ioo_ofReal_id hr.le,
          ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg r) zero_le_two)]
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioo (fun s hs ↦ ?_)
        gcongr
        have hsub : closedBall a |s| ⊆ ball a r := by
          rw [abs_of_pos hs.1]; exact closedBall_subset_ball hs.2
        refine (ofReal_two_pi_mul_norm_le_lintegral_circle hg hsub).trans_eq ?_
        refine setLIntegral_congr_fun measurableSet_Ioc (fun θ _ ↦ ?_)
        simp [f, hsub (sphere_subset_closedBall (circleMap_mem_sphere' a s θ))]

private theorem rpow_neg_inv_le_max {A q : ℝ} (hA : 0 < A) (hq : 1 ≤ q) :
    A ^ (-(1 / q)) ≤ max 1 A⁻¹ := by
  rcases le_or_gt 1 A with h1A | hA1
  · exact ((Real.rpow_le_rpow_of_exponent_le h1A (neg_nonpos.mpr (by positivity))).trans_eq
      (Real.rpow_zero A)).trans (le_max_left _ _)
  · have hq1 : -(1 : ℝ) ≤ -(1 / q) := neg_le_neg (div_le_one_of_le₀ hq (by positivity))
    exact ((Real.rpow_le_rpow_of_exponent_ge hA hA1.le hq1).trans_eq
      (Real.rpow_neg_one A)).trans (le_max_right _ _)

private theorem norm_le_max_eLpNorm_ball {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hg : DifferentiableOn ℂ g (ball a r)) :
    ENNReal.ofReal ‖g a‖ ≤
      ENNReal.ofReal (max 1 (Real.pi * r ^ 2)⁻¹) * eLpNorm g p (volume.restrict (ball a r)) := by
  set μ₀ := volume.restrict (ball a r)
  have hg_meas : AEStronglyMeasurable g μ₀ :=
    hg.continuousOn.aestronglyMeasurable measurableSet_ball
  have h1 : ∫⁻ z in ball a r, ENNReal.ofReal ‖g z‖ = eLpNorm g 1 μ₀ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg_meas]; simp_rw [ofReal_norm]; rfl
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg_meas (μ := μ₀)
  rw [← h1, ENNReal.toReal_one, div_one, show μ₀ Set.univ = ENNReal.ofReal (Real.pi * r ^ 2) by
    simp [μ₀, BOC.volume_ball_complex a hr.le]] at hholder
  have hA : 0 < Real.pi * r ^ 2 := by positivity
  have hpi : ENNReal.ofReal (Real.pi * r ^ 2) * ENNReal.ofReal ‖g a‖ ≤
      eLpNorm g p μ₀ * ENNReal.ofReal (Real.pi * r ^ 2) ^ (1 - 1 / p.toReal) := by
    rw [← ENNReal.ofReal_mul hA.le]; exact (norm_le_lintegral_ball hr hg).trans hholder
  have hpi' := mul_le_mul_of_nonneg_left hpi (zero_le (a := (ENNReal.ofReal (Real.pi * r ^ 2))⁻¹))
  have hrpow : (ENNReal.ofReal (Real.pi * r ^ 2))⁻¹ *
      ENNReal.ofReal (Real.pi * r ^ 2) ^ (1 - 1 / p.toReal) =
      ENNReal.ofReal (Real.pi * r ^ 2) ^ (-(1 / p.toReal)) := by
    rw [← ENNReal.rpow_neg_one,
      ← ENNReal.rpow_add (-1 : ℝ) (1 - 1 / p.toReal) (by positivity) ENNReal.ofReal_ne_top]
    ring_nf
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul,
    mul_left_comm, hrpow, ENNReal.ofReal_rpow_of_pos hA, mul_comm (eLpNorm g p μ₀)] at hpi'
  exact hpi'.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (rpow_neg_inv_le_max hA (ENNReal.toReal_mono hp' hp))) zero_le)

private def localWeightNorm (φ : ℂ → ℝ) (p : ℝ≥0∞) (U : Set ℂ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ∞ then ⨆ ζ ∈ U, ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ))
  else eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p (volume.restrict U)

private theorem localWeightNorm_mono {φ : ℂ → ℝ} {p : ℝ≥0∞} {U V : Set ℂ} (hUV : U ⊆ V)
    (f : ℂ → ℂ) : localWeightNorm φ p U f ≤ localWeightNorm φ p V f := by
  by_cases hp : p = ∞ <;> simp only [localWeightNorm, hp, ↓reduceIte]
  · exact iSup_le fun ζ ↦ iSup_le fun hζ ↦ le_iSup₂_of_le ζ (hUV hζ) le_rfl
  · exact eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl)

private theorem localWeightNorm_univ (φ : ℂ → ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    localWeightNorm φ p univ f = fockNorm φ p f := by
  by_cases hp : p = ∞ <;> simp [localWeightNorm, fockNorm, hp]

private theorem local_exp_pointwise_bound {φ : ℂ → ℝ} {U : Set ℂ} {a ζ : ℂ} {r K : ℝ}
    (hr : 0 < r) (hsub : ball ζ r ⊆ U) {p : ℝ≥0∞} (hp : 1 ≤ p) {f h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball ζ r)) (hh : DifferentiableOn ℂ h (ball ζ r))
    (hb : ∀ w ∈ ball ζ r, |φ w - φ a - (h w).re| ≤ K) :
    ENNReal.ofReal (‖f ζ * Complex.exp (-h ζ)‖ * Real.exp (-φ a)) ≤
      ENNReal.ofReal (max 1 (Real.pi * r ^ 2)⁻¹ * Real.exp K) *
        localWeightNorm φ p U f := by
  by_cases hp_inf : p = ∞ <;> simp only [localWeightNorm, hp_inf, ↓reduceIte]
  · have hpt : ‖f ζ * Complex.exp (-h ζ)‖ * Real.exp (-φ a) ≤
        max 1 (Real.pi * r ^ 2)⁻¹ * Real.exp K * (‖f ζ‖ * Real.exp (-φ ζ)) := by
      have hexp1 : Real.exp (-(h ζ).re + -φ a) ≤ Real.exp K * Real.exp (-φ ζ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb ζ (mem_ball_self hr))).2])
      rw [norm_mul, Complex.norm_exp, neg_re, mul_assoc, ← Real.exp_add]
      have h1 := mul_le_mul_of_nonneg_left hexp1 (norm_nonneg (f ζ))
      rw [mul_left_comm (‖f ζ‖) (Real.exp K)] at h1
      exact h1.trans (by
        rw [← one_mul (Real.exp K * _), mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    refine (ENNReal.ofReal_le_ofReal hpt).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr; exact le_iSup₂_of_le ζ (hsub (mem_ball_self hr)) le_rfl
  · set g : ℂ → ℂ := fun w ↦ f w * Complex.exp (-h w)
    have hg : DifferentiableOn ℂ g (ball ζ r) := hf.mul hh.neg.cexp
    have hg_meas : AEStronglyMeasurable (fun w ↦ Real.exp (-φ a) • g w)
        (volume.restrict (ball ζ r)) :=
      ((continuousOn_const (c := Real.exp (-φ a))).smul hg.continuousOn).aestronglyMeasurable
        measurableSet_ball
    have hsmul : ∀ (c : ℝ) (u : ℂ → ℂ),
        ENNReal.ofReal (Real.exp c) * eLpNorm u p (volume.restrict (ball ζ r)) =
          eLpNorm (Real.exp c • u) p (volume.restrict (ball ζ r)) := fun c u ↦ by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    calc ENNReal.ofReal (‖g ζ‖ * Real.exp (-φ a))
        = ENNReal.ofReal (Real.exp (-φ a)) * ENNReal.ofReal ‖g ζ‖ := by
          rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal (max 1 (Real.pi * r ^ 2)⁻¹) *
            eLpNorm (Real.exp (-φ a) • g) p (volume.restrict (ball ζ r)) := by
          have hmv := mul_le_mul_of_nonneg_left (norm_le_max_eLpNorm_ball hr hp hp_inf hg)
            (zero_le (a := ENNReal.ofReal (Real.exp (-φ a))))
          rwa [mul_left_comm, hsmul] at hmv
      _ ≤ ENNReal.ofReal (max 1 (Real.pi * r ^ 2)⁻¹) *
            eLpNorm (Real.exp K • fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
              (volume.restrict (ball ζ r)) := by
          gcongr
          refine eLpNorm_mono_eNorm_ae hg_meas ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
          rw [eNorm_le_iff_norm_le]
          simp only [Pi.smul_apply, g, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            norm_mul, Complex.norm_exp, neg_re, norm_real]
          have hexp : Real.exp (-φ a + -(h w).re) ≤ Real.exp (K + -φ w) :=
            Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb w hw)).2])
          calc Real.exp (-φ a) * (‖f w‖ * Real.exp (-(h w).re))
              = ‖f w‖ * Real.exp (-φ a + -(h w).re) := by rw [Real.exp_add]; ring
            _ ≤ ‖f w‖ * Real.exp (K + -φ w) := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
            _ = Real.exp K * (‖f w‖ * Real.exp (-φ w)) := by rw [Real.exp_add]; ring
      _ ≤ ENNReal.ofReal (max 1 (Real.pi * r ^ 2)⁻¹ * Real.exp K) *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict U) := by
          rw [← hsmul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; gcongr

/-! ### Local pointwise and complex perturbation estimates -/

/-- Local weighted `L^p` mean-value estimate on `ball a r` (`0 < r ≤ 1`), uniform in `a` and `φ`
with `IsBoundedLapWeight φ μ m M`. -/
theorem exists_local_pointwise_bound (M r : ℝ) (hM : 0 < M) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a r) →
        ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
          ENNReal.ofReal C *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (ball a r)) := by
  refine ⟨max 1 (Real.pi * r ^ 2)⁻¹ * Real.exp (34 * M),
    mul_pos (lt_max_of_lt_left one_pos) (Real.exp_pos _), fun φ μ m hφ p hp hp' a f hf ↦ ?_⟩
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, _, _⟩ := exists_smooth_mollification hφ one_pos
  have hmM : ∀ z, |BOC.lap ψ z| ≤ M := fun z ↦ by
    rw [← paperLap_eq_boc_lap]
    exact abs_le.mpr ⟨by linarith [(hψ_lap z).1, hφ.hm, hM], (hψ_lap z).2⟩
  obtain ⟨G, hGd, hGa, hGb⟩ := BOC.exists_local_holo_approx (φ := ψ) (a := a) (R := r) (R' := 2)
    (M := M) hr (by linarith) (hψ_cd.of_le (by norm_num)).contDiffOn (fun z _ ↦ hmM z)
  have hbd : ∀ w ∈ ball a r, |φ w - φ a - (2 * G w).re| ≤ 34 * M := fun w hw ↦ by
    have hwψ : |ψ w - ψ a - (2 * G w).re| ≤ 32 * M := by
      have h1 : 16 * M * r * 2 ≤ 32 * M := by nlinarith
      simpa only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] using (hGb w hw).trans h1
    rw [abs_le] at hwψ ⊢
    constructor <;> linarith [(hψ_sub w).1, (hψ_sub w).2, (hψ_sub a).1, (hψ_sub a).2]
  simpa [hGa, localWeightNorm, hp'] using
    local_exp_pointwise_bound hr subset_rfl hp hf (hGd.const_mul 2) hbd

/-- **Lemma 1 (pointwise estimate, p. 252):** For `f ∈ 𝓕^p_φ` (`1 ≤ p ≤ ∞`),
`|f(z)| ≤ C ‖f‖_{φ,p} e^{φ(z)}` with `C` depending only on `M`. -/
theorem lemma1_pointwise (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f → ∀ z : ℂ,
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤ ENNReal.ofReal C * fockNorm φ p f := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_local_pointwise_bound M 1 hM one_pos le_rfl
  refine ⟨max C₁ 1, by positivity, fun φ μ m hφ p hp f hf z ↦ ?_⟩
  by_cases hp_inf : p = ∞ <;> simp only [fockNorm, hp_inf, ↓reduceIte]
  · calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))
        = ENNReal.ofReal 1 * ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by simp
      _ ≤ ENNReal.ofReal (max C₁ 1) * ⨆ w, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) := by
          gcongr
          · exact le_max_right _ _
          · exact le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-φ w))) z
  · refine (hbd φ μ m hφ p hp hp_inf z f hf.1.differentiableOn).trans ?_
    gcongr
    · exact le_max_left _ _
    · exact Measure.restrict_le_self

private theorem diff_le_of_norm_le_closedBall {F : ℂ → ℂ} {a : ℂ} {R₁ R₂ R₃ B : ℝ}
    (hr : 0 < R₂ - R₁) (hR₂₃ : R₂ < R₃) (hF : DifferentiableOn ℂ F (ball a R₃))
    (hB : ∀ ζ ∈ closedBall a R₂, ‖F ζ‖ ≤ B)
    {w z : ℂ} (hw : w ∈ closedBall a R₁) (hz : z ∈ closedBall a R₁) :
    ‖F w - F z‖ ≤ (B / (R₂ - R₁)) * dist w z := by
  have hderiv : ∀ u ∈ closedBall a R₁, ‖deriv F u‖ ≤ B / (R₂ - R₁) := fun u hu ↦ by
    have hcl : closedBall u (R₂ - R₁) ⊆ closedBall a R₂ := fun ζ hζ ↦ by
      rw [mem_closedBall] at hu hζ ⊢; linarith [dist_triangle ζ u a]
    have hball : closedBall u (R₂ - R₁) ⊆ ball a R₃ := hcl.trans (closedBall_subset_ball hR₂₃)
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hF.diffContOnCl_ball hball) ?_
    exact fun ζ hζ ↦ hB ζ (hcl (sphere_subset_closedBall hζ))
  have hmv := (convex_closedBall a R₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu ↦
      (hF.differentiableAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by linarith) hu))).hasDerivAt.hasFDerivAt.hasFDerivWithinAt)
    (fun u hu ↦ by simpa using hderiv u hu) hz hw
  simpa [dist_eq_norm] using hmv

/-- Local complex perturbation bound (engine for both Lemma 1 gradient and the repaired Lemma 6):
for smooth `φ` with `|Δφ| ≤ M`, around any `a ∈ ℂ` there is `h` holomorphic on `ball a 2` with
`h a = 0` and `|φ w - φ a - (h w).re| ≤ 96 M` such that for any `f` holomorphic on `ball a 2` and
`w ∈ ball a (1 / 2)`, `|f w - f a · e^{h w}| e^{-φ w}` is controlled by `C(M) · |w - a|` times
the local `L^p` (or `L^∞`) norm of `f e^{-φ}` on `ball a 2`. -/
theorem exists_local_complex_perturbation (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ → (∀ z, |paperLap φ z| ≤ M) →
      ∀ a : ℂ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball a 2) ∧ h a = 0 ∧
        (∀ w ∈ ball a 2, |φ w - φ a - (h w).re| ≤ 96 * M) ∧
        (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 2) →
          ∀ w ∈ ball a (1 / 2),
            ENNReal.ofReal (‖f w - f a * Complex.exp (h w)‖ * Real.exp (-φ w)) ≤
              ENNReal.ofReal (C * dist w a) *
                (if p = ∞ then ⨆ ζ ∈ ball a 2, ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ))
                 else eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
                   (volume.restrict (ball a 2)))) := by
  have : 0 < M := hM
  refine ⟨2 * Real.exp (192 * M), by positivity, fun φ hφ hlap a ↦ ?_⟩
  obtain ⟨G, hGd, hGa, hGb⟩ := BOC.exists_local_holo_approx (φ := φ) (a := a)
    (R := 2) (R' := 3) (M := M) (by norm_num) (by norm_num) hφ.contDiffOn (fun z _ ↦ hlap z)
  set h : ℂ → ℂ := fun w ↦ 2 * G w
  have hh : DifferentiableOn ℂ h (ball a 2) := hGd.const_mul 2
  have hhb : ∀ w ∈ ball a 2, |φ w - φ a - (h w).re| ≤ 96 * M := fun w hw ↦ by
    simpa only [h, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      show (16 : ℝ) * M * 2 * 3 = 96 * M by ring] using hGb w hw
  refine ⟨h, hh, by simp [h, hGa], hhb, fun p hp f hf w hw ↦ ?_⟩
  change _ ≤ ENNReal.ofReal (2 * Real.exp (192 * M) * dist w a) * localWeightNorm φ p (ball a 2) f
  by_cases hwa : w = a
  · simp [hwa, h, hGa]
  set N := localWeightNorm φ p (ball a 2) f
  by_cases hN : N = ∞
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (mul_pos (by positivity) (dist_pos.mpr hwa))).ne']
    exact le_top
  set B := N.toReal
  set F : ℂ → ℂ := fun ζ ↦ f ζ * Complex.exp (-h ζ)
  have hF : DifferentiableOn ℂ F (ball a 2) := hf.mul hh.neg.cexp
  have hFB : ∀ ζ ∈ closedBall a 1, ‖F ζ‖ ≤ Real.exp (96 * M + φ a) * B := fun ζ hζ ↦ by
    have hsub : ball ζ 1 ⊆ ball a 2 := fun u hu ↦ by
      rw [mem_closedBall] at hζ; rw [mem_ball] at hu ⊢; linarith [dist_triangle u ζ a]
    have hpt := local_exp_pointwise_bound one_pos hsub hp (hf.mono hsub) (hh.mono hsub)
      (fun u hu ↦ hhb u (hsub hu))
    change ENNReal.ofReal (‖F ζ‖ * Real.exp (-φ a)) ≤ _ * N at hpt
    have hmax : max 1 (Real.pi * (1 : ℝ) ^ 2)⁻¹ = 1 := by
      rw [one_pow, mul_one, max_eq_left (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))]
    rw [hmax, one_mul, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hpt
    calc ‖F ζ‖ = (‖F ζ‖ * Real.exp (-φ a)) * Real.exp (φ a) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (Real.exp (96 * M) * B) * Real.exp (φ a) := by gcongr
      _ = Real.exp (96 * M + φ a) * B := by rw [Real.exp_add]; ring
  have hdiff := diff_le_of_norm_le_closedBall (R₁ := 1 / 2) (R₂ := 1) (R₃ := 2)
    (by norm_num) (by norm_num) hF hFB (ball_subset_closedBall hw)
    (mem_closedBall_self (by norm_num))
  have heq : f w - f a * Complex.exp (h w) = Complex.exp (h w) * (F w - F a) := by
    simp only [F, h, hGa, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [mul_sub, mul_left_comm (Complex.exp (2 * G w)), ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, mul_one, mul_comm (Complex.exp (2 * G w))]
  have hfin : ‖f w - f a * Complex.exp (h w)‖ * Real.exp (-φ w) ≤
      2 * Real.exp (192 * M) * dist w a * B := by
    have hexp :
        Real.exp (h w).re * Real.exp (96 * M + φ a) * Real.exp (-φ w) ≤ Real.exp (192 * M) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by linarith [(abs_le.mp (hhb w (ball_subset_ball (by norm_num) hw))).1])
    rw [heq, norm_mul, Complex.norm_exp, mul_assoc]
    calc Real.exp (h w).re * (‖F w - F a‖ * Real.exp (-φ w))
        ≤ Real.exp (h w).re * ((Real.exp (96 * M + φ a) * B / (1 - 1 / 2)) * dist w a *
            Real.exp (-φ w)) := by gcongr
      _ = (Real.exp (h w).re * Real.exp (96 * M + φ a) * Real.exp (-φ w)) *
            (2 * dist w a * B) := by ring
      _ ≤ Real.exp (192 * M) * (2 * dist w a * B) := by gcongr
      _ = 2 * Real.exp (192 * M) * dist w a * B := by ring
  calc ENNReal.ofReal (‖f w - f a * Complex.exp (h w)‖ * Real.exp (-φ w))
      ≤ ENNReal.ofReal (2 * Real.exp (192 * M) * dist w a * B) := ENNReal.ofReal_le_ofReal hfin
    _ = ENNReal.ofReal (2 * Real.exp (192 * M) * dist w a) * N := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hN]

private theorem abs_exp_sub_exp_le_of_le {a b U : ℝ} (ha : a ≤ U) (hb : b ≤ U) :
    |Real.exp a - Real.exp b| ≤ Real.exp U * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := Real.exp) (f' := fun x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (Real.exp x))
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx ↦ by
      have h1 : Real.exp x ≤ Real.exp U := Real.exp_le_exp.mpr (hx.2.trans hb)
      exact (by simp [abs_of_pos (Real.exp_pos _)] :
        ‖(1 : ℝ →L[ℝ] ℝ).smulRight (Real.exp x)‖ = Real.exp x).trans_le h1)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [Real.norm_eq_abs, abs_sub_comm] using hmv

private theorem local_contDiff_lipschitz (M : ℝ) (hM : 0 < M) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ψ : ℂ → ℝ), ContDiff ℝ 2 ψ → (∀ z, |paperLap ψ z| ≤ M) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 3) →
        ∀ z ∈ closedBall a 1, ∀ w ∈ closedBall a 1,
          ENNReal.ofReal |‖f w‖ * Real.exp (-ψ w) - ‖f z‖ * Real.exp (-ψ z)| ≤
            ENNReal.ofReal (C₁ * dist w z) * localWeightNorm ψ p (ball a 3) f := by
  have : 0 < M := hM
  set K₀ := max 1 (Real.pi * (1 / 2 : ℝ) ^ 2)⁻¹
  refine ⟨(2 + 48 * M) * K₀ * Real.exp (384 * M), by positivity,
    fun ψ hψ hlap p hp a f hf z hz w hw ↦ ?_⟩
  obtain ⟨h, hh, _, hhb, hhgrad⟩ := exists_local_holo_approx_deriv (φ := ψ) (a := a)
    (R := 2) (R' := 3) (M := M) (by norm_num) (by norm_num) hψ.contDiffOn (fun u _ ↦ hlap u)
  by_cases hwz : w = z
  · simp [hwz]
  set N := localWeightNorm ψ p (ball a 3) f
  by_cases hN : N = ∞
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (mul_pos (by positivity) (dist_pos.mpr hwz))).ne']
    exact le_top
  set B := N.toReal
  set F : ℂ → ℂ := fun u ↦ f u * Complex.exp (-h u)
  set α : ℂ → ℝ := fun u ↦ ψ u - (h u).re
  have hF : DifferentiableOn ℂ F (ball a 2) := (hf.mono (ball_subset_ball (by norm_num))).mul
    hh.neg.cexp
  have hhb' : ∀ u ∈ ball a 2, |ψ u - ψ a - (h u).re| ≤ 192 * M := fun u hu ↦ by
    simpa [show (32 : ℝ) * M * 2 * 3 = 192 * M by ring] using hhb u hu
  have hFB : ∀ ζ ∈ closedBall a (3 / 2), ‖F ζ‖ ≤ K₀ * Real.exp (192 * M + ψ a) * B := fun ζ hζ ↦ by
    have hsub3 : ball ζ (1 / 2) ⊆ ball a 3 := fun u hu ↦ by
      rw [mem_closedBall] at hζ; rw [mem_ball] at hu ⊢; linarith [dist_triangle u ζ a]
    have hsub2 : ball ζ (1 / 2) ⊆ ball a 2 := fun u hu ↦ by
      rw [mem_closedBall] at hζ; rw [mem_ball] at hu ⊢; linarith [dist_triangle u ζ a]
    have hpt := local_exp_pointwise_bound (by norm_num) hsub3 hp (hf.mono hsub3) (hh.mono hsub2)
      (fun u hu ↦ hhb' u (hsub2 hu))
    change ENNReal.ofReal (‖F ζ‖ * Real.exp (-ψ a)) ≤ _ * N at hpt
    rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hpt
    calc ‖F ζ‖ = (‖F ζ‖ * Real.exp (-ψ a)) * Real.exp (ψ a) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (K₀ * Real.exp (192 * M) * B) * Real.exp (ψ a) := by gcongr
      _ = K₀ * Real.exp (192 * M + ψ a) * B := by rw [Real.exp_add]; ring
  have hFdiff := diff_le_of_norm_le_closedBall (R₁ := 1) (R₂ := 3 / 2) (R₃ := 2)
    (by norm_num) (by norm_num) hF hFB hw hz
  have hαdiff : |α w - α z| ≤ 48 * M * dist w z := by
    have hd : ∀ u ∈ closedBall a 1,
        HasFDerivWithinAt α (fderiv ℝ α u) (closedBall a 1) u := fun u hu ↦
      ((hψ.differentiable (by norm_num) u).sub (reCLM.differentiableAt.comp u
        ((hh.differentiableAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball (by norm_num) hu))).restrictScalars
          ℝ))).hasFDerivAt.hasFDerivWithinAt
    have hb : ∀ u ∈ closedBall a 1, ‖fderiv ℝ α u‖ ≤ 48 * M := fun u hu ↦ by
      simpa [show (16 : ℝ) * M * 3 = 48 * M by ring] using
        hhgrad u (closedBall_subset_ball (by norm_num) hu)
    simpa [Real.norm_eq_abs, dist_eq_norm] using
      (convex_closedBall a 1).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hz hw
  have hwa : -α w ≤ 192 * M - ψ a := by
    have := (abs_le.mp (hhb' w (closedBall_subset_ball (by norm_num) hw))).1; dsimp [α]; linarith
  have hza : -α z ≤ 192 * M - ψ a := by
    have := (abs_le.mp (hhb' z (closedBall_subset_ball (by norm_num) hz))).1; dsimp [α]; linarith
  have hFz : ‖F z‖ ≤ K₀ * Real.exp (192 * M + ψ a) * B :=
    hFB z (closedBall_subset_closedBall (by norm_num) hz)
  have hexp_diff : |Real.exp (-α w) - Real.exp (-α z)| ≤
      Real.exp (192 * M - ψ a) * (48 * M * dist w z) :=
    (abs_exp_sub_exp_le_of_le hwa hza).trans (by rw [neg_sub_neg, abs_sub_comm]; gcongr)
  have hexp384 : Real.exp (192 * M + ψ a) * Real.exp (192 * M - ψ a) = Real.exp (384 * M) := by
    rw [← Real.exp_add]; ring_nf
  have hterm1 : |‖F w‖ - ‖F z‖| * Real.exp (-α w) ≤
      2 * K₀ * Real.exp (384 * M) * B * dist w z := by
    calc |‖F w‖ - ‖F z‖| * Real.exp (-α w)
        ≤ ‖F w - F z‖ * Real.exp (-α w) := by gcongr; exact abs_norm_sub_norm_le _ _
      _ ≤ ((K₀ * Real.exp (192 * M + ψ a) * B / (3 / 2 - 1)) * dist w z) *
            Real.exp (192 * M - ψ a) := by gcongr
      _ = 2 * K₀ * Real.exp (384 * M) * B * dist w z := by
          rw [← hexp384]; ring
  have hterm2 : ‖F z‖ * |Real.exp (-α w) - Real.exp (-α z)| ≤
      48 * M * K₀ * Real.exp (384 * M) * B * dist w z := by
    calc ‖F z‖ * |Real.exp (-α w) - Real.exp (-α z)|
        ≤ (K₀ * Real.exp (192 * M + ψ a) * B) *
            (Real.exp (192 * M - ψ a) * (48 * M * dist w z)) := by gcongr
      _ = 48 * M * K₀ * Real.exp (384 * M) * B * dist w z := by rw [← hexp384]; ring
  have heq : ∀ u, ‖f u‖ * Real.exp (-ψ u) = ‖F u‖ * Real.exp (-α u) := fun u ↦ by
    simp only [F, α, norm_mul, Complex.norm_exp, neg_re, mul_assoc, ← Real.exp_add]; ring_nf
  rw [heq w, heq z]
  have htri : |‖F w‖ * Real.exp (-α w) - ‖F z‖ * Real.exp (-α z)| ≤
      |‖F w‖ - ‖F z‖| * Real.exp (-α w) + ‖F z‖ * |Real.exp (-α w) - Real.exp (-α z)| := by
    have h1 : ‖F w‖ * Real.exp (-α w) - ‖F z‖ * Real.exp (-α z) =
        (‖F w‖ - ‖F z‖) * Real.exp (-α w) + ‖F z‖ * (Real.exp (-α w) - Real.exp (-α z)) := by ring
    rw [h1]; refine (abs_add_le _ _).trans ?_; simp [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc ENNReal.ofReal |‖F w‖ * Real.exp (-α w) - ‖F z‖ * Real.exp (-α z)|
      ≤ ENNReal.ofReal ((2 + 48 * M) * K₀ * Real.exp (384 * M) * dist w z * B) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal ((2 + 48 * M) * K₀ * Real.exp (384 * M) * dist w z) * N := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hN]

/-! ### Lemma 1: Lipschitz, gradient bound (`r ≥ 1`), and counterexample (`0 < r < 1`) -/

private theorem abs_rpow_sub_rpow_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 1 ≤ r) :
    |x ^ r - y ^ r| ≤ r * max x y ^ (r - 1) * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (x ^ r) (y ^ r), max_comm x y, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  rw [max_eq_right hxy, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hr0 : 0 ≤ r := by linarith
  rw [abs_sub_comm (x ^ r) (y ^ r), abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy hr0))]
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hx with rfl | _
  · rw [Real.zero_rpow (by linarith), sub_zero, sub_zero]
    have h1 : y ^ r = y ^ (r - 1) * y := by
      rw [← Real.rpow_add_one hlt.ne', sub_add_cancel]
    calc y ^ r = 1 * (y ^ (r - 1) * y) := by rw [h1, one_mul]
      _ ≤ r * (y ^ (r - 1) * y) := by gcongr
      _ = r * y ^ (r - 1) * y := by ring
  have hmv := (convex_Icc x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun t : ℝ ↦ t ^ r) (f' := fun t ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (r * t ^ (r - 1)))
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hr)).hasFDerivAt.hasFDerivWithinAt)
    (fun t ht ↦ by
      have h2 : ‖(1 : ℝ →L[ℝ] ℝ).smulRight (r * t ^ (r - 1))‖ = r * t ^ (r - 1) := by
        simp [abs_of_nonneg hr0, abs_of_nonneg (Real.rpow_nonneg (hx.trans ht.1) _)]
      rw [h2]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hx.trans ht.1) ht.2 (sub_nonneg.mpr hr)) hr0)
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy hr0)),
    abs_of_nonneg (sub_nonneg.mpr hlt.le)] using hmv

private theorem rpow_sub_one_mul_self {B r : ℝ} (hB : 0 ≤ B) (hr : r ≠ 0) :
    B ^ (r - 1) * B = B ^ r := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simp [Real.zero_rpow hr]
  · rw [← Real.rpow_add_one hBpos.ne', sub_add_cancel]

private theorem exists_mollify_seq {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) :
    ∃ (ψ : ℕ → ℂ → ℝ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n u, m ≤ paperLap (ψ n) u ∧ paperLap (ψ n) u ≤ M) ∧
      (∀ n u, 0 ≤ ψ n u - φ u ∧ ψ n u - φ u ≤ M * δ n ^ 2) ∧
      (∀ u, Tendsto (fun n ↦ ψ n u) atTop (𝓝 (φ u))) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hex : ∀ n, ∃ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ u, m ≤ paperLap ψ u ∧ paperLap ψ u ≤ M) ∧
      (∀ u, 0 ≤ ψ u - φ u ∧ ψ u - φ u ≤ M * δ n ^ 2) := fun n ↦ by
    obtain ⟨ψ, h1, h2, _, h3, _, _⟩ := exists_smooth_mollification hφ (by positivity : 0 < δ n)
    exact ⟨ψ, h1, h2, h3⟩
  choose ψ hψ_cd hψ_lap hψ_sub using hex
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨ψ, δ, hδ0, hψ_cd, hψ_lap, hψ_sub, fun u ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ M * δ n ^ 2) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (hψ_sub n u).1]; exact (hψ_sub n u).2
  · simpa using tendsto_const_nhds.mul (hδ0.pow 2)

/-- Real-variable estimate `|aᵠ - bᵠ| ≤ q Cᵠ⁻¹ K I` from `a, b ≤ C B`, `|a - b| ≤ K B`,
`Bᵠ ≤ I`. -/
private lemma abs_rpow_sub_rpow_le_of_le {a b B C K I q : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 < C) (hK : 0 ≤ K) (haC : a ≤ C * B) (hbC : b ≤ C * B)
    (hab : |a - b| ≤ K * B) (hBI : B ^ q ≤ I) : |a ^ q - b ^ q| ≤ q * C ^ (q - 1) * K * I := by
  have hq0 : 0 < q := by linarith
  calc |a ^ q - b ^ q|
      ≤ q * max a b ^ (q - 1) * |a - b| := abs_rpow_sub_rpow_le ha hb hq
    _ ≤ q * (C * B) ^ (q - 1) * (K * B) := by
        gcongr; exact max_le haC hbC
    _ = q * C ^ (q - 1) * K * (B ^ (q - 1) * B) := by
        rw [Real.mul_rpow hC.le hB]; ring
    _ ≤ q * C ^ (q - 1) * K * I := by
        rw [rpow_sub_one_mul_self hB hq0.ne']; gcongr

theorem lemma1_lipschitz (M r : ℝ) (hM : 0 < M) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f →
        ∀ z w : ℂ, dist z w ≤ 1 →
          |‖f z‖ ^ r * Real.exp (-r * φ z) - ‖f w‖ ^ r * Real.exp (-r * φ w)| ≤
            C * (fockNorm φ p f).toReal ^ r * dist z w := by
  obtain ⟨C₀, hC₀, hpt⟩ := lemma1_pointwise M hM
  obtain ⟨C₁, hC₁, hlip⟩ := local_contDiff_lipschitz M hM
  refine ⟨r * C₀ ^ (r - 1) * C₁, by positivity, fun φ μ m hφ p hp f hf z w hzw ↦ ?_⟩
  obtain ⟨ψ, δ, hδ0, hψ_cd, hψ_lap, hψ_sub, hψ_lim⟩ := exists_mollify_seq hφ
  have hstep : ∀ n, |‖f z‖ ^ r * Real.exp (-r * ψ n z) - ‖f w‖ ^ r * Real.exp (-r * ψ n w)| ≤
      r * C₀ ^ (r - 1) * C₁ * (Real.exp (M * δ n ^ 2) * (fockNorm φ p f).toReal) ^ r *
        dist z w := fun n ↦ by
    have hmM : ∀ u, |paperLap (ψ n) u| ≤ M := fun u ↦ abs_le.mpr
      ⟨by linarith [(hψ_lap n u).1, hφ.hm, hφ.hmM], (hψ_lap n u).2⟩
    have hbw := isBoundedLapWeight_of_contDiff ((hψ_cd n).of_le (by norm_num)) hφ.hm hφ.hmM
      (hψ_lap n)
    have hfock : fockNorm (ψ n) p f ≤ ENNReal.ofReal (Real.exp (M * δ n ^ 2)) * fockNorm φ p f :=
      fockNorm_le_of_abs_sub_le (hψ_cd n).continuous.measurable
        hφ.subharmonic.continuous.measurable
        (fun u ↦ by rw [abs_of_nonneg (hψ_sub n u).1]; exact (hψ_sub n u).2) p f
    have hfock_ne : fockNorm (ψ n) p f ≠ ∞ :=
      (hfock.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)).ne
    set B := (fockNorm (ψ n) p f).toReal
    have hB_le : B ≤ Real.exp (M * δ n ^ 2) * (fockNorm φ p f).toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_toReal hfock_ne,
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hf.2.ne]
      exact hfock
    have hpt_u : ∀ u, ‖f u‖ * Real.exp (-ψ n u) ≤ C₀ * B := fun u ↦ by
      have h1 := hpt (ψ n) _ m hbw p hp f ⟨hf.1, hfock_ne.lt_top⟩ u
      rwa [← ENNReal.ofReal_toReal hfock_ne, ← ENNReal.ofReal_mul hC₀.le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have hlip_zw : |‖f z‖ * Real.exp (-ψ n z) - ‖f w‖ * Real.exp (-ψ n w)| ≤
        C₁ * dist z w * B := by
      have h1 := hlip (ψ n) ((hψ_cd n).of_le (by norm_num)) hmM p hp z f hf.1.differentiableOn
        w (by simpa [mem_closedBall, dist_comm] using hzw) z (mem_closedBall_self zero_le_one)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (localWeightNorm_mono (subset_univ _) f)
        zero_le)
      rw [localWeightNorm_univ, ← ENNReal.ofReal_toReal hfock_ne,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
      simpa [dist_comm] using h2
    have hrpow : ∀ u, ‖f u‖ ^ r * Real.exp (-r * ψ n u) =
        (‖f u‖ * Real.exp (-ψ n u)) ^ r := fun u ↦ by
      rw [Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
    rw [hrpow z, hrpow w]
    calc _ ≤ r * C₀ ^ (r - 1) * (C₁ * dist z w) * (Real.exp (M * δ n ^ 2) *
            (fockNorm φ p f).toReal) ^ r :=
          abs_rpow_sub_rpow_le_of_le hr (by positivity) (by positivity) ENNReal.toReal_nonneg hC₀
            (by positivity) (hpt_u z) (hpt_u w) hlip_zw
            (Real.rpow_le_rpow ENNReal.toReal_nonneg hB_le (by linarith))
      _ = _ := by ring
  have hlhs : Tendsto (fun n ↦ |‖f z‖ ^ r * Real.exp (-r * ψ n z) -
      ‖f w‖ ^ r * Real.exp (-r * ψ n w)|) atTop
      (𝓝 |‖f z‖ ^ r * Real.exp (-r * φ z) - ‖f w‖ ^ r * Real.exp (-r * φ w)|) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.mul (hψ_lim z)).rexp).sub
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hψ_lim w)).rexp)).abs
  have hrhs : Tendsto (fun n ↦ r * C₀ ^ (r - 1) * C₁ *
      (Real.exp (M * δ n ^ 2) * (fockNorm φ p f).toReal) ^ r * dist z w) atTop
      (𝓝 (r * C₀ ^ (r - 1) * C₁ * (fockNorm φ p f).toReal ^ r * dist z w)) := by
    have hexp : Tendsto (fun n ↦ Real.exp (M * δ n ^ 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.mul (hδ0.pow 2)).rexp
    have h1 := ((hexp.mul_const (fockNorm φ p f).toReal).rpow_const
      (Or.inr (by linarith : 0 ≤ r))).const_mul (r * C₀ ^ (r - 1) * C₁)
    simpa using h1.mul_const (dist z w)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)

/-- **Lemma 1 (gradient estimate, p. 252, corrected `r ≥ 1`):** For `C²` weight `φ` with
`0 < m ≤ Δφ ≤ M`, `1 ≤ p ≤ ∞`, `1 ≤ r`, `f ∈ 𝓕^p_φ`, and `f(z) ≠ 0`,
`‖∇(|f|^r e^{-rφ})(z)‖ ≤ C(M, r) ‖f‖^r_{φ,p}`. -/
theorem lemma1_grad (M r : ℝ) (hM : 0 < M) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (m : ℝ), ContDiff ℝ 2 φ → 0 < m →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℂ → ℂ), MemFock φ p f →
        ∀ z : ℂ, f z ≠ 0 →
          ‖fderiv ℝ (fun w ↦ ‖f w‖ ^ r * Real.exp (-r * φ w)) z‖ ≤
            C * (fockNorm φ p f).toReal ^ r := by
  obtain ⟨C, hC, hlip⟩ := lemma1_lipschitz M r hM hr
  refine ⟨C, hC, fun φ m hφ hm hbounds p hp f hf z hfz ↦ ?_⟩
  have hbw := isBoundedLapWeight_of_contDiff hφ hm ((hbounds 0).1.trans (hbounds 0).2) hbounds
  set g : ℂ → ℝ := fun w ↦ ‖f w‖ ^ r * Real.exp (-r * φ w)
  have hfnorm_sq : DifferentiableAt ℝ (fun w ↦ ‖f w‖ ^ 2) z :=
    (hasStrictFDerivAt_norm_sq (f z)).differentiableAt.comp z ((hf.1 z).restrictScalars ℝ)
  have hg_diff : DifferentiableAt ℝ g z := by
    have h1 : DifferentiableAt ℝ (fun w ↦ (‖f w‖ ^ 2) ^ (r / 2)) z :=
      hfnorm_sq.rpow_const (Or.inl (by positivity : ‖f z‖ ^ 2 ≠ 0))
    have h2 : DifferentiableAt ℝ (fun w ↦ Real.exp (-r * φ w)) z :=
      ((hφ.differentiable (by decide) z).const_mul (-r)).exp
    have heq : g = fun w ↦ (‖f w‖ ^ 2) ^ (r / 2) * Real.exp (-r * φ w) := by
      ext w; dsimp [g]; rw [← Real.rpow_natCast ‖f w‖ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
    rw [heq]; exact h1.mul h2
  change ‖fderiv ℝ g z‖ ≤ C * (fockNorm φ p f).toReal ^ r
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hγ : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hg0 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by
    simpa using hg_diff.hasFDerivAt
  have hd := hg0.comp_hasDerivAt 0 hγ
  have hslope : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (g (z + t • v) - g z)‖)
      (𝓝[>] 0) (𝓝 ‖fderiv ℝ g z v‖) := by
    simpa [Function.comp_def] using hd.tendsto_slope_zero_right.norm
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖t⁻¹ • (g (z + t • v) - g z)‖ ≤ C * (fockNorm φ p f).toReal ^ r * ‖v‖ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (‖v‖ + 1))] with t ht
    have hdist : dist (z + t • v) z ≤ 1 := by
      simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      calc t * ‖v‖ ≤ (1 / (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
        _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
    have hbd := hlip φ _ m hbw p hp f hf (z + t • v) z hdist
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hbd
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht.1]
    calc t⁻¹ * |g (z + t • v) - g z|
        ≤ t⁻¹ * (C * (fockNorm φ p f).toReal ^ r * (t * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr ht.1.le)
      _ = (t⁻¹ * t) * (C * (fockNorm φ p f).toReal ^ r * ‖v‖) := by ring
      _ = C * (fockNorm φ p f).toReal ^ r * ‖v‖ := by rw [inv_mul_cancel₀ ht.1.ne', one_mul]
  exact le_of_tendsto hslope hev

private theorem memFock_quad_id {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemFock (fun z : ℂ ↦ ‖z‖ ^ 2) p id := by
  refine ⟨differentiable_id, ?_⟩
  by_cases hp_inf : p = ∞
  · simp only [fockNorm, hp_inf, ↓reduceIte, id_eq]
    refine (iSup_le fun z ↦ ?_).trans_lt ENNReal.one_lt_top
    rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
    have h2 : 1 + ‖z‖ ^ 2 ≤ Real.exp (‖z‖ ^ 2) := by linarith [Real.add_one_le_exp (‖z‖ ^ 2)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h1.trans h2
  · simp only [fockNorm, hp_inf, ↓reduceIte, id_eq]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ z * (Real.exp (-‖z‖ ^ 2) : ℂ)) volume :=
      (by fun_prop : Continuous fun z : ℂ ↦ z * (Real.exp (-‖z‖ ^ 2) : ℂ)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hmeas]
    set q := p.toReal
    have hq : 1 ≤ q := ENNReal.toReal_mono hp_inf hp
    have heq : ∀ z : ℂ, ‖z * (Real.exp (-‖z‖ ^ 2) : ℂ)‖ₑ ^ q =
        ENNReal.ofReal ((‖z - 0‖ ^ 2) ^ (q / 2) * Real.exp (-q * ‖z - 0‖ ^ 2)) := fun z ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
      congr 1
      rw [sub_zero, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      ring_nf
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    simp_rw [heq]
    rw [BOC.lintegral_comp_normSq_sub 0
      (F := fun t ↦ ENNReal.ofReal (t ^ (q / 2) * Real.exp (-q * t))) (by fun_prop)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    set k : ℕ := ⌈q / 2⌉₊
    set Ck : ℝ := (Nat.factorial k : ℝ) / (q / 2) ^ k
    have hle : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q / 2) * Real.exp (-q * t)) ≤
        ENNReal.ofReal (Real.exp (-q * t)) +
          ENNReal.ofReal Ck * ENNReal.ofReal (Real.exp (-(q / 2) * t)) := fun t ht ↦ by
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have htk : t ^ (q / 2) ≤ 1 + t ^ k := by
        rcases le_or_gt t 1 with ht1 | ht1
        · exact (Real.rpow_le_one ht.le ht1 (by positivity)).trans
            (le_add_of_nonneg_right (pow_nonneg ht.le _))
        · calc t ^ (q / 2) ≤ t ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil _)
            _ = t ^ k := Real.rpow_natCast t k
            _ ≤ 1 + t ^ k := le_add_of_nonneg_left zero_le_one
      have hexp_k : t ^ k ≤ Ck * Real.exp ((q / 2) * t) := by
        have h := Real.pow_div_factorial_le_exp (q / 2 * t) (mul_nonneg (by positivity) ht.le) k
        rw [div_le_iff₀ (by positivity), mul_pow,
          ← le_div_iff₀' (by positivity : 0 < (q / 2) ^ k)] at h
        exact h.trans_eq (by dsimp [Ck]; ring)
      calc t ^ (q / 2) * Real.exp (-q * t) ≤ (1 + t ^ k) * Real.exp (-q * t) := by gcongr
        _ ≤ Real.exp (-q * t) + Ck * Real.exp ((q / 2) * t) * Real.exp (-q * t) := by
            rw [add_mul, one_mul]; gcongr
        _ = Real.exp (-q * t) + Ck * Real.exp (-(q / 2) * t) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    refine (setLIntegral_mono' measurableSet_Ioi hle).trans_lt ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    have hfin : ∀ {a : ℝ}, a < 0 → ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (a * t)) < ∞ :=
      fun {a} ha ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha 0)
          (.of_forall fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_lt_top
    exact ENNReal.add_lt_top.mpr ⟨hfin (by linarith),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin (by linarith))⟩

private theorem fderiv_quad_rpow_apply {r x : ℝ} (hx : 0 < x) :
    fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ r * Real.exp (-r * ‖w‖ ^ 2)) (x : ℂ) 1 =
      r * x ^ (r - 1) * (1 - 2 * x ^ 2) * Real.exp (-r * x ^ 2) := by
  set g : ℂ → ℝ := fun w ↦ ‖w‖ ^ r * Real.exp (-r * ‖w‖ ^ 2)
  have hnorm_sq : DifferentiableAt ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) (x : ℂ) :=
    (hasStrictFDerivAt_norm_sq (x : ℂ)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ (‖w‖ ^ 2) ^ (r / 2)) (x : ℂ) :=
    hnorm_sq.rpow_const (Or.inl (by simp [hx.ne'] : ‖(x : ℂ)‖ ^ 2 ≠ 0))
  have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ Real.exp (-r * ‖w‖ ^ 2)) (x : ℂ) :=
    (hnorm_sq.const_mul (-r)).exp
  have heq : g = fun w ↦ (‖w‖ ^ 2) ^ (r / 2) * Real.exp (-r * ‖w‖ ^ 2) := by
    ext w; dsimp [g]; rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
  have hg_d : DifferentiableAt ℝ g (x : ℂ) := by rw [heq]; exact h1.mul h2
  have hcomp := hg_d.hasFDerivAt.comp_hasDerivAt x
    (ofRealCLM.hasDerivAt : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x)
  have hreal : HasDerivAt (fun t : ℝ ↦ t ^ r * Real.exp (-r * t ^ 2))
      (r * x ^ (r - 1) * (1 - 2 * x ^ 2) * Real.exp (-r * x ^ 2)) x := by
    have ha : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * x ^ (r - 1)) x := by
      simpa using Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inl hx.ne')
    have hb : HasDerivAt (fun t : ℝ ↦ Real.exp (-r * t ^ 2))
        (Real.exp (-r * x ^ 2) * (-r * (2 * x))) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-r)).exp
    have hxx : x ^ (r - 1) * x = x ^ r := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    convert ha.mul hb using 1
    calc r * x ^ (r - 1) * (1 - 2 * x ^ 2) * Real.exp (-r * x ^ 2)
        = r * x ^ (r - 1) * Real.exp (-r * x ^ 2) +
            (x ^ (r - 1) * x) * (Real.exp (-r * x ^ 2) * (-r * (2 * x))) := by ring
      _ = r * x ^ (r - 1) * Real.exp (-r * x ^ 2) +
            x ^ r * (Real.exp (-r * x ^ 2) * (-r * (2 * x))) := by rw [hxx]
  have hev : (fun t : ℝ ↦ g (t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ r * Real.exp (-r * t ^ 2) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simp [g, Real.norm_of_nonneg ht.le]
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique hreal

/-- **Counterexample to Lemma 1 for `0 < r < 1` (NOTEBOOK N-04):** With `φ(z) = |z|²` and
`f(z) = z ∈ 𝓕^p_φ`, `‖∇(|f|^r e^{-rφ})(z)‖` is unbounded as `z → 0`. -/
theorem lemma1_grad_false_of_lt_one {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    MemFock (fun z : ℂ ↦ ‖z‖ ^ 2) p id ∧
      ∀ C : ℝ, ∃ z : ℂ, z ≠ 0 ∧
        C < ‖fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ r * Real.exp (-r * ‖w‖ ^ 2)) z‖ := by
  refine ⟨memFock_quad_id hp, fun C ↦ ?_⟩
  set c := r / 2 * Real.exp (-1)
  have hc : 0 < c := by positivity
  set M₀ := (max C 0 + 1) / c
  have hM₀ : 0 < M₀ := by positivity
  set x := min (1 / 2) (M₀ ^ (1 / (r - 1)))
  have hx : 0 < x := lt_min (by norm_num) (Real.rpow_pos_of_pos hM₀ _)
  have hx12 : x ≤ 1 / 2 := min_le_left _ _
  refine ⟨(x : ℂ), Complex.ofReal_ne_zero.mpr hx.ne', ?_⟩
  have hnorm : |fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ r * Real.exp (-r * ‖w‖ ^ 2)) (x : ℂ) 1| ≤
      ‖fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ r * Real.exp (-r * ‖w‖ ^ 2)) (x : ℂ)‖ := by
    simpa only [norm_one, mul_one, Real.norm_eq_abs] using
      (fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ r * Real.exp (-r * ‖w‖ ^ 2)) (x : ℂ)).le_opNorm 1
  refine lt_of_lt_of_le ?_ hnorm
  rw [fderiv_quad_rpow_apply hx]
  have h12 : 1 / 2 ≤ 1 - 2 * x ^ 2 := by nlinarith
  have hexp : Real.exp (-1) ≤ Real.exp (-r * x ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hxr : M₀ ≤ x ^ (r - 1) := by
    have hrneg : r - 1 < 0 := sub_neg.mpr hr1
    calc M₀ = (M₀ ^ (1 / (r - 1))) ^ (r - 1) := by
          rw [← Real.rpow_mul hM₀.le, one_div_mul_cancel hrneg.ne, Real.rpow_one]
      _ ≤ x ^ (r - 1) := Real.rpow_le_rpow_of_nonpos hx (min_le_right _ _) hrneg.le
  rw [abs_of_nonneg (by positivity)]
  calc C < max C 0 + 1 := by linarith [le_max_left C 0]
    _ = c * M₀ := by dsimp [M₀]; field_simp
    _ ≤ c * x ^ (r - 1) := by gcongr
    _ = r * x ^ (r - 1) * (1 / 2) * Real.exp (-1) := by dsimp [c]; ring
    _ ≤ r * x ^ (r - 1) * (1 - 2 * x ^ 2) * Real.exp (-r * x ^ 2) := by gcongr

/-! ### Plancherel–Pólya inequalities (3.3)–(3.4) (p. 253) -/

/-- **Equation (3.3), local form (uniform in `(φ, Γ)`):** For any `δ`-separated sequence `Γ`,
any weight with Laplacian upper bound `M`, and any `f` holomorphic on `⋃ γ ∈ Γ, ball γ 1`, the
weighted `ℓ^p` sum on `Γ` is controlled by `C(M, δ, p)` times the weighted `L^p` integral over
`⋃ γ ∈ Γ, ball γ 1`. -/
theorem plancherel_polya_local (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m : ℝ), IsBoundedLapWeight φ μ m M →
      ∀ (Γ : Set ℂ), (∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b) →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (⋃ γ ∈ Γ, ball γ 1) →
        seqNorm φ p Γ f ≤
          C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
            (volume.restrict (⋃ γ ∈ Γ, ball γ 1)) := by
  classical
  set r : ℝ := min (δ / 2) 1
  have hr : 0 < r := lt_min (by positivity) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  obtain ⟨C₀, hC₀, hpt⟩ := exists_local_pointwise_bound M r hM hr hr1
  refine ⟨C₀.toNNReal, fun φ μ m hφ Γ hsep f hf ↦ ?_⟩
  set U : Set ℂ := ⋃ γ ∈ Γ, ball γ 1
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set g : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ z) : ℂ)
  set F : ℂ → ℝ≥0∞ := U.indicator (fun z ↦ ‖g z‖ₑ ^ p.toReal)
  have hg_cont : ContinuousOn g U := hf.continuousOn.mul
    (continuous_ofReal.comp hφ.subharmonic.continuous.neg.rexp).continuousOn
  have hcount : Countable Γ := (BOC.IsSeparated.countable ⟨δ, hδ, hsep⟩).to_subtype
  have hdisj : Pairwise fun a b : Γ ↦ Disjoint (ball (a : ℂ) r) (ball (b : ℂ) r) := fun a b hab ↦
    (BOC.pairwiseDisjoint_ball_of_sep hsep a.2 b.2 (Subtype.coe_ne_coe.mpr hab)).mono
      (ball_subset_ball (min_le_left _ _)) (ball_subset_ball (min_le_left _ _))
  have hsubU : ∀ γ : Γ, ball (γ : ℂ) r ⊆ U := fun γ ↦
    (ball_subset_ball hr1).trans (subset_biUnion_of_mem (u := fun x ↦ ball x 1) γ.2)
  have hterm : ∀ γ : Γ, ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ p.toReal ≤
      ENNReal.ofReal C₀ ^ p.toReal * ∫⁻ w in ball (γ : ℂ) r, F w := fun γ ↦ by
    have h1 := hpt φ μ m hφ p hp hp' γ f (hf.mono (hsubU γ))
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le] at h2
    refine h2.trans_eq ?_
    congr 1
    have hg_meas : AEStronglyMeasurable g (volume.restrict (ball (γ : ℂ) r)) :=
      (hg_cont.mono (hsubU γ)).aestronglyMeasurable measurableSet_ball
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hg_meas, one_div,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    exact setLIntegral_congr_fun measurableSet_ball fun w hw ↦ by simp [F, hsubU γ hw]
  have hsum : ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ p.toReal ≤
      ENNReal.ofReal C₀ ^ p.toReal * ∫⁻ w in U, F w := by
    calc ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ p.toReal
        ≤ ∑' γ : Γ, ENNReal.ofReal C₀ ^ p.toReal * ∫⁻ w in ball (γ : ℂ) r, F w := tsum_le_tsum hterm
      _ = ENNReal.ofReal C₀ ^ p.toReal *
            ∑' γ : Γ, ∫⁻ w in ball (γ : ℂ) r, F w := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C₀ ^ p.toReal * ∫⁻ w in (⋃ γ : Γ, ball (γ : ℂ) r), F w := by
          rw [← lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj]
      _ ≤ ENNReal.ofReal C₀ ^ p.toReal * ∫⁻ w in U, F w := by gcongr; exact iUnion_subset hsubU
  have hg_measU : AEStronglyMeasurable g (volume.restrict U) :=
    hg_cont.aestronglyMeasurable hU_open.measurableSet
  have heLp : ∫⁻ w in U, F w = eLpNorm g p (volume.restrict U) ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hg_measU, one_div,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    exact setLIntegral_congr_fun hU_open.measurableSet fun w hw ↦ by simp [F, hw]
  rw [heLp] at hsum
  simp only [seqNorm, hp', ↓reduceIte]
  have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ← Real.coe_toNNReal C₀ hC₀.le, ENNReal.ofReal_coe_nnreal] at hpow
  exact hpow

private theorem tsum_iUnion_le {n : ℕ} (Γs : Fin n → Set ℂ) (F : ℂ → ℝ≥0∞) :
    ∑' γ : ↥(⋃ i : Fin n, Γs i), F γ ≤ ∑ i : Fin n, ∑' γ : Γs i, F γ := by
  classical
  simp_rw [tsum_subtype]
  have hpt : ∀ z, (⋃ i : Fin n, Γs i).indicator F z ≤ ∑ i : Fin n, (Γs i).indicator F z :=
    fun z ↦ by
      by_cases hz : z ∈ ⋃ i : Fin n, Γs i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        rw [indicator_of_mem hz]
        exact (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans_eq'
          (by rw [indicator_of_mem hi])
      · simp [hz]
  have hcomm : ∀ (s : Finset (Fin n)) (G : Fin n → ℂ → ℝ≥0∞),
      ∑' z, ∑ i ∈ s, G i z = ∑ i ∈ s, ∑' z, G i z := fun s G ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp_rw [Finset.sum_insert hi, tsum_add, ih]
  exact (tsum_le_tsum hpt).trans_eq (hcomm Finset.univ _)

/-- **Equation (3.3), global form (p. 253):** If `Γ` is a finite union of uniformly separated
sequences and `1 ≤ p < ∞`, then `‖f|Γ‖_{φ,p} ≤ C ‖f‖_{φ,p}` for all `f ∈ 𝓕^p_φ`. -/
theorem plancherel_polya {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hΓ : IsFiniteUnionSeparated Γ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f → seqNorm φ p Γ f ≤ C * fockNorm φ p f := by
  obtain ⟨n, Γs, hsep, rfl⟩ := hΓ
  choose δs hδs hsep_s using hsep
  have hloc : ∀ i : Fin n, ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemFock φ p f →
      seqNorm φ p (Γs i) f ≤ C * fockNorm φ p f := fun i ↦ by
    obtain ⟨Cᵢ, hCᵢ⟩ := plancherel_polya_local M (δs i) (hφ.hm.trans_le hφ.hmM) (hδs i) hp hp'
    refine ⟨Cᵢ, fun f hf ↦ ?_⟩
    calc seqNorm φ p (Γs i) f
        ≤ Cᵢ * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p
            (volume.restrict (⋃ γ ∈ Γs i, ball γ 1)) :=
          hCᵢ φ μ m hφ (Γs i) (hsep_s i) f hf.1.differentiableOn
      _ ≤ Cᵢ * fockNorm φ p f := by
          simp only [fockNorm, hp', ↓reduceIte]; gcongr; exact Measure.restrict_le_self
  choose Cs hCs using hloc
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  set C : ℝ≥0 := ((∑ i : Fin n, (Cs i : ℝ) ^ p.toReal) ^ (1 / p.toReal)).toNNReal
  refine ⟨C, fun f hf ↦ ?_⟩
  simp only [seqNorm, hp', ↓reduceIte]
  have hsum : ∑' γ : ↥(⋃ i : Fin n, Γs i), ENNReal.ofReal (‖f γ‖ * Real.exp (-φ γ)) ^ p.toReal ≤
      (∑ i : Fin n, (Cs i : ℝ≥0∞) ^ p.toReal) * fockNorm φ p f ^ p.toReal := by
    refine (tsum_iUnion_le Γs
      (fun z ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p.toReal)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hCs i f hf
    simp only [seqNorm, hp', ↓reduceIte] at hi
    have h1 := ENNReal.rpow_le_rpow hi hq.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at h1
    exact h1
  have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
    ← ENNReal.rpow_mul (fockNorm φ p f), mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow
  refine hpow.trans ?_
  gcongr
  have hsum_real : ∑ i : Fin n, (Cs i : ℝ≥0∞) ^ p.toReal =
      ENNReal.ofReal (∑ i : Fin n, (Cs i : ℝ) ^ p.toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
    congr 1; ext i
    rw [← ENNReal.ofReal_rpow_of_nonneg (Cs i).coe_nonneg hq.le, ENNReal.ofReal_coe_nnreal]
  rw [hsum_real, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (one_div_nonneg.mpr hq.le), ← Real.coe_toNNReal
      ((∑ i : Fin n, (Cs i : ℝ) ^ p.toReal) ^ (1 / p.toReal)) (by positivity),
    ENNReal.ofReal_coe_nnreal]

/-- The pointwise bound hypothesis of Lemma 1 for bounded-Laplacian weights with Laplacian
bound `M`, constant `C_pt`. -/
private def LocalPtBound (M C_pt : ℝ) : Prop :=
  ∀ (ψ : ℂ → ℝ) (ν : Measure ℂ) (m' : ℝ), IsBoundedLapWeight ψ ν m' M →
    ∀ (p' : ℝ≥0∞), 1 ≤ p' → p' ≠ ∞ → ∀ (a : ℂ) (f : ℂ → ℂ),
      DifferentiableOn ℂ f (ball a (1 / 2)) →
      ENNReal.ofReal (‖f a‖ * Real.exp (-ψ a)) ≤
        ENNReal.ofReal C_pt *
          eLpNorm (fun w ↦ f w * (Real.exp (-ψ w) : ℂ)) p' (volume.restrict (ball a (1 / 2)))

/-- The local Lipschitz hypothesis for smooth weights with `|Δψ| ≤ M`, constant `C₁`. -/
private def LocalLipBound (M C₁ : ℝ) : Prop :=
  ∀ (ψ : ℂ → ℝ), ContDiff ℝ 2 ψ → (∀ z, |paperLap ψ z| ≤ M) →
    ∀ (p' : ℝ≥0∞), 1 ≤ p' → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 3) →
      ∀ z ∈ closedBall a 1, ∀ w ∈ closedBall a 1,
        ENNReal.ofReal |‖f w‖ * Real.exp (-ψ w) - ‖f z‖ * Real.exp (-ψ z)| ≤
          ENNReal.ofReal (C₁ * dist w z) * localWeightNorm ψ p' (ball a 3) f

/-- `‖f e^{-ψ}‖_{L^p(U)}^p ≤ ∫_U ‖f e^{-φ}‖ᵖ` when `φ ≤ ψ`. -/
private lemma eLpNorm_rpow_le_lintegral {φ ψ : ℂ → ℝ} {f : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {U : Set ℂ} (hU : MeasurableSet U)
    (hψ_meas : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) (volume.restrict U))
    (hφψ : ∀ ζ, φ ζ ≤ ψ ζ) :
    eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p (volume.restrict U) ^ p.toReal ≤
      ∫⁻ ζ in U, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ p.toReal := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' hp' hψ_meas, one_div,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
  refine setLIntegral_mono' hU fun ζ _ ↦ ?_
  gcongr; rw [← ofReal_norm, ← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  gcongr; linarith [hφψ ζ]

/-- One step of `local_osc_gamma_bound`: the estimate for a smooth weight `ψ ≥ φ`. -/
private lemma local_osc_gamma_step {φ ψ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {C_pt C₁ : ℝ} (hC_pt : 0 < C_pt) (hC₁ : 0 < C₁) (hpt : LocalPtBound M C_pt)
    (hlip : LocalLipBound M C₁) (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_lap : ∀ u, m ≤ paperLap ψ u ∧ paperLap ψ u ≤ M) (hψ_sub : ∀ u, 0 ≤ ψ u - φ u)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) {γ w : ℂ} (hdw : dist w γ ≤ η)
    {f : ℂ → ℂ} (hf : MemFock φ p f)
    (hIγ_ne : ∫⁻ ζ in ball γ 3, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ p.toReal ≠ ∞) :
    ENNReal.ofReal |‖f w‖ ^ p.toReal * Real.exp (-p.toReal * ψ w) -
        ‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * ψ γ)| ≤
      ENNReal.ofReal (p.toReal * C_pt ^ (p.toReal - 1) * C₁ * η) *
        ∫⁻ ζ in ball γ 3, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ p.toReal := by
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := by linarith
  set Iγ := ∫⁻ ζ in ball γ 3, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q
  have hmM : ∀ u, |paperLap ψ u| ≤ M := fun u ↦ abs_le.mpr
    ⟨by linarith [(hψ_lap u).1, hφ.hm, hφ.hmM], (hψ_lap u).2⟩
  have hbw := isBoundedLapWeight_of_contDiff (hψ_cd.of_le (by norm_num)) hφ.hm hφ.hmM hψ_lap
  have hψ_meas : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ))
      (volume.restrict (ball γ 3)) :=
    (hf.1.continuous.mul
      (continuous_ofReal.comp hψ_cd.continuous.neg.rexp)).aestronglyMeasurable
  have heLp_le : eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p
      (volume.restrict (ball γ 3)) ^ q ≤ Iγ :=
    eLpNorm_rpow_le_lintegral hp hp' measurableSet_ball hψ_meas fun ζ ↦ by
      linarith [hψ_sub ζ]
  have heLp_lt :
      eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p (volume.restrict (ball γ 3)) ≠ ∞ := by
    have hpow := ENNReal.rpow_le_rpow heLp_le (one_div_nonneg.mpr hq0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hpow
    exact (hpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hIγ_ne)).ne
  set B := (eLpNorm (fun ζ ↦ f ζ * (Real.exp (-ψ ζ) : ℂ)) p
    (volume.restrict (ball γ 3))).toReal
  have hpt_u : ∀ u, ball u (1 / 2) ⊆ ball γ 3 →
      ‖f u‖ * Real.exp (-ψ u) ≤ C_pt * B := fun u hu ↦ by
    have h1 := (hpt ψ _ m hbw p hp hp' u f hf.1.differentiableOn).trans
      (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ (Measure.restrict_mono hu le_rfl))
        zero_le)
    rwa [← ENNReal.ofReal_toReal heLp_lt, ← ENNReal.ofReal_mul hC_pt.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hlip_wγ : |‖f w‖ * Real.exp (-ψ w) - ‖f γ‖ * Real.exp (-ψ γ)| ≤ C₁ * η * B := by
    have h1 := hlip ψ (hψ_cd.of_le (by norm_num)) hmM p hp γ f hf.1.differentiableOn
      γ (mem_closedBall_self zero_le_one) w (by rw [mem_closedBall]; linarith)
    simp only [localWeightNorm, hp', ↓reduceIte] at h1
    rw [← ENNReal.ofReal_toReal heLp_lt, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact h1.trans (by gcongr)
  have hrpow : ∀ u, ‖f u‖ ^ q * Real.exp (-q * ψ u) = (‖f u‖ * Real.exp (-ψ u)) ^ q := fun u ↦ by
    rw [Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
  have hBq_le : B ^ q ≤ Iγ.toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le,
      ENNReal.ofReal_toReal heLp_lt, ENNReal.ofReal_toReal hIγ_ne]
    exact heLp_le
  rw [hrpow w, hrpow γ]
  have hreal := abs_rpow_sub_rpow_le_of_le (a := ‖f w‖ * Real.exp (-ψ w))
    (b := ‖f γ‖ * Real.exp (-ψ γ)) (C := C_pt) (K := C₁ * η) hq (by positivity) (by positivity)
    ENNReal.toReal_nonneg hC_pt (by positivity)
    (hpt_u w (fun ζ hζ ↦ by rw [mem_ball] at hζ ⊢; linarith [dist_triangle ζ w γ]))
    (hpt_u γ (ball_subset_ball (by norm_num))) hlip_wγ hBq_le
  calc ENNReal.ofReal |(‖f w‖ * Real.exp (-ψ w)) ^ q - (‖f γ‖ * Real.exp (-ψ γ)) ^ q|
      ≤ ENNReal.ofReal (q * C_pt ^ (q - 1) * (C₁ * η) * Iγ.toReal) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (q * C_pt ^ (q - 1) * C₁ * η) * Iγ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hIγ_ne]
        ring_nf

private theorem local_osc_gamma_bound {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {C_pt C₁ : ℝ} (hC_pt : 0 < C_pt) (hC₁ : 0 < C₁)
    (hpt : ∀ (ψ : ℂ → ℝ) (ν : Measure ℂ) (m' : ℝ), IsBoundedLapWeight ψ ν m' M →
      ∀ (p' : ℝ≥0∞), 1 ≤ p' → p' ≠ ∞ → ∀ (a : ℂ) (f : ℂ → ℂ),
        DifferentiableOn ℂ f (ball a (1 / 2)) →
        ENNReal.ofReal (‖f a‖ * Real.exp (-ψ a)) ≤
          ENNReal.ofReal C_pt *
            eLpNorm (fun w ↦ f w * (Real.exp (-ψ w) : ℂ)) p' (volume.restrict (ball a (1 / 2))))
    (hlip : ∀ (ψ : ℂ → ℝ), ContDiff ℝ 2 ψ → (∀ z, |paperLap ψ z| ≤ M) →
      ∀ (p' : ℝ≥0∞), 1 ≤ p' → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 3) →
        ∀ z ∈ closedBall a 1, ∀ w ∈ closedBall a 1,
          ENNReal.ofReal |‖f w‖ * Real.exp (-ψ w) - ‖f z‖ * Real.exp (-ψ z)| ≤
            ENNReal.ofReal (C₁ * dist w z) * localWeightNorm ψ p' (ball a 3) f)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) {γ w : ℂ} (hdw : dist w γ ≤ η)
    {f : ℂ → ℂ} (hf : MemFock φ p f) :
    ENNReal.ofReal |‖f w‖ ^ p.toReal * Real.exp (-p.toReal * φ w) -
        ‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * φ γ)| ≤
      ENNReal.ofReal (p.toReal * C_pt ^ (p.toReal - 1) * C₁ * η) *
        ∫⁻ ζ in ball γ 3, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ p.toReal := by
  set q := p.toReal
  have hq : 1 ≤ q := ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set Iγ := ∫⁻ ζ in ball γ 3, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q
  have hφ_meas : AEStronglyMeasurable (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ))
      (volume.restrict (ball γ 3)) :=
    (hf.1.continuous.mul
      (continuous_ofReal.comp hφ.subharmonic.continuous.neg.rexp)).aestronglyMeasurable
  have hIγ_le : Iγ ≤ fockNorm φ p f ^ q := by
    have h1 := eLpNorm_mono_measure (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ))
      (Measure.restrict_le_self (μ := volume) (s := ball γ 3)) (p := p)
    have h2 := ENNReal.rpow_le_rpow h1 hq0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hφ_meas, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one] at h2
    simpa [fockNorm, hp', Iγ] using h2
  have hIγ_ne : Iγ ≠ ∞ := (hIγ_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq0.le hf.2.ne)).ne
  obtain ⟨ψ, _, _, hψ_cd, hψ_lap, hψ_sub, hψ_lim⟩ := exists_mollify_seq hφ
  have hstep : ∀ n, ENNReal.ofReal |‖f w‖ ^ q * Real.exp (-q * ψ n w) -
      ‖f γ‖ ^ q * Real.exp (-q * ψ n γ)| ≤
      ENNReal.ofReal (q * C_pt ^ (q - 1) * C₁ * η) * Iγ := fun n ↦
    local_osc_gamma_step hφ hp hp' hC_pt hC₁ hpt hlip (hψ_cd n) (hψ_lap n)
      (fun u ↦ (hψ_sub n u).1) hη0 hη1 hdw hf hIγ_ne
  have hlhs : Tendsto (fun n ↦ ENNReal.ofReal |‖f w‖ ^ q * Real.exp (-q * ψ n w) -
      ‖f γ‖ ^ q * Real.exp (-q * ψ n γ)|) atTop
      (𝓝 (ENNReal.ofReal |‖f w‖ ^ q * Real.exp (-q * φ w) -
        ‖f γ‖ ^ q * Real.exp (-q * φ γ)|)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_const_nhds.mul (tendsto_const_nhds.mul (hψ_lim w)).rexp).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hψ_lim γ)).rexp)).abs)
  exact le_of_tendsto hlhs (Eventually.of_forall hstep)

/-- **Equation (3.4), oscillation-sum form (p. 253):** For a uniformly separated `Γ` and
`1 ≤ p < ∞`, perturbing each `γ ∈ Γ` to `q γ` within distance `η ≤ 1/2` satisfies
`∑_γ ||f(q γ)|^p e^{-pφ(q γ)} - |f(γ)|^p e^{-pφ(γ)}| ≤ C · η · ‖f‖^p_{φ,p}`. -/
theorem local_oscillation_sum {φ : ℂ → ℝ} {μ : Measure ℂ} {m M δ : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ}
    (hδ : 0 < δ) (hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ), 0 ≤ η → η ≤ 1 / 2 → ∀ (q : Γ → ℂ),
      (∀ γ : Γ, dist (q γ) γ ≤ η) → ∀ f : ℂ → ℂ, MemFock φ p f →
        ∑' γ : Γ, ENNReal.ofReal
          |‖f (q γ)‖ ^ p.toReal * Real.exp (-p.toReal * φ (q γ)) -
            ‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * φ γ)| ≤
          ENNReal.ofReal (C * η) * fockNorm φ p f ^ p.toReal := by
  have hM : 0 < M := hφ.hm.trans_le hφ.hmM
  obtain ⟨C_pt, hC_pt, hpt⟩ := exists_local_pointwise_bound M (1 / 2) hM (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, hlip⟩ := local_contDiff_lipschitz M hM
  obtain ⟨N, hN⟩ := (BOC.IsSeparated.exists_tsum_lintegral_ball_le ⟨δ, hδ, hsep⟩ 3)
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set C₂ := p.toReal * C_pt ^ (p.toReal - 1) * C₁
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨max (N : ℝ) 1 * C₂, by positivity, fun η hη0 hη1 qmap hqmap f hf ↦ ?_⟩
  set F : ℂ → ℝ≥0∞ := fun ζ ↦ ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ p.toReal
  have hcont : Continuous fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ) :=
    hf.1.continuous.mul (continuous_ofReal.comp hφ.subharmonic.continuous.neg.rexp)
  have hF_meas : Measurable F := by
    have heq : F = fun ζ ↦ ENNReal.ofReal (‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ ^ p.toReal) := by
      ext ζ; dsimp only [F]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (hcont.norm.measurable.pow_const p.toReal)
  calc ∑' γ : Γ, ENNReal.ofReal
        |‖f (qmap γ)‖ ^ p.toReal * Real.exp (-p.toReal * φ (qmap γ)) -
          ‖f γ‖ ^ p.toReal * Real.exp (-p.toReal * φ γ)|
      ≤ ∑' γ : Γ, ENNReal.ofReal (C₂ * η) * ∫⁻ ζ in ball (γ : ℂ) 3, F ζ :=
        tsum_le_tsum fun γ ↦
          local_osc_gamma_bound hφ hp hp' hC_pt hC₁ hpt hlip hη0 hη1 (hqmap γ) hf
    _ = ENNReal.ofReal (C₂ * η) * ∑' γ : Γ, ∫⁻ ζ in ball (γ : ℂ) 3, F ζ := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (C₂ * η) * ((N : ℝ≥0∞) * ∫⁻ ζ, F ζ) := by gcongr; exact hN F hF_meas
    _ = (ENNReal.ofReal (N : ℝ) * ENNReal.ofReal (C₂ * η)) * fockNorm φ p f ^ p.toReal := by
        have hvol : ∫⁻ ζ, F ζ = fockNorm φ p f ^ p.toReal := by
          simp only [fockNorm, hp', ↓reduceIte]
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hcont.aestronglyMeasurable, one_div,
            ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
        rw [hvol, ENNReal.ofReal_natCast]; ring
    _ ≤ ENNReal.ofReal (max (N : ℝ) 1 * C₂ * η) * fockNorm φ p f ^ p.toReal := by
        gcongr
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [le_max_left (N : ℝ) 1, mul_nonneg hC₂.le hη0])

/-! ### Completeness and Montel normal families -/

private theorem fock_tsum_converges_locallyUniformly {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {fs : ℕ → ℂ → ℂ} (hfs : ∀ k, MemFock φ p (fs k))
    (hsum : (∑' k, fockNorm φ p (fs k)) < ∞) :
    (∀ z : ℂ, Summable fun k ↦ ‖fs k z‖) ∧
      TendstoLocallyUniformly (fun N z ↦ ∑ k ∈ Finset.range N, fs k z)
        (fun z ↦ ∑' k, fs k z) atTop := by
  obtain ⟨C₀, hC₀, hpt⟩ := lemma1_pointwise M (hφ.hm.trans_le hφ.hmM)
  have hsumm_norm : Summable fun k ↦ (fockNorm φ p (fs k)).toReal :=
    ENNReal.summable_toReal hsum.ne
  have hne_top : ∀ k, fockNorm φ p (fs k) ≠ ∞ := fun k ↦ (hfs k).2.ne
  have hpt_bound : ∀ k z, ‖fs k z‖ ≤ C₀ * Real.exp (φ z) * (fockNorm φ p (fs k)).toReal := by
    intro k z
    have hk := hpt φ μ m hφ p hp (fs k) (hfs k) z
    rw [← ENNReal.ofReal_toReal (hne_top k), ← ENNReal.ofReal_mul hC₀.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hk
    calc ‖fs k z‖ = (‖fs k z‖ * Real.exp (-φ z)) * Real.exp (φ z) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (C₀ * (fockNorm φ p (fs k)).toReal) * Real.exp (φ z) := by gcongr
      _ = C₀ * Real.exp (φ z) * (fockNorm φ p (fs k)).toReal := by ring
  have hcompact : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, fs k z)
        (fun z ↦ ∑' k, fs k z) atTop K := fun K hK ↦ by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφ.subharmonic.continuous.rexp.continuousOn
    refine tendstoUniformlyOn_tsum_nat (hsumm_norm.mul_left (C₀ * max B 0)) fun k z hz ↦ ?_
    have hexp : Real.exp (φ z) ≤ max B 0 :=
      (by simpa [abs_of_pos (Real.exp_pos _)] using hB z hz : Real.exp (φ z) ≤ B).trans
        (le_max_left _ _)
    exact (hpt_bound k z).trans (by gcongr)
  exact ⟨fun z ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hpt_bound k z)
    (hsumm_norm.mul_left (C₀ * Real.exp (φ z))),
    tendstoLocallyUniformly_iff_forall_isCompact.mpr hcompact⟩

/-- Absolute series convergence in `𝓕^p_φ` (`1 ≤ p ≤ ∞`): if `∑' k, ‖f k‖_{φ,p} < ∞` with
`f k ∈ 𝓕^p_φ`, then `z ↦ ∑' k, f k z` defines an entire function in `𝓕^p_φ` with norm at most
`∑' k, ‖f k‖_{φ,p}`, and partial sums converge locally uniformly. -/
theorem fock_tsum_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {fs : ℕ → ℂ → ℂ} (hfs : ∀ k, MemFock φ p (fs k))
    (hsum : (∑' k, fockNorm φ p (fs k)) < ∞) :
    MemFock φ p (fun z ↦ ∑' k, fs k z) ∧
      fockNorm φ p (fun z ↦ ∑' k, fs k z) ≤ ∑' k, fockNorm φ p (fs k) ∧
      TendstoLocallyUniformly (fun N z ↦ ∑ k ∈ Finset.range N, fs k z)
        (fun z ↦ ∑' k, fs k z) atTop := by
  obtain ⟨hsumm_pt, hloc⟩ := fock_tsum_converges_locallyUniformly hφ hp hfs hsum
  set S : ℕ → ℂ → ℂ := fun N z ↦ ∑ k ∈ Finset.range N, fs k z
  set S_lim : ℂ → ℂ := fun z ↦ ∑' k, fs k z
  have hdiff_S : ∀ N, Differentiable ℂ (S N) := fun N ↦
    Differentiable.fun_sum fun k _ ↦ (hfs k).1
  have hdiff_lim : Differentiable ℂ S_lim := by
    rw [← differentiableOn_univ]
    exact hloc.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦ (hdiff_S N).differentiableOn) isOpen_univ
  have hnorm_le : fockNorm φ p S_lim ≤ ∑' k, fockNorm φ p (fs k) := by
    by_cases hp_inf : p = ∞
    · simp only [fockNorm, hp_inf, ↓reduceIte]
      refine iSup_le fun z ↦ ?_
      have hsumm_w : Summable fun k ↦ ‖fs k z‖ * Real.exp (-φ z) := (hsumm_pt z).mul_right _
      have hle : ‖S_lim z‖ * Real.exp (-φ z) ≤ ∑' k, ‖fs k z‖ * Real.exp (-φ z) := by
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hsumm_pt z)) (Real.exp_pos _).le
      calc ENNReal.ofReal (‖S_lim z‖ * Real.exp (-φ z))
          ≤ ENNReal.ofReal (∑' k, ‖fs k z‖ * Real.exp (-φ z)) := ENNReal.ofReal_le_ofReal hle
        _ = ∑' k, ENNReal.ofReal (‖fs k z‖ * Real.exp (-φ z)) :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_w
        _ ≤ ∑' k, ⨆ w, ENNReal.ofReal (‖fs k w‖ * Real.exp (-φ w)) :=
            tsum_le_tsum fun k ↦ le_iSup (fun w ↦ ENNReal.ofReal (‖fs k w‖ * Real.exp (-φ w))) z
    · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_inf
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hexp_c : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
        continuous_ofReal.comp hφ.subharmonic.continuous.neg.rexp
      have hS_norm : ∀ N, fockNorm φ p (S N) ≤ ∑ k ∈ Finset.range N, fockNorm φ p (fs k) := by
        intro N
        induction N with
        | zero => simp [fockNorm, hp_inf, S]
        | succ N ih =>
          simp only [fockNorm, hp_inf, ↓reduceIte] at ih ⊢
          rw [Finset.sum_range_succ]
          have heq : (fun z ↦ S (N + 1) z * (Real.exp (-φ z) : ℂ)) =
              (fun z ↦ S N z * (Real.exp (-φ z) : ℂ)) +
              (fun z ↦ fs N z * (Real.exp (-φ z) : ℂ)) := by
            ext z; simp [S, Finset.sum_range_succ, add_mul]
          rw [heq]
          exact (eLpNorm_add_le hp).trans (add_le_add ih le_rfl)
      have hS_pow : ∀ N, ∫⁻ z, ‖S N z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal ≤
          (∑' k, fockNorm φ p (fs k)) ^ p.toReal := fun N ↦ by
        have h1 : fockNorm φ p (S N) ≤ ∑' k, fockNorm φ p (fs k) :=
          (hS_norm N).trans (sum_le_tsum (Finset.range N))
        have h2 := ENNReal.rpow_le_rpow h1 hq.le
        have hm : AEStronglyMeasurable (fun z ↦ S N z * (Real.exp (-φ z) : ℂ)) volume :=
          ((hdiff_S N).continuous.mul hexp_c).aestronglyMeasurable
        rwa [show fockNorm φ p (S N) =
            eLpNorm (fun z ↦ S N z * (Real.exp (-φ z) : ℂ)) p volume from
              by simp [fockNorm, hp_inf],
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hm, one_div, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at h2
      have hmeas : ∀ N, Measurable fun z ↦ ‖S N z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal := fun N ↦
        (continuous_eNorm.comp ((hdiff_S N).continuous.mul hexp_c)).measurable.pow_const p.toReal
      have hlim_pt : ∀ z, Tendsto (fun N ↦ ‖S N z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal) atTop
          (𝓝 (‖S_lim z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal)) := fun z ↦ by
        have hS_tendsto : Tendsto (fun N ↦ S N z) atTop (𝓝 (S_lim z)) :=
          (Summable.of_norm (hsumm_pt z)).hasSum.tendsto_sum_nat
        exact (ENNReal.continuous_rpow_const.tendsto _).comp
          ((continuous_eNorm.tendsto _).comp (hS_tendsto.mul_const _))
      have hfatou : ∫⁻ z, ‖S_lim z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal ≤
          (∑' k, fockNorm φ p (fs k)) ^ p.toReal :=
        calc ∫⁻ z, ‖S_lim z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal
            = ∫⁻ z, liminf (fun N ↦ ‖S N z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal) atTop := by
              congr 1; ext z; exact (hlim_pt z).liminf_eq.symm
          _ ≤ liminf (fun N ↦ ∫⁻ z, ‖S N z * (Real.exp (-φ z) : ℂ)‖ₑ ^ p.toReal) atTop :=
              lintegral_liminf_le hmeas
          _ ≤ (∑' k, fockNorm φ p (fs k)) ^ p.toReal :=
              liminf_le_of_frequently_le' (Eventually.of_forall hS_pow).frequently
      have hpow := ENNReal.rpow_le_rpow hfatou (one_div_nonneg.mpr hq.le)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow
      have hm_lim : AEStronglyMeasurable (fun z ↦ S_lim z * (Real.exp (-φ z) : ℂ)) volume :=
        (hdiff_lim.continuous.mul hexp_c).aestronglyMeasurable
      rwa [show fockNorm φ p S_lim =
          eLpNorm (fun z ↦ S_lim z * (Real.exp (-φ z) : ℂ)) p volume from
            by simp [fockNorm, hp_inf],
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hm_lim]
  exact ⟨⟨hdiff_lim, hnorm_le.trans_lt hsum⟩, hnorm_le, hloc⟩

private theorem uniform_bound_and_lipschitz_on_closedBall {φs : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ}
    (hφs : TendstoLocallyUniformly φs ψ atTop) (hψ : Continuous ψ)
    {fs : ℕ → ℂ → ℂ} (hfs : ∀ j, Differentiable ℂ (fs j))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ j z, ‖fs j z‖ ≤ C * Real.exp (φs j z)) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ j, ∀ z ∈ closedBall (0 : ℂ) n, ‖fs j z‖ ≤ M) ∧
      (∀ j, ∀ z ∈ closedBall (0 : ℂ) n, ∀ w ∈ closedBall (0 : ℂ) n,
        ‖fs j z - fs j w‖ ≤ M * dist z w) := by
  set K := closedBall (0 : ℂ) (n + 1 : ℝ)
  have hK : IsCompact K := isCompact_closedBall 0 _
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  have hB' : ∀ z ∈ K, ψ z ≤ B := fun z hz ↦ (le_abs_self _).trans (hB z hz)
  have hunif : TendstoUniformlyOn φs ψ atTop K :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hφs) K hK
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos)
  have htail : ∀ j ≥ J, ∀ z ∈ K, ‖fs j z‖ ≤ C * Real.exp (B + 1) := fun j hj z hz ↦ by
    have hφ_le : φs j z ≤ B + 1 := by
      have := (abs_lt.mp (by simpa [Real.dist_eq] using hJ j hj z hz)).1; linarith [hB' z hz]
    exact (hC j z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hφ_le) hC0)
  have hhead : ∀ j, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ z ∈ K, ‖fs j z‖ ≤ Mj := fun j ↦ by
    obtain ⟨Mj, hMj⟩ := hK.exists_bound_of_continuousOn (hfs j).continuous.continuousOn
    exact ⟨max Mj 0, le_max_right _ _, fun z hz ↦ (hMj z hz).trans (le_max_left _ _)⟩
  choose Ms hMs0 hMs using hhead
  set M := C * Real.exp (B + 1) + ∑ j ∈ Finset.range J, Ms j
  have hM0 : 0 ≤ M := add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hMs0 j)
  have hMK : ∀ j, ∀ z ∈ K, ‖fs j z‖ ≤ M := fun j z hz ↦ by
    by_cases hj : J ≤ j
    · exact (htail j hj z hz).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hMs0 i))
    · exact (hMs j z hz).trans ((Finset.single_le_sum (fun i _ ↦ hMs0 i)
        (Finset.mem_range.mpr (not_le.mp hj))).trans (le_add_of_nonneg_left (by positivity)))
  refine ⟨M, hM0, fun j z hz ↦ hMK j z (closedBall_subset_closedBall (by linarith) hz),
    fun j z hz w hw ↦ ?_⟩
  have hderiv : ∀ u ∈ closedBall (0 : ℂ) n, ‖deriv (fs j) u‖ ≤ M := fun u hu ↦ by
    have hcl : closedBall u 1 ⊆ K := fun ζ hζ ↦ by
      rw [mem_closedBall] at hu hζ ⊢; linarith [dist_triangle ζ u 0]
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
      (hfs j).differentiableOn.diffContOnCl (fun ζ hζ ↦ hMK j ζ (hcl (sphere_subset_closedBall hζ)))
  simpa [dist_eq_norm] using
    (convex_closedBall (0 : ℂ) n).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ ↦ (hfs j u).hasDerivAt.hasFDerivAt.hasFDerivWithinAt)
      (fun u hu ↦ by simpa using hderiv u hu) hw hz

private theorem exists_subseq_tendstoUniformlyOn_closedBall {fs : ℕ → ℂ → ℂ}
    (hfs : ∀ j, Differentiable ℂ (fs j)) (n : ℕ) {M : ℝ}
    (hDn : ∀ j, ∀ z ∈ closedBall (0 : ℂ) n, ‖fs j z‖ ≤ M)
    (hLip : ∀ j, ∀ z ∈ closedBall (0 : ℂ) n, ∀ w ∈ closedBall (0 : ℂ) n,
      ‖fs j z - fs j w‖ ≤ M * dist z w) (τ : ℕ → ℕ) :
    ∃ (ρ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ρ ∧
      TendstoUniformlyOn (fun j ↦ fs (τ (ρ j))) g atTop (closedBall (0 : ℂ) n) := by
  let α := ↥(closedBall (0 : ℂ) n)
  have : CompactSpace α := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 n)
  let seq : ℕ → BoundedContinuousFunction α ℂ := fun j ↦
    ⟨⟨fun x ↦ fs (τ j) x.1, (hfs (τ j)).continuous.comp continuous_subtype_val⟩,
      2 * M, fun x y ↦ by
        rw [dist_eq_norm]
        calc ‖fs (τ j) x.1 - fs (τ j) y.1‖ ≤ ‖fs (τ j) x.1‖ + ‖fs (τ j) y.1‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hDn (τ j) x.1 x.2) (hDn (τ j) y.1 y.2)
          _ = 2 * M := by ring⟩
  have hin : ∀ (f : BoundedContinuousFunction α ℂ) (x : α),
      f ∈ Set.range seq → f x ∈ closedBall (0 : ℂ) M := by
    rintro _ x ⟨j, rfl⟩; simpa [seq, mem_closedBall] using hDn (τ j) x.1 x.2
  have heq : Equicontinuous ((↑) : Set.range seq → α → ℂ) := by
    have hmul : Tendsto (fun t : ℝ ↦ M * t) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ M * t) hmul _ fun x y f ↦ ?_
    obtain ⟨f_val, ⟨j, rfl⟩⟩ := f
    exact (dist_eq_norm _ _).trans_le (hLip (τ j) x.1 x.2 y.1 y.2)
  have hcomp : IsCompact (closure (Set.range seq)) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall 0 M) (isCompact_closedBall 0 M)
      (Set.range seq) hin heq
  obtain ⟨lim, _, ρ, hρ, hlim⟩ := hcomp.isSeqCompact fun j ↦ subset_closure (Set.mem_range_self j)
  let g : ℂ → ℂ := Function.extend Subtype.val lim (fun _ ↦ 0)
  have hg : TendstoUniformlyOn (fun j ↦ fs (τ (ρ j))) g atTop (closedBall (0 : ℂ) n) := by
    have hu := (Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hu ε hε] with j hj z hz
    simpa [g, seq, Subtype.val_injective.extend_apply lim (fun _ ↦ 0) ⟨z, hz⟩] using hj ⟨z, hz⟩
  exact ⟨ρ, g, hρ, hg⟩

/-- Montel compactness for weighted entire functions: if `φ_j → ψ` locally uniformly and
`‖f_j z‖ ≤ C e^{φ_j z}` for entire `f_j`, then a subsequence converges locally uniformly to an
entire `f` with `‖f z‖ ≤ C e^{ψ z}`. -/
theorem exists_subseq_tendstoLocallyUniformly_fock {φs : ℕ → ℂ → ℝ} {ψ : ℂ → ℝ}
    (hφs : TendstoLocallyUniformly φs ψ atTop) (hψ : Continuous ψ)
    {fs : ℕ → ℂ → ℂ} (hfs : ∀ j, Differentiable ℂ (fs j))
    {C : ℝ} (hC : ∀ j z, ‖fs j z‖ ≤ C * Real.exp (φs j z)) :
    ∃ (σ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono σ ∧ Differentiable ℂ f ∧
      TendstoLocallyUniformly (fun j ↦ fs (σ j)) f atTop ∧
      ∀ z, ‖f z‖ ≤ C * Real.exp (ψ z) := by
  by_cases hC0 : C < 0
  · exfalso
    have h0 : 0 ≤ C * Real.exp (φs 0 0) := (norm_nonneg _).trans (hC 0 0)
    linarith [mul_neg_of_neg_of_pos hC0 (Real.exp_pos (φs 0 0))]
  have hC_nn : 0 ≤ C := not_lt.mp hC0
  have hstep : ∀ (n : ℕ) (τ : ℕ → ℕ), ∃ (ρ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ρ ∧
      TendstoUniformlyOn (fun j ↦ fs (τ (ρ j))) g atTop (closedBall (0 : ℂ) n) := fun n τ ↦ by
    obtain ⟨M, _, hDn, hLip⟩ :=
      uniform_bound_and_lipschitz_on_closedBall hφs hψ hfs hC_nn hC n
    exact exists_subseq_tendstoUniformlyOn_closedBall hfs n hDn hLip τ
  choose next_ρ next_g next_mono next_unif using hstep
  let τ : ℕ → ℕ → ℕ := Nat.rec (next_ρ 0 id) (fun n τn ↦ τn ∘ next_ρ (n + 1) τn)
  have hτ_mono : ∀ n, StrictMono (τ n) := fun n ↦ by
    induction n with
    | zero => exact next_mono 0 id
    | succ n ih => exact ih.comp (next_mono (n + 1) (τ n))
  let σ : ℕ → ℕ := fun k ↦ τ k k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 : τ k k < τ k (k + 1) := hτ_mono k (Nat.lt_succ_self k)
    have h2 : k + 1 ≤ next_ρ (k + 1) (τ k) (k + 1) := (next_mono (k + 1) (τ k)).id_le (k + 1)
    exact h1.trans_le ((hτ_mono k).monotone h2)
  have htail : ∀ n k, n ≤ k → ∃ i ≥ k, τ k k = τ n i := by
    have aux : ∀ k n, n ≤ k → ∀ j ≥ k, ∃ i ≥ j, τ k j = τ n i := by
      intro k
      induction k with
      | zero =>
        intro n hn j _
        obtain rfl : n = 0 := by omega
        exact ⟨j, le_rfl, rfl⟩
      | succ k ih =>
        intro n hn j hj
        rcases eq_or_lt_of_le hn with rfl | hnk
        · exact ⟨j, le_rfl, rfl⟩
        · have hj' : j ≤ next_ρ (k + 1) (τ k) j := (next_mono (k + 1) (τ k)).id_le j
          obtain ⟨i, hi, heq⟩ := ih n (by omega) (next_ρ (k + 1) (τ k) j) (by omega)
          exact ⟨i, hj'.trans hi, heq⟩
    exact fun n k hn ↦ aux k n hn k le_rfl
  let f : ℂ → ℂ := fun z ↦ limUnder atTop (fun k ↦ fs (σ k) z)
  have hσ_unif : ∀ n : ℕ, TendstoUniformlyOn (fun k ↦ fs (σ k)) f atTop (closedBall (0 : ℂ) n) := by
    intro n
    let gn : ℂ → ℂ := match n with | 0 => next_g 0 id | m + 1 => next_g (m + 1) (τ m)
    have hτn : TendstoUniformlyOn (fun j ↦ fs (τ n j)) gn atTop (closedBall (0 : ℂ) n) := by
      cases n with
      | zero => exact next_unif 0 id
      | succ m => exact next_unif (m + 1) (τ m)
    have hgn : TendstoUniformlyOn (fun k ↦ fs (σ k)) gn atTop (closedBall (0 : ℂ) n) := by
      rw [Metric.tendstoUniformlyOn_iff] at hτn ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hτn ε hε)
      refine eventually_atTop.mpr ⟨max K n, fun k hk z hz ↦ ?_⟩
      obtain ⟨i, hi, heq⟩ := htail n k (le_trans (le_max_right _ _) hk)
      rw [show σ k = τ n i from heq]
      exact hK i (le_trans (le_trans (le_max_left _ _) hk) hi) z hz
    exact hgn.congr_right fun z hz ↦ (hgn.tendsto_at hz).limUnder_eq.symm
  have hloc : TendstoLocallyUniformly (fun k ↦ fs (σ k)) f atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact (hσ_unif n).mono (hKR.trans (closedBall_subset_closedBall hn))
  have hdiff : Differentiable ℂ f := by
    rw [← differentiableOn_univ]
    exact hloc.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun k ↦ (hfs (σ k)).differentiableOn) isOpen_univ
  have hpt : ∀ z, ‖f z‖ ≤ C * Real.exp (ψ z) := fun z ↦ by
    have hf_z : Tendsto (fun k ↦ ‖fs (σ k) z‖) atTop (𝓝 ‖f z‖) :=
      (hloc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).norm
    have hφ_z : Tendsto (fun k ↦ C * Real.exp (φs (σ k) z)) atTop (𝓝 (C * Real.exp (ψ z))) :=
      tendsto_const_nhds.mul
        ((hφs.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).comp hσ_mono.tendsto_atTop).rexp
    exact le_of_tendsto_of_tendsto hf_z hφ_z (Eventually.of_forall fun k ↦ hC (σ k) z)
  exact ⟨σ, f, hσ_mono, hdiff, hloc, hpt⟩

end BD
