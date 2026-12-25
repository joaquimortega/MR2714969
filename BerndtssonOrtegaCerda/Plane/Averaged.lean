/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Plane.Sampling
import BerndtssonOrtegaCerda.Plane.Interpolation

/-!
# M14 — Theorem 2: averaged density conditions in `ℂ`

See `blueprint/M14_AveragedPlane.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- `φ_r(z) = (πr²)⁻¹ ∫_{|w|<r} φ(z + w) dm(w)`. -/
def phiAvg (φ : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball (0 : ℂ) r, φ (z + w)
/-! ### Auxiliary: parametric integrals over a fixed ball -/

section BallIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem integrableOn_ball_of_continuous {f : ℂ → E} (hf : Continuous f) (z : ℂ) (r : ℝ) :
    IntegrableOn f (ball z r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall

/-- Translating a set integral over a ball. -/
theorem setIntegral_ball_zero_add (f : ℂ → E) (z : ℂ) (r : ℝ) :
    ∫ w in ball (0 : ℂ) r, f (z + w) = ∫ ζ in ball z r, f ζ := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self ((ball z r).indicator f) z]
  congr 1
  ext w
  simp only [indicator, mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left]

theorem continuous_integral_ball_add {f : ℂ → E} (hf : Continuous f) (r : ℝ) :
    Continuous (fun z ↦ ∫ w in ball (0 : ℂ) r, f (z + w)) := by
  have hae : ball (0 : ℂ) r =ᵐ[volume] closedBall (0 : ℂ) r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have : (fun z ↦ ∫ w in ball (0 : ℂ) r, f (z + w)) =
      fun z ↦ ∫ w in closedBall (0 : ℂ) r, f (z + w) :=
    funext fun z ↦ setIntegral_congr_set hae
  rw [this]
  exact continuous_parametric_integral_of_continuous (f := fun z w ↦ f (z + w))
    (hf.comp continuous_add) (isCompact_closedBall 0 r)

/-- Differentiation under the integral sign over a fixed ball. -/
theorem hasFDerivAt_integral_ball_add {f : ℂ → E} (hf : ContDiff ℝ 1 f) (r : ℝ) (z₀ : ℂ) :
    HasFDerivAt (fun z ↦ ∫ w in ball (0 : ℂ) r, f (z + w))
      (∫ w in ball (0 : ℂ) r, fderiv ℝ f (z₀ + w)) z₀ := by
  have hfc : Continuous f := hf.continuous
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ closedBall z₀ (1 + r), ‖fderiv ℝ f x‖ ≤ C :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn hdf.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (ball (0 : ℂ) r)) (F := fun z w ↦ f (z + w))
    (F' := fun z w ↦ fderiv ℝ f (z + w)) (s := ball z₀ 1) (bound := fun _ ↦ C)
    (ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun z ↦
      (hfc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact integrableOn_ball_of_continuous (hfc.comp (continuous_const.add continuous_id)) 0 r
  · exact (hdf.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_ball fun w hw x hx ↦ hC _ ?_
    rw [mem_ball, dist_zero_right] at hw
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall, dist_eq_norm, show x + w - z₀ = (x - z₀) + w by ring]
    exact (norm_add_le _ _).trans (by linarith)
  · exact integrableOn_const
  · exact Filter.Eventually.of_forall fun w x _ ↦
      (hasFDerivAt_comp_add_right w).mpr (hdiff (x + w)).hasFDerivAt

theorem fderiv_integral_ball_add {f : ℂ → E} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    fderiv ℝ (fun z ↦ ∫ w in ball (0 : ℂ) r, f (z + w)) =
      fun z ↦ ∫ w in ball (0 : ℂ) r, fderiv ℝ f (z + w) :=
  funext fun z ↦ (hasFDerivAt_integral_ball_add hf r z).fderiv

/-- Evaluating a ball integral of continuous linear maps (stated generically, which avoids
instance-synthesis problems for iterated spaces of linear maps). -/
theorem integral_ball_clm_apply {f : ℂ → ℂ →L[ℝ] E} (hf : Continuous f) (z : ℂ) (r : ℝ)
    (v : ℂ) : (∫ w in ball (0 : ℂ) r, f (z + w)) v = ∫ w in ball (0 : ℂ) r, f (z + w) v :=
  ContinuousLinearMap.integral_apply
    (integrableOn_ball_of_continuous (hf.comp (continuous_const.add continuous_id)) 0 r) v

end BallIntegral

/-! ### Bounded perturbations of the weight -/

theorem exp_neg_le_of_abs_sub_le {a b K : ℝ} (h : |a - b| ≤ K) :
    Real.exp (-a) ≤ Real.exp K * Real.exp (-b) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).1])

theorem ofReal_mul_exp_le {x a b K : ℝ} (hx : 0 ≤ x) (h : |a - b| ≤ K) :
    ENNReal.ofReal (x * Real.exp (-a)) ≤
      ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (x * Real.exp (-b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos K).le]
  apply ENNReal.ofReal_le_ofReal
  calc x * Real.exp (-a) ≤ x * (Real.exp K * Real.exp (-b)) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_of_abs_sub_le h) hx
    _ = Real.exp K * (x * Real.exp (-b)) := by ring

theorem fockNormSq_le_of_abs_sub_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z, |φ z - φ' z| ≤ K)
    (f : ℂ → ℂ) : fockNormSq φ f ≤ ENNReal.ofReal (Real.exp K) * fockNormSq φ' f := by
  unfold fockNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun z ↦ ofReal_mul_exp_le (by positivity) (hK z)

theorem seqNormSq_le_of_abs_sub_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z, |φ z - φ' z| ≤ K)
    (Γ : Set ℂ) (c : ℂ → ℂ) :
    seqNormSq φ Γ c ≤ ENNReal.ofReal (Real.exp K) * seqNormSq φ' Γ c := by
  unfold seqNormSq
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun z ↦ ofReal_mul_exp_le (by positivity) (hK z)

theorem memFock_of_abs_sub_le {φ φ' : ℂ → ℝ} {K : ℝ} (hK : ∀ z, |φ z - φ' z| ≤ K)
    {f : ℂ → ℂ} (hf : MemFock φ' f) : MemFock φ f :=
  ⟨hf.1, (fockNormSq_le_of_abs_sub_le hK f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-! ### Second derivatives of the ball integral -/

theorem lap_eq_fderiv_fderiv (f : ℂ → ℝ) (z : ℂ) :
    lap f z = (1 / 4 : ℝ) * (fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I) := by
  simp [lap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]

theorem contDiff_integral_ball_add {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (r : ℝ) :
    ContDiff ℝ 2 (fun z ↦ ∫ w in ball (0 : ℂ) r, φ (z + w)) := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h3 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h2.continuous_fderiv one_ne_zero
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun z ↦ ∫ w in ball (0 : ℂ) r, fderiv ℝ φ (z + w), ?_,
    fun z ↦ hasFDerivAt_integral_ball_add h1 r z⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun z ↦ ∫ w in ball (0 : ℂ) r, fderiv ℝ (fderiv ℝ φ) (z + w), ?_,
    fun z ↦ hasFDerivAt_integral_ball_add h2 r z⟩
  rw [Nat.cast_zero, contDiff_zero]
  exact continuous_integral_ball_add h3 r

theorem lap_integral_ball_add {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (r : ℝ) (z : ℂ) :
    lap (fun z ↦ ∫ w in ball (0 : ℂ) r, φ (z + w)) z =
      ∫ w in ball (0 : ℂ) r, lap φ (z + w) := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h3 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h2.continuous_fderiv one_ne_zero
  have h3z : Continuous (fun w ↦ fderiv ℝ (fderiv ℝ φ) (z + w)) :=
    h3.comp (continuous_const.add continuous_id)
  have hD : fderiv ℝ (fderiv ℝ (fun z ↦ ∫ w in ball (0 : ℂ) r, φ (z + w))) z =
      ∫ w in ball (0 : ℂ) r, fderiv ℝ (fderiv ℝ φ) (z + w) := by
    rw [fderiv_integral_ball_add h1 r, fderiv_integral_ball_add h2 r]
  have happ : ∀ v v' : ℂ, (∫ w in ball (0 : ℂ) r, fderiv ℝ (fderiv ℝ φ) (z + w)) v v' =
      ∫ w in ball (0 : ℂ) r, fderiv ℝ (fderiv ℝ φ) (z + w) v v' := by
    intro v v'
    have hi1 : IntegrableOn (fun w ↦ fderiv ℝ (fderiv ℝ φ) (z + w) v) (ball 0 r) :=
      integrableOn_ball_of_continuous (h3z.clm_apply continuous_const) 0 r
    rw [integral_ball_clm_apply h3 z r v, ContinuousLinearMap.integral_apply hi1]
  have hint : ∀ v : ℂ, IntegrableOn (fun w ↦ fderiv ℝ (fderiv ℝ φ) (z + w) v v) (ball 0 r) :=
    fun v ↦ integrableOn_ball_of_continuous
      ((h3z.clm_apply continuous_const).clm_apply continuous_const) 0 r
  rw [lap_eq_fderiv_fderiv, hD, happ, happ, ← integral_add (hint 1) (hint I),
    ← integral_const_mul]
  simp only [lap_eq_fderiv_fderiv]

theorem contDiff_phiAvg {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (r : ℝ) :
    ContDiff ℝ 2 (phiAvg φ r) := by
  exact contDiff_const.mul (contDiff_integral_ball_add hφ r)

theorem lap_phiAvg {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (r : ℝ) (z : ℂ) :
    lap (phiAvg φ r) z = avgLap φ z r := by
  have h := lap_const_mul (Real.pi * r ^ 2)⁻¹
    ((contDiff_integral_ball_add hφ r).contDiffAt (x := z))
  rw [show phiAvg φ r = fun w ↦ (Real.pi * r ^ 2)⁻¹ * ∫ v in ball (0 : ℂ) r, φ (w + v) from rfl,
    h, lap_integral_ball_add hφ r z, setIntegral_ball_zero_add (lap φ) z r, avgLap]

theorem goodWeight_phiAvg {φ : ℂ → ℝ} (hφ : GoodWeight φ) {r : ℝ} (hr : 0 < r) :
    GoodWeight (phiAvg φ r) := by
  obtain ⟨M, hM⟩ := hφ.lap_bdd
  have hlapc : Continuous (lap φ) :=
    continuousOn_univ.mp (continuousOn_lap isOpen_univ hφ.contDiff.contDiffOn)
  have hc : 0 < Real.pi * r ^ 2 := by positivity
  refine ⟨contDiff_phiAvg hφ.contDiff r, fun z ↦ ?_, ⟨M, fun z ↦ ?_⟩⟩
  · rw [lap_phiAvg hφ.contDiff r]
    exact mul_nonneg (inv_nonneg.mpr hc.le)
      (setIntegral_nonneg measurableSet_ball fun ζ _ ↦ hφ.lap_nonneg ζ)
  · rw [lap_phiAvg hφ.contDiff r]
    have hle : ∫ ζ in ball z r, lap φ ζ ≤ ∫ _ in ball z r, M :=
      setIntegral_mono_on (integrableOn_ball_of_continuous hlapc z r) integrableOn_const
        measurableSet_ball fun ζ _ ↦ hM ζ
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_complex z hr.le,
      ENNReal.toReal_ofReal hc.le] at hle
    calc avgLap φ z r ≤ (Real.pi * r ^ 2)⁻¹ * (Real.pi * r ^ 2 * M) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
      _ = M := by field_simp

theorem abs_phiAvg_sub_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : ∀ z, |lap φ z| ≤ M)
    {r : ℝ} (hr : 0 < r) (z : ℂ) : |phiAvg φ r z - φ z| ≤ 128 * M * r ^ 2 := by
  obtain ⟨G, hGd, hGz, hGb⟩ := exists_local_holo_approx (φ := φ) (a := z) (R := 2 * r)
    (R' := 4 * r) (M := M) (by positivity) (by linarith) hφ.contDiffOn (fun ζ _ ↦ hM ζ)
  have hc : 0 < Real.pi * r ^ 2 := by positivity
  have hmaps : ∀ w ∈ ball (0 : ℂ) (2 * r), z + w ∈ ball z (2 * r) := by
    intro w hw
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right, ← mem_ball]
  have hGd' : DifferentiableOn ℂ (fun w ↦ G (z + w)) (ball 0 (2 * r)) :=
    hGd.comp ((differentiableOn_const z).add differentiableOn_id) hmaps
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 (2 * r) := closedBall_subset_ball (by linarith)
  have hint1 : IntegrableOn (fun w ↦ φ (z + w)) (ball (0 : ℂ) r) :=
    integrableOn_ball_of_continuous (hφ.continuous.comp (continuous_const.add continuous_id)) 0 r
  have hint2 : IntegrableOn (fun w ↦ (G (z + w)).re) (ball (0 : ℂ) r) :=
    ((continuous_re.comp_continuousOn (hGd'.continuousOn.mono hsub)).integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hRe : ∫ w in ball (0 : ℂ) r, (G (z + w)).re = 0 := by
    rw [integral_re_ball hr (by linarith) hGd', add_zero, hGz, zero_re, mul_zero]
  have hconst : ∫ _ in ball (0 : ℂ) r, φ z = Real.pi * r ^ 2 * φ z := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_complex 0 hr.le,
      ENNReal.toReal_ofReal hc.le]
  have key : phiAvg φ r z - φ z =
      (Real.pi * r ^ 2)⁻¹ * ∫ w in ball (0 : ℂ) r, (φ (z + w) - φ z - 2 * (G (z + w)).re) := by
    have hA : ∫ w in ball (0 : ℂ) r, (φ (z + w) - φ z - 2 * (G (z + w)).re) =
        (∫ w in ball (0 : ℂ) r, (φ (z + w) - φ z)) - ∫ w in ball (0 : ℂ) r, 2 * (G (z + w)).re :=
      integral_sub (f := fun w ↦ φ (z + w) - φ z) (g := fun w ↦ 2 * (G (z + w)).re)
        (hint1.sub (integrableOn_const (C := φ z))) (hint2.const_mul 2)
    have hB : ∫ w in ball (0 : ℂ) r, (φ (z + w) - φ z) =
        (∫ w in ball (0 : ℂ) r, φ (z + w)) - ∫ _ in ball (0 : ℂ) r, φ z :=
      integral_sub hint1 (integrableOn_const (C := φ z))
    rw [hA, hB, integral_const_mul, hRe, hconst]
    unfold phiAvg
    field_simp
    ring
  have hbound : ‖∫ w in ball (0 : ℂ) r, (φ (z + w) - φ z - 2 * (G (z + w)).re)‖ ≤
      (128 * M * r ^ 2) * volume.real (ball (0 : ℂ) r) := by
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun w hw ↦ ?_
    rw [Real.norm_eq_abs]
    calc _ ≤ 16 * M * (2 * r) * (4 * r) :=
          hGb (z + w) (hmaps w (ball_subset_ball (by linarith) hw))
      _ = 128 * M * r ^ 2 := by ring
  rw [Real.norm_eq_abs, measureReal_def, volume_ball_complex 0 hr.le,
    ENNReal.toReal_ofReal hc.le] at hbound
  rw [key, abs_mul, abs_inv, abs_of_pos hc]
  calc (Real.pi * r ^ 2)⁻¹ * |∫ w in ball (0 : ℂ) r, (φ (z + w) - φ z - 2 * (G (z + w)).re)|
      ≤ (Real.pi * r ^ 2)⁻¹ * (128 * M * r ^ 2 * (Real.pi * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc.le)
    _ = 128 * M * r ^ 2 := by field_simp

theorem isSampling_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z, |φ z - φ' z| ≤ K) (h : IsSampling φ' Γ) : IsSampling φ Γ := by
  obtain ⟨A, B, hA, hAB⟩ := h
  have hK' : ∀ z, |φ' z - φ z| ≤ K := fun z ↦ by rw [abs_sub_comm]; exact hK z
  refine ⟨A * (Real.exp (-(2 * K))).toNNReal, B * (Real.exp (2 * K)).toNNReal,
    mul_pos hA (Real.toNNReal_pos.mpr (Real.exp_pos _)), fun g hg ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hAB g (memFock_of_abs_sub_le hK' hg)
  have e1 := fockNormSq_le_of_abs_sub_le hK g
  have e2 := fockNormSq_le_of_abs_sub_le hK' g
  have s1 := seqNormSq_le_of_abs_sub_le hK Γ g
  have s2 := seqNormSq_le_of_abs_sub_le hK' Γ g
  set eK := ENNReal.ofReal (Real.exp K)
  have hprod : ∀ a : ℝ,
      ENNReal.ofReal (Real.exp a) * eK * eK = ENNReal.ofReal (Real.exp (a + 2 * K)) := by
    intro a
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [ENNReal.coe_mul, ENNReal.coe_mul]
  change (A : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * K))) * fockNormSq φ g ≤ seqNormSq φ Γ g ∧
    seqNormSq φ Γ g ≤ (B : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * K)) * fockNormSq φ g
  constructor
  · calc (A : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * K))) * fockNormSq φ g
        ≤ (A : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * K))) * (eK * fockNormSq φ' g) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (-(2 * K))) * eK * (A * fockNormSq φ' g) := by ring
      _ ≤ ENNReal.ofReal (Real.exp (-(2 * K))) * eK * seqNormSq φ' Γ g := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp (-(2 * K))) * eK * (eK * seqNormSq φ Γ g) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(2 * K))) * eK * eK * seqNormSq φ Γ g := by ring
      _ = seqNormSq φ Γ g := by
          rw [hprod, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · calc seqNormSq φ Γ g ≤ eK * seqNormSq φ' Γ g := s1
      _ ≤ eK * (B * fockNormSq φ' g) := by gcongr
      _ ≤ eK * (B * (eK * fockNormSq φ g)) := by gcongr
      _ = B * (ENNReal.ofReal (Real.exp 0) * eK * eK) * fockNormSq φ g := by
          rw [Real.exp_zero, ENNReal.ofReal_one]; ring
      _ = B * ENNReal.ofReal (Real.exp (2 * K)) * fockNormSq φ g := by
          rw [hprod, zero_add]

theorem isInterpolating_of_abs_sub_le {φ φ' : ℂ → ℝ} {Γ : Set ℂ} {K : ℝ}
    (hK : ∀ z, |φ z - φ' z| ≤ K) (h : IsInterpolating φ' Γ) : IsInterpolating φ Γ := by
  intro c hc
  have hK' : ∀ z, |φ' z - φ z| ≤ K := fun z ↦ by rw [abs_sub_comm]; exact hK z
  obtain ⟨g, hg, hgc⟩ := h c ((seqNormSq_le_of_abs_sub_le hK' Γ c).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc))
  exact ⟨g, memFock_of_abs_sub_le hK hg, hgc⟩

theorem abs_lap_le_of_goodWeight {φ : ℂ → ℝ} (hφ : GoodWeight φ) :
    ∃ M : ℝ, ∀ z, |lap φ z| ≤ M := by
  obtain ⟨M, hM⟩ := hφ.lap_bdd
  exact ⟨M, fun z ↦ abs_le.mpr ⟨by linarith [hφ.lap_nonneg z, hM z], hM z⟩⟩

/-- **Theorem 2(a).** -/
theorem theorem2a (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (ht : IsThinAvg φ Γ) : IsInterpolating φ Γ := by
  obtain ⟨r, hr, δ, hδ, hthin⟩ := ht
  obtain ⟨M, hM⟩ := abs_lap_le_of_goodWeight hφ
  have hthin' : IsThin (phiAvg φ r) Γ :=
    ⟨r, hr, δ, hδ, fun z ↦ by rw [lap_phiAvg hφ.contDiff r]; exact hthin z⟩
  exact isInterpolating_of_abs_sub_le (K := 128 * M * r ^ 2)
    (fun z ↦ by rw [abs_sub_comm]; exact abs_phiAvg_sub_le hφ.contDiff hM hr z)
    (theorem1a (phiAvg φ r) (goodWeight_phiAvg hφ hr) Γ hΓ hthin')

/-- **Theorem 2(b).** -/
theorem theorem2b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseAvg φ Γ) : IsSampling φ Γ := by
  obtain ⟨r, hr, δ, hδ, hdense⟩ := hd
  obtain ⟨M, hM⟩ := abs_lap_le_of_goodWeight hφ
  have hdense' : IsDenseFor (phiAvg φ r) Γ :=
    ⟨r, hr, δ, hδ, fun z ↦ by rw [lap_phiAvg hφ.contDiff r]; exact hdense z⟩
  exact isSampling_of_abs_sub_le (K := 128 * M * r ^ 2)
    (fun z ↦ by rw [abs_sub_comm]; exact abs_phiAvg_sub_le hφ.contDiff hM hr z)
    (theorem1b (phiAvg φ r) (goodWeight_phiAvg hφ hr) Γ hΓ hdense')

end BOC
