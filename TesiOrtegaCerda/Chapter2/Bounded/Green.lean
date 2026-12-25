/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.DiscGreen
public import TesiOrtegaCerda.Chapter2.Bounded.Fourier
public import AnalysisToolkit.Complex.Polar

/-!
# Fourier coefficients of the logarithmic potential of the Laplacian

For `v` smooth and `W(e^{iθ}) = (1/2π) ∫_D log |1 - ζ̄ e^{iθ}|² Δv(ζ) dm(ζ)` the coefficient of
order `m ≠ 0` is `v̂(m) - (∂_r v)^(m) / |m|`, and the coefficient of order `0` vanishes.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Laplacian
open scoped Topology Real ComplexConjugate ContDiff

namespace Tesi.Bounded

/-- The point `e^{iθ}`. -/
noncomputable def cis (θ : ℝ) : ℂ := circleMap 0 1 θ

@[fun_prop]
theorem continuous_cis : Continuous cis := continuous_circleMap 0 1

theorem norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := by simp [cis]

theorem ex_neg_one (θ : ℝ) : ex (-1) θ = cis θ := by
  rw [ex, cis, circleMap_zero]; push_cast; rw [one_mul]; congr 1; ring

theorem cis_periodic : Function.Periodic cis (2 * π) := periodic_circleMap 0 1

theorem circleMap_eq_smul_cis (s θ : ℝ) : circleMap 0 s θ = s • cis θ := circleMap_zero_eq_smul s θ

variable {v : ℂ → ℝ}

private noncomputable def c₀ (v : ℂ → ℝ) (m : ℤ) (s : ℝ) : ℂ :=
  cf (fun θ ↦ (v (circleMap 0 s θ) : ℂ)) m

private noncomputable def c₁ (v : ℂ → ℝ) (m : ℤ) (s : ℝ) : ℂ :=
  cf (fun θ ↦ (fderiv ℝ v (circleMap 0 s θ) (cis θ) : ℂ)) m

private noncomputable def c₂ (v : ℂ → ℝ) (m : ℤ) (s : ℝ) : ℂ :=
  cf (fun θ ↦ (fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (cis θ) (cis θ) : ℂ)) m

private theorem hasDerivAt_cf {F F' : ℝ → ℝ → ℝ} {m : ℤ} {s : ℝ}
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ θ t, HasDerivAt (F · θ) (F' t θ) t) :
    HasDerivAt (fun s ↦ cf (fun θ ↦ (F s θ : ℂ)) m) (cf (fun θ ↦ (F' s θ : ℂ)) m) s := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod
    (isCompact_Icc (a := 0) (b := 2 * π))).exists_bound_of_continuousOn hF'.continuousOn
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s θ ↦ (F s θ : ℂ) * ex m θ) (F' := fun s θ ↦ (F' s θ : ℂ) * ex m θ)
    (x₀ := s) (a := 0) (b := 2 * π) (μ := volume) (s := Ioo (s - 1) (s + 1))
    (bound := fun _ ↦ C) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t ↦ (by fun_prop :
      Continuous fun θ ↦ (F t θ : ℂ) * ex m θ).aestronglyMeasurable)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (by fun_prop : Continuous fun θ ↦ (F' s θ : ℂ) * ex m θ).aestronglyMeasurable
    (ae_of_all _ fun θ hθ t ht ↦ by
      rw [uIoc_of_le h2π] at hθ
      rw [norm_mul, norm_ex, mul_one, Complex.norm_real]
      exact hC (t, θ) ⟨Ioo_subset_Icc_self ht, Ioc_subset_Icc_self hθ⟩)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ t _ ↦ ((hd θ t).ofReal_comp).mul_const _)).2
  exact key.const_mul ((2 * (π : ℂ))⁻¹)

private theorem continuous_polar_comp {E : Type*} [TopologicalSpace E] {g : ℂ → E}
    (hg : Continuous g) : Continuous fun p : ℝ × ℝ ↦ g (circleMap 0 p.1 p.2) :=
  hg.comp (by unfold circleMap; fun_prop)

private theorem continuous_fderiv₂ (hv : ContDiff ℝ 2 v) : Continuous (fderiv ℝ (fderiv ℝ v)) :=
  (hv.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

private theorem hasDerivAt_c₀ (hv : ContDiff ℝ 2 v) (m : ℤ) (s : ℝ) :
    HasDerivAt (c₀ v m) (c₁ v m s) s := by
  have h1 := hv.continuous_fderiv (by norm_num)
  refine hasDerivAt_cf (F := fun s θ ↦ v (circleMap 0 s θ))
    (F' := fun s θ ↦ fderiv ℝ v (circleMap 0 s θ) (cis θ))
    (continuous_polar_comp hv.continuous)
    ((continuous_polar_comp h1).clm_apply (continuous_cis.comp continuous_snd)) fun θ t ↦ ?_
  exact ((hv.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_circleMap_radius θ t)

private theorem hasDerivAt_c₁ (hv : ContDiff ℝ 2 v) (m : ℤ) (s : ℝ) :
    HasDerivAt (c₁ v m) (c₂ v m s) s := by
  have h1 := hv.continuous_fderiv (by norm_num)
  have h2 := continuous_fderiv₂ hv
  have hc : Continuous fun p : ℝ × ℝ ↦ cis p.2 := continuous_cis.comp continuous_snd
  refine hasDerivAt_cf (F := fun s θ ↦ fderiv ℝ v (circleMap 0 s θ) (cis θ))
    (F' := fun s θ ↦ fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (cis θ) (cis θ))
    ((continuous_polar_comp h1).clm_apply hc)
    (((continuous_polar_comp h2).clm_apply hc).clm_apply hc) fun θ t ↦ ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ v) (circleMap 0 t θ) :=
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  have h := hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap_radius θ t)
  exact (ContinuousLinearMap.apply ℝ ℝ (cis θ)).hasFDerivAt.comp_hasDerivAt t h

/-- The Laplacian in polar coordinates, on the Fourier side. -/
private theorem cf_laplacian (hv : ContDiff ℝ 2 v) (m : ℤ) {s : ℝ} (hs : s ≠ 0) :
    cf (fun θ ↦ (Δ v (circleMap 0 s θ) : ℂ)) m
      = c₂ v m s + c₁ v m s / s - m ^ 2 * c₀ v m s / s ^ 2 := by
  have h1 := hv.continuous_fderiv (by norm_num)
  have h2 := continuous_fderiv₂ hv
  have hcm : Continuous fun θ ↦ circleMap 0 s θ := continuous_circleMap 0 s
  have hI : Continuous fun θ ↦ Complex.I * cis θ := continuous_const.mul continuous_cis
  -- the derivatives of `θ ↦ v (s e^{iθ})`
  have e1 : ∀ θ, circleMap 0 s θ * Complex.I = s • (Complex.I * cis θ) := fun θ ↦ by
    rw [circleMap_eq_smul_cis, smul_mul_assoc, mul_comm]
  have d1 : ∀ θ, HasDerivAt (fun θ ↦ (v (circleMap 0 s θ) : ℂ))
      ((s * fderiv ℝ v (circleMap 0 s θ) (Complex.I * cis θ) : ℝ) : ℂ) θ := fun θ ↦ by
    have h := ((hv.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt θ
      (hasDerivAt_circleMap 0 s θ)
    rw [e1, map_smul, smul_eq_mul] at h
    exact h.ofReal_comp
  have d2 : ∀ θ, HasDerivAt
      (fun θ ↦ ((s * fderiv ℝ v (circleMap 0 s θ) (Complex.I * cis θ) : ℝ) : ℂ))
      ((s ^ 2 * fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (Complex.I * cis θ) (Complex.I * cis θ)
        - s * fderiv ℝ v (circleMap 0 s θ) (cis θ) : ℝ) : ℂ) θ := fun θ ↦ by
    have hd : DifferentiableAt ℝ (fderiv ℝ v) (circleMap 0 s θ) :=
      ((hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
    have h := hd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 s θ)
    have h' := (hasDerivAt_circleMap 0 1 θ).const_mul Complex.I
    have e2 : Complex.I * (circleMap 0 1 θ * Complex.I) = -cis θ := by
      unfold cis; linear_combination circleMap 0 1 θ * Complex.I_mul_I
    have h3 := (h.clm_apply h').const_mul s
    refine (h3.congr_deriv ?_).ofReal_comp
    rw [e1, e2, map_smul, map_neg, Function.comp_apply]
    simp only [cis, smul_apply, smul_eq_mul]
    ring
  have c1 : Continuous fun θ ↦
      ((s * fderiv ℝ v (circleMap 0 s θ) (Complex.I * cis θ) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul ((h1.comp hcm).clm_apply hI))
  have c2 : Continuous fun θ ↦
      ((s ^ 2 * fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (Complex.I * cis θ) (Complex.I * cis θ)
        - s * fderiv ℝ v (circleMap 0 s θ) (cis θ) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul
      (((h2.comp hcm).clm_apply hI).clm_apply hI)).sub
      (continuous_const.mul ((h1.comp hcm).clm_apply continuous_cis)))
  have p1 : Function.Periodic (fun θ ↦ (v (circleMap 0 s θ) : ℂ)) (2 * π) := fun θ ↦ by
    simp only [periodic_circleMap 0 s θ]
  have p2 : Function.Periodic
      (fun θ ↦ ((s * fderiv ℝ v (circleMap 0 s θ) (Complex.I * cis θ) : ℝ) : ℂ)) (2 * π) :=
    fun θ ↦ by simp only [periodic_circleMap 0 s θ, cis_periodic θ]
  have k1 := cf_deriv d1 c1 p1 m
  have k2 := cf_deriv d2 c2 p2 m
  rw [k1] at k2
  have hA : Continuous fun θ ↦ (fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (cis θ) (cis θ) : ℂ) :=
    Complex.continuous_ofReal.comp (((h2.comp hcm).clm_apply continuous_cis).clm_apply
      continuous_cis)
  have hB : Continuous fun θ ↦ (fderiv ℝ v (circleMap 0 s θ) (cis θ) : ℂ) :=
    Complex.continuous_ofReal.comp ((h1.comp hcm).clm_apply continuous_cis)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have e : (fun θ ↦ (Δ v (circleMap 0 s θ) : ℂ)) = fun θ ↦
      (fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (cis θ) (cis θ) : ℂ)
      + (((s : ℂ) ^ 2)⁻¹ * ((s ^ 2 * fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (Complex.I * cis θ)
          (Complex.I * cis θ) - s * fderiv ℝ v (circleMap 0 s θ) (cis θ) : ℝ) : ℂ)
        + (s : ℂ)⁻¹ * (fderiv ℝ v (circleMap 0 s θ) (cis θ) : ℂ)) := by
    funext θ
    rw [laplacian_eq_frame v _ (norm_cis θ)]
    push_cast
    field_simp
    ring
  rw [e, cf_add (hA.intervalIntegrable _ _)
      (((continuous_const.fun_mul c2).fun_add
        (continuous_const.fun_mul hB)).intervalIntegrable _ _),
    cf_add ((continuous_const.fun_mul c2).intervalIntegrable _ _)
      ((continuous_const.fun_mul hB).intervalIntegrable _ _), cf_const_mul, cf_const_mul, k2]
  change c₂ v m s + (((s : ℂ) ^ 2)⁻¹ * (m * Complex.I * (m * Complex.I * c₀ v m s))
    + (s : ℂ)⁻¹ * c₁ v m s) = _
  linear_combination ((s : ℂ) ^ 2)⁻¹ * (m : ℂ) ^ 2 * c₀ v m s * Complex.I_mul_I

theorem continuous_laplacian_of_contDiff (hv : ContDiff ℝ 2 v) : Continuous (Δ v) := by
  rw [funext (laplacian_eq_fderiv_fderiv v)]
  have h2 := continuous_fderiv₂ hv
  exact ((h2.clm_apply continuous_const).clm_apply continuous_const).add
    ((h2.clm_apply continuous_const).clm_apply continuous_const)

/-- Green's formula against `ζ̄^m`. -/
theorem integral_conj_pow_mul_laplacian (hv : ContDiff ℝ 2 v) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ζ in ball (0 : ℂ) 1, conj ζ ^ m * (Δ v ζ : ℂ)
      = 2 * π * (cf (fun θ ↦ (fderiv ℝ v (cis θ) (cis θ) : ℂ)) m
          - m * cf (fun θ ↦ (v (cis θ) : ℂ)) m) := by
  have hΔ := continuous_laplacian_of_contDiff hv
  have hf : Continuous fun ζ : ℂ ↦ conj ζ ^ m * (Δ v ζ : ℂ) :=
    (Complex.continuous_conj.pow m).mul (Complex.continuous_ofReal.comp hΔ)
  have hi : IntegrableOn (fun ζ : ℂ ↦ conj ζ ^ m * (Δ v ζ : ℂ)) (ball (0 : ℂ) 1) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [AnalysisToolkit.setIntegral_ball_eq_intervalIntegral_circleAverage 0 zero_le_one hi]
  set g : ℝ → ℂ := fun s ↦ (s : ℂ) ^ (m + 1) * c₁ v m s - m * (s : ℂ) ^ m * c₀ v m s with hg
  set g' : ℝ → ℂ := fun s ↦ (s : ℂ) ^ (m + 1) * c₂ v m s + (s : ℂ) ^ m * c₁ v m s
    - (m : ℂ) ^ 2 * (s : ℂ) ^ (m - 1) * c₀ v m s with hg'
  have hd : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have p : ∀ k : ℕ, HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ k) (k * (s : ℂ) ^ (k - 1)) s := fun k ↦ by
      simpa using (hasDerivAt_pow k (s : ℂ)).comp_ofReal
    refine (((p (m + 1)).mul (hasDerivAt_c₁ hv m s)).sub
      (((p m).const_mul (m : ℂ)).mul (hasDerivAt_c₀ hv m s))).congr_deriv ?_
    simp only [hg', Nat.add_sub_cancel]
    push_cast; ring
  have c0 : Continuous (c₀ v m) :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_c₀ hv m s).continuousAt
  have c1 : Continuous (c₁ v m) :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_c₁ hv m s).continuousAt
  have c2 : Continuous (c₂ v m) := by
    have h2 := continuous_fderiv₂ hv
    have hc : Continuous fun p : ℝ × ℝ ↦ cis p.2 := continuous_cis.comp continuous_snd
    have hu : Continuous (Function.uncurry fun s θ ↦
        (fderiv ℝ (fderiv ℝ v) (circleMap 0 s θ) (cis θ) (cis θ) : ℂ) * ex m θ) :=
      (Complex.continuous_ofReal.comp
        (((continuous_polar_comp h2).clm_apply hc).clm_apply hc)).mul
        ((continuous_ex m).comp continuous_snd)
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu 0 (2 * π))
  have hc' : Continuous g' := by simp only [hg']; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ ↦ hd s) (hc'.intervalIntegrable _ _)
  have h0 : g 0 = 0 := by
    simp only [hg, Complex.ofReal_zero]
    rw [zero_pow (by lia), zero_pow (by lia)]; ring
  have h1 : g 1 = c₁ v m 1 - m * c₀ v m 1 := by simp [hg]
  rw [h0, h1, sub_zero] at h
  have e : ∫ s in (0 : ℝ)..1, (2 * π * s) • Real.circleAverage
      (fun ζ : ℂ ↦ conj ζ ^ m * (Δ v ζ : ℂ)) 0 s = ∫ s in (0 : ℝ)..1, 2 * π * g' s := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    have e1 : Real.circleAverage (fun ζ : ℂ ↦ conj ζ ^ m * (Δ v ζ : ℂ)) 0 s
        = (s : ℂ) ^ m * cf (fun θ ↦ (Δ v (circleMap 0 s θ) : ℂ)) m := by
      have e2 : ∀ θ, conj (circleMap 0 s θ) ^ m * (Δ v (circleMap 0 s θ) : ℂ)
          = (s : ℂ) ^ m * ((Δ v (circleMap 0 s θ) : ℂ) * ex m θ) := fun θ ↦ by
        have e3 : conj (circleMap 0 s θ) = (s : ℂ) * ex 1 θ := by
          rw [circleMap_eq_smul_cis, Complex.real_smul, map_mul, Complex.conj_ofReal,
            ← ex_neg_one, conj_ex, neg_neg]
        have e4 : ex 1 θ ^ m = ex m θ := by
          rw [ex, ex, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        rw [e3, mul_pow, e4]; ring
      rw [Real.circleAverage, cf, avg, Complex.real_smul]
      simp only [e2, intervalIntegral.integral_const_mul]
      push_cast; ring
    rw [e1, cf_laplacian hv m hs0]
    simp only [hg', Complex.real_smul]
    have e5 : (s : ℂ) ^ m = (s : ℂ) ^ (m - 1) * s := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    push_cast
    rw [pow_succ (s : ℂ) m, e5]
    field_simp
  rw [e, intervalIntegral.integral_const_mul, h]
  simp only [c₀, c₁, cis]

end Tesi.Bounded
