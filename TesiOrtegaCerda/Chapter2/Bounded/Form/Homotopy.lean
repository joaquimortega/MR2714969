/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Bounded.FormDefs
public import TesiOrtegaCerda.Chapter2.Bounded.Form.ParamIntegral
public import TesiOrtegaCerda.Chapter2.Bounded.Form.Wirtinger

/-!
# The homotopy operator for closed real `(1,1)`-forms

Step B1 of the blueprint `M50_GeneralData.md`: `a_k(z) = ∫₀¹ t Σ_j z_j θ_jk(tz) dt` satisfies
`∂̄_l a_k = ∂̄_k a_l` and `∂_j a_k + conj (∂_k a_j) = θ_jk` in the closed bidisc.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ContDiff ComplexConjugate Topology Interval

namespace Tesi.Bounded

variable {θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} {z : ℂ × ℂ}

/-- The `(0,1)`-form `a_k(z) = ∫₀¹ t Σ_j z_j θ_jk(tz) dt`. -/
@[expose] noncomputable def formHomotopy (θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (k : Fin 2)
    (z : ℂ × ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (t : ℂ) * (z.1 * θ 0 k (t • z) + z.2 * θ 1 k (t • z))

private noncomputable def integrand (θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) (k : Fin 2)
    (p : ℝ × (ℂ × ℂ)) : ℂ :=
  (p.1 : ℂ) * (p.2.1 * θ 0 k (p.1 • p.2) + p.2.2 * θ 1 k (p.1 • p.2))

private theorem contDiff_integrand (hθ : ∀ j k, ContDiff ℝ ∞ (θ j k)) (k : Fin 2) :
    ContDiff ℝ ∞ (integrand θ k) := by
  have h : ∀ j, ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℂ) ↦ θ j k (p.1 • p.2) := fun j ↦
    (hθ j k).comp (contDiff_fst.smul contDiff_snd)
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (((contDiff_fst.comp contDiff_snd).mul (h 0)).add
      ((contDiff_snd.comp contDiff_snd).mul (h 1)))

/-- The form `a_k` is smooth. -/
theorem contDiff_formHomotopy (hθ : ∀ j k, ContDiff ℝ ∞ (θ j k)) (k : Fin 2) :
    ContDiff ℝ ∞ (formHomotopy θ k) :=
  contDiff_paramIntegral (contDiff_integrand hθ k) 0 1

private theorem paramFDeriv_integrand (hθ : ∀ j k, ContDiff ℝ ∞ (θ j k)) (k : Fin 2) (t : ℝ)
    (z v : ℂ × ℂ) :
    paramFDeriv (integrand θ k) (t, z) v =
      (t : ℂ) * (v.1 * θ 0 k (t • z) + v.2 * θ 1 k (t • z) +
        (t : ℂ) * (z.1 * fderiv ℝ (θ 0 k) (t • z) v + z.2 * fderiv ℝ (θ 1 k) (t • z) v)) := by
  have h : ∀ j, HasFDerivAt (fun y : ℂ × ℂ ↦ θ j k (t • y))
      ((fderiv ℝ (θ j k) (t • z)).comp (t • ContinuousLinearMap.id ℝ (ℂ × ℂ))) z := fun j ↦
    ((hθ j k).differentiable (by simp)).differentiableAt.hasFDerivAt.comp z
      ((t • ContinuousLinearMap.id ℝ (ℂ × ℂ)).hasFDerivAt)
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).mul (h 0)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).mul (h 1)
  have h3 := (h1.add h2).const_mul (t : ℂ)
  have h4 := (hasFDerivAt_slice (contDiff_integrand hθ k) t z).unique h3
  rw [h4]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.real_smul]
  ring

private theorem fderiv_formHomotopy (hθ : ∀ j k, ContDiff ℝ ∞ (θ j k)) (k : Fin 2)
    (z v : ℂ × ℂ) :
    fderiv ℝ (formHomotopy θ k) z v =
      ∫ t in (0 : ℝ)..1, paramFDeriv (integrand θ k) (t, z) v := by
  have h := (hasFDerivAt_paramIntegral (contDiff_integrand hθ k) 0 1 z).fderiv
  change fderiv ℝ (fun y ↦ ∫ t in (0 : ℝ)..1, integrand θ k (t, y)) z v = _
  rw [h, ContinuousLinearMap.intervalIntegral_apply]
  exact ((contDiff_paramFDeriv (contDiff_integrand hθ k)).continuous.comp
    (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

private theorem continuous_fderiv_integrand (hθ : ∀ j k, ContDiff ℝ ∞ (θ j k)) (k : Fin 2)
    (z v : ℂ × ℂ) : Continuous fun t : ℝ ↦ paramFDeriv (integrand θ k) (t, z) v :=
  ((contDiff_paramFDeriv (contDiff_integrand hθ k)).continuous.comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const

private theorem continuous_scaled_comp {f : ℂ × ℂ → ℂ} (hf : Continuous f) (z : ℂ × ℂ) :
    Continuous fun t : ℝ ↦ f (t • z) :=
  hf.comp (continuous_id.smul continuous_const)

private theorem dzbar_formHomotopy (hθ : ∀ j k, ContDiff ℝ ∞ (θ j k)) (k l : Fin 2)
    (z : ℂ × ℂ) :
    ZB.dzbar l (formHomotopy θ k) z = ∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 *
      (z.1 * ZB.dzbar l (θ 0 k) (t • z) + z.2 * ZB.dzbar l (θ 1 k) (t • z)) := by
  have i := fun v ↦ (continuous_fderiv_integrand hθ k z v).intervalIntegrable (μ := volume) 0 1
  rw [ZB.dzbar, fderiv_formHomotopy hθ, fderiv_formHomotopy hθ,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i _)
      ((i _).const_mul _), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hd : (ZB.dir l).1 + Complex.I * (Complex.I • ZB.dir l).1 = 0 ∧
      (ZB.dir l).2 + Complex.I * (Complex.I • ZB.dir l).2 = 0 := by
    fin_cases l <;> simp [ZB.dir]
  simp only [paramFDeriv_integrand hθ, ZB.dzbar]
  linear_combination (t : ℂ) / 2 * θ 0 k (t • z) * hd.1 + (t : ℂ) / 2 * θ 1 k (t • z) * hd.2

private theorem dz_formHomotopy (hθ : ∀ j k, ContDiff ℝ ∞ (θ j k)) (k j : Fin 2)
    (z : ℂ × ℂ) :
    ZB.dz j (formHomotopy θ k) z = ∫ t in (0 : ℝ)..1, ((t : ℂ) * θ j k (t • z) + (t : ℂ) ^ 2 *
      (z.1 * ZB.dz j (θ 0 k) (t • z) + z.2 * ZB.dz j (θ 1 k) (t • z))) := by
  have i := fun v ↦ (continuous_fderiv_integrand hθ k z v).intervalIntegrable (μ := volume) 0 1
  rw [ZB.dz, fderiv_formHomotopy hθ, fderiv_formHomotopy hθ,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i _)
      ((i _).const_mul _), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hd : (ZB.dir j).1 - Complex.I * (Complex.I • ZB.dir j).1 = (if j = 0 then 2 else 0) ∧
      (ZB.dir j).2 - Complex.I * (Complex.I • ZB.dir j).2 = (if j = 0 then 0 else 2) := by
    fin_cases j <;> simp [ZB.dir] <;> norm_num
  have hj : (t : ℂ) * θ j k (t • z) = (t : ℂ) / 2 * θ 0 k (t • z) * (if j = 0 then 2 else 0) +
      (t : ℂ) / 2 * θ 1 k (t • z) * (if j = 0 then 0 else 2) := by
    fin_cases j <;> simp <;> ring
  simp only [paramFDeriv_integrand hθ, ZB.dz, hj, ← hd.1, ← hd.2]
  ring

private theorem smul_mem_closedBall (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) {t : ℝ}
    (ht : t ∈ [[(0 : ℝ), 1]]) : t • z ∈ closedBall (0 : ℂ × ℂ) 1 := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_mul ht.2 hz (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- `conj (∂_l θ_kj) = ∂̄_l θ_jk` in the closed bidisc. -/
theorem IsClosedRealForm.conj_dz (hθ : IsClosedRealForm θ) (j k l : Fin 2)
    (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) : conj (ZB.dz l (θ k j) z) = ZB.dzbar l (θ j k) z := by
  have h : EqOn (fun w ↦ conj (ZB.dz l (θ k j) w)) (ZB.dzbar l (θ j k)) (ball 0 1) := by
    intro w hw
    have e : θ j k =ᶠ[𝓝 w] fun y ↦ conj (θ k j y) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      exact (hθ.conj_symm k j y (ball_subset_closedBall hy)).symm
    rw [dzbar_congr e, dzbar_conj]
  have h' := h.closure (Complex.continuous_conj.comp (contDiff_dz (hθ.contDiff k j) l).continuous)
    (contDiff_dzbar (hθ.contDiff j k) l).continuous
  rw [closure_ball _ one_ne_zero] at h'
  exact h' hz

/-- The condition `∂̄_l θ_jk = ∂̄_k θ_jl` for a closed real form. -/
theorem IsClosedRealForm.closed_bar (hθ : IsClosedRealForm θ) (j k l : Fin 2)
    (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) : ZB.dzbar l (θ j k) z = ZB.dzbar k (θ j l) z := by
  rw [← hθ.conj_dz j k l hz, ← hθ.conj_dz j l k hz, hθ.closed k j l z hz]

/-- `∂̄_l a_k = ∂̄_k a_l` in the closed bidisc. -/
theorem dzbar_formHomotopy_symm (hθ : IsClosedRealForm θ) (k l : Fin 2)
    (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) :
    ZB.dzbar l (formHomotopy θ k) z = ZB.dzbar k (formHomotopy θ l) z := by
  rw [dzbar_formHomotopy hθ.contDiff, dzbar_formHomotopy hθ.contDiff]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have h := smul_mem_closedBall hz ht
  simp only [hθ.closed_bar _ k l h]

private theorem hasDerivAt_radial {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ × ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 * f (s • z))
      (2 * (t : ℂ) * f (t • z) + (t : ℂ) ^ 2 * fderiv ℝ f (t • z) z) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
    have h := (hasDerivAt_pow 2 t).ofReal_comp
    push_cast at h
    simpa using h
  have h2 : HasDerivAt (fun s : ℝ ↦ s • z) z t := by
    simpa using (hasDerivAt_id t).smul_const z
  exact h1.mul ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t h2)

private theorem integral_radial {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ × ℂ) :
    ∫ t in (0 : ℝ)..1, (2 * (t : ℂ) * f (t • z) + (t : ℂ) ^ 2 * fderiv ℝ f (t • z) z) = f z := by
  have hc : Continuous fun t : ℝ ↦
      2 * (t : ℂ) * f (t • z) + (t : ℂ) ^ 2 * fderiv ℝ f (t • z) z :=
    ((continuous_const.mul Complex.continuous_ofReal).mul
      (continuous_scaled_comp hf.continuous z)).add ((Complex.continuous_ofReal.pow 2).mul
        (((hf.continuous_fderiv (by simp)).comp
        (continuous_id.smul continuous_const)).clm_apply continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_radial hf z t)
    (hc.intervalIntegrable _ _)]
  simp

/-- `∂_j a_k + conj (∂_k a_j) = θ_jk` in the closed bidisc. -/
theorem dz_formHomotopy_add (hθ : IsClosedRealForm θ) (j k : Fin 2)
    (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) :
    ZB.dz j (formHomotopy θ k) z + conj (ZB.dz k (formHomotopy θ j) z) = θ j k z := by
  have hc : ∀ a b c : Fin 2, Continuous fun t : ℝ ↦ ((t : ℂ) * θ a b (t • z) + (t : ℂ) ^ 2 *
      (z.1 * ZB.dz c (θ 0 b) (t • z) + z.2 * ZB.dz c (θ 1 b) (t • z))) := fun a b c ↦ by
    have h := fun d ↦ continuous_scaled_comp (contDiff_dz (hθ.contDiff d b) c).continuous z
    exact (Complex.continuous_ofReal.mul
      (continuous_scaled_comp (hθ.contDiff a b).continuous z)).add
        ((Complex.continuous_ofReal.pow 2).mul
          ((continuous_const.mul (h 0)).add (continuous_const.mul (h 1))))
  have hconj : ∀ f : ℝ → ℂ, conj (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, conj (f t) :=
    fun f ↦ (intervalIntegral.intervalIntegral_conj).symm
  have hconjc := fun f : ℝ → ℂ ↦ fun h : Continuous f ↦ Complex.continuous_conj.comp h
  rw [dz_formHomotopy hθ.contDiff, dz_formHomotopy hθ.contDiff, hconj,
    ← intervalIntegral.integral_add ((hc j k j).intervalIntegrable _ _)
      (g := fun t : ℝ ↦ conj _) ((hconjc _ (hc k j k)).intervalIntegrable _ _)]
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
    (integral_radial (hθ.contDiff j k) z)
  have h := smul_mem_closedBall hz ht
  have e1 : ∀ m, ZB.dz j (θ m k) (t • z) = ZB.dz m (θ j k) (t • z) := fun m ↦
    hθ.closed m k j _ h
  have e2 : ∀ m, conj (ZB.dz k (θ m j) (t • z)) = ZB.dzbar m (θ j k) (t • z) := fun m ↦ by
    rw [hθ.conj_dz j m k h, hθ.closed_bar j m k h]
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, e2, hθ.conj_symm k j _ h, e1,
    fderiv_eq_dz_dzbar (f := θ j k) (t • z) z]
  ring

end Tesi.Bounded
