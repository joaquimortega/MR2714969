/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Laurent.Parametric

/-!
# M04 (part 2) — Laurent projections in one variable

For `F` holomorphic on an annulus `{r₁ < |w| < r₂}` and radii `r₁ < ρ < ρ' < r₂`,

* `lplus ρ' F w = (2πi)⁻¹ ∮_{|ξ| = ρ'} F(ξ)/(ξ - w) dξ` (the part with nonnegative powers,
  holomorphic on `|w| < ρ'`),
* `lminus ρ F w = -(2πi)⁻¹ ∮_{|ξ| = ρ} F(ξ)/(ξ - w) dξ` (the part with negative powers,
  holomorphic on `|w| > ρ`, tending to `0` at `∞`),

and `F = lplus ρ' F + lminus ρ F` on `ρ < |w| < ρ'` (Cauchy's formula on an annulus).
Both are written as circle averages (`Real.circleAverage`), since
`(2πi)⁻¹ dξ/(ξ - w) = (2π)⁻¹ ξ/(ξ - w) dθ` on `ξ = ρ e^{iθ}`; this matches the shape of
`COC.torusAverage` and of the parametric lemmas of `Laurent/Parametric.lean`.

Blueprint `M04_Laurent.md`, §3.2.
-/

@[expose] public section

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- The open annulus `{w : r₁ < |w| < r₂}`. -/
def annulus (r₁ r₂ : ℝ) : Set ℂ :=
  {w | r₁ < ‖w‖ ∧ ‖w‖ < r₂}

/-- Laurent projection onto the nonnegative powers, computed on the circle `|ξ| = ρ`:
`lplus ρ F w = (2πi)⁻¹ ∮_{|ξ|=ρ} F(ξ)/(ξ - w) dξ`. -/
noncomputable def lplus (ρ : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ξ ↦ ξ / (ξ - w) * F ξ) 0 ρ

/-- Laurent projection onto the negative powers, computed on the circle `|ξ| = ρ`:
`lminus ρ F w = -(2πi)⁻¹ ∮_{|ξ|=ρ} F(ξ)/(ξ - w) dξ`. -/
noncomputable def lminus (ρ : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ξ ↦ ξ / (w - ξ) * F ξ) 0 ρ

theorem isOpen_annulus (r₁ r₂ : ℝ) : IsOpen (annulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem mem_annulus {r₁ r₂ : ℝ} {w : ℂ} : w ∈ annulus r₁ r₂ ↔ r₁ < ‖w‖ ∧ ‖w‖ < r₂ :=
  Iff.rfl

/-- An open annulus is preconnected (for `r₁ < 0` it is the disc `D_{r₂}`; for `0 ≤ r₁` it is the
image of `(r₁, r₂) × ℝ` under polar coordinates). -/
theorem isPreconnected_annulus (r₁ r₂ : ℝ) : IsPreconnected (annulus r₁ r₂) := by
  rcases lt_or_ge r₁ 0 with h | h
  · have : annulus r₁ r₂ = ball (0 : ℂ) r₂ := by
      ext w
      simp only [annulus, mem_ofPred_eq, mem_ball, dist_zero_right]
      exact ⟨fun hw ↦ hw.2, fun hw ↦ ⟨h.trans_le (norm_nonneg w), hw⟩⟩
    rw [this]
    exact (convex_ball 0 r₂).isPreconnected
  · have : annulus r₁ r₂ =
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp (p.2 * I)) '' (Ioo r₁ r₂ ×ˢ univ) := by
      ext w
      simp only [annulus, mem_ofPred_eq, mem_image, mem_prod, mem_Ioo, mem_univ, and_true,
        Prod.exists]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨‖w‖, arg w, ⟨h1, h2⟩, norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨r, θ, ⟨h1, h2⟩, rfl⟩
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (h.trans h1.le)]
        exact ⟨h1, h2⟩
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The circle `|ξ| = ρ` lies in the annulus `{r₁ < |ξ| < r₂}` when `r₁ < ρ < r₂`. -/
theorem sphere_subset_annulus {r₁ r₂ ρ : ℝ} (h₁ : r₁ < ρ) (h₂ : ρ < r₂) :
    sphere (0 : ℂ) ρ ⊆ annulus r₁ r₂ := by
  intro w hw
  rw [mem_sphere_zero_iff_norm] at hw
  exact ⟨hw ▸ h₁, hw ▸ h₂⟩

/-- `lplus` as a Cauchy integral. -/
theorem lplus_eq_circleIntegral {ρ : ℝ} (hρ : 0 < ρ) (F : ℂ → ℂ) (w : ℂ) :
    lplus ρ F w = (2 * π * I)⁻¹ • ∮ ξ in C(0, ρ), (ξ - w)⁻¹ • F ξ := by
  rw [lplus, Real.circleAverage_eq_circleIntegral hρ.ne']
  refine congrArg ((2 * π * I)⁻¹ • ·) (circleIntegral.integral_congr hρ.le fun ξ hξ ↦ ?_)
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp only [mem_sphere_iff_norm, sub_zero, norm_zero] at hξ
    linarith
  simp only [sub_zero, smul_eq_mul]
  by_cases h : ξ - w = 0
  · simp [h]
  · field_simp

/-- `lminus ρ F = - lplus ρ F`, pointwise. -/
theorem lminus_eq_neg_lplus (ρ : ℝ) (F : ℂ → ℂ) (w : ℂ) : lminus ρ F w = -lplus ρ F w := by
  have : (fun ξ : ℂ ↦ ξ / (w - ξ) * F ξ) = fun ξ ↦ (-1 : ℂ) • (ξ / (ξ - w) * F ξ) := by
    ext ξ
    rw [← neg_sub ξ w, div_neg]
    simp
  rw [lminus, lplus, this, Real.circleAverage_fun_smul]
  simp

/-- `lminus` as a Cauchy integral. -/
theorem lminus_eq_neg_circleIntegral {ρ : ℝ} (hρ : 0 < ρ) (F : ℂ → ℂ) (w : ℂ) :
    lminus ρ F w = -((2 * π * I)⁻¹ • ∮ ξ in C(0, ρ), (ξ - w)⁻¹ • F ξ) := by
  rw [← lplus_eq_circleIntegral hρ, lminus_eq_neg_lplus]

/-- At the centre, `lplus` is the circle mean. -/
theorem lplus_zero {ρ : ℝ} (hρ : ρ ≠ 0) (F : ℂ → ℂ) :
    lplus ρ F 0 = Real.circleAverage F 0 ρ := by
  refine Real.circleAverage_congr_sphere fun ξ hξ ↦ ?_
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp only [mem_sphere_iff_norm, sub_zero, norm_zero] at hξ
    exact hρ (abs_eq_zero.mp hξ.symm)
  simp [hξ0]

/-- `lplus ρ F` only depends on the values of `F` on the circle `|ξ| = ρ`. -/
theorem lplus_congr {ρ : ℝ} {F G : ℂ → ℂ} (h : EqOn F G (sphere 0 |ρ|)) (w : ℂ) :
    lplus ρ F w = lplus ρ G w :=
  Real.circleAverage_congr_sphere fun ξ hξ ↦ by simp only [h hξ]

/-- `lminus ρ F` only depends on the values of `F` on the circle `|ξ| = ρ`. -/
theorem lminus_congr {ρ : ℝ} {F G : ℂ → ℂ} (h : EqOn F G (sphere 0 |ρ|)) (w : ℂ) :
    lminus ρ F w = lminus ρ G w :=
  Real.circleAverage_congr_sphere fun ξ hξ ↦ by simp only [h hξ]

private theorem continuousOn_kernel {ρ : ℝ} {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    ContinuousOn (fun ξ : ℂ ↦ ξ / (ξ - w)) (sphere (0 : ℂ) ρ) := by
  have hne : ∀ ξ ∈ sphere (0 : ℂ) ρ, ξ - w ≠ 0 := by
    intro ξ hξ h
    rw [mem_sphere_zero_iff_norm] at hξ
    exact hw (by rw [← hξ, sub_eq_zero.mp h])
  exact ContinuousOn.div (f := fun ξ : ℂ ↦ ξ) (g := fun ξ : ℂ ↦ ξ - w) (by fun_prop)
    (by fun_prop) hne

private theorem continuousOn_kernel' {ρ : ℝ} {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    ContinuousOn (fun ξ : ℂ ↦ ξ / (w - ξ)) (sphere (0 : ℂ) ρ) := by
  have hne : ∀ ξ ∈ sphere (0 : ℂ) ρ, w - ξ ≠ 0 := by
    intro ξ hξ h
    rw [mem_sphere_zero_iff_norm] at hξ
    exact hw (by rw [← hξ, sub_eq_zero.mp h])
  exact ContinuousOn.div (f := fun ξ : ℂ ↦ ξ) (g := fun ξ : ℂ ↦ w - ξ) (by fun_prop)
    (by fun_prop) hne

/-- Additivity of `lplus` (off the circle). -/
theorem lplus_add {ρ : ℝ} (hρ : 0 ≤ ρ) {F G : ℂ → ℂ} (hF : ContinuousOn F (sphere 0 ρ))
    (hG : ContinuousOn G (sphere 0 ρ)) {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    lplus ρ (fun ξ ↦ F ξ + G ξ) w = lplus ρ F w + lplus ρ G w := by
  simp only [lplus, mul_add]
  exact Real.circleAverage_fun_add (((continuousOn_kernel hw).mul hF).circleIntegrable hρ)
    (((continuousOn_kernel hw).mul hG).circleIntegrable hρ)

/-- Additivity of `lminus` (off the circle). -/
theorem lminus_add {ρ : ℝ} (hρ : 0 ≤ ρ) {F G : ℂ → ℂ} (hF : ContinuousOn F (sphere 0 ρ))
    (hG : ContinuousOn G (sphere 0 ρ)) {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    lminus ρ (fun ξ ↦ F ξ + G ξ) w = lminus ρ F w + lminus ρ G w := by
  simp only [lminus, mul_add]
  exact Real.circleAverage_fun_add (((continuousOn_kernel' hw).mul hF).circleIntegrable hρ)
    (((continuousOn_kernel' hw).mul hG).circleIntegrable hρ)

/-- `lplus ρ F` is holomorphic inside the circle. -/
theorem differentiableOn_lplus {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 ρ)) : DifferentiableOn ℂ (lplus ρ F) (ball 0 ρ) := by
  have hne : ∀ p : ℂ × ℂ, p ∈ ball (0 : ℂ) ρ ×ˢ sphere (0 : ℂ) ρ → p.2 - p.1 ≠ 0 := by
    rintro ⟨w, ξ⟩ ⟨hw, hξ⟩ h
    simp only [mem_ball_zero_iff, mem_sphere_zero_iff_norm] at hw hξ
    simp only at hw hξ h
    rw [← sub_eq_zero.mp h] at hw
    exact absurd hξ hw.ne
  refine differentiableOn_circleAverage (f := fun w ξ ↦ ξ / (ξ - w) * F ξ) isOpen_ball hρ ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.div (f := fun p : ℂ × ℂ ↦ p.2)
      (g := fun p : ℂ × ℂ ↦ p.2 - p.1) (by fun_prop) (by fun_prop) hne) ?_
    exact hF.comp continuousOn_snd fun p hp ↦ hp.2
  · intro ξ hξ
    rw [mem_sphere_zero_iff_norm] at hξ
    refine DifferentiableOn.mul_const (DifferentiableOn.div (s := ball (0 : ℂ) ρ)
      (c := fun _ : ℂ ↦ ξ) (d := fun w : ℂ ↦ ξ - w) (differentiableOn_const _)
      (by fun_prop) fun w hw h ↦ ?_) _
    rw [mem_ball_zero_iff] at hw
    rw [← sub_eq_zero.mp h] at hw
    exact absurd hξ hw.ne

/-- `lminus ρ F` is holomorphic outside the circle. -/
theorem differentiableOn_lminus {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 ρ)) :
    DifferentiableOn ℂ (lminus ρ F) {w | ρ < ‖w‖} := by
  have hne : ∀ p : ℂ × ℂ, p ∈ {w : ℂ | ρ < ‖w‖} ×ˢ sphere (0 : ℂ) ρ → p.1 - p.2 ≠ 0 := by
    rintro ⟨w, ξ⟩ ⟨hw, hξ⟩ h
    simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm] at hw hξ
    simp only at hw hξ h
    rw [← sub_eq_zero.mp h] at hξ
    exact absurd hξ hw.ne'
  refine differentiableOn_circleAverage (f := fun w ξ ↦ ξ / (w - ξ) * F ξ)
    (isOpen_lt continuous_const continuous_norm) hρ ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.div (f := fun p : ℂ × ℂ ↦ p.2)
      (g := fun p : ℂ × ℂ ↦ p.1 - p.2) (by fun_prop) (by fun_prop) hne) ?_
    exact hF.comp continuousOn_snd fun p hp ↦ hp.2
  · intro ξ hξ
    rw [mem_sphere_zero_iff_norm] at hξ
    refine DifferentiableOn.mul_const (DifferentiableOn.div (s := {w : ℂ | ρ < ‖w‖})
      (c := fun _ : ℂ ↦ ξ) (d := fun w : ℂ ↦ w - ξ) (differentiableOn_const _)
      (by fun_prop) fun w hw h ↦ ?_) _
    rw [sub_eq_zero.mp h] at hw
    exact absurd hξ hw.ne'

private theorem continuousOn_inv_sub {ρ : ℝ} {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    ContinuousOn (fun ξ : ℂ ↦ (ξ - w)⁻¹) (sphere (0 : ℂ) ρ) := by
  have hne : ∀ ξ ∈ sphere (0 : ℂ) ρ, ξ - w ≠ 0 := by
    intro ξ hξ h
    rw [mem_sphere_zero_iff_norm] at hξ
    exact hw (by rw [← hξ, sub_eq_zero.mp h])
  exact ContinuousOn.inv₀ (f := fun ξ : ℂ ↦ ξ - w) (by fun_prop) hne

/-- The circle integral of `dslope F w` in terms of that of `F`. -/
private theorem circleIntegral_dslope {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 ρ)) {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    ∮ ξ in C(0, ρ), dslope F w ξ =
      (∮ ξ in C(0, ρ), (ξ - w)⁻¹ • F ξ) - (∮ ξ in C(0, ρ), (ξ - w)⁻¹) • F w := by
  have h1 : CircleIntegrable (fun ξ : ℂ ↦ (ξ - w)⁻¹ • F ξ) 0 ρ :=
    ((continuousOn_inv_sub hw).smul hF).circleIntegrable hρ
  have h2 : CircleIntegrable (fun ξ : ℂ ↦ (ξ - w)⁻¹ • F w) 0 ρ :=
    ((continuousOn_inv_sub hw).smul continuousOn_const).circleIntegrable hρ
  rw [← circleIntegral.integral_smul_const, ← circleIntegral.integral_sub h1 h2]
  refine circleIntegral.integral_congr hρ fun ξ hξ ↦ ?_
  have hξw : ξ ≠ w := by
    rintro rfl
    rw [mem_sphere_zero_iff_norm] at hξ
    exact hw hξ
  rw [dslope_of_ne _ hξw, slope_def_module, smul_sub]

/-- **Cauchy's formula on an annulus**: `F = P⁺F + P⁻F` between the two circles. -/
theorem lplus_add_lminus {F : ℂ → ℂ} {r₁ r₂ ρ ρ' : ℝ} (hr₁ : 0 ≤ r₁) (h₁ : r₁ < ρ)
    (h₂ : ρ' < r₂) (hF : DifferentiableOn ℂ F (annulus r₁ r₂)) {w : ℂ} (hρw : ρ < ‖w‖)
    (hwρ' : ‖w‖ < ρ') :
    lplus ρ' F w + lminus ρ F w = F w := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr₁ h₁
  have hρρ' : ρ ≤ ρ' := (hρw.trans hwρ').le
  have hρ'0 : 0 < ρ' := hρ0.trans_le hρρ'
  have hwA : w ∈ annulus r₁ r₂ := ⟨h₁.trans hρw, hwρ'.trans h₂⟩
  have hg : DifferentiableOn ℂ (dslope F w) (annulus r₁ r₂) :=
    (differentiableOn_dslope ((isOpen_annulus _ _).mem_nhds hwA)).2 hF
  have hcl : closedBall (0 : ℂ) ρ' \ ball 0 ρ ⊆ annulus r₁ r₂ := by
    rintro ξ ⟨h, h'⟩
    rw [mem_closedBall_zero_iff] at h
    rw [mem_ball_zero_iff, not_lt] at h'
    exact ⟨h₁.trans_le h', h.trans_lt h₂⟩
  have hcirc := circleIntegral_eq_of_differentiable_on_annulus_off_countable hρ0 hρρ'
    countable_empty (hg.continuousOn.mono hcl) fun z hz ↦
    hg.differentiableAt ((isOpen_annulus _ _).mem_nhds
      (hcl ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩))
  have hsph : ∀ r, r₁ < r → r < r₂ → ContinuousOn F (sphere 0 r) := fun r a b ↦
    hF.continuousOn.mono (sphere_subset_annulus a b)
  have hzero : ∮ ξ in C(0, ρ), (ξ - w)⁻¹ = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0.le countable_empty
      (ContinuousOn.inv₀ (f := fun ξ : ℂ ↦ ξ - w) (by fun_prop) fun ξ hξ h ↦ ?_)
      fun ξ hξ ↦ ?_
    · rw [mem_closedBall_zero_iff] at hξ
      rw [← sub_eq_zero.mp h] at hρw
      linarith
    · rw [Set.mem_sdiff, mem_ball_zero_iff] at hξ
      refine DifferentiableAt.inv (by fun_prop) fun h ↦ ?_
      rw [← sub_eq_zero.mp h] at hρw
      linarith [hξ.1]
  have hone : ∮ ξ in C(0, ρ'), (ξ - w)⁻¹ = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by rwa [mem_ball_zero_iff])
  rw [circleIntegral_dslope hρ'0.le (hsph ρ' (h₁.trans_le hρρ') h₂) hwρ'.ne,
    circleIntegral_dslope hρ0.le (hsph ρ h₁ (hρw.trans (hwρ'.trans h₂))) hρw.ne',
    hone, hzero] at hcirc
  rw [lplus_eq_circleIntegral hρ'0, lminus_eq_neg_circleIntegral hρ0]
  simp only [smul_eq_mul] at hcirc ⊢
  have _h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  generalize (∮ ξ in C(0, ρ'), (ξ - w)⁻¹ • F ξ) = A' at hcirc ⊢
  generalize (∮ ξ in C(0, ρ), (ξ - w)⁻¹ • F ξ) = A at hcirc ⊢
  have : A' = A + 2 * π * I * F w := by linear_combination hcirc
  rw [this]
  field_simp
  ring

/-- `P⁻` kills functions holomorphic on a disc containing the circle. -/
theorem lminus_eq_zero {F : ℂ → ℂ} {r ρ : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hF : DifferentiableOn ℂ F (ball 0 r)) {w : ℂ} (hw : ρ < ‖w‖) :
    lminus ρ F w = 0 := by
  rcases hρ.eq_or_lt with rfl | hρ0
  · simp [lminus, Real.circleAverage_zero]
  rw [lminus_eq_neg_circleIntegral hρ0]
  have hball : closedBall (0 : ℂ) ρ ⊆ ball 0 r := closedBall_subset_ball hρr
  have hne : ∀ ξ ∈ closedBall (0 : ℂ) ρ, ξ - w ≠ 0 := by
    intro ξ hξ h
    rw [mem_closedBall_zero_iff] at hξ
    rw [← sub_eq_zero.mp h] at hw
    linarith
  have hd : DifferentiableOn ℂ (fun ξ : ℂ ↦ (ξ - w)⁻¹ • F ξ) (closedBall 0 ρ) :=
    DifferentiableOn.smul (DifferentiableOn.inv (by fun_prop) hne) (hF.mono hball)
  rw [circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0.le countable_empty
    hd.continuousOn fun z hz ↦ hd.differentiableAt
      (mem_nhds_iff.2 ⟨ball 0 ρ, ball_subset_closedBall, isOpen_ball, hz.1⟩)]
  simp

/-- Crude bound for `lplus` on a large circle. -/
private theorem norm_lplus_le {R ε : ℝ} {F : ℂ → ℂ} {w : ℂ} (hR0 : 0 < R) (hR : 2 * ‖w‖ ≤ R)
    (hF : ContinuousOn F (sphere 0 R)) (hε : ∀ ξ ∈ sphere (0 : ℂ) R, ‖F ξ‖ ≤ ε) :
    ‖lplus R F w‖ ≤ 2 * ε := by
  have hwR : ‖w‖ ≠ R := by
    intro h
    rw [h] at hR
    linarith
  refine Real.norm_circleAverage_le_circleAverage_norm.trans
    (Real.circleAverage_mono_on_of_le_circle ?_ fun ξ hξ ↦ ?_)
  · exact (((continuousOn_kernel hwR).mul hF).norm).circleIntegrable hR0.le
  · rw [abs_of_pos hR0, mem_sphere_zero_iff_norm] at hξ
    have h1 : R / 2 ≤ ‖ξ - w‖ := by
      have := norm_sub_norm_le ξ w
      linarith
    have h2 : ‖ξ / (ξ - w)‖ ≤ 2 := by
      rw [norm_div, hξ, div_le_iff₀ (by linarith)]
      linarith
    rw [norm_mul]
    exact (mul_le_mul h2 (hε ξ (by rwa [mem_sphere_zero_iff_norm])) (norm_nonneg _)
      (by norm_num)).trans_eq' rfl

/-- `P⁻F = F` for `F` holomorphic outside a disc and tending to `0` at `∞`. -/
theorem lminus_eq_self {F : ℂ → ℂ} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hF : DifferentiableOn ℂ F {w | r < ‖w‖}) (hlim : Tendsto F (cocompact ℂ) (𝓝 0)) {w : ℂ}
    (hw : ρ < ‖w‖) :
    lminus ρ F w = F w := by
  -- for every large radius, `lplus R F w = F w - lminus ρ F w`
  have key : ∀ R : ℝ, ‖w‖ < R → lplus R F w = F w - lminus ρ F w := by
    intro R hR
    have hFa : DifferentiableOn ℂ F (annulus r (R + 1)) := hF.mono fun ξ hξ ↦ hξ.1
    have := lplus_add_lminus hr hrρ (by linarith) hFa hw hR
    linear_combination this
  have hsmall : ∀ ε : ℝ, 0 < ε → ‖F w - lminus ρ F w‖ ≤ 2 * ε := by
    intro ε hε
    have hev := Metric.tendsto_nhds.1 hlim ε hε
    rw [Filter.eventually_iff, mem_cocompact] at hev
    obtain ⟨t, ht, hts⟩ := hev
    obtain ⟨B, hB⟩ := ht.isBounded.subset_closedBall 0
    obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, 2 * ‖w‖ + 1 ≤ R ∧ B + 1 ≤ R :=
      ⟨max (2 * ‖w‖ + 1) (B + 1), le_max_left _ _, le_max_right _ _⟩
    have _hw0 := norm_nonneg w
    have hR0 : 0 < R := by linarith
    have hcont : ContinuousOn F (sphere 0 R) := by
      refine hF.continuousOn.mono fun ξ hξ ↦ ?_
      rw [mem_sphere_zero_iff_norm] at hξ
      change r < ‖ξ‖
      linarith
    rw [← key R (by linarith)]
    refine norm_lplus_le hR0 (by linarith) hcont fun ξ hξ ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hξ
    have hξt : ξ ∈ tᶜ := fun h ↦ by
      have := mem_closedBall_zero_iff.1 (hB h)
      linarith
    have := hts hξt
    simp only [mem_ofPred_eq, dist_zero_right] at this
    exact this.le
  have h0 : ‖F w - lminus ρ F w‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have := hsmall (ε / 2) (by positivity)
    linarith
  have := norm_le_zero_iff.1 h0
  linear_combination -this

/-- The circle means of a function holomorphic on an annulus do not depend on the radius. -/
theorem circleAverage_eq_of_annulus {F : ℂ → ℂ} {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ₁) (h₁' : ρ₁ < r₂) (h₂ : r₁ < ρ₂) (h₂' : ρ₂ < r₂)
    (hF : DifferentiableOn ℂ F (annulus r₁ r₂)) :
    Real.circleAverage F 0 ρ₁ = Real.circleAverage F 0 ρ₂ := by
  wlog h : ρ₁ ≤ ρ₂ generalizing ρ₁ ρ₂
  · exact (this h₂ h₂' h₁ h₁' (le_of_not_ge h)).symm
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt hr₁ h₁
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le h
  have hcl : closedBall (0 : ℂ) ρ₂ \ ball 0 ρ₁ ⊆ annulus r₁ r₂ := by
    rintro ξ ⟨h, h'⟩
    rw [mem_closedBall_zero_iff] at h
    rw [mem_ball_zero_iff, not_lt] at h'
    exact ⟨h₁.trans_le h', h.trans_lt h₂'⟩
  rw [Real.circleAverage_eq_circleIntegral hρ₁.ne', Real.circleAverage_eq_circleIntegral hρ₂.ne',
    circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable hρ₁ h
      countable_empty (f := F) (hF.continuousOn.mono hcl) fun z hz ↦
      hF.differentiableAt ((isOpen_annulus _ _).mem_nhds
        (hcl ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩))]

end COC
