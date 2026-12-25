/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# M07 — Local holomorphic approximation of the weight

Substitute for the Riesz decomposition.  See `blueprint/M07_LocalApprox.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- `dz u` is `C¹` on an open set where `u` is `C²`. -/
private theorem contDiffOn_dz_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u Ω) : ContDiffOn ℝ 1 (dz u) Ω := by
  have h : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z 1) Ω := h.clm_apply contDiffOn_const
  have hI : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z I) Ω := h.clm_apply contDiffOn_const
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))

/-- The support of a `ContDiffBump`, viewed as a complex function, lies in the closed ball of
radius `rOut`. -/
private theorem support_ofReal_bump_subset {a : ℂ} (χ : ContDiffBump a) :
    Function.support (fun z ↦ (χ z : ℂ)) ⊆ closedBall a χ.rOut := by
  intro z hz
  by_contra hz'
  apply hz
  rw [mem_closedBall, not_le] at hz'
  simp [χ.zero_of_le_dist hz'.le]

private theorem norm_lap_mul_bump_le {φ : ℂ → ℝ} {a : ℂ} {R' M : ℝ} (χ : ContDiffBump a)
    (hM0 : 0 ≤ M) (hM : ∀ z ∈ Metric.ball a R', |lap φ z| ≤ M) (hχR : χ.rOut ≤ R') (z : ℂ) :
    ‖(lap φ z : ℂ) * (χ z : ℂ)‖ ≤ M := by
  simp only [norm_mul, norm_real, Real.norm_eq_abs]
  by_cases hz : z ∈ ball a R'
  · calc |lap φ z| * |χ z| ≤ M * 1 := by
          gcongr
          · exact hM z hz
          · rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
      _ = M := mul_one M
  · have h0 : χ z = 0 := by
      refine χ.zero_of_le_dist ?_
      rw [mem_ball, not_lt] at hz
      exact hχR.trans hz
    simp [h0, hM0]

/-- Operator norm bound for the derivative of `φ - 2 Re G`, where `G' = ∂φ - T`. -/
private theorem norm_local_approx_deriv_le {φ : ℂ → ℝ} (z t : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ht : ‖t‖ ≤ C) {k : ℂ} (hk : k = dz (cplx φ) z - t) :
    ‖fderiv ℝ φ z -
      (2 : ℝ) • (reCLM.comp (((1 : ℂ →L[ℂ] ℂ).smulRight k).restrictScalars ℝ))‖ ≤ 2 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w ↦ ?_)
  have hLw : (fderiv ℝ φ z -
      (2 : ℝ) • (reCLM.comp (((1 : ℂ →L[ℂ] ℂ).smulRight k).restrictScalars ℝ))) w =
      2 * (t * w).re := by
    simp only [_root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, reCLM_apply,
      smul_eq_mul, fderiv_real_eq_two_re_dz φ z w, hk]
    rw [show (1 : ℂ →L[ℂ] ℂ) w = w from rfl, mul_comm w, sub_mul, sub_re]
    ring
  rw [hLw, Real.norm_eq_abs, abs_mul, abs_two]
  calc 2 * |(t * w).re| ≤ 2 * ‖t * w‖ := by gcongr; exact abs_re_le_norm _
    _ = 2 * ‖t‖ * ‖w‖ := by rw [norm_mul, mul_assoc]
    _ ≤ 2 * C * ‖w‖ := by gcongr

theorem exists_local_holo_approx {φ : ℂ → ℝ} {a : ℂ} {R R' M : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hφ : ContDiffOn ℝ 2 φ (Metric.ball a R'))
    (hM : ∀ z ∈ Metric.ball a R', |lap φ z| ≤ M) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball a R) ∧ G a = 0 ∧
      ∀ z ∈ Metric.ball a R, |φ z - φ a - 2 * (G z).re| ≤ 16 * M * R * R' := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (mem_ball_self (hR.trans hRR')))
  set R₂ : ℝ := (R + R') / 2 with hR₂
  have hRR₂ : R < R₂ := by rw [hR₂]; linarith
  have hR₂R' : R₂ < R' := by rw [hR₂]; linarith
  have hsubR : ball a R ⊆ ball a R' := ball_subset_ball hRR'.le
  have hφat : ∀ z ∈ ball a R', ContDiffAt ℝ 2 φ z := fun z hz ↦
    hφ.contDiffAt (isOpen_ball.mem_nhds hz)
  -- Step 1: the cut-off `χ`, equal to `1` on `closedBall a R`, supported in `closedBall a R₂`.
  let χ : ContDiffBump a := ⟨R, R₂, hR, hRR₂⟩
  have hχsupp : Function.support (fun z ↦ (χ z : ℂ)) ⊆ closedBall a R₂ :=
    support_ofReal_bump_subset χ
  have hχ1 : ∀ z ∈ ball a R, χ z = 1 := fun z hz ↦
    χ.one_of_mem_closedBall (ball_subset_closedBall hz)
  -- the right-hand side `f = χ · lap φ`
  set f : ℂ → ℂ := fun z ↦ (lap φ z : ℂ) * (χ z : ℂ) with hf_def
  have hlapc : ContinuousOn (fun z ↦ (lap φ z : ℂ)) (ball a R') :=
    continuous_ofReal.comp_continuousOn (continuousOn_lap isOpen_ball hφ)
  have hχc : Continuous (fun z ↦ (χ z : ℂ)) := continuous_ofReal.comp χ.continuous
  have hχts : tsupport (fun z ↦ (χ z : ℂ)) ⊆ ball a R' :=
    (closure_minimal hχsupp isClosed_closedBall).trans (closedBall_subset_ball hR₂R')
  have hfc : Continuous f := continuous_mul_of_tsupport_subset isOpen_ball hlapc hχc hχts
  have hfcs : HasCompactSupport f :=
    (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_left
  have hfts : tsupport f ⊆ closedBall a R₂ :=
    tsupport_mul_subset_right.trans (closure_minimal hχsupp isClosed_closedBall)
  have hfM : ∀ z, ‖f z‖ ≤ M := fun z ↦ norm_lap_mul_bump_le χ hM0 hM hR₂R'.le z
  have hfeq : ∀ z ∈ ball a R, f z = lap φ z := fun z hz ↦ by
    simp [hf_def, hχ1 z hz]
  -- Step 2: the Cauchy transform `T` of `f`.
  set T : ℂ → ℂ := cauchyTransform f
  have hTc : Continuous T := continuous_cauchyTransform hfc hfcs
  have hTb : ∀ w ∈ ball a R, ‖T w‖ ≤ 4 * M * R₂ := fun w hw ↦
    norm_cauchyTransform_le hfM hfts (ball_subset_closedBall (ball_subset_ball hRR₂.le hw))
  have hTsol : IsWeakDbarSol univ T f := isWeakDbarSol_cauchyTransform hfc hfcs
  -- Step 3: `K = dz φ - T` is holomorphic on `ball a R`.
  have hcplx : ContDiffOn ℝ 2 (cplx φ) (ball a R') := ofRealCLM.contDiff.comp_contDiffOn hφ
  have hdz : ContDiffOn ℝ 1 (dz (cplx φ)) (ball a R') :=
    contDiffOn_dz_of_contDiffOn isOpen_ball hcplx
  set K : ℂ → ℂ := dz (cplx φ) - T
  have hKsol : IsWeakDbarSol (ball a R) K 0 := by
    have h1 := (isWeakDbarSol_of_contDiffOn isOpen_ball hdz).mono hsubR
    have h2 := hTsol.mono (subset_univ (ball a R))
    refine (h1.sub h2).congr isOpen_ball ?_
    intro z hz
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [dbar_dz_cplx (hφat z (hsubR hz)), hfeq z hz, sub_self]
  have hKc : ContinuousOn K (ball a R) := (hdz.continuousOn.mono hsubR).sub hTc.continuousOn
  have hKd : DifferentiableOn ℂ K (ball a R) :=
    differentiableOn_of_isWeakDbarSol_zero isOpen_ball hKc hKsol
  -- Step 4: a primitive `G` of `K` with `G a = 0`.
  obtain ⟨G, hGa, hG⟩ := hKd.isExactOn_ball.with_val_at a 0
  refine ⟨G, fun z hz ↦ (hG z hz).differentiableAt.differentiableWithinAt, hGa, ?_⟩
  -- Step 5: the mean value inequality for `F = φ - 2 Re G`.
  set F : ℂ → ℝ := fun z ↦ φ z - 2 * (G z).re with hF_def
  let L : ℂ → (ℂ →L[ℝ] ℝ) := fun z ↦ fderiv ℝ φ z -
    (2 : ℝ) • (reCLM.comp (((1 : ℂ →L[ℂ] ℂ).smulRight (K z)).restrictScalars ℝ))
  have hφd : ∀ z ∈ ball a R, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφat z (hsubR hz)).differentiableAt (by norm_num)
  have hFd : ∀ z ∈ ball a R, HasFDerivAt F (L z) z := by
    intro z hz
    have hGd := (hG z hz).hasFDerivAt.restrictScalars ℝ
    exact (hφd z hz).hasFDerivAt.sub ((reCLM.hasFDerivAt.comp z hGd).const_mul 2)
  have hR₂0 : 0 ≤ R₂ := by linarith
  have hLb : ∀ z ∈ ball a R, ‖L z‖ ≤ 2 * (4 * M * R₂) := fun z hz ↦
    norm_local_approx_deriv_le (φ := φ) z (T z) (by positivity) (hTb z hz) rfl
  intro z hz
  have hmv := (convex_ball a R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx ↦ (hFd x hx).hasFDerivWithinAt) hLb (mem_ball_self hR) hz
  have hFa : F a = φ a := by simp [hF_def, hGa]
  rw [hFa, Real.norm_eq_abs] at hmv
  have hza : ‖z - a‖ < R := mem_ball_iff_norm.mp hz
  have hFz : φ z - φ a - 2 * (G z).re = F z - φ a := by simp only [hF_def]; ring
  rw [hFz]
  calc |F z - φ a| ≤ 2 * (4 * M * R₂) * ‖z - a‖ := hmv
    _ ≤ 2 * (4 * M * R') * R := by
        have : 0 ≤ R₂ := by linarith
        have : 0 ≤ 2 * (4 * M * R') := by have := (hR.trans hRR').le; positivity
        gcongr
    _ ≤ 16 * M * R * R' := by nlinarith [mul_nonneg (mul_nonneg hM0 hR.le) (hR.trans hRR').le]

/-- Local Bergman inequality for weighted norms [p. 117, "the other inequality is trivial"]. -/
theorem norm_sq_mul_exp_le {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiff ℝ 2 φ) (hM : ∀ z, |lap φ z| ≤ M)
    {h : ℂ → ℂ} (hh : Differentiable ℂ h) {a : ℂ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (Real.pi * s ^ 2 * (‖h a‖ ^ 2 * Real.exp (-φ a))) ≤
      ENNReal.ofReal (Real.exp (64 * M)) *
        ∫⁻ z in Metric.ball a s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a)
  obtain ⟨G, hGd, hGa, hGb⟩ := exists_local_holo_approx (φ := φ) (a := a) (R := 1) (R' := 2)
    (M := M) one_pos one_lt_two hφ.contDiffOn (fun z _ ↦ hM z)
  set g : ℂ → ℂ := fun z ↦ h z * Complex.exp (-G z) with hg_def
  have hsub : ball a s ⊆ ball a 1 := ball_subset_ball hs1
  have hgd : DifferentiableOn ℂ g (ball a s) :=
    (hh.differentiableOn.mul hGd.neg.cexp).mono hsub
  have hga : g a = h a := by simp [hg_def, hGa]
  have hB := norm_sq_le_lintegral_ball hs hgd
  rw [hga] at hB
  have hpt : ∀ z ∈ ball a s, ENNReal.ofReal (Real.exp (-φ a)) * ENNReal.ofReal (‖g z‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp (64 * M)) * ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
    intro z hz
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hb : φ z - φ a - 2 * (G z).re ≤ 64 * M := by
      have := (abs_le.mp (hGb z (hsub hz))).2
      linarith
    have hgz : ‖g z‖ ^ 2 = ‖h z‖ ^ 2 * Real.exp (-2 * (G z).re) := by
      rw [hg_def, norm_mul, Complex.norm_exp, mul_pow, sq (Real.exp _), ← Real.exp_add, neg_re]
      ring_nf
    have hexp : Real.exp (-φ a) * Real.exp (-2 * (G z).re) ≤
        Real.exp (64 * M) * Real.exp (-φ z) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hgz]
    calc Real.exp (-φ a) * (‖h z‖ ^ 2 * Real.exp (-2 * (G z).re))
        = ‖h z‖ ^ 2 * (Real.exp (-φ a) * Real.exp (-2 * (G z).re)) := by ring
      _ ≤ ‖h z‖ ^ 2 * (Real.exp (64 * M) * Real.exp (-φ z)) := by gcongr
      _ = Real.exp (64 * M) * (‖h z‖ ^ 2 * Real.exp (-φ z)) := by ring
  calc ENNReal.ofReal (Real.pi * s ^ 2 * (‖h a‖ ^ 2 * Real.exp (-φ a)))
      = ENNReal.ofReal (Real.exp (-φ a)) * ENNReal.ofReal (Real.pi * s ^ 2 * ‖h a‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (Real.exp (-φ a)) * ∫⁻ z in ball a s, ENNReal.ofReal (‖g z‖ ^ 2) := by
        gcongr
    _ = ∫⁻ z in ball a s, ENNReal.ofReal (Real.exp (-φ a)) * ENNReal.ofReal (‖g z‖ ^ 2) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ z in ball a s, ENNReal.ofReal (Real.exp (64 * M)) *
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) :=
        setLIntegral_mono' measurableSet_ball hpt
    _ = ENNReal.ofReal (Real.exp (64 * M)) *
          ∫⁻ z in ball a s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end BOC
