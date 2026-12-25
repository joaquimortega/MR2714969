/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BerndtssonOrtegaCerda.Complex.LocalApprox

/-!
# M02 auxiliary: local holomorphic approximation with a derivative bound

On a disc where `φ ∈ C²` has bounded Laplacian, `φ - φ(a)` is uniformly close to `Re h` for a
holomorphic `h` with `h(a) = 0` and bounded derivative (`exists_local_holo_approx_deriv`), used
for the complex perturbation estimates of `LocalEstimates.lean`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Local holomorphic approximation with derivative bound -/

private theorem contDiffOn_dz_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u Ω) : ContDiffOn ℝ 1 (BOC.dz u) Ω := by
  have h : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  exact contDiffOn_const.mul ((h.clm_apply contDiffOn_const).sub
    (contDiffOn_const.mul (h.clm_apply contDiffOn_const)))

private theorem support_ofReal_bump_subset {a : ℂ} (χ : ContDiffBump a) :
    Function.support (fun z ↦ (χ z : ℂ)) ⊆ closedBall a χ.rOut := by
  intro z hz; by_contra hz'; apply hz
  rw [mem_closedBall, not_le] at hz'; simp [χ.zero_of_le_dist hz'.le]

/-- On a disc `ball a R ⊂ ball a R'` where `φ ∈ C²` has `|Δφ| ≤ M`, there is a holomorphic `h`
with `h a = 0`, `|φ - φ a - Re h| ≤ 32 M R R'`, and `‖∇(φ - Re h)‖ ≤ 16 M R'`. -/
theorem exists_local_holo_approx_deriv {φ : ℂ → ℝ} {a : ℂ} {R R' M : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hφ : ContDiffOn ℝ 2 φ (ball a R'))
    (hM : ∀ z ∈ ball a R', |paperLap φ z| ≤ M) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball a R) ∧ h a = 0 ∧
      (∀ z ∈ ball a R, |φ z - φ a - (h z).re| ≤ 32 * M * R * R') ∧
      (∀ z ∈ ball a R, ‖fderiv ℝ (fun w ↦ φ w - (h w).re) z‖ ≤ 16 * M * R') := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (mem_ball_self (hR.trans hRR')))
  have hR'0 : 0 ≤ R' := (hR.trans hRR').le
  set R₂ : ℝ := (R + R') / 2
  have hRR₂ : R < R₂ := by dsimp [R₂]; linarith
  have hR₂R' : R₂ < R' := by dsimp [R₂]; linarith
  have hsubR : ball a R ⊆ ball a R' := ball_subset_ball hRR'.le
  have hφat : ∀ z ∈ ball a R', ContDiffAt ℝ 2 φ z := fun z hz ↦
    hφ.contDiffAt (isOpen_ball.mem_nhds hz)
  let χ : ContDiffBump a := ⟨R, R₂, hR, hRR₂⟩
  have hχsupp : Function.support (fun z ↦ (χ z : ℂ)) ⊆ closedBall a R₂ :=
    support_ofReal_bump_subset χ
  set f : ℂ → ℂ := fun z ↦ (BOC.lap φ z : ℂ) * (χ z : ℂ)
  have hfc : Continuous f := BOC.continuous_mul_of_tsupport_subset isOpen_ball
    (continuous_ofReal.comp_continuousOn (BOC.continuousOn_lap isOpen_ball hφ))
    (continuous_ofReal.comp χ.continuous)
    ((closure_minimal hχsupp isClosed_closedBall).trans (closedBall_subset_ball hR₂R'))
  have hfcs : HasCompactSupport f :=
    (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_left
  have hfts : tsupport f ⊆ closedBall a R₂ :=
    tsupport_mul_subset_right.trans (closure_minimal hχsupp isClosed_closedBall)
  have hfM : ∀ z, ‖f z‖ ≤ M := fun z ↦ by
    simp only [f, norm_mul, norm_real, Real.norm_eq_abs]
    by_cases hz : z ∈ ball a R'
    · have hMz : |BOC.lap φ z| ≤ M := by rw [← paperLap_eq_boc_lap]; exact hM z hz
      simpa using mul_le_mul hMz ((abs_of_nonneg χ.nonneg).trans_le χ.le_one) (abs_nonneg _) hM0
    · simp [χ.zero_of_le_dist (hR₂R'.le.trans (not_lt.mp (by simpa using hz))), hM0]
  have hfeq : ∀ z ∈ ball a R, f z = BOC.lap φ z := fun z hz ↦ by
    simp [f, χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
  set T : ℂ → ℂ := BOC.cauchyTransform f
  have hTc : Continuous T := BOC.continuous_cauchyTransform hfc hfcs
  have hTb : ∀ w ∈ ball a R, ‖T w‖ ≤ 4 * M * R₂ := fun w hw ↦
    BOC.norm_cauchyTransform_le hfM hfts (ball_subset_closedBall (ball_subset_ball hRR₂.le hw))
  have hdz : ContDiffOn ℝ 1 (BOC.dz (BOC.cplx φ)) (ball a R') :=
    contDiffOn_dz_of_contDiffOn isOpen_ball (ofRealCLM.contDiff.comp_contDiffOn hφ)
  set K : ℂ → ℂ := BOC.dz (BOC.cplx φ) - T
  have hKsol : BOC.IsWeakDbarSol (ball a R) K 0 := by
    have h1 := (BOC.isWeakDbarSol_of_contDiffOn isOpen_ball hdz).mono hsubR
    have h2 := (BOC.isWeakDbarSol_cauchyTransform hfc hfcs).mono (subset_univ (ball a R))
    refine (h1.sub h2).congr isOpen_ball fun z hz ↦ ?_
    simp [BOC.dbar_dz_cplx (hφat z (hsubR hz)), hfeq z hz]
  have hKd : DifferentiableOn ℂ K (ball a R) := BOC.differentiableOn_of_isWeakDbarSol_zero
    isOpen_ball ((hdz.continuousOn.mono hsubR).sub hTc.continuousOn) hKsol
  obtain ⟨G, hGa, hG⟩ := hKd.isExactOn_ball.with_val_at a 0
  have hgrad : ∀ z ∈ ball a R, ‖fderiv ℝ (fun w ↦ φ w - (2 * G w).re) z‖ ≤ 16 * M * R' := by
    intro z hz
    have hφd : DifferentiableAt ℝ φ z := (hφat z (hsubR hz)).differentiableAt (by norm_num)
    let L : ℂ →L[ℝ] ℝ := fderiv ℝ φ z -
      (2 : ℝ) • (reCLM.comp (((1 : ℂ →L[ℂ] ℂ).smulRight (K z)).restrictScalars ℝ))
    have hFd : HasFDerivAt (fun w ↦ φ w - 2 * (G w).re) L z :=
      hφd.hasFDerivAt.sub
        ((reCLM.hasFDerivAt.comp z ((hG z hz).hasFDerivAt.restrictScalars ℝ)).const_mul 2)
    have hFd' : HasFDerivAt (fun w ↦ φ w - (2 * G w).re) L z := by
      simpa only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] using hFd
    rw [hFd'.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hLw : L w = 2 * (T z * w).re := by
      simp only [L, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
        reCLM_apply, smul_eq_mul, BOC.fderiv_real_eq_two_re_dz φ z w, K, Pi.sub_apply]
      rw [show (1 : ℂ →L[ℂ] ℂ) w = w from rfl, mul_comm w, sub_mul, sub_re]; ring
    rw [hLw, Real.norm_eq_abs, abs_mul, abs_two]
    have hMR : 8 * M * R₂ ≤ 16 * M * R' := by nlinarith
    calc 2 * |(T z * w).re| ≤ 2 * ‖T z * w‖ := by gcongr; exact abs_re_le_norm _
      _ = 2 * ‖T z‖ * ‖w‖ := by rw [norm_mul, mul_assoc]
      _ ≤ 2 * (4 * M * R₂) * ‖w‖ := by gcongr; exact hTb z hz
      _ = (8 * M * R₂) * ‖w‖ := by ring
      _ ≤ (16 * M * R') * ‖w‖ := by gcongr
  refine ⟨fun w ↦ 2 * G w,
    fun z hz ↦ ((hG z hz).differentiableAt.const_mul 2).differentiableWithinAt,
    by simp [hGa], ?_, hgrad⟩
  intro z hz
  have hdiff : DifferentiableOn ℝ (fun w ↦ φ w - (2 * G w).re) (ball a R) := fun x hx ↦
    (((hφat x (hsubR hx)).differentiableAt (by norm_num)).sub
      (reCLM.differentiableAt.comp x
        (((hG x hx).differentiableAt.const_mul 2).restrictScalars ℝ))).differentiableWithinAt
  have hmv := (convex_ball a R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx ↦ (hdiff.differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt)
    hgrad (mem_ball_self hR) hz
  rw [show φ a - (2 * G a).re = φ a by simp [hGa], Real.norm_eq_abs] at hmv
  have hza : ‖z - a‖ ≤ R := (mem_ball_iff_norm.mp hz).le
  calc |φ z - φ a - (2 * G z).re| = |φ z - (2 * G z).re - φ a| := by ring_nf
    _ ≤ 16 * M * R' * ‖z - a‖ := hmv
    _ ≤ 16 * M * R' * R := by gcongr
    _ ≤ 32 * M * R * R' := by nlinarith [mul_nonneg (mul_nonneg hM0 hR.le) hR'0]

end BD
