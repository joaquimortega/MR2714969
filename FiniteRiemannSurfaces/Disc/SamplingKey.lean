/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SamplingNecessary

/-!
# Sampling in the disc: the key lemma of the necessary condition (blueprint M13, part E5)

A holomorphic function whose weighted modulus is the exponential of the Green potential of
`μ - Σ δ_λ`, and the contradiction with the sampling inequality if this potential is large.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS.Disc

/-- The holomorphic function `e^H` times the Blaschke product of the points `Z`: its weighted
modulus is the exponential of the Green potential of `μ` minus the points. -/
theorem exists_green_function {C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : AnalysisToolkit.IsSubharmonicWeight 𝔻 φ μ) (hμ : μ ≤ C • areaDisc) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (Z : Finset ℂ) (hZt : ∀ l ∈ Z, ‖l‖ < t) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 t) ∧ (∀ z ∈ Z, f z = 0) ∧
      ∀ z ∈ ball (0 : ℂ) t, z ∉ Z → ‖wt φ f z‖ = Real.exp
        ((2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) t, Gt t z w ∂μ - ∑ l ∈ Z, Gt t z l) := by
  obtain ⟨H, hH, hHre⟩ := greenRep h hμ ht
  set f : ℂ → ℂ := fun z ↦ exp (H z) *
    ∏ l ∈ Z, (t : ℂ) * (z - l) / ((t : ℂ) ^ 2 - conj l * z) with hf
  have hden : ∀ z ∈ ball (0 : ℂ) t, ∀ l ∈ Z, (t : ℂ) ^ 2 - conj l * z ≠ 0 := by
    intro z hz l hl h0
    have h1 := congrArg norm (sub_eq_zero.1 h0)
    rw [norm_pow, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le] at h1
    have h2 : ‖l‖ * ‖z‖ ≤ t * ‖z‖ := mul_le_mul_of_nonneg_right (hZt l hl).le (norm_nonneg z)
    have h3 : t * ‖z‖ < t * t := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) ht.1
    nlinarith
  have hfd : DifferentiableOn ℂ f (ball 0 t) := by
    refine hH.cexp.mul (DifferentiableOn.fun_finsetProd fun l hl ↦ ?_)
    exact DifferentiableOn.fun_div (by fun_prop) (by fun_prop) fun z hz ↦ hden z hz l hl
  have hfZ : ∀ z ∈ Z, f z = 0 := fun z hz ↦ by
    have : ∏ l ∈ Z, (t : ℂ) * (z - l) / ((t : ℂ) ^ 2 - conj l * z) = 0 :=
      Finset.prod_eq_zero hz (by rw [sub_self, mul_zero, zero_div])
    simp only [hf, this, mul_zero]
  refine ⟨f, hfd, hfZ, fun z hz hzZ ↦ ?_⟩
  have hfac : ∀ l ∈ Z, ‖(t : ℂ) * (z - l) / ((t : ℂ) ^ 2 - conj l * z)‖ =
      Real.exp (-Gt t z l) := by
    intro l hl
    have h1 : 0 < ‖z - l‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e ↦ hzZ (e ▸ hl))
    have h2 : 0 < ‖(t : ℂ) ^ 2 - conj l * z‖ := norm_pos_iff.2 (hden z hz l hl)
    rw [Gt, Real.exp_neg, Real.exp_log (div_pos h2 (mul_pos ht.1 h1)), inv_div, norm_div,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  rw [norm_wt, hf]
  simp only [norm_mul, norm_prod]
  rw [Finset.prod_congr rfl hfac, ← Real.exp_sum, Complex.norm_exp, hHre z hz,
    ← Real.exp_add, ← Real.exp_add, Finset.sum_neg_distrib]
  ring_nf

/-- The Green potential of `μ` minus the points `Z` is at most `C (R - d(0, z))` on the disc of
hyperbolic radius `R`. -/
theorem green_sub_points_le {C : ℝ≥0} {μ : Measure ℂ} (hμ : μ ≤ C • areaDisc) {R : ℝ}
    (hR0 : 0 < R) (Z : Finset ℂ) (hZt : ∀ l ∈ Z, ‖l‖ < tR R) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (tR R)) :
    (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) (tR R), Gt (tR R) z w ∂μ - ∑ l ∈ Z, Gt (tR R) z l ≤
      C * (R - dd 0 z) := by
  set t : ℝ := tR R with htR
  have ht := tR_mem_Ioo hR0
  rw [← htR] at ht
  have ht𝔻 : ball (0 : ℂ) t ⊆ 𝔻 := ball_subset_ball ht.2.le
  have htor := torsion hR0 (show z ∈ ball (0 : ℂ) (tR R) from htR ▸ hz)
  rw [← htR] at htor
  have hd : dd 0 z < R := (mem_ball_tR_iff (ht𝔻 hz)).1 (htR ▸ hz)
  have hd0 : 0 ≤ dd 0 z := by
    rw [dd_zero_left]
    exact mul_nonneg zero_le_two (Real.artanh_nonneg (norm_nonneg _))
  have hint : Integrable (fun w ↦ Gt t z w) (areaDisc.restrict (ball 0 t)) := by
    by_contra hn
    rw [integral_undef hn] at htor
    have h1 : 1 < Real.cosh (R / 2) / Real.cosh (dd 0 z / 2) := by
      rw [one_lt_div (Real.cosh_pos _), Real.cosh_lt_cosh, abs_of_nonneg (by linarith),
        abs_of_pos (by linarith)]
      linarith
    exact (mul_pos (mul_pos four_pos Real.pi_pos) (Real.log_pos h1)).ne htor.1
  have hG0 : ∀ᵐ w ∂(C • areaDisc).restrict (ball 0 t), 0 ≤ Gt t z w := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact Gt_nonneg (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hw)
  have h1 : ∫ w in ball (0 : ℂ) t, Gt t z w ∂μ ≤
      C * ∫ w in ball (0 : ℂ) t, Gt t z w ∂areaDisc := by
    have h2 := integral_mono_measure (Measure.restrict_mono subset_rfl hμ) hG0
      (show Integrable (fun w ↦ Gt t z w) ((C • areaDisc).restrict (ball 0 t)) by
        rw [Measure.restrict_smul]
        exact hint.smul_measure_nnreal)
    rwa [Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def,
      smul_eq_mul] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left htor.2 C.coe_nonneg)
  have h4 : 0 ≤ ∑ l ∈ Z, Gt t z l := Finset.sum_nonneg fun l hl ↦
    Gt_nonneg (mem_ball_zero_iff.1 hz) (hZt l hl)
  have h5 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 Real.two_pi_pos.le)
  have e : (2 * Real.pi)⁻¹ * (C * (2 * Real.pi * (R - dd 0 z))) = C * (R - dd 0 z) := by
    have := Real.pi_ne_zero
    field_simp
  linarith

/-- The product of a smooth function supported in `‖z‖ < t` and a function holomorphic there
is smooth on the whole plane. -/
private theorem contDiff_mul_of_tsupport_subset {v f : ℂ → ℂ} {t : ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvt : tsupport v ⊆ ball 0 t)
    (hf : DifferentiableOn ℂ f (ball 0 t)) : ContDiff ℝ (⊤ : ℕ∞) fun z ↦ v z * f z := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : z ∈ tsupport fun z ↦ v z * f z
  swap
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz)
  have hzt := hvt (tsupport_mul_subset_left hz)
  exact hv.contDiffAt.mul (((hf.contDiffOn isOpen_ball
    (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt (isOpen_ball.mem_nhds hzt)).restrict_scalars ℝ)

/-- For `χ` supported in `‖z‖ < t` and `f` holomorphic there, `∂̄(χ f) = (∂̄χ) f`. -/
private theorem dbar_mul_of_tsupport_subset {χ f : ℂ → ℂ} {t : ℝ} (hχ : Differentiable ℝ χ)
    (hχt : tsupport χ ⊆ ball 0 t) (hf : DifferentiableOn ℂ f (ball 0 t)) (z : ℂ) :
    AnalysisToolkit.dbar (fun w ↦ χ w * f w) z = AnalysisToolkit.dbar χ z * f z := by
  by_cases hzt : z ∈ ball (0 : ℂ) t
  · have h1 : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_ball.mem_nhds hzt)
    rw [AnalysisToolkit.dbar_mul (hχ z) (h1.restrictScalars ℝ),
      (AnalysisToolkit.differentiableAt_iff_dbar_eq_zero (h1.restrictScalars ℝ)).1 h1,
      mul_zero, add_zero]
  · have h1 : z ∉ tsupport χ := fun h ↦ hzt (hχt h)
    rw [AnalysisToolkit.dbar_eq_zero_of_notMem_tsupport fun h ↦ h1 (tsupport_mul_subset_left h),
      AnalysisToolkit.dbar_eq_zero_of_notMem_tsupport h1, zero_mul]

/-- The `∂̄` correction of a cut-off: if `|f| e^{-φ} ≤ S` on `‖z‖ < t` and `χ` is a cut-off
supported there with `(1 - ‖z‖²) |∂̄χ| ≤ C_X / L`, then there is `u` with `χ f - u` holomorphic
in the disc and `|u| e^{-φ} ≤ C₁ S C_X / L`. -/
private theorem exists_dbar_cutoff {φ : ℂ → ℝ} {C₁ C_X L t S : ℝ} (hC_X : 0 ≤ C_X) (hL0 : 0 < L)
    (hdbar : ∀ g : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 → ∀ B : ℝ, 0 ≤ B →
      (∀ z ∈ 𝔻, ‖g z‖ * (1 - ‖z‖ ^ 2) ≤ B * Real.exp (φ z)) →
      ∃ u : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u 𝔻 ∧ (∀ z ∈ 𝔻, AnalysisToolkit.dbar u z = g z) ∧
        ∀ z ∈ 𝔻, ‖u z‖ ≤ C₁ * B * Real.exp (φ z))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (ball 0 t)) (hS0 : 0 ≤ S)
    (hSle : ∀ z ∈ ball (0 : ℂ) t, ‖wt φ f z‖ ≤ S) {χ : ℂ → ℝ} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hsupp : tsupport χ ⊆ ball (0 : ℂ) t)
    (hχd : ∀ z ∈ 𝔻, (1 - ‖z‖ ^ 2) * ‖AnalysisToolkit.dbar (fun z ↦ (χ z : ℂ)) z‖ ≤ C_X / L) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ (fun z ↦ (χ z : ℂ) * f z - u z) 𝔻 ∧
      ∀ z ∈ 𝔻, ‖wt φ u z‖ ≤ C₁ * (S * C_X / L) := by
  set χc : ℂ → ℂ := fun z ↦ (χ z : ℂ)
  have hχcs : ContDiff ℝ (⊤ : ℕ∞) χc := ofRealCLM.contDiff.comp hχs
  have hχct : tsupport χc ⊆ ball (0 : ℂ) t :=
    (tsupport_comp_subset Complex.ofReal_zero χ).trans hsupp
  have hdbars : ContDiff ℝ (⊤ : ℕ∞) (AnalysisToolkit.dbar χc) :=
    AnalysisToolkit.contDiff_dbar hχcs (by exact_mod_cast le_top)
  set F : ℂ → ℂ := fun z ↦ χc z * f z with hF
  set g : ℂ → ℂ := fun z ↦ AnalysisToolkit.dbar χc z * f z with hg
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_mul_of_tsupport_subset hχcs hχct hfd
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_mul_of_tsupport_subset hdbars
    ((AnalysisToolkit.tsupport_dbar_subset χc).trans hχct) hfd
  have hB : 0 ≤ S * C_X / L := div_nonneg (mul_nonneg hS0 hC_X) hL0.le
  have hgb : ∀ z ∈ 𝔻, ‖g z‖ * (1 - ‖z‖ ^ 2) ≤ S * C_X / L * Real.exp (φ z) := by
    intro z hz
    by_cases hzt : z ∈ ball (0 : ℂ) t
    swap
    · have : g z = 0 := by
        rw [hg]
        change AnalysisToolkit.dbar χc z * f z = 0
        rw [AnalysisToolkit.dbar_eq_zero_of_notMem_tsupport fun h1 ↦ hzt (hχct h1), zero_mul]
      rw [this, norm_zero, zero_mul]
      exact mul_nonneg hB (Real.exp_pos _).le
    have h1 := hSle z hzt
    rw [norm_wt, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    have h2 := hχd z hz
    calc ‖g z‖ * (1 - ‖z‖ ^ 2)
        = ((1 - ‖z‖ ^ 2) * ‖AnalysisToolkit.dbar χc z‖) * ‖f z‖ := by
          rw [hg, norm_mul]
          ring
      _ ≤ C_X / L * (S * Real.exp (φ z)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (div_nonneg hC_X hL0.le)
      _ = S * C_X / L * Real.exp (φ z) := by ring
  obtain ⟨u, hus, hdu, hub⟩ := hdbar g hgs.contDiffOn (S * C_X / L) hB hgb
  refine ⟨u, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 : DifferentiableAt ℝ F z := (hFs.differentiable (by simp)) z
    have h2 : DifferentiableAt ℝ u z :=
      (hus.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (AnalysisToolkit.differentiableAt_iff_dbar_eq_zero (h1.sub h2)).2 ?_
    have h3 : AnalysisToolkit.dbar (fun z ↦ F z - u z) z + AnalysisToolkit.dbar u z =
        AnalysisToolkit.dbar F z := by
      rw [← AnalysisToolkit.dbar_add (g := u)
        (show DifferentiableAt ℝ (fun z ↦ F z - u z) z from h1.sub h2) h2]
      simp only [sub_add_cancel]
    rw [hdu z hz, hF, dbar_mul_of_tsupport_subset (hχcs.differentiable (by simp)) hχct hfd] at h3
    exact add_eq_right.1 h3
  · rw [norm_wt, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hub z hz

/-- A function holomorphic on `‖z‖ < t`, vanishing on the sampling set and almost maximal (in the
weighted sense) at the centre of a large cut-off contradicts the sampling inequality. Here `C₁` is
the constant of the `∂̄` estimate and `C_X / L` bounds the derivative of the cut-off `χ`. -/
theorem false_of_peak {c C K : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ)
    {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (hS : IsSampW φ Λ K) {C₁ C_X L t S : ℝ} (hC_X : 0 ≤ C_X)
    (hL : 8 * (K + 1) * C₁ * C_X ≤ L) (hL0 : 0 < L)
    (hdbar : ∀ g : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 → ∀ B : ℝ, 0 ≤ B →
      (∀ z ∈ 𝔻, ‖g z‖ * (1 - ‖z‖ ^ 2) ≤ B * Real.exp (φ z)) →
      ∃ u : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u 𝔻 ∧ (∀ z ∈ 𝔻, AnalysisToolkit.dbar u z = g z) ∧
        ∀ z ∈ 𝔻, ‖u z‖ ≤ C₁ * B * Real.exp (φ z))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (ball 0 t))
    (hfΛ : ∀ l ∈ Λ, l ∈ ball (0 : ℂ) t → f l = 0)
    (hS0 : 0 < S) (hSle : ∀ z ∈ ball (0 : ℂ) t, ‖wt φ f z‖ ≤ S) {z₀ : ℂ} (hz₀𝔻 : z₀ ∈ 𝔻)
    (hz₀S : S / 2 < ‖wt φ f z₀‖) {χ : ℂ → ℝ} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχI : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hsupp : tsupport χ ⊆ ball (0 : ℂ) t) (hχ1 : χ z₀ = 1)
    (hχd : ∀ z ∈ 𝔻, (1 - ‖z‖ ^ 2) * ‖AnalysisToolkit.dbar (fun z ↦ (χ z : ℂ)) z‖ ≤ C_X / L) :
    False := by
  have hφ := h.weight.continuousOn
  obtain ⟨u, hGd, hub⟩ := exists_dbar_cutoff hC_X hL0 hdbar hfd hS0.le hSle hχs hsupp hχd
  have hsmall : C₁ * (S * C_X / L) ≤ S / (8 * (K + 1)) := by
    have hK1 : (0 : ℝ) < 8 * (K + 1) := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hL0 hK1]
    have := mul_le_mul_of_nonneg_left hL hS0.le
    linarith
  have hu : ∀ z ∈ 𝔻, ‖wt φ u z‖ ≤ S / (8 * (K + 1)) := fun z hz ↦ (hub z hz).trans hsmall
  -- the holomorphic function contradicting the sampling inequality
  set F : ℂ → ℂ := fun z ↦ (χ z : ℂ) * f z with hF
  set G : ℂ → ℂ := fun z ↦ F z - u z with hG
  have hwG : ∀ z, wt φ G z = wt φ F z - wt φ u z := fun z ↦ by
    simp only [wt, hG, sub_mul]
  have hFb : ∀ z ∈ 𝔻, ‖wt φ F z‖ ≤ S := by
    intro z _
    have e : ‖wt φ F z‖ = χ z * ‖wt φ f z‖ := by
      rw [norm_wt, norm_wt, hF]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχI z).1, mul_assoc]
    rw [e]
    by_cases hzt : z ∈ ball (0 : ℂ) t
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hχI z).2).trans (hSle z hzt)
    · rw [image_eq_zero_of_notMem_tsupport fun h1 ↦ hzt (hsupp h1), zero_mul]
      exact hS0.le
  have hGmem : MemP ∞ φ G := by
    refine (memP_top_iff hφ).2 ⟨hGd, lt_of_le_of_lt
      (nrm_le_ofReal (a := S + S / (8 * (K + 1))) fun z hz ↦ ?_) ENNReal.ofReal_lt_top⟩
    rw [hwG]
    exact (norm_sub_le _ _).trans (add_le_add (hFb z hz) (hu z hz))
  have hGΛ : nrm φ Λ G ≤ ENNReal.ofReal (S / (8 * (K + 1))) := by
    refine nrm_le_ofReal fun l hl ↦ ?_
    have h1 : F l = 0 := by
      by_cases hlt : l ∈ ball (0 : ℂ) t
      · simp only [hF, hfΛ l hl hlt, mul_zero]
      · simp only [hF, image_eq_zero_of_notMem_tsupport fun h1 ↦ hlt (hsupp h1),
          Complex.ofReal_zero, zero_mul]
    have h2 : wt φ F l = 0 := by simp only [wt, h1, zero_mul]
    rw [hwG, h2, zero_sub, norm_neg]
    exact hu l (hΛ hl)
  have hKS : (K : ℝ) * (S / (8 * (K + 1))) ≤ S / 8 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_nonneg hS0.le K.coe_nonneg
    linarith
  have hGnorm : nrm φ 𝔻 G ≤ ENNReal.ofReal (S / 8) := by
    refine (hS G hGmem).trans ((mul_le_mul_right hGΛ _).trans ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hKS
  have hGz₀ : ‖wt φ G z₀‖ ≤ S / 8 := by
    have h1 := norm_wt_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGnorm) hz₀𝔻
    exact h1.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hGnorm)
  have hFz₀ : wt φ F z₀ = wt φ f z₀ := by
    simp only [wt, hF, hχ1, Complex.ofReal_one, one_mul]
  have h1 := norm_sub_norm_le (wt φ F z₀) (wt φ u z₀)
  rw [← hwG, hFz₀] at h1
  have h2 := hu z₀ hz₀𝔻
  have h3 : S / (8 * (K + 1)) ≤ S / 8 := by
    refine div_le_div_of_nonneg_left hS0.le (by norm_num) ?_
    linarith [K.coe_nonneg]
  linarith

end FRS.Disc
