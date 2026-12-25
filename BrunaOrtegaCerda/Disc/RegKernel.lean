/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Flat
import BrunaOrtegaCerda.Disc.Projection

/-!
# The regularized kernel and the good points (M12, §4.1)

See `blueprint/M12_DiscKernels.md`, §4.

`regKernel s z = K(z, ·) − (4π)⁻¹ W_s(· − z)`, where `W_s = OC.wFun (s²/4) s²` is the compactly
supported smooth correction of `log |·|²` (`0` off `B(0, s)`).  It is flat for
`0 < s ≤ (1 − |z|)/2` and `Δ regKernel s z = k_s(· − z) − π⁻¹ P(z, ·)` (`k_s = OC.bumpKernel s`), so
the extended Green identity gives `∫_𝔻 regKernel s z dμ = ∫_𝔻 v k_s(· − z) − ℙv(z)`
(`integral_regKernel_eq`).  At a.e. `z` (no atom of `μ`, `log |· − z|` locally `μ`-integrable)
`∫_𝔻 regKernel s z dμ → 𝕂[μ](z)` as `s → 0⁺` (`tendsto_integral_regKernel`).

The integrability lemmas `integrableOn_mul_of_bdd` and `integrableOn_mul_harmonicBergmanKernel`
(`v P(z, ·) ∈ L¹(𝔻)`) live here; they are shared by `Disc/Decomposition.lean` and M17.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## Laplacians of the pieces -/

/-- `ζ ↦ log |1 − z̄ ζ|²` is harmonic where `z̄ ζ ≠ 1`. -/
theorem laplacian_log_normSq_one_sub_eq_zero {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (fun w ↦ Real.log (‖1 - conj z * w‖ ^ 2)) ζ = 0 := by
  have hA : AnalyticAt ℂ (fun w : ℂ ↦ 1 - conj z * w) ζ := by fun_prop
  have hH := (hA.harmonicAt_log_norm h).const_smul (c := (2 : ℝ))
  have hfun : (fun w : ℂ ↦ Real.log (‖1 - conj z * w‖ ^ 2)) =
      (2 : ℝ) • fun w : ℂ ↦ Real.log ‖1 - conj z * w‖ := by
    funext w
    simp [Real.log_pow]
  rw [hfun]
  exact hH.2.self_of_nhds

/-- **`Δ_ζ[(1 − |ζ|²) Re((1 + z̄ ζ)/(1 − z̄ ζ))] = −4 P(z, ζ)`** (where `z̄ ζ ≠ 1`). -/
theorem laplacian_one_sub_normSq_mul_re {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * ((1 + conj z * w) / (1 - conj z * w)).re : ℝ)) ζ =
      -4 * harmonicBergmanKernel z ζ := by
  set a : ℂ := conj z with ha
  have hne : 1 - a * ζ ≠ 0 := h
  have hd : HasDerivAt (fun w : ℂ ↦ (1 + a * w) / (1 - a * w)) (2 * a / (1 - a * ζ) ^ 2) ζ := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + a * w) a ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul a).const_add 1
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 - a * w) (-a) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul a).const_sub 1
    refine (h1.div h2 hne).congr_deriv ?_
    ring
  have hAn : AnalyticAt ℂ (fun w : ℂ ↦ (1 + a * w) / (1 - a * w)) ζ := by
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 + a * w) ζ :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - a * w) ζ :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact h1.div h2 hne
  have hH := hAn.harmonicAt_re
  have hc : ContDiff ℝ 2 (fun t : ℝ ↦ 1 - t) := contDiff_const.sub contDiff_id
  have hform := laplacian_comp_normSq_mul hc hH.1
  have hderiv1 : ∀ t : ℝ, deriv (fun t : ℝ ↦ 1 - t) t = -1 := fun t ↦ by simp
  have hderiv2 : ∀ t : ℝ, deriv (deriv (fun t : ℝ ↦ 1 - t)) t = 0 := fun t ↦ by
    have : deriv (fun t : ℝ ↦ 1 - t) = fun _ ↦ (-1 : ℝ) := funext hderiv1
    rw [this]; simp
  have hfun : (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * ((1 + a * w) / (1 - a * w)).re : ℝ)) =
      fun w ↦ (fun t : ℝ ↦ 1 - t) (‖w‖ ^ 2) * (fun w : ℂ ↦ ((1 + a * w) / (1 - a * w)).re) w :=
    rfl
  have h0 : Δ (fun z : ℂ ↦ ((1 + a * z) / (1 - a * z)).re) ζ = 0 := hH.2.self_of_nhds
  rw [hfun, hform, hderiv1, hderiv2, h0,
    fderiv_re_apply hAn.differentiableAt, hd.deriv]
  have key : (1 + a * ζ) / (1 - a * ζ) + 2 * a / (1 - a * ζ) ^ 2 * ζ =
      2 * (1 - a * ζ)⁻¹ ^ 2 - 1 := by
    field_simp
    ring
  have hP : harmonicBergmanKernel z ζ = (2 * (1 - a * ζ)⁻¹ ^ 2 - 1 : ℂ).re := by
    unfold harmonicBergmanKernel
    have h1 : 1 - conj ζ * z = conj (1 - a * ζ) := by
      simp [ha, mul_comm]
    rw [h1, ← map_inv₀, ← map_pow, Complex.conj_re]
    generalize (1 - a * ζ)⁻¹ ^ 2 = X
    simp
  have key' := congrArg Complex.re key
  rw [Complex.add_re] at key'
  rw [hP]
  linarith [key']

/-! ## The regularized kernel -/

/-- `K(z, ·)` with the logarithmic singularity at `z` smoothed at scale `s`:
`(4π)⁻¹ {−S_s(|ζ − z|²) − log |1 − z̄ ζ|² + (1 − |ζ|²) Re((1 + z̄ ζ)/(1 − z̄ ζ))}`, where
`S_s = OC.sFun (s²/4) s²` equals `−log` on `[s², ∞)`. -/
def regKernel (s : ℝ) (z ζ : ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    (-OC.sFun (s ^ 2 / 4) (s ^ 2) (‖ζ - z‖ ^ 2) - Real.log (‖1 - conj z * ζ‖ ^ 2) +
      (1 - ‖ζ‖ ^ 2) * ((1 + conj z * ζ) / (1 - conj z * ζ)).re)

private theorem isOpen_setOf_one_sub_ne (z : ℂ) : IsOpen {ζ : ℂ | 1 - conj z * ζ ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

private theorem analyticAt_ratio {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ (1 + conj z * w) / (1 - conj z * w)) ζ := by
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 + conj z * w) ζ :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - conj z * w) ζ :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact h1.div h2 h

private theorem contDiffOn_logTerm (z : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun ζ : ℂ ↦ Real.log (‖1 - conj z * ζ‖ ^ 2))
      {ζ | 1 - conj z * ζ ≠ 0} := by
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun ζ : ℂ ↦ ‖1 - conj z * ζ‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  exact hn.contDiffOn.log fun ζ hζ ↦ by
    have : 1 - conj z * ζ ≠ 0 := hζ
    positivity

private theorem contDiffOn_poissonTerm (z : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ζ : ℂ ↦ (1 - ‖ζ‖ ^ 2) * ((1 + conj z * ζ) / (1 - conj z * ζ)).re)
      {ζ | 1 - conj z * ζ ≠ 0} := by
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun ζ : ℂ ↦ (1 + conj z * ζ) / (1 - conj z * ζ))
      {ζ | 1 - conj z * ζ ≠ 0} := by
    have : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ (1 + conj z * ζ) / (1 - conj z * ζ))
        {ζ | 1 - conj z * ζ ≠ 0} := fun ζ hζ ↦ analyticAt_ratio hζ
    exact (this.contDiffOn (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (isOpen_setOf_one_sub_ne z).uniqueDiffOn).restrict_scalars ℝ
  exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn.mul
      (Complex.reCLM.contDiff.comp_contDiffOn hR)

theorem contDiffOn_regKernel {s : ℝ} (hs : 0 < s) (z : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (regKernel s z) {ζ | 1 - conj z * ζ ≠ 0} := by
  have hA : ContDiff ℝ (⊤ : ℕ∞)
      (fun ζ : ℂ ↦ -OC.sFun (s ^ 2 / 4) (s ^ 2) (‖ζ - z‖ ^ 2)) :=
    (OC.contDiff_sFun_normSq_sub hs z).neg
  exact contDiffOn_const.mul ((hA.contDiffOn.sub (contDiffOn_logTerm z)).add
    (contDiffOn_poissonTerm z))

/-- `Δ_ζ regKernel s z ζ = k_s(ζ − z) − π⁻¹ P(z, ζ)`. -/
theorem laplacian_regKernel {s : ℝ} (hs : 0 < s) {z ζ : ℂ} (h : 1 - conj z * ζ ≠ 0) :
    Δ (regKernel s z) ζ = OC.bumpKernel s (ζ - z) - Real.pi⁻¹ * harmonicBergmanKernel z ζ := by
  have hΩ : {w : ℂ | 1 - conj z * w ≠ 0} ∈ 𝓝 ζ := (isOpen_setOf_one_sub_ne z).mem_nhds h
  set S : ℂ → ℝ := fun w ↦ OC.sFun (s ^ 2 / 4) (s ^ 2) (‖w - z‖ ^ 2) with hSdef
  set L : ℂ → ℝ := fun w ↦ Real.log (‖1 - conj z * w‖ ^ 2) with hLdef
  set C : ℂ → ℝ := fun w ↦ (1 - ‖w‖ ^ 2) * ((1 + conj z * w) / (1 - conj z * w)).re
    with hCdef
  have hS : ContDiffAt ℝ 2 S ζ := (OC.contDiff_sFun_normSq_sub hs z).contDiffAt.of_le (by norm_cast)
  have hL : ContDiffAt ℝ 2 L ζ := ((contDiffOn_logTerm z).contDiffAt hΩ).of_le (by norm_cast)
  have hC : ContDiffAt ℝ 2 C ζ := ((contDiffOn_poissonTerm z).contDiffAt hΩ).of_le (by norm_cast)
  have hfun : regKernel s z = (4 * Real.pi)⁻¹ • ((-S - L) + C) := by
    funext w
    simp [regKernel, hSdef, hLdef, hCdef]
  have hnS : ContDiffAt ℝ 2 (-S) ζ := hS.neg
  have hsub : ContDiffAt ℝ 2 (-S - L) ζ := hnS.sub hL
  have hsum : ContDiffAt ℝ 2 ((-S - L) + C) ζ := hsub.add hC
  have hΔS : Δ S ζ = -(4 * Real.pi) * OC.bumpKernel s (ζ - z) := OC.laplacian_sFun_normSq_sub hs z ζ
  have hΔL : Δ L ζ = 0 := laplacian_log_normSq_one_sub_eq_zero h
  have hΔC : Δ C ζ = -4 * harmonicBergmanKernel z ζ := laplacian_one_sub_normSq_mul_re h
  rw [hfun, InnerProductSpace.laplacian_smul _ hsum, hsub.laplacian_add hC,
    hnS.laplacian_sub hL, InnerProductSpace.laplacian_neg]
  simp only [Pi.neg_apply, smul_eq_mul, hΔS, hΔL, hΔC]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private theorem wFun_eq (a b : ℝ) (x : ℂ) :
    OC.wFun a b x = Real.log (‖x‖ ^ 2) + OC.sFun a b (‖x‖ ^ 2) := rfl

/-- Off `ζ = z`, `regKernel s z = K(z, ·) − (4π)⁻¹ W_s(· − z)`. -/
theorem regKernel_eq_sub_wFun {s : ℝ} {z ζ : ℂ} (hζz : ζ ≠ z) (h : 1 - conj z * ζ ≠ 0) :
    regKernel s z ζ = discKernel z ζ - (4 * Real.pi)⁻¹ * OC.wFun (s ^ 2 / 4) (s ^ 2) (ζ - z) := by
  have hD : ‖1 - conj ζ * z‖ = ‖1 - conj z * ζ‖ := OC.mk_norm_one_sub_conj_mul_comm ζ z
  have hnz : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hζz)
  have hw : ‖conj z * ζ‖ = ‖z‖ * ‖ζ‖ := by rw [norm_mul, Complex.norm_conj]
  unfold regKernel discKernel
  rw [hD, wFun_eq, re_div_one_add _ h, hw, Real.log_div (by positivity) (by positivity)]
  field_simp
  ring

/-- `regKernel s z ζ = K(z, ζ)` for `|ζ − z| ≥ s`. -/
theorem regKernel_eq_discKernel {s : ℝ} (hs : 0 < s) {z ζ : ℂ} (hsz : s ≤ ‖ζ - z‖)
    (h : 1 - conj z * ζ ≠ 0) : regKernel s z ζ = discKernel z ζ := by
  have hζz : ζ ≠ z := fun e ↦ by
    rw [e, sub_self, norm_zero] at hsz; linarith
  rw [regKernel_eq_sub_wFun hζz h, OC.wFun_eq_zero (OC.bump_pos hs) (OC.bump_lt hs)
    (pow_le_pow_left₀ hs.le hsz 2)]
  ring

/-- Near the pole: `|regKernel s z ζ − K(z, ζ)| ≤ (4π)⁻¹ (2 |log |ζ − z|| + C₀)` for
`0 < s ≤ 1`, `ζ ≠ z` in `𝔻`. -/
theorem exists_abs_regKernel_sub_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z ∈ disc, ∀ ζ ∈ disc, ζ ≠ z →
      |regKernel s z ζ - discKernel z ζ| ≤ (4 * Real.pi)⁻¹ * (2 * |Real.log ‖ζ - z‖| + C₀) := by
  obtain ⟨C, hC0, hC⟩ := OC.exists_abs_wFun_bump_le
  refine ⟨C, hC0, fun s hs hs1 z hz ζ hζ hζz ↦ ?_⟩
  have h : 1 - conj z * ζ ≠ 0 := by
    intro e
    have h1 : ‖conj z * ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      have := mem_ball_zero_iff.1 hz
      have := mem_ball_zero_iff.1 hζ
      nlinarith [norm_nonneg z, norm_nonneg ζ]
    have : conj z * ζ = 1 := by linear_combination -e
    rw [this] at h1; simp at h1
  have hx : ζ - z ≠ 0 := sub_ne_zero.2 hζz
  have := hC s hs hs1 (ζ - z) hx
  have hlog : |Real.log (‖ζ - z‖ ^ 2)| = 2 * |Real.log ‖ζ - z‖| := by
    rw [Real.log_pow]; simp [abs_mul]
  rw [regKernel_eq_sub_wFun hζz h, sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹)]
  rw [hlog] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- `1 − z̄ζ ≠ 0` for `|z| < 1`, `|ζ| ≤ 1` (from `OC.one_sub_conj_mul_ne_zero`). -/
private theorem one_sub_conj_mul_ne_zero {z ζ : ℂ} (hz : ‖z‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    1 - conj z * ζ ≠ 0 :=
  OC.one_sub_conj_mul_ne_zero ((mul_le_of_le_one_right (norm_nonneg z) hζ).trans_lt hz)

/-- `regKernel s z` is flat for `0 < s ≤ (1 − |z|)/2`. -/
theorem isFlat_regKernel {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ disc)
    (hsz : s ≤ (1 - ‖z‖) / 2) : IsFlat (regKernel s z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set δ : ℝ := 1 - ‖z‖ with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith [norm_nonneg z]
  have hU : closedBall (0 : ℂ) 1 ⊆ {ζ : ℂ | 1 - conj z * ζ ≠ 0} := fun ζ hζ ↦
    one_sub_conj_mul_ne_zero hz1 (mem_closedBall_zero_iff.1 hζ)
  have hsm := contDiffOn_regKernel hs z
  -- compact part
  set ρ : ℝ := (1 + ‖z‖) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hcl : closedBall (0 : ℂ) ρ ⊆ {ζ : ℂ | 1 - conj z * ζ ≠ 0} := fun ζ hζ ↦
    one_sub_conj_mul_ne_zero hz1 ((mem_closedBall_zero_iff.1 hζ).trans hρ1.le)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    ((hsm.continuousOn).mono hcl)
  set L : ℝ := Real.log (4 / δ)
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδpos]; linarith)
  refine ⟨_, (isOpen_setOf_one_sub_ne z), hU, hsm,
    max (4 / Real.pi * (4 / δ ^ 2) * (1 + L)) (4 * max M 0 / δ ^ 2), fun ζ hζ ↦ ?_⟩
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
  have hζU : 1 - conj z * ζ ≠ 0 := one_sub_conj_mul_ne_zero hz1 hζ1.le
  have h0 := norm_nonneg ζ
  by_cases hc : ρ ≤ ‖ζ‖
  · have hzζ : δ / 2 ≤ ‖ζ - z‖ := by
      have := norm_sub_norm_le ζ z
      rw [hδ]; rw [hρ] at hc; linarith
    have hsz' : s ≤ ‖ζ - z‖ := hsz.trans hzζ
    rw [regKernel_eq_discKernel hs hsz' hζU]
    have hD : ‖1 - conj ζ * z‖ = ‖1 - conj z * ζ‖ := OC.mk_norm_one_sub_conj_mul_comm ζ z
    have hw : ‖conj z * ζ‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg z]
    have hD1 : δ ≤ ‖1 - conj z * ζ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (conj z * ζ)
      rw [norm_one] at this; rw [hδ]; linarith
    have hD2 : ‖1 - conj z * ζ‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) (conj z * ζ)
      rw [norm_one] at this
      have : ‖z‖ < 1 := hz1
      linarith
    have hK := abs_discKernel_le hz hζ
    rw [hD] at hK
    set D : ℝ := ‖1 - conj z * ζ‖
    have hDpos : 0 < D := hδpos.trans_le hD1
    have hnz : 0 < ‖ζ - z‖ := (by linarith : 0 < δ / 2).trans_le hzζ
    have e1 : ((1 - ‖ζ‖ ^ 2) / D) ^ 2 ≤ 4 * (1 - ‖ζ‖) ^ 2 / δ ^ 2 := by
      rw [div_pow]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hδpos.le hD1 2)
      have : (1 - ‖ζ‖ ^ 2) ^ 2 = (1 - ‖ζ‖) ^ 2 * (1 + ‖ζ‖) ^ 2 := by ring
      rw [this]
      have h4 : (1 + ‖ζ‖) ^ 2 ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (1 - ‖ζ‖))]
    have e2 : 1 + Real.log (D / ‖ζ - z‖) ≤ 1 + L := by
      have : D / ‖ζ - z‖ ≤ 4 / δ := by
        rw [div_le_div_iff₀ hnz hδpos]
        nlinarith [mul_le_mul_of_nonneg_right hD2 hδpos.le]
      have := Real.log_le_log (div_pos hDpos hnz) this
      linarith
    have hA : 0 ≤ 4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 := by positivity
    calc |discKernel z ζ| ≤ 4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 * (1 + Real.log (D / ‖ζ - z‖)) :=
          hK
      _ ≤ 4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / D) ^ 2 * (1 + L) :=
          mul_le_mul_of_nonneg_left e2 hA
      _ ≤ 4 / Real.pi * (4 * (1 - ‖ζ‖) ^ 2 / δ ^ 2) * (1 + L) := by
          gcongr
      _ = 4 / Real.pi * (4 / δ ^ 2) * (1 + L) * (1 - ‖ζ‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hc := not_le.1 hc
    have hm := hM ζ (mem_closedBall_zero_iff.2 hc.le)
    rw [Real.norm_eq_abs] at hm
    have hd : δ / 2 ≤ 1 - ‖ζ‖ := by rw [hρ] at hc; rw [hδ]; linarith
    have hq : δ ^ 2 / 4 ≤ (1 - ‖ζ‖) ^ 2 := by nlinarith [hd, hδpos]
    calc |regKernel s z ζ| ≤ max M 0 := hm.trans (le_max_left _ _)
      _ = 4 * max M 0 / δ ^ 2 * (δ ^ 2 / 4) := by field_simp
      _ ≤ 4 * max M 0 / δ ^ 2 * (1 - ‖ζ‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Integrability of a product with a bounded function on the disc. -/
theorem integrableOn_mul_of_bdd {f g : ℂ → ℝ} (hf : IntegrableOn f disc)
    (hg : AEStronglyMeasurable g (volume.restrict disc)) {C : ℝ} (hC : ∀ ζ ∈ disc, ‖g ζ‖ ≤ C) :
    IntegrableOn (fun ζ ↦ f ζ * g ζ) disc := by
  refine Integrable.mono' (hf.norm.mul_const C) (hf.1.mul hg) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with ζ hζ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC ζ hζ) (norm_nonneg _)

/-- `v P(z, ·)` is integrable on `𝔻` for `v ∈ L¹(𝔻)`, `z ∈ 𝔻`. -/
theorem integrableOn_mul_harmonicBergmanKernel {v : ℂ → ℝ} (hv : IntegrableOn v disc) {z : ℂ}
    (hz : z ∈ disc) : IntegrableOn (fun ζ ↦ v ζ * harmonicBergmanKernel z ζ) disc := by
  refine integrableOn_mul_of_bdd hv ?_ (C := 2 / (1 - ‖z‖) ^ 2 + 1) fun ζ hζ ↦ ?_
  · exact (measurable_harmonicBergmanKernel.comp measurable_prodMk_left).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_harmonicBergmanKernel_le_of_norm_le (by simpa using hz) le_rfl
      (mem_ball_zero_iff.1 hζ).le

/-- The Green identity for `regKernel`:
`∫_𝔻 regKernel s z dμ = ∫_𝔻 v k_s(· − z) − ℙ v(z)`. -/
theorem integral_regKernel_eq {v : ℂ → ℝ} {μ : Measure ℂ} (hv : IntegrableOn v disc)
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) (hΔ : IsWeakLaplacian disc v μ)
    {z : ℂ} (hz : z ∈ disc) {s : ℝ} (hs : 0 < s) (hsz : s ≤ (1 - ‖z‖) / 2) :
    ∫ ζ in disc, regKernel s z ζ ∂μ =
      (∫ ζ in disc, v ζ * OC.bumpKernel s (ζ - z)) - harmonicProj v z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hflat := isFlat_regKernel hs hz hsz
  obtain ⟨-, hG⟩ := integral_eq_integral_mul_laplacian_of_isFlat hv hμ hΔ hflat
  rw [hG]
  have hk : IntegrableOn (fun ζ ↦ v ζ * OC.bumpKernel s (ζ - z)) disc :=
    integrableOn_mul_of_bdd hv
      ((OC.contDiff_bumpKernel s).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
      (C := 4 / (Real.pi * s ^ 2)) fun ζ _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (OC.bumpKernel_nonneg hs _)]
        refine (OC.bumpKernel_le hs _).trans ?_
        have : (ball (0 : ℂ) s).indicator (1 : ℂ → ℝ) (ζ - z) ≤ 1 := by
          by_cases h : ζ - z ∈ ball (0 : ℂ) s <;> simp [h]
        calc _ ≤ 4 / (Real.pi * s ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := mul_one _
  have hP : IntegrableOn (fun ζ ↦ v ζ * harmonicBergmanKernel z ζ) disc :=
    integrableOn_mul_harmonicBergmanKernel hv hz
  have hcongr : ∫ ζ in disc, v ζ * Δ (regKernel s z) ζ =
      ∫ ζ in disc, (v ζ * OC.bumpKernel s (ζ - z) -
        Real.pi⁻¹ * (v ζ * harmonicBergmanKernel z ζ)) := by
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    have h := one_sub_conj_mul_ne_zero hz1 (mem_ball_zero_iff.1 hζ).le
    simp only [laplacian_regKernel hs h]
    ring
  rw [hcongr, integral_sub hk (hP.const_mul _), integral_const_mul]
  rfl

/-! ## Almost every point is good -/

/-- For a.e. `z ∈ 𝔻`, `z` is not an atom of `μ` (Tonelli on the diagonal). -/
theorem ae_measure_singleton_eq_zero {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∀ᵐ z ∂(volume.restrict disc), μ {z} = 0 := by
  have : SigmaFinite (μ.restrict disc) := sigmaFinite_restrict_disc hμ
  set ν : Measure ℂ := μ.restrict disc with hν
  set ρ : Measure ℂ := volume.restrict disc with hρ
  have hmeas : Measurable (fun p : ℂ × ℂ ↦ ({p.1} : Set ℂ).indicator (1 : ℂ → ℝ≥0∞) p.2) := by
    have : (fun p : ℂ × ℂ ↦ ({p.1} : Set ℂ).indicator (1 : ℂ → ℝ≥0∞) p.2) =
        (Set.diagonal ℂ).indicator 1 := by
      funext p
      simp only [indicator, mem_singleton_iff, mem_diagonal_iff, Pi.one_apply]
      by_cases h : p.2 = p.1
      · simp [h]
      · simp [h, Ne.symm h]
    rw [this]
    exact measurable_one.indicator measurableSet_diagonal
  have hswap := lintegral_lintegral_swap (μ := ρ) (ν := ν)
    (f := fun z ζ ↦ ({z} : Set ℂ).indicator (1 : ℂ → ℝ≥0∞) ζ) hmeas.aemeasurable
  have hR : ∫⁻ ζ, ∫⁻ z, ({z} : Set ℂ).indicator (1 : ℂ → ℝ≥0∞) ζ ∂ρ ∂ν = 0 := by
    have : ∀ ζ, ∫⁻ z, ({z} : Set ℂ).indicator (1 : ℂ → ℝ≥0∞) ζ ∂ρ = 0 := fun ζ ↦ by
      have h2 : (fun z ↦ ({z} : Set ℂ).indicator (1 : ℂ → ℝ≥0∞) ζ) =
          ({ζ} : Set ℂ).indicator 1 := by
        funext z
        simp only [indicator, mem_singleton_iff, Pi.one_apply]
        by_cases h : z = ζ
        · simp [h]
        · simp [h, Ne.symm h]
      rw [h2, lintegral_indicator_one (measurableSet_singleton ζ), hρ,
        Measure.restrict_apply (measurableSet_singleton ζ)]
      exact measure_mono_null inter_subset_left (measure_singleton ζ)
    simp only [this, lintegral_zero]
  have hL : ∀ z, ∫⁻ ζ, ({z} : Set ℂ).indicator (1 : ℂ → ℝ≥0∞) ζ ∂ν = ν {z} := fun z ↦
    lintegral_indicator_one (measurableSet_singleton z)
  simp only [hL] at hswap
  rw [hR] at hswap
  have hm : Measurable fun z ↦ ν {z} := by
    have := hmeas.lintegral_prod_right' (ν := ν)
    simpa only [hL] using this
  have hae := (lintegral_eq_zero_iff hm).1 hswap
  filter_upwards [hae, ae_restrict_mem measurableSet_ball] with z hz hzd
  rw [Pi.zero_apply] at hz
  rwa [hν, Measure.restrict_apply' measurableSet_ball, inter_eq_left.2 (singleton_subset_iff.2 hzd)]
    at hz

private theorem ae_integrableOn_log_ball {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {R : ℝ} (hR : R < 1) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) R)),
      IntegrableOn (fun ζ ↦ Real.log ‖ζ - z‖) (ball (0 : ℂ) R) μ := by
  set B : Set ℂ := ball (0 : ℂ) R
  have hBd : closedBall (0 : ℂ) R ⊆ disc := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx; rw [mem_ball_zero_iff]; linarith
  have hμB : μ B < ∞ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (hμ _ (isCompact_closedBall _ _) hBd)
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hμB⟩
  obtain ⟨M, hM⟩ := OC.integrableOn_log_norm_sub_uniform (isCompact_closedBall (0 : ℂ) 1)
    (isCompact_closedBall (0 : ℂ) 1)
  have hBc : B ⊆ closedBall (0 : ℂ) 1 := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx; rw [mem_closedBall_zero_iff]; linarith
  have hmeas : Measurable (fun p : ℂ × ℂ ↦ ‖Real.log ‖p.2 - p.1‖‖ₑ) :=
    (Real.measurable_log.comp (measurable_snd.sub measurable_fst).norm).eNorm
  have hswap := lintegral_lintegral_swap (μ := volume.restrict B) (ν := μ.restrict B)
    (f := fun z ζ ↦ ‖Real.log ‖ζ - z‖‖ₑ) hmeas.aemeasurable
  have hinner : ∀ ζ ∈ B, ∫⁻ z in B, ‖Real.log ‖ζ - z‖‖ₑ ≤ ENNReal.ofReal M := by
    intro ζ hζ
    have hint : IntegrableOn (fun z ↦ Real.log ‖z - ζ‖) B :=
      ((hM ζ (hBc hζ)).1).mono_set hBc
    have h1 : ∫⁻ z in B, ‖Real.log ‖ζ - z‖‖ₑ = ENNReal.ofReal (∫ z in B, ‖Real.log ‖z - ζ‖‖) := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hint]
      simp only [norm_sub_rev]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (setIntegral_mono_set (hM ζ (hBc hζ)).1.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hBc)).trans ?_
    simpa using (hM ζ (hBc hζ)).2
  have hfin : ∫⁻ ζ in B, ∫⁻ z in B, ‖Real.log ‖ζ - z‖‖ₑ ∂volume ∂μ < ∞ := by
    calc _ ≤ ∫⁻ _ in B, ENNReal.ofReal M ∂μ :=
          setLIntegral_mono measurable_const hinner
      _ = ENNReal.ofReal M * μ B := by rw [setLIntegral_const]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμB
  rw [← hswap] at hfin
  have hm : Measurable fun z ↦ ∫⁻ ζ in B, ‖Real.log ‖ζ - z‖‖ₑ ∂μ :=
    hmeas.lintegral_prod_right' (ν := μ.restrict B)
  filter_upwards [ae_lt_top hm hfin.ne] with z hz
  refine ⟨(Real.measurable_log.comp (measurable_id.sub measurable_const).norm).aestronglyMeasurable,
    ?_⟩
  exact hz

/-- For a.e. `z ∈ 𝔻`, `log |· − z|` is `μ`-integrable near `z` (Tonelli and the uniform `L¹`
bound `OC.integrableOn_log_norm_sub_uniform`). -/
theorem ae_integrableOn_log_norm_sub {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) :
    ∀ᵐ z ∂(volume.restrict disc),
      ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun ζ ↦ Real.log ‖ζ - z‖) (ball z r) μ := by
  have hcover : disc = ⋃ n : ℕ, ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) := by
    ext x
    simp only [mem_iUnion, mem_ball_zero_iff]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖x‖))
      refine ⟨n, ?_⟩
      have hpos : 0 < 1 - ‖x‖ := by linarith
      rw [div_lt_iff₀ hpos] at hn
      have : 1 / ((n : ℝ) + 2) < 1 - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  rw [hcover, ae_restrict_iUnion_iff]
  intro n
  have hn : 0 < 1 / ((n : ℝ) + 2) := by positivity
  filter_upwards [ae_integrableOn_log_ball hμ (by linarith : 1 - 1 / ((n : ℝ) + 2) < 1),
    ae_restrict_mem measurableSet_ball] with z hz hzB
  refine ⟨1 - 1 / ((n : ℝ) + 2) - ‖z‖, ?_, ?_⟩
  · have := mem_ball_zero_iff.1 hzB; linarith
  · refine hz.mono_set fun x hx ↦ ?_
    rw [mem_ball_iff_norm] at hx
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le x z
    linarith

/-- At a good point `z`, `K(z, ·) ∈ L¹(μ|𝔻)` and `∫_𝔻 regKernel s z dμ → 𝕂[μ](z)` as `s → 0⁺`. -/
theorem tendsto_integral_regKernel {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) {z : ℂ} (hz : z ∈ disc)
    (h1 : μ {z} = 0) {r : ℝ} (hr : 0 < r)
    (hlog : IntegrableOn (fun ζ ↦ Real.log ‖ζ - z‖) (ball z r) μ) :
    Integrable (discKernel z) (μ.restrict disc) ∧
      Tendsto (fun s ↦ ∫ ζ in disc, regKernel s z ζ ∂μ) (𝓝[>] 0) (𝓝 (discSolution μ z)) := by
  have hμ := measure_lt_top_of_lintegral hfin
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set δ : ℝ := 1 - ‖z‖ with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set s₀ : ℝ := min 1 (min (δ / 2) r)
  have hs₀ : 0 < s₀ := lt_min one_pos (lt_min (by linarith [hδpos]) hr)
  have hs₀1 : s₀ ≤ 1 := min_le_left _ _
  have hs₀δ : s₀ ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₀r : s₀ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hcld : closedBall z s₀ ⊆ disc := fun ζ hζ ↦ by
    rw [mem_closedBall_iff_norm] at hζ
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' ζ z
    linarith
  have hμB : μ (ball z s₀) < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt (hμ _ (isCompact_closedBall _ _) hcld)
  obtain ⟨C₀, hC₀, hC⟩ := exists_abs_regKernel_sub_le
  set G : ℂ → ℝ := fun ζ ↦ (4 * Real.pi)⁻¹ * (2 * |Real.log ‖ζ - z‖| + C₀) with hG
  have hGint : IntegrableOn G (ball z s₀) μ := by
    have h1 : IntegrableOn (fun ζ ↦ |Real.log ‖ζ - z‖|) (ball z s₀) μ :=
      (hlog.mono_set (ball_subset_ball hs₀r)).norm
    have h2 : IntegrableOn (fun _ : ℂ ↦ C₀) (ball z s₀) μ := by
      have : IsFiniteMeasure (μ.restrict (ball z s₀)) := ⟨by simpa using hμB⟩
      exact integrable_const C₀
    exact ((h1.const_mul 2).add h2).const_mul _
  set g : ℂ → ℝ := (ball z s₀).indicator G with hg
  have hgint : Integrable g (μ.restrict disc) := by
    rw [hg, integrable_indicator_iff measurableSet_ball]
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 ((ball_subset_closedBall).trans hcld)]
    exact hGint
  have hg0 : ∀ ζ, 0 ≤ g ζ := fun ζ ↦ by
    rw [hg]
    refine indicator_nonneg (fun ζ _ ↦ ?_) ζ
    rw [hG]; positivity
  have hflat : ∀ s : ℝ, 0 < s → s ≤ s₀ → Integrable (regKernel s z) (μ.restrict disc) :=
    fun s hs hss ↦ (isFlat_regKernel hs hz (hss.trans hs₀δ)).integrable hfin
  have hzae : ∀ᵐ ζ ∂(μ.restrict disc), ζ ≠ z := by
    refine ae_restrict_of_ae ?_
    have := (measure_eq_zero_iff_ae_notMem.1 h1)
    filter_upwards [this] with ζ hζ
    exact fun e ↦ hζ (by simp [e])
  have hF : ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ᵐ ζ ∂(μ.restrict disc), ‖regKernel s z ζ - discKernel z ζ‖ ≤ g ζ := by
    intro s hs hss
    filter_upwards [hzae, ae_restrict_mem measurableSet_ball] with ζ hζz hζd
    rw [Real.norm_eq_abs]
    by_cases hsζ : s ≤ ‖ζ - z‖
    · have h := one_sub_conj_mul_ne_zero hz1 (mem_ball_zero_iff.1 hζd).le
      rw [regKernel_eq_discKernel hs hsζ h, sub_self, abs_zero]
      exact hg0 ζ
    · have hmem : ζ ∈ ball z s₀ := by
        rw [mem_ball_iff_norm]; linarith [not_le.1 hsζ]
      rw [hg, indicator_of_mem hmem]
      exact hC s hs (hss.trans hs₀1) z hz ζ hζd hζz
  have hKmeas : AEStronglyMeasurable (discKernel z) (μ.restrict disc) :=
    (measurable_discKernel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hKint : Integrable (discKernel z) (μ.restrict disc) := by
    have hFint : Integrable (fun ζ ↦ regKernel s₀ z ζ - discKernel z ζ) (μ.restrict disc) :=
      hgint.mono' ((hflat s₀ hs₀ le_rfl).1.sub hKmeas) (hF s₀ hs₀ le_rfl)
    have := (hflat s₀ hs₀ le_rfl).sub hFint
    refine this.congr (Eventually.of_forall fun ζ ↦ ?_)
    simp
  refine ⟨hKint, ?_⟩
  have hT : Tendsto (fun s : ℝ ↦ ∫ ζ in disc, (regKernel s z ζ - discKernel z ζ) ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict disc)
      (F := fun s ζ ↦ regKernel s z ζ - discKernel z ζ) (f := fun _ ↦ (0 : ℝ))
      (l := 𝓝[>] (0 : ℝ)) g ?_ ?_ hgint ?_
    · simpa using this
    · filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs
      exact (hflat s hs.1 hs.2).1.sub hKmeas
    · filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs
      exact hF s hs.1 hs.2
    · filter_upwards [hzae, ae_restrict_mem measurableSet_ball] with ζ hζz hζd
      have hpos : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hζz)
      have h := one_sub_conj_mul_ne_zero hz1 (mem_ball_zero_iff.1 hζd).le
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
      rw [regKernel_eq_discKernel hs.1 hs.2.le h, sub_self]
  have hEq : (fun s : ℝ ↦ (∫ ζ in disc, (regKernel s z ζ - discKernel z ζ) ∂μ) +
      ∫ ζ in disc, discKernel z ζ ∂μ) =ᶠ[𝓝[>] 0] fun s ↦ ∫ ζ in disc, regKernel s z ζ ∂μ := by
    filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs
    rw [integral_sub (hflat s hs.1 hs.2) hKint]
    ring
  have := (hT.add_const (∫ ζ in disc, discKernel z ζ ∂μ)).congr' hEq
  simpa [discSolution] using this

/-- If `∫_𝔻 (1 − |ζ|²)² dμ < ∞`, the integral defining `𝕂[μ](z)` converges absolutely for a.e.
`z ∈ 𝔻`. -/
theorem ae_integrable_discKernel {μ : Measure ℂ}
    (hfin : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂μ < ∞) :
    ∀ᵐ z ∂(volume.restrict disc), Integrable (discKernel z) (μ.restrict disc) := by
  have hμ := measure_lt_top_of_lintegral hfin
  filter_upwards [ae_measure_singleton_eq_zero hμ, ae_integrableOn_log_norm_sub hμ,
    ae_restrict_mem measurableSet_ball] with z h1 hlog hz
  obtain ⟨r, hr, hr'⟩ := hlog
  exact (tendsto_integral_regKernel hfin hz h1 hr hr').1

end Disc

end BrOC
