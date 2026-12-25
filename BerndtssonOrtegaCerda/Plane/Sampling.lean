/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Geometry.Separated
import BerndtssonOrtegaCerda.Complex.LocalApprox
import BerndtssonOrtegaCerda.Potential.Radial
import BerndtssonOrtegaCerda.Potential.DensityTransfer
import BerndtssonOrtegaCerda.Plane.SamplingAux

/-!
# M12 — Theorem 1(b): dense ⇒ sampling in `F²_φ(ℂ)`

See `blueprint/M12_SamplingPlane.md`.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-- Step A. -/
theorem integral_normSq_exp_mul_lap_nonneg {h : ℂ → ℂ} {ψ : ℂ → ℝ} (hh : Differentiable ℂ h)
    (hψ : ContDiff ℝ 2 ψ) {L : ℝ} (hL : ∀ z, |lap ψ z| ≤ L)
    (hfin : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-ψ z)) < ∞) :
    0 ≤ ∫ z, ‖h z‖ ^ 2 * Real.exp (-ψ z) * lap ψ z :=
  integral_normSq_exp_mul_lap_nonneg_aux hh hψ hL hfin

/-- The sampling weight. -/
def samplingWeight (φ : ℂ → ℝ) (Γ : Set ℂ) (a b t ε : ℝ) (z : ℂ) : ℝ :=
  φ z + t * ∑' w : Γ, (sFun a b (‖z - w‖ ^ 2) - sFun (ε ^ 2 / 4) (ε ^ 2) (‖z - w‖ ^ 2))

theorem samplingWeight_eq (φ : ℂ → ℝ) (Γ : Set ℂ) (a b t ε : ℝ) :
    samplingWeight φ Γ a b t ε = fun z ↦ φ z + t * ∑' w : Γ, sampQ a b ε (z - w) := rfl

section samplingWeightAux

variable {Γ : Set ℂ} {a b ε : ℝ}

theorem sampQ_vanish (ha : 0 < a) (hab : a < b) (hε : 0 < ε) (hεa : ε ^ 2 ≤ a)
    (z : ℂ) : ∀ w ∈ Γ, w ∉ Metric.ball z (Real.sqrt b) → sampQ a b ε (z - w) = 0 := by
  intro w _ hw
  apply sampQ_eq_zero_of_le_norm ha hab hε hεa
  rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hw
  exact hw

theorem IsSeparated.contDiff_tsum_sampQ (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hεa : ε ^ 2 ≤ a) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∑' w : Γ, sampQ a b ε (z - w)) :=
  hΓ.contDiff_tsum_of_support_subset_ball (fun w z ↦ sampQ a b ε (z - w))
    (fun w _ ↦ support_sampQ_sub_subset ha hab hε hεa w)
    (fun _ _ ↦ (contDiff_sampQ ha hab hε).comp (contDiff_id.sub contDiff_const))

theorem IsSeparated.lap_tsum_sampQ (hΓ : IsSeparated Γ) (ha : 0 < a) (hab : a < b)
    (hε : 0 < ε) (hεa : ε ^ 2 ≤ a) (z₀ : ℂ) :
    lap (fun z ↦ ∑' w : Γ, sampQ a b ε (z - w)) z₀ =
      Real.pi * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z₀ - Real.pi * kernelSum a b Γ z₀ := by
  set T := (hΓ.finite_inter_ball z₀ (Real.sqrt b + 1)).toFinset
  have hev : (fun z ↦ ∑' w : Γ, sampQ a b ε (z - w)) =ᶠ[𝓝 z₀]
      fun z ↦ ∑ w ∈ T, sampQ a b ε (z - w) :=
    hΓ.eventually_tsum_eq_sum_of_support_subset_ball (fun w z ↦ sampQ a b ε (z - w))
      (fun w _ ↦ support_sampQ_sub_subset ha hab hε hεa w) z₀
  have hQC : ContDiff ℝ 2 (sampQ a b ε) := (contDiff_sampQ ha hab hε).of_le (by simp)
  rw [lap_congr hev, lap_sum_finset (F := fun w z ↦ sampQ a b ε (z - w)) T (fun w _ ↦ (hQC.comp
    (contDiff_id.sub contDiff_const)).contDiffAt)]
  simp_rw [lap_comp_sub (sampQ a b ε), lap_sampQ ha hab hε]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsb : Real.sqrt (ε ^ 2) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
  have hk1 : kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z₀ = ∑ w ∈ T, kernel (ε ^ 2 / 4) (ε ^ 2) (z₀ - w) :=
    hΓ.tsum_eq_sum_of_support_subset_ball (fun w z ↦ kernel (ε ^ 2 / 4) (ε ^ 2) (z - w))
      (fun w _ ↦ (support_kernel_sub_subset (eps_sq_div_four_pos hε) (eps_sq_div_four_lt hε)
        w).trans (Metric.ball_subset_ball hsb)) (Metric.mem_ball_self one_pos)
  have hk2 : kernelSum a b Γ z₀ = ∑ w ∈ T, kernel a b (z₀ - w) :=
    hΓ.tsum_eq_sum_of_support_subset_ball (fun w z ↦ kernel a b (z - w))
      (fun w _ ↦ support_kernel_sub_subset ha hab w) (Metric.mem_ball_self one_pos)
  rw [hk1, hk2]

/-- Estimate (ii') for the sum: `|∑ Q_ε(z − w) − log ε²| ≤ C_own + N C_far` near `w₀ ∈ Γ`. -/
theorem IsSeparated.abs_tsum_sampQ_sub_log_le (hΓ : IsSeparated Γ) {εs : ℝ}
    (hsep : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → εs ≤ dist x y) (ha : 0 < a) (hab : a < b) {N : ℕ}
    (hN : ∀ z, (Γ ∩ Metric.ball z (Real.sqrt b)).ncard ≤ N) {Cown Cfar : ℝ}
    (hown : ∀ ε : ℝ, 0 < ε → ε ^ 2 ≤ a → ∀ z : ℂ, ‖z‖ < ε →
      |sampQ a b ε z - Real.log (ε ^ 2)| ≤ Cown)
    (hCfar : 0 ≤ Cfar)
    (hfar : ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, εs / 2 ≤ ‖z‖ → ε ≤ ‖z‖ → |sampQ a b ε z| ≤ Cfar)
    (hε : 0 < ε) (hεa : ε ^ 2 ≤ a) (hεs : ε ≤ εs / 2) {w₀ : ℂ} (hw₀ : w₀ ∈ Γ) {z : ℂ}
    (hz : z ∈ Metric.ball w₀ ε) :
    |∑' w : Γ, sampQ a b ε (z - w) - Real.log (ε ^ 2)| ≤ Cown + N * Cfar := by
  have hfin := hΓ.finite_inter_ball z (Real.sqrt b)
  rw [hΓ.tsum_eq_sum_of_vanish (sampQ_vanish (Γ := Γ) ha hab hε hεa z)]
  set T := hfin.toFinset with hT
  have hzw₀ : dist z w₀ < ε := Metric.mem_ball.1 hz
  have hεsa : ε ≤ Real.sqrt a := Real.le_sqrt_of_sq_le hεa
  have hsab : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.le hab
  have hw₀T : w₀ ∈ T := by
    rw [hT, Set.Finite.mem_toFinset]
    refine ⟨hw₀, ?_⟩
    rw [Metric.mem_ball, dist_comm]
    linarith
  rw [← Finset.add_sum_erase T _ hw₀T]
  have h1 : |sampQ a b ε (z - w₀) - Real.log (ε ^ 2)| ≤ Cown := by
    apply hown ε hε hεa
    rw [← dist_eq_norm]; exact hzw₀
  have h2 : |∑ w ∈ T.erase w₀, sampQ a b ε (z - w)| ≤ N * Cfar := by
    calc |∑ w ∈ T.erase w₀, sampQ a b ε (z - w)|
        ≤ ∑ w ∈ T.erase w₀, |sampQ a b ε (z - w)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ T.erase w₀, Cfar := Finset.sum_le_sum fun w hw ↦ by
          rw [Finset.mem_erase, hT, Set.Finite.mem_toFinset] at hw
          have hd := hsep w hw.2.1 w₀ hw₀ hw.1
          have htri := dist_triangle w z w₀
          have hzw : εs / 2 ≤ ‖z - w‖ := by
            rw [← dist_eq_norm, dist_comm]; linarith
          exact hfar ε hε _ hzw (hεs.trans hzw)
      _ = (T.erase w₀).card * Cfar := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * Cfar := by
          gcongr ?_ * _
          calc ((T.erase w₀).card : ℝ) ≤ T.card := by
                exact_mod_cast Finset.card_erase_le
            _ = (Γ ∩ Metric.ball z (Real.sqrt b)).ncard := by
                rw [Set.ncard_eq_toFinset_card _ hfin]
            _ ≤ N := by exact_mod_cast hN z
  calc |sampQ a b ε (z - w₀) + ∑ w ∈ T.erase w₀, sampQ a b ε (z - w) - Real.log (ε ^ 2)|
      = |(sampQ a b ε (z - w₀) - Real.log (ε ^ 2)) + ∑ w ∈ T.erase w₀, sampQ a b ε (z - w)| := by
        ring_nf
    _ ≤ |sampQ a b ε (z - w₀) - Real.log (ε ^ 2)| + |∑ w ∈ T.erase w₀, sampQ a b ε (z - w)| :=
        abs_add_le _ _
    _ ≤ Cown + N * Cfar := add_le_add h1 h2

end samplingWeightAux

theorem samplingWeight_spec {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ε₁ > 0, ∃ C₁ : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
      ContDiff ℝ 2 (samplingWeight φ Γ a b t ε) ∧
      (∀ z, samplingWeight φ Γ a b t ε z ≤ φ z) ∧
      (∃ Cε : ℝ, ∀ z, φ z - Cε ≤ samplingWeight φ Γ a b t ε z) ∧
      (∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε,
        |samplingWeight φ Γ a b t ε z - φ z - t * Real.log (ε ^ 2)| ≤ C₁) ∧
      (∀ z, lap (samplingWeight φ Γ a b t ε) z =
        lap φ z + Real.pi * t * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z
          - Real.pi * t * kernelSum a b Γ z) := by
  obtain ⟨εs, hεs0, hsep⟩ := id hΓ
  obtain ⟨N, hN⟩ := hΓ.exists_ncard_le (Real.sqrt b)
  obtain ⟨Cown, -, hown⟩ := exists_abs_sampQ_sub_log_le ha hab
  obtain ⟨Cfar, hCfar0, hfar⟩ := exists_abs_sampQ_far_le ha hab (half_pos hεs0)
  refine ⟨min (Real.sqrt a) (εs / 2), lt_min (Real.sqrt_pos.2 ha) (half_pos hεs0),
    Cown + N * Cfar, fun t ht ε hε ↦ ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hε0, hε1⟩ := hε
  have hεa : ε ^ 2 ≤ a := (Real.le_sqrt hε0.le ha.le).1 (hε1.trans (min_le_left _ _))
  have hεs : ε ≤ εs / 2 := hε1.trans (min_le_right _ _)
  set S : ℂ → ℝ := fun z ↦ ∑' w : Γ, sampQ a b ε (z - w)
  have hψ : samplingWeight φ Γ a b t ε = fun z ↦ φ z + t * S z := rfl
  have hSC : ContDiff ℝ 2 S := (hΓ.contDiff_tsum_sampQ ha hab hε0 hεa).of_le (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hψ]; exact hφ.contDiff.add (contDiff_const.mul hSC)
  · intro z
    rw [hψ]
    have : S z ≤ 0 := tsum_nonpos fun w ↦ sampQ_nonpos hab hε0 hεa _
    have : t * S z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le this
    linarith
  · obtain ⟨CQ, hCQ0, hCQ⟩ := exists_abs_sampQ_le ha hab hε0 hεa
    refine ⟨N * CQ, fun z ↦ ?_⟩
    have hb := hΓ.abs_tsum_le_of_vanish (hN z) hCQ0 (g := fun w ↦ sampQ a b ε (z - w))
      (sampQ_vanish (Γ := Γ) ha hab hε0 hεa z) (fun w _ ↦ hCQ _)
    have h1 : -(N * CQ) ≤ S z := (abs_le.1 hb).1
    have hNC : 0 ≤ (N : ℝ) * CQ := by positivity
    rw [hψ]
    nlinarith
  · intro w hw z hz
    have hb := hΓ.abs_tsum_sampQ_sub_log_le hsep ha hab hN hown hCfar0 hfar hε0 hεa hεs hw hz
    rw [hψ]
    rw [show φ z + t * S z - φ z - t * Real.log (ε ^ 2) = t * (S z - Real.log (ε ^ 2)) by ring,
      abs_mul, abs_of_pos ht0]
    calc t * |S z - Real.log (ε ^ 2)| ≤ 1 * |S z - Real.log (ε ^ 2)| := by gcongr
      _ ≤ Cown + N * Cfar := by rw [one_mul]; exact hb
  · intro z
    rw [hψ, lap_add (φ := φ) (ψ := fun z ↦ t * S z) hφ.contDiff.contDiffAt
      (contDiff_const.mul hSC).contDiffAt, lap_const_mul t hSC.contDiffAt,
      hΓ.lap_tsum_sampQ ha hab hε0 hεa]
    ring

theorem volume_ball_eq_ofReal (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr, mul_comm]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]

/-- Comparison of `|h|²e^{-φ}` with `|h e^{-G}|²` when `|φ - φ(w) - 2 Re G| ≤ K`. -/
theorem local_g_bounds {φ : ℂ → ℝ} {G : ℂ → ℂ} {w z : ℂ} {K : ℝ}
    (hG : |φ z - φ w - 2 * (G z).re| ≤ K) (h : ℂ → ℂ) :
    ‖h z‖ ^ 2 * Real.exp (-φ z) ≤
        Real.exp K * Real.exp (-φ w) * ‖h z * Complex.exp (-G z)‖ ^ 2 ∧
      ‖h z * Complex.exp (-G z)‖ ^ 2 ≤
        Real.exp K * Real.exp (φ w) * (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
  have e1 : ‖h z * Complex.exp (-G z)‖ ^ 2 = ‖h z‖ ^ 2 * Real.exp (-2 * (G z).re) := by
    rw [norm_mul, Complex.norm_exp, mul_pow, sq (Real.exp _), ← Real.exp_add, neg_re]
    ring_nf
  have hab := abs_le.1 hG
  rw [e1]
  constructor
  · calc ‖h z‖ ^ 2 * Real.exp (-φ z)
        ≤ ‖h z‖ ^ 2 * Real.exp (K + -φ w + -2 * (G z).re) := by
          gcongr; linarith [hab.1]
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  · calc ‖h z‖ ^ 2 * Real.exp (-2 * (G z).re)
        ≤ ‖h z‖ ^ 2 * Real.exp (K + φ w + -φ z) := by
          gcongr; linarith [hab.2]
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- Step C. -/
theorem local_sampling_estimate {φ : ℂ → ℝ} {M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM : ∀ z, |lap φ z| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, Differentiable ℂ h → ∀ w : ℂ, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∫⁻ z in Metric.ball w ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) ≤
        ENNReal.ofReal (C * ε ^ 2 * (‖h w‖ ^ 2 * Real.exp (-φ w))) +
        ENNReal.ofReal (C * ε ^ 4) *
          ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
  set K₀ : ℝ := 16 * M * 1 * 2
  set A : ℝ := Real.exp K₀
  set C : ℝ := 2 * Real.pi * A + 512 * A ^ 2 with hC
  refine ⟨C, by positivity, fun h hh w ε hε ↦ ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  set I₁ := ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))
  by_cases htop : I₁ = ⊤
  · rw [htop, ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    simp
  obtain ⟨G, hGd, hG0, hGb⟩ := exists_local_holo_approx (φ := φ) (a := w) (R := 1) (R' := 2)
    (M := M) one_pos one_lt_two hφ.contDiffOn (fun z _ ↦ hM z)
  set g : ℂ → ℂ := fun z ↦ h z * Complex.exp (-G z) with hg
  have hgd : DifferentiableOn ℂ g (Metric.ball w 1) :=
    hh.differentiableOn.mul hGd.neg.cexp
  have hgw : g w = h w := by simp [hg, hG0]
  have hb : ∀ z ∈ Metric.ball w 1, ‖h z‖ ^ 2 * Real.exp (-φ z) ≤
        A * Real.exp (-φ w) * ‖g z‖ ^ 2 ∧
      ‖g z‖ ^ 2 ≤ A * Real.exp (φ w) * (‖h z‖ ^ 2 * Real.exp (-φ z)) :=
    fun z hz ↦ local_g_bounds (hGb z hz) h
  set J := I₁.toReal
  have hI₁J : I₁ = ENNReal.ofReal J := (ENNReal.ofReal_toReal htop).symm
  have hgint : ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖g z‖ ^ 2) ≤
      ENNReal.ofReal (A * Real.exp (φ w) * J) := by
    calc ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖g z‖ ^ 2)
        ≤ ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (A * Real.exp (φ w)) *
            ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hb z hz).2
      _ = ENNReal.ofReal (A * Real.exp (φ w)) * I₁ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by rw [hI₁J, ← ENNReal.ofReal_mul (by positivity)]
  set D2 : ℝ := 256 / Real.pi * (A * Real.exp (φ w) * J) with hD2
  have hD20 : 0 ≤ D2 := by positivity
  have hderiv : ∀ z ∈ Metric.ball w (1 / 2), ‖deriv g z‖ ≤ Real.sqrt D2 := by
    intro z hz
    have h1 := norm_deriv_sq_le one_pos hgd hz
    have h2 : ENNReal.ofReal (‖deriv g z‖ ^ 2) ≤ ENNReal.ofReal D2 := by
      refine h1.trans ?_
      rw [one_pow, mul_one, hD2, ENNReal.ofReal_mul (by positivity)]
      gcongr
    rw [ENNReal.ofReal_le_ofReal_iff hD20] at h2
    exact Real.le_sqrt_of_sq_le h2
  set Y : ℝ := A * Real.exp (-φ w) * (2 * ‖h w‖ ^ 2 + 2 * ε ^ 2 * D2) with hY
  have hpt : ∀ z ∈ Metric.ball w ε, ‖h z‖ ^ 2 * Real.exp (-φ z) ≤ Y := by
    intro z hz
    have hzw : z ∈ Metric.ball w (1 / 2) := Metric.ball_subset_ball hε1 hz
    have hz1 : z ∈ Metric.ball w 1 := Metric.ball_subset_ball (by norm_num) hzw
    have hmv : ‖g z - g w‖ ≤ Real.sqrt D2 * ‖z - w‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx ↦ ?_) hderiv
        (convex_ball _ _) (Metric.mem_ball_self (by norm_num)) hzw
      exact hgd.differentiableAt (isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by norm_num) hx))
    have hzw' : ‖z - w‖ ≤ ε := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hz).le
    have hgz : ‖g z‖ ≤ ‖h w‖ + Real.sqrt D2 * ε := by
      have := norm_le_norm_add_norm_sub' (g z) (g w)
      rw [hgw] at this hmv
      nlinarith [Real.sqrt_nonneg D2]
    have hgz2 : ‖g z‖ ^ 2 ≤ 2 * ‖h w‖ ^ 2 + 2 * ε ^ 2 * D2 := by
      have hs := Real.sq_sqrt hD20
      have h0 : 0 ≤ ‖g z‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖h w‖ - Real.sqrt D2 * ε), Real.sqrt_nonneg D2]
    calc ‖h z‖ ^ 2 * Real.exp (-φ z) ≤ A * Real.exp (-φ w) * ‖g z‖ ^ 2 := (hb z hz1).1
      _ ≤ Y := by rw [hY]; gcongr
  have hint : ∫⁻ z in Metric.ball w ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) ≤
      ENNReal.ofReal (Y * (Real.pi * ε ^ 2)) := by
    calc ∫⁻ z in Metric.ball w ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))
        ≤ ∫⁻ _ in Metric.ball w ε, ENNReal.ofReal Y :=
          setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal (hpt z hz)
      _ = ENNReal.ofReal Y * ENNReal.ofReal (Real.pi * ε ^ 2) := by
          rw [setLIntegral_const, volume_ball_eq_ofReal w hε0.le]
      _ = _ := by
          rw [← ENNReal.ofReal_mul]
          rw [hY]; positivity
  set X : ℝ := ‖h w‖ ^ 2 * Real.exp (-φ w) with hX
  have hYeq : Y * (Real.pi * ε ^ 2) = 2 * Real.pi * A * ε ^ 2 * X + 512 * A ^ 2 * ε ^ 4 * J := by
    have hexp : Real.exp (-φ w) * Real.exp (φ w) = 1 := by
      rw [← Real.exp_add]; simp
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hpi' : Real.pi * (256 / Real.pi) = 256 := by field_simp
    rw [hY, hD2, hX]
    linear_combination (2 * A ^ 2 * ε ^ 4 * J * (Real.pi * (256 / Real.pi))) * hexp +
      (2 * A ^ 2 * ε ^ 4 * J) * hpi'
  refine hint.trans ?_
  rw [hI₁J, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hYeq, hC]
  have : (2 * Real.pi * A + 512 * A ^ 2) * ε ^ 2 * X + (2 * Real.pi * A + 512 * A ^ 2) * ε ^ 4 * J
      - (2 * Real.pi * A * ε ^ 2 * X + 512 * A ^ 2 * ε ^ 4 * J) =
      512 * A ^ 2 * ε ^ 2 * X + 2 * Real.pi * A * ε ^ 4 * J := by ring
  have : 0 ≤ 512 * A ^ 2 * ε ^ 2 * X + 2 * Real.pi * A * ε ^ 4 * J := by positivity
  linarith

/-- Step E. -/
theorem upper_sampling {φ : ℂ → ℝ} {Γ : Set ℂ} (hφ : GoodWeight φ) (hΓ : IsSeparated Γ) :
    ∃ B : ℝ≥0, ∀ h : ℂ → ℂ, MemFock φ h → seqNormSq φ Γ h ≤ (B : ℝ≥0∞) * fockNormSq φ h := by
  obtain ⟨M, hM⟩ := hφ.lap_bdd
  have hM' : ∀ z, |lap φ z| ≤ M := fun z ↦ by
    rw [abs_of_nonneg (hφ.lap_nonneg z)]; exact hM z
  obtain ⟨ε, hε0, hε⟩ := hΓ
  set s : ℝ := min (ε / 2) 1
  have hs0 : 0 < s := lt_min (by linarith) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hsε : s ≤ ε / 2 := min_le_left _ _
  have hsep : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → 2 * s ≤ dist a b := fun a ha b hb hab ↦ by
    have := hε a ha b hb hab; linarith
  set c : ℝ := Real.exp (64 * M) / (Real.pi * s ^ 2) with hc
  refine ⟨Real.toNNReal c, fun h hh ↦ ?_⟩
  have hhc : Continuous h := hh.1.continuous
  have hF : Measurable (fun z ↦ ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))) :=
    ((continuous_norm.comp hhc).pow 2 |>.mul
      (Real.continuous_exp.comp hφ.contDiff.continuous.neg)).measurable.ennreal_ofReal
  have hsum := tsum_lintegral_ball_le_of_sep (by positivity : 0 < 2 * s) hsep _ hF
  rw [show 2 * s / 2 = s by ring] at hsum
  have hpt : ∀ w : Γ, ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w)) ≤ ENNReal.ofReal c *
      ∫⁻ z in Metric.ball (w : ℂ) s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
    intro w
    have key := norm_sq_mul_exp_le hφ.contDiff hM' hh.1 (a := (w : ℂ)) hs0 hs1
    have hps : 0 < Real.pi * s ^ 2 := by positivity
    calc ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w))
        = ENNReal.ofReal ((Real.pi * s ^ 2)⁻¹) *
            ENNReal.ofReal (Real.pi * s ^ 2 * (‖h w‖ ^ 2 * Real.exp (-φ w))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ hps.ne',
            one_mul]
      _ ≤ ENNReal.ofReal ((Real.pi * s ^ 2)⁻¹) * (ENNReal.ofReal (Real.exp (64 * M)) *
            ∫⁻ z in Metric.ball (w : ℂ) s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))) := by
          gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hc, div_eq_mul_inv,
            mul_comm (Real.exp _)]
  calc seqNormSq φ Γ h
      ≤ ∑' w : Γ, ENNReal.ofReal c *
          ∫⁻ z in Metric.ball (w : ℂ) s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) :=
        tsum_le_tsum hpt
    _ = ENNReal.ofReal c * ∑' w : Γ,
          ∫⁻ z in Metric.ball (w : ℂ) s, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal c * fockNormSq φ h := by gcongr; exact hsum
    _ = _ := rfl

/-! ### Step B -/

theorem IsSeparated.summable_of_vanish {Γ : Set ℂ} (hΓ : IsSeparated Γ) {z : ℂ} {R : ℝ}
    {g : ℂ → ℝ} (hg : ∀ w ∈ Γ, w ∉ Metric.ball z R → g w = 0) :
    Summable (fun w : Γ ↦ g w) := by
  apply summable_of_hasFiniteSupport
  refine ((hΓ.finite_inter_ball z R).preimage Subtype.val_injective.injOn).subset ?_
  intro w hw
  rw [Function.mem_support] at hw
  exact ⟨w.2, by_contra fun h ↦ hw (hg w w.2 h)⟩

/-- `∫ U B_ε ≤ (πε²/4)⁻¹ c ∑_w ∫_{B(w,ε)} V` when `U ≤ cV` on the balls `B(w, ε)`. -/
theorem IsSeparated.lintegral_mul_kernelSum_le {Γ : Set ℂ} (hΓ : IsSeparated Γ) {U V : ℂ → ℝ}
    (hU : Continuous U) (hU0 : ∀ z, 0 ≤ U z) {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hUV : ∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε, U z ≤ c * V z) :
    ∫⁻ z, ENNReal.ofReal (U z * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z) ≤
      ENNReal.ofReal ((Real.pi * (ε ^ 2 / 4))⁻¹ * c) *
        ∑' w : Γ, ∫⁻ z in Metric.ball (w : ℂ) ε, ENNReal.ofReal (V z) := by
  have : Countable Γ := hΓ.countable.to_subtype
  have ha := eps_sq_div_four_pos hε
  have hab := eps_sq_div_four_lt hε
  have hβc : Continuous (kernel (ε ^ 2 / 4) (ε ^ 2)) := (contDiff_kernel _ _).continuous
  have hpt : ∀ z, ENNReal.ofReal (U z * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z) =
      ∑' w : Γ, ENNReal.ofReal (U z * kernel (ε ^ 2 / 4) (ε ^ 2) (z - w)) := by
    intro z
    have hsum : Summable (fun w : Γ ↦ kernel (ε ^ 2 / 4) (ε ^ 2) (z - w)) := by
      apply hΓ.summable_of_vanish (z := z) (R := ε)
        (g := fun w ↦ kernel (ε ^ 2 / 4) (ε ^ 2) (z - w))
      intro w _ hw
      apply kernel_eq_zero hab
      rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hw
      exact pow_le_pow_left₀ hε.le hw 2
    rw [kernelSum, ← tsum_mul_left]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun w ↦ mul_nonneg (hU0 z) (kernel_nonneg ha hab _)) (hsum.mul_left _)
  simp_rw [hpt]
  rw [lintegral_tsum (f := fun (w : Γ) z ↦ ENNReal.ofReal (U z * kernel (ε ^ 2 / 4) (ε ^ 2)
    (z - w))) (fun w ↦ ((hU.mul (hβc.comp (continuous_id.sub continuous_const))
    ).measurable.ennreal_ofReal).aemeasurable)]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : z ∈ Metric.ball (w : ℂ) ε
  · have h1 := hUV w w.2 z hz
    have hcV : 0 ≤ c * V z := (hU0 z).trans h1
    rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 := kernel_le ha hab (z - w)
    have h3 := kernel_nonneg ha hab (z - w)
    calc U z * kernel (ε ^ 2 / 4) (ε ^ 2) (z - w)
        ≤ (c * V z) * (Real.pi * (ε ^ 2 / 4))⁻¹ := mul_le_mul h1 h2 h3 hcV
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hz]
    have : kernel (ε ^ 2 / 4) (ε ^ 2) (z - w) = 0 := by
      apply kernel_eq_zero hab
      rw [Metric.mem_ball, not_lt, dist_eq_norm] at hz
      exact pow_le_pow_left₀ hε.le hz 2
    rw [this, mul_zero, ENNReal.ofReal_zero]

/-- Step B (eq. (4) of the paper): for `h ∈ F²_φ` and a weight `ψ` as produced by
`samplingWeight_spec`, `(δ/2) ‖h‖²_φ ≤ K ∑_w ∫_{B(w,ε)} |h|² e^{-φ}`. -/
theorem stepB_main {φ ψ : ℂ → ℝ} {Γ : Set ℂ} (hΓ : IsSeparated Γ) {h : ℂ → ℂ}
    (hh : MemFock φ h) (hψ : ContDiff ℝ 2 ψ) {L : ℝ} (hL : ∀ z, |lap ψ z| ≤ L)
    (hψφ : ∀ z, ψ z ≤ φ z) {Cε : ℝ} (hCε : ∀ z, φ z - Cε ≤ ψ z)
    {t ε δ C₁ CB : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (hδ : 0 < δ)
    (hlap : ∀ z, lap ψ z ≤ Real.pi * t * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z - δ / 2)
    (hCB : ∀ z, kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z ≤ CB)
    (hloc : ∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε, |ψ z - φ z - t * Real.log (ε ^ 2)| ≤ C₁) :
    ENNReal.ofReal (δ / 2) * fockNormSq φ h ≤
      ENNReal.ofReal (Real.pi * t * ((Real.pi * (ε ^ 2 / 4))⁻¹ *
          Real.exp (C₁ - t * Real.log (ε ^ 2)))) *
        ∑' w : Γ, ∫⁻ z in Metric.ball (w : ℂ) ε,
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
  set U : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2 * Real.exp (-ψ z)
  set B : ℂ → ℝ := kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ
  have ha := eps_sq_div_four_pos hε
  have hab := eps_sq_div_four_lt hε
  have hB0 : ∀ z, 0 ≤ B z := kernelSum_nonneg Γ ha hab
  have hBc : Continuous B := (hΓ.contDiff_kernelSum ha hab).continuous
  have hU0 : ∀ z, 0 ≤ U z := fun z ↦ by positivity
  have hhc : Continuous h := hh.1.continuous
  have hUc : Continuous U :=
    ((continuous_norm.comp hhc).pow 2).mul (Real.continuous_exp.comp hψ.continuous.neg)
  have hUle : ∀ z, U z ≤ Real.exp Cε * (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
    intro z
    have := hCε z
    calc U z = ‖h z‖ ^ 2 * Real.exp (-ψ z) := rfl
      _ ≤ ‖h z‖ ^ 2 * Real.exp (Cε + -φ z) := by gcongr; linarith
      _ = _ := by rw [Real.exp_add]; ring
  have hfin : ∫⁻ z, ENNReal.ofReal (U z) < ∞ := by
    calc ∫⁻ z, ENNReal.ofReal (U z)
        ≤ ∫⁻ z, ENNReal.ofReal (Real.exp Cε) *
            ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
          refine lintegral_mono fun z ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (hUle z)
      _ = ENNReal.ofReal (Real.exp Cε) * fockNormSq φ h :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2
  have hUi : Integrable U := by
    refine ⟨hUc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hU0)]
    exact hfin
  have hA : 0 ≤ ∫ z, U z * lap ψ z := integral_normSq_exp_mul_lap_nonneg hh.1 hψ hL hfin
  have hlapc : Continuous (lap ψ) :=
    continuousOn_univ.1 (continuousOn_lap isOpen_univ hψ.contDiffOn)
  have hVi : Integrable (fun z ↦ U z * lap ψ z) := by
    refine (hUi.mul_const L).mono' (hUc.mul hlapc).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hU0 z), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hL z) (hU0 z)
  have hUBi : Integrable (fun z ↦ U z * B z) := by
    refine (hUi.mul_const (max CB 0)).mono' (hUc.mul hBc).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hU0 z), Real.norm_of_nonneg (hB0 z)]
    exact mul_le_mul_of_nonneg_left ((hCB z).trans (le_max_left _ _)) (hU0 z)
  have hB1 : δ / 2 * ∫ z, U z ≤ Real.pi * t * ∫ z, U z * B z := by
    have h1 : ∫ z, U z * lap ψ z ≤ ∫ z, (Real.pi * t * (U z * B z) - δ / 2 * U z) := by
      refine integral_mono hVi ((hUBi.const_mul _).sub (hUi.const_mul _)) fun z ↦ ?_
      calc U z * lap ψ z ≤ U z * (Real.pi * t * B z - δ / 2) :=
            mul_le_mul_of_nonneg_left (hlap z) (hU0 z)
        _ = _ := by ring
    rw [integral_sub (hUBi.const_mul _) (hUi.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    linarith
  have hφU : fockNormSq φ h ≤ ∫⁻ z, ENNReal.ofReal (U z) :=
    lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (by
      change ‖h z‖ ^ 2 * Real.exp (-φ z) ≤ ‖h z‖ ^ 2 * Real.exp (-ψ z)
      gcongr; exact hψφ z)
  have hUint : ∫⁻ z, ENNReal.ofReal (U z) = ENNReal.ofReal (∫ z, U z) :=
    (ofReal_integral_eq_lintegral_ofReal hUi (Eventually.of_forall hU0)).symm
  have hUBint : ∫⁻ z, ENNReal.ofReal (U z * B z) = ENNReal.ofReal (∫ z, U z * B z) :=
    (ofReal_integral_eq_lintegral_ofReal hUBi
      (Eventually.of_forall fun z ↦ mul_nonneg (hU0 z) (hB0 z))).symm
  have hloc' : ∀ w ∈ Γ, ∀ z ∈ Metric.ball w ε, U z ≤
      Real.exp (C₁ - t * Real.log (ε ^ 2)) * (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
    intro w hw z hz
    have := (abs_le.1 (hloc w hw z hz)).1
    calc U z = ‖h z‖ ^ 2 * Real.exp (-ψ z) := rfl
      _ ≤ ‖h z‖ ^ 2 * Real.exp ((C₁ - t * Real.log (ε ^ 2)) + -φ z) := by
          gcongr; linarith
      _ = _ := by rw [Real.exp_add]; ring
  have hB2 := hΓ.lintegral_mul_kernelSum_le hUc hU0 hε (Real.exp_pos _).le hloc'
  calc ENNReal.ofReal (δ / 2) * fockNormSq φ h
      ≤ ENNReal.ofReal (δ / 2) * ENNReal.ofReal (∫ z, U z) := by
        gcongr; rw [← hUint]; exact hφU
    _ = ENNReal.ofReal (δ / 2 * ∫ z, U z) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (Real.pi * t * ∫ z, U z * B z) := ENNReal.ofReal_le_ofReal hB1
    _ = ENNReal.ofReal (Real.pi * t) * ∫⁻ z, ENNReal.ofReal (U z * B z) := by
        rw [hUBint, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Real.pi * t) * (ENNReal.ofReal ((Real.pi * (ε ^ 2 / 4))⁻¹ *
          Real.exp (C₁ - t * Real.log (ε ^ 2))) * ∑' w : Γ, ∫⁻ z in Metric.ball (w : ℂ) ε,
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-! ### Step D -/

theorem tendsto_sq_mul_exp_neg_log {t : ℝ} (ht : t < 1) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * Real.exp (-(t * Real.log (ε ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ (1 - t) * (2 * Real.log ε)) (𝓝[>] 0) atBot :=
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot two_pos).const_mul_atBot (by linarith)
  refine (Real.tendsto_exp_atBot.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  simp only [Function.comp]
  have e : Real.exp (2 * Real.log ε) = ε ^ 2 := by
    rw [show (2 : ℝ) * Real.log ε = Real.log (ε ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (pow_pos hε' 2)]
  rw [Real.log_pow]
  push_cast
  rw [← e, ← Real.exp_add]
  ring_nf

/-- Absorption in `ℝ≥0∞`: from `(δ/2) F ≤ D S + E F` with `E ≤ δ/4` and `F < ∞`,
deduce `(δ/(4D)) F ≤ S`. -/
theorem absorb_ennreal {F S : ℝ≥0∞} (hF : F ≠ ∞) {δ D E : ℝ} (hδ : 0 < δ) (hE : E ≤ δ / 4)
    (hD : 0 < D) (h : ENNReal.ofReal (δ / 2) * F ≤ ENNReal.ofReal D * S + ENNReal.ofReal E * F) :
    ENNReal.ofReal (δ / 4 / D) * F ≤ S := by
  have h1 : ENNReal.ofReal (δ / 4) * F + ENNReal.ofReal (δ / 4) * F ≤
      ENNReal.ofReal D * S + ENNReal.ofReal (δ / 4) * F := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show δ / 4 + δ / 4 = δ / 2 by ring]
    refine h.trans ?_
    gcongr
  have h2 : ENNReal.ofReal (δ / 4) * F ≤ ENNReal.ofReal D * S :=
    (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF)).mp h1
  have h0 : ENNReal.ofReal D ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hD
  refine (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).mp ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le, mul_div_cancel₀ _ hD.ne']
  exact h2

/-- Step C summed over `Γ`. -/
theorem sum_local_estimate {φ : ℂ → ℝ} {Γ : Set ℂ} {C₂ : ℝ} {N₁ : ℕ}
    (hloc : ∀ h : ℂ → ℂ, Differentiable ℂ h → ∀ w : ℂ, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∫⁻ z in Metric.ball w ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) ≤
        ENNReal.ofReal (C₂ * ε ^ 2 * (‖h w‖ ^ 2 * Real.exp (-φ w))) +
        ENNReal.ofReal (C₂ * ε ^ 4) *
          ∫⁻ z in Metric.ball w 1, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)))
    (hC₂ : 0 < C₂)
    (hN₁ : ∀ F : ℂ → ℝ≥0∞, Measurable F →
      ∑' a : Γ, ∫⁻ z in Metric.ball (a : ℂ) 1, F z ≤ (N₁ : ℝ≥0∞) * ∫⁻ z, F z)
    (hφc : Continuous φ) {h : ℂ → ℂ} (hh : Differentiable ℂ h) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ∑' w : Γ, ∫⁻ z in Metric.ball (w : ℂ) ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) ≤
      ENNReal.ofReal (C₂ * ε ^ 2) * seqNormSq φ Γ h +
        ENNReal.ofReal (C₂ * ε ^ 4 * N₁) * fockNormSq φ h := by
  have hF : Measurable (fun z ↦ ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))) :=
    ((continuous_norm.comp hh.continuous).pow 2 |>.mul
      (Real.continuous_exp.comp hφc.neg)).measurable.ennreal_ofReal
  have hε0 := hε.1
  calc ∑' w : Γ, ∫⁻ z in Metric.ball (w : ℂ) ε, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))
      ≤ ∑' w : Γ, (ENNReal.ofReal (C₂ * ε ^ 2) *
          ENNReal.ofReal (‖h w‖ ^ 2 * Real.exp (-φ w)) + ENNReal.ofReal (C₂ * ε ^ 4) *
          ∫⁻ z in Metric.ball (w : ℂ) 1, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))) := by
        refine tsum_le_tsum fun w ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact hloc h hh w ε hε
    _ = ENNReal.ofReal (C₂ * ε ^ 2) * seqNormSq φ Γ h + ENNReal.ofReal (C₂ * ε ^ 4) *
          ∑' w : Γ, ∫⁻ z in Metric.ball (w : ℂ) 1,
            ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        rfl
    _ ≤ ENNReal.ofReal (C₂ * ε ^ 2) * seqNormSq φ Γ h + ENNReal.ofReal (C₂ * ε ^ 4) *
          ((N₁ : ℝ≥0∞) * fockNormSq φ h) := by
        gcongr
        exact hN₁ _ hF
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

/-- **Theorem 1(b).** -/
theorem theorem1b (φ : ℂ → ℝ) (hφ : GoodWeight φ) (Γ : Set ℂ) (hΓ : IsSeparated Γ)
    (hd : IsDenseFor φ Γ) : IsSampling φ Γ := by
  obtain ⟨M, hM⟩ := hφ.lap_bdd
  have hM0 : 0 ≤ M := (hφ.lap_nonneg 0).trans (hM 0)
  have hM' : ∀ z, |lap φ z| ≤ M := fun z ↦ by
    rw [abs_of_nonneg (hφ.lap_nonneg z)]; exact hM z
  obtain ⟨a, b, δ, ha, hab, hδ, hdense⟩ := dense_kernel hΓ hM hφ.lap_nonneg hd
  obtain ⟨B, hB⟩ := upper_sampling hφ hΓ
  obtain ⟨ε₁, hε₁, C₁, hspec⟩ := samplingWeight_spec hφ hΓ ha hab
  obtain ⟨C₂, hC₂, hloc⟩ := local_sampling_estimate hφ.contDiff hM'
  obtain ⟨N₁, hN₁⟩ := hΓ.exists_tsum_lintegral_ball_le 1
  obtain ⟨CK, hCK⟩ := hΓ.exists_kernelSum_bdd ha hab
  have hφc : Continuous φ := hφ.contDiff.continuous
  -- the parameter `t₀`
  set t₀ : ℝ := (M + δ / 2) / (M + δ) with ht₀
  have hMδ : 0 < M + δ := by linarith
  have ht₀0 : 0 < t₀ := by positivity
  have ht₀1 : t₀ < 1 := by rw [ht₀, div_lt_one hMδ]; linarith
  have hkey : (1 - t₀) * M - t₀ * δ = -(δ / 2) := by
    rw [ht₀]; field_simp; ring
  -- the parameter `ε`
  set η : ℝ := δ / (16 * (Real.exp C₁ * C₂ * ((N₁ : ℝ) + 1))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ε, hεη, hεI⟩ := (((tendsto_sq_mul_exp_neg_log ht₀1).eventually (gt_mem_nhds hη0)).and
    (Ioc_mem_nhdsGT (lt_min hε₁ (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  obtain ⟨hε0, hεle⟩ := hεI
  have hεε₁ : ε ≤ ε₁ := hεle.trans (min_le_left _ _)
  have hεhalf : ε ≤ 1 / 2 := hεle.trans (min_le_right _ _)
  obtain ⟨hψC, hψφ, ⟨Cε, hCε⟩, hψloc, hψlap⟩ := hspec t₀ ⟨ht₀0, ht₀1⟩ ε ⟨hε0, hεε₁⟩
  set ψ := samplingWeight φ Γ a b t₀ ε
  have ha' := eps_sq_div_four_pos hε0
  have hab' := eps_sq_div_four_lt hε0
  obtain ⟨CB, hCB⟩ := hΓ.exists_kernelSum_bdd ha' hab'
  -- bounds on `lap ψ`
  have hlap_le : ∀ z, lap ψ z ≤ Real.pi * t₀ * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z - δ / 2 := by
    intro z
    rw [hψlap z]
    have h1 := hdense z
    have h4 : t₀ * (lap φ z + δ) ≤ Real.pi * t₀ * kernelSum a b Γ z := by
      have := mul_le_mul_of_nonneg_left h1 ht₀0.le
      linarith
    have h5 : (1 - t₀) * lap φ z ≤ (1 - t₀) * M :=
      mul_le_mul_of_nonneg_left (hM z) (by linarith)
    nlinarith
  have hL : ∀ z, |lap ψ z| ≤ M + Real.pi * CB + Real.pi * CK := by
    intro z
    rw [hψlap z]
    have hB0 := kernelSum_nonneg Γ ha' hab' z
    have hK0 := kernelSum_nonneg Γ ha hab z
    have e1 : Real.pi * t₀ * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z ≤ Real.pi * 1 * CB := by
      gcongr; exact hCB z
    have e2 : Real.pi * t₀ * kernelSum a b Γ z ≤ Real.pi * 1 * CK := by
      gcongr; exact hCK z
    have e3 : 0 ≤ Real.pi * t₀ * kernelSum (ε ^ 2 / 4) (ε ^ 2) Γ z := by positivity
    have e4 : 0 ≤ Real.pi * t₀ * kernelSum a b Γ z := by positivity
    have e6 := hφ.lap_nonneg z
    have e7 := hM z
    rw [abs_le]; constructor <;> nlinarith
  -- constants
  set Kc : ℝ := Real.pi * t₀ * ((Real.pi * (ε ^ 2 / 4))⁻¹ *
    Real.exp (C₁ - t₀ * Real.log (ε ^ 2))) with hKc
  have hKc0 : 0 < Kc := by positivity
  have hKc' : Kc = 4 * t₀ * Real.exp C₁ * Real.exp (-(t₀ * Real.log (ε ^ 2))) / ε ^ 2 := by
    rw [hKc, sub_eq_add_neg, Real.exp_add]
    field_simp
  set D : ℝ := Kc * (C₂ * ε ^ 2)
  have hD0 : 0 < D := by positivity
  set E : ℝ := Kc * (C₂ * ε ^ 4 * N₁) with hE
  have hEle : E ≤ δ / 4 := by
    have hEeq : E = 4 * t₀ * Real.exp C₁ * C₂ * N₁ *
        (ε ^ 2 * Real.exp (-(t₀ * Real.log (ε ^ 2)))) := by
      rw [hE, hKc']; field_simp
    rw [hEeq]
    calc 4 * t₀ * Real.exp C₁ * C₂ * N₁ * (ε ^ 2 * Real.exp (-(t₀ * Real.log (ε ^ 2))))
        ≤ 4 * 1 * Real.exp C₁ * C₂ * ((N₁ : ℝ) + 1) * η := by
          gcongr
          linarith
      _ = δ / 4 := by rw [hη]; field_simp; norm_num
  -- the sampling constants
  refine ⟨Real.toNNReal (δ / 4 / D), B, Real.toNNReal_pos.2 (by positivity),
    fun h hh ↦ ⟨?_, hB h hh⟩⟩
  have hstepB := stepB_main hΓ hh hψC hL hψφ hCε ht₀0.le hε0 hδ hlap_le hCB hψloc
  have hsum := sum_local_estimate (Γ := Γ) hloc hC₂ hN₁ hφc hh.1 ⟨hε0, hεhalf⟩
  have hmain : ENNReal.ofReal (δ / 2) * fockNormSq φ h ≤
      ENNReal.ofReal D * seqNormSq φ Γ h + ENNReal.ofReal E * fockNormSq φ h := by
    refine hstepB.trans ?_
    rw [← hKc]
    calc ENNReal.ofReal Kc * ∑' w : Γ, ∫⁻ z in Metric.ball (w : ℂ) ε,
          ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z))
        ≤ ENNReal.ofReal Kc * (ENNReal.ofReal (C₂ * ε ^ 2) * seqNormSq φ Γ h +
            ENNReal.ofReal (C₂ * ε ^ 4 * N₁) * fockNormSq φ h) := by gcongr
      _ = _ := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hKc0.le,
            ← ENNReal.ofReal_mul hKc0.le]
  have := absorb_ennreal hh.2.ne hδ hEle hD0 hmain
  rw [ENNReal.ofReal] at this
  exact this

end BOC
