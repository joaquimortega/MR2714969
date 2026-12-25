/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Decomposition

/-!
# The biharmonic Green function and Lemma 4.3 (M13, §4.2, p. 584)

See `blueprint/M13_Section42.md`, §4.

* `biharmonicGreen`:
  `G(z, η) = (16π)⁻¹ {|z − η|² log |(z − η)/(1 − η̄ z)|² + (1 − |z|²)(1 − |η|²)}`; symmetric,
  `(32π)⁻¹ A ≤ G ≤ (16π)⁻¹ A` with `A = (1 − |z|²)²(1 − |η|²)²/|1 − z̄ η|²` (the printed
  `H ≃ (1 − |ζ|²)(1 − |η|²)²/|1 − ζ̄ η|²` misses a square), `Δ_z G(z, η) = K(z, η)` off `z = η`,
  `Δ²_z G(·, η) = δ_η` on `𝔻`, `0 ≤ G(z, η) ≤ π⁻¹ (1 − |z|)²`.
* `regGreen`: `G(·, η)` with the `r² log r²` singularity smoothed at scale `s` (flat for small `s`).
* `integral_discKernel_mul_eq_integral_green`: for `u ∈ L²(𝔻)` with `Δu = μ`,
  `∫_𝔻 K(z, η) u(z) dA(z) = ∫_𝔻 G(η, ζ) dμ(ζ)` (extended Green identity with `regGreen`, `s → 0`).
* `BrOC.lemma4_3`: `H(ζ, η) = ∫_𝔻 K(z, ζ) K(z, η) dA(z) = G(ζ, η)` (the case `u = K(·, ζ)`).
* The energy identity and the `L²` criterion are in `Disc/Energy.lean`.

## Implementation notes

* `laplacian_biharmonicGreen`: proved directly with `laplacian_comp_normSq_mul` (blueprint 4.4,
  route via `Δ(‖w − η‖² L)`), the algebraic identity is `re_aux_green`; `greenLog`, `greenRem`
  are new
  helper definitions.
* `exists_abs_laplacian_regSq_sub_le`: instead of differentiating `S_s` via `OC.sFun_scale`, the
  scaling identity `Θ_s(x) = s² Θ_1(x/s) + log(s²)|x|²` (`regSq_scale`) is used, so
  `Δ Θ_s(x) = (ΔΘ_1)(x/s) + 4 log s²` and boundedness of `ΔΘ_1` on the closed unit disc suffices.
* `tendsto_integral_mul_laplacian_regGreen`: the local `L²` estimate uses `log² r ≤ 4/r`
  (`sq_log_le_four_div`) and `∫_{B(η,s)} |z − η|⁻¹ = 2π s` instead of polar coordinates.
* New helpers: `integral_mul_le_sqrt_mul_sqrt` (Cauchy–Schwarz), `integrableOn_ball_const_add_inv`,
  the instance `isFiniteMeasure_volume_restrict_disc`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology Laplacian ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## §4 The biharmonic Green function -/

/-- The Green function of `Δ²` on `𝔻` ([Gara, p. 272]):
`G(z, η) = (16π)⁻¹ {|z − η|² log |(z − η)/(1 − η̄ z)|² + (1 − |z|²)(1 − |η|²)}`. -/
def biharmonicGreen (z η : ℂ) : ℝ :=
  (16 * Real.pi)⁻¹ *
    (‖z - η‖ ^ 2 * Real.log (‖z - η‖ ^ 2 / ‖1 - conj η * z‖ ^ 2) + (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2))

theorem biharmonicGreen_comm (z η : ℂ) : biharmonicGreen z η = biharmonicGreen η z := by
  unfold biharmonicGreen
  rw [norm_sub_rev z η, OC.mk_norm_one_sub_conj_mul_comm η z]
  ring

theorem green_alg_aux {Z D P : ℝ} (hD : 0 < D) (h : Z = D ^ 2 - P) :
    Z * Real.log (Z / D ^ 2) + P =
      D ^ 2 * ((1 - P / D ^ 2) * Real.log (1 - P / D ^ 2) + P / D ^ 2) := by
  have h2 : Z / D ^ 2 = 1 - P / D ^ 2 := by rw [h]; field_simp
  rw [h2]
  generalize ht : P / D ^ 2 = t at *
  have h3 : Z = D ^ 2 * (1 - t) := by rw [← h2]; field_simp
  have h4 : P = D ^ 2 * t := by rw [← ht]; field_simp
  linear_combination Real.log (1 - t) * h3 + h4

/-- The normal form `G = (16π)⁻¹ D² f(t)`, `D = |1 − η̄ z|`, `t = (1 − |z|²)(1 − |η|²)/D²`,
`f(t) = (1 − t) log (1 − t) + t`. -/
theorem biharmonicGreen_eq_of_mem {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    biharmonicGreen z η =
      (16 * Real.pi)⁻¹ * (‖1 - conj η * z‖ ^ 2 *
        ((1 - (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) / ‖1 - conj η * z‖ ^ 2) *
          Real.log (1 - (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) / ‖1 - conj η * z‖ ^ 2) +
          (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) / ‖1 - conj η * z‖ ^ 2)) := by
  have hD : 0 < ‖1 - conj η * z‖ := OC.norm_one_sub_conj_mul_pos hη hz
  have key := OC.norm_one_sub_conj_mul_sq_sub η z
  have h1 : ‖z - η‖ ^ 2 = ‖1 - conj η * z‖ ^ 2 -
      (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) := by
    rw [norm_sub_rev z η]; nlinarith [key]
  unfold biharmonicGreen
  rw [← green_alg_aux hD h1]

/-- **The comparison `H ≃ …`** (p. 584, corrected): on `𝔻 × 𝔻`,
`(32π)⁻¹ A ≤ G(z, η) ≤ (16π)⁻¹ A` with `A = (1 − |z|²)²(1 − |η|²)²/|1 − z̄ η|²`. -/
theorem biharmonicGreen_comparable {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    (32 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj z * η‖ ^ 2) ≤
        biharmonicGreen z η ∧
      biharmonicGreen z η ≤
        (16 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / ‖1 - conj z * η‖ ^ 2) := by
  have hD : 0 < ‖1 - conj η * z‖ := OC.norm_one_sub_conj_mul_pos hη hz
  have key := OC.norm_one_sub_conj_mul_sq_sub η z
  rw [biharmonicGreen_eq_of_mem hz hη, OC.mk_norm_one_sub_conj_mul_comm z η]
  generalize ‖1 - conj η * z‖ = D at hD key ⊢
  have hP : 0 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) := by
    have := OC.one_sub_normSq_pos hz
    have := OC.one_sub_normSq_pos hη
    positivity
  have hDP : (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) ≤ D ^ 2 := by
    nlinarith [sq_nonneg ‖η - z‖]
  generalize hPdef : (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2) = P at hP hDP ⊢
  have hA : (1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 = P ^ 2 := by rw [← hPdef]; ring
  rw [hA]
  have ht0 : 0 ≤ P / D ^ 2 := by positivity
  have ht1 : P / D ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hDP
  have hf := sq_div_two_le_and_le_sq ht0 ht1
  have e : P ^ 2 / D ^ 2 = D ^ 2 * (P / D ^ 2) ^ 2 := by field_simp
  rw [e]
  constructor
  · have := mul_le_mul_of_nonneg_left hf.1 (by positivity : (0:ℝ) ≤ D ^ 2)
    have h32 : (32 * Real.pi)⁻¹ = (16 * Real.pi)⁻¹ / 2 := by field_simp; ring
    rw [h32]
    have h16 : (0:ℝ) ≤ (16 * Real.pi)⁻¹ := by positivity
    nlinarith
  · exact mul_le_mul_of_nonneg_left (by nlinarith [hf.2, sq_nonneg D]) (by positivity)

/-- `G > 0` on `𝔻 × 𝔻`. -/
theorem biharmonicGreen_pos {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    0 < biharmonicGreen z η := by
  refine lt_of_lt_of_le ?_ (biharmonicGreen_comparable hz hη).1
  have := OC.one_sub_normSq_pos hz
  have := OC.one_sub_normSq_pos hη
  have := OC.norm_one_sub_conj_mul_pos hz hη
  positivity

/-- `G(·, η)` vanishes to second order on `∂𝔻`, uniformly in `η`: `G(z, η) ≤ π⁻¹ (1 − |z|)²`. -/
theorem biharmonicGreen_le {z η : ℂ} (hz : z ∈ disc) (hη : η ∈ disc) :
    biharmonicGreen z η ≤ Real.pi⁻¹ * (1 - ‖z‖) ^ 2 := by
  refine (biharmonicGreen_comparable hz hη).2.trans ?_
  have hz1 : ‖z‖ < 1 := OC.norm_lt_one_of_mem_disc hz
  have hη1 : ‖η‖ < 1 := OC.norm_lt_one_of_mem_disc hη
  have hD := OC.norm_one_sub_conj_mul_pos hz hη
  have hD1 : 1 - ‖η‖ ≤ ‖1 - conj z * η‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (conj z * η)
    rw [norm_one, norm_mul, RCLike.norm_conj] at h
    nlinarith [norm_nonneg z, norm_nonneg η]
  generalize ‖1 - conj z * η‖ = D at hD hD1
  have hz0 := norm_nonneg z
  have hη0 := norm_nonneg η
  have h2 : (1 - ‖η‖ ^ 2) ^ 2 ≤ 4 * D ^ 2 := by
    have := pow_le_pow_left₀ (by nlinarith : 0 ≤ 1 - ‖η‖ ^ 2)
      (by nlinarith : 1 - ‖η‖ ^ 2 ≤ 2 * D) 2
    nlinarith
  have h3 : (1 - ‖z‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖z‖) ^ 2 := by
    have := pow_le_pow_left₀ (by nlinarith : 0 ≤ 1 - ‖z‖ ^ 2)
      (by nlinarith : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖)) 2
    nlinarith
  have h4 : (1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / D ^ 2 ≤ 16 * (1 - ‖z‖) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h6 : 0 ≤ (1 - ‖η‖ ^ 2) ^ 2 := by positivity
    nlinarith [mul_le_mul h3 h2 h6 (by positivity), sq_nonneg (1 - ‖z‖)]
  calc (16 * Real.pi)⁻¹ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 - ‖η‖ ^ 2) ^ 2 / D ^ 2)
      ≤ (16 * Real.pi)⁻¹ * (16 * (1 - ‖z‖) ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = Real.pi⁻¹ * (1 - ‖z‖) ^ 2 := by field_simp

/-- `L(w) = log |w − η|² − log |1 − η̄ w|²`, the logarithm in the Green function. -/
def greenLog (η w : ℂ) : ℝ :=
  Real.log (‖w - η‖ ^ 2) - Real.log (‖1 - conj η * w‖ ^ 2)

theorem contDiffAt_log_norm_sub {η z : ℂ} (hzη : z ≠ η) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (‖w - η‖ ^ 2)) z := by
  refine ContDiffAt.log ?_ (by simpa [sub_eq_zero] using hzη)
  exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt

theorem contDiffAt_log_norm_one_sub {η z : ℂ} (h : 1 - conj η * z ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (‖1 - conj η * w‖ ^ 2)) z := by
  refine ContDiffAt.log ?_ (by simpa using h)
  refine ((contDiff_norm_sq ℝ).comp ?_).contDiffAt
  exact contDiff_const.sub (contDiff_const.mul contDiff_id)

theorem contDiffAt_greenLog {η z : ℂ} (hzη : z ≠ η) (h : 1 - conj η * z ≠ 0) :
    ContDiffAt ℝ 2 (greenLog η) z :=
  (contDiffAt_log_norm_sub hzη).sub (contDiffAt_log_norm_one_sub h)

theorem laplacian_greenLog {η z : ℂ} (hzη : z ≠ η) (h : 1 - conj η * z ≠ 0) :
    Δ (greenLog η) z = 0 := by
  have h1 := contDiffAt_log_norm_sub hzη
  have h2 := contDiffAt_log_norm_one_sub h
  have h3 : Δ (fun w : ℂ ↦ Real.log (‖w - η‖ ^ 2)) z = 0 := by
    rw [OC.laplacian_eq_four_mul_lap,
      OC.lap_comp_sub (fun x : ℂ ↦ Real.log (‖x‖ ^ 2)) η z,
      OC.lap_log_normSq (sub_ne_zero.2 hzη)]
    ring
  change Δ ((fun w : ℂ ↦ Real.log (‖w - η‖ ^ 2)) -
    (fun w : ℂ ↦ Real.log (‖1 - conj η * w‖ ^ 2))) z = 0
  rw [h1.laplacian_sub h2, h3, laplacian_log_normSq_one_sub_eq_zero h]
  ring

theorem re_aux_green (z η : ℂ) (h : 1 - conj η * z ≠ 0) :
    2 + 2 * ((conj η * (z - η)) / (1 - conj η * z)).re - (1 - ‖η‖ ^ 2) =
      (1 - ‖η‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj η * z‖ ^ 2 +
        ‖z‖ ^ 2 * ((1 - ‖η‖ ^ 2) / ‖1 - conj η * z‖) ^ 2 := by
  have hn : Complex.normSq (1 - conj η * z) ≠ 0 := by simpa using h
  simp only [div_pow, Complex.sq_norm, Complex.div_re]
  obtain ⟨N, hN⟩ : ∃ N, N = Complex.normSq (1 - conj η * z) := ⟨_, rfl⟩
  rw [← hN] at hn ⊢
  have hN' : N = (1 - (η.re * z.re + η.im * z.im)) ^ 2 + (η.re * z.im - η.im * z.re) ^ 2 := by
    rw [hN, Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
    ring
  simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re,
    one_im]
  field_simp
  rw [hN']
  ring

theorem fderiv_greenLog_self {η z : ℂ} (hzη : z ≠ η) (h : 1 - conj η * z ≠ 0) :
    fderiv ℝ (greenLog η) z (z - η) =
      2 + 2 * ((conj η * (z - η)) / (1 - conj η * z)).re := by
  have hz1 : (fun w : ℂ ↦ w - η) z ≠ 0 := sub_ne_zero.2 hzη
  have e1 := fderiv_log_normSq_apply (g := fun w : ℂ ↦ w - η) (z := z)
    ((differentiableAt_id.sub_const η)) hz1 (z - η)
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - conj η * w) z :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  have e2 := fderiv_log_normSq_apply (g := fun w : ℂ ↦ 1 - conj η * w) (z := z) hd2 h (z - η)
  have d1 : deriv (fun w : ℂ ↦ w - η) z = 1 := by simp
  have d2 : deriv (fun w : ℂ ↦ 1 - conj η * w) z = -conj η := by simp
  rw [d1] at e1
  rw [d2] at e2
  have hsub : fderiv ℝ (greenLog η) z (z - η) =
      fderiv ℝ (fun w : ℂ ↦ Real.log (‖w - η‖ ^ 2)) z (z - η) -
        fderiv ℝ (fun w : ℂ ↦ Real.log (‖1 - conj η * w‖ ^ 2)) z (z - η) := by
    unfold greenLog
    rw [fderiv_fun_sub ((contDiffAt_log_norm_sub hzη).differentiableAt (by norm_num))
      ((contDiffAt_log_norm_one_sub h).differentiableAt (by norm_num))]
    rfl
  rw [hsub, e1, e2]
  have : (1 * (z - η) / (z - η) : ℂ) = 1 := by field_simp
  rw [this]
  have h3 : (-conj η * (z - η) / (1 - conj η * z)) =
      -((conj η * (z - η)) / (1 - conj η * z)) := by ring
  rw [h3]
  simp

/-- **`K = Δ_z G`** (proof of Lemma 4.3): `Δ_z G(z, η) = K(z, η)` for `z ≠ η`, `η̄ z ≠ 1`. -/
theorem laplacian_biharmonicGreen {z η : ℂ} (hzη : z ≠ η) (h : 1 - conj η * z ≠ 0) :
    Δ (fun w ↦ biharmonicGreen w η) z = discKernel z η := by
  have hL := contDiffAt_greenLog hzη h
  set c : ℝ := (16 * Real.pi)⁻¹ with hc
  -- local form
  have hev : (fun w ↦ biharmonicGreen w η) =ᶠ[𝓝 z]
      fun w ↦ c * (‖w - η‖ ^ 2 * greenLog η w + (1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2)) := by
    have h1 : ∀ᶠ w in 𝓝 z, w ≠ η := isOpen_ne.mem_nhds hzη
    have h2 : ∀ᶠ w in 𝓝 z, 1 - conj η * w ≠ 0 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne h
    filter_upwards [h1, h2] with w hw1 hw2
    unfold biharmonicGreen greenLog
    rw [Real.log_div (by simpa [sub_eq_zero] using hw1) (by simpa using hw2)]
  rw [InnerProductSpace.laplacian_congr_nhds hev |>.eq_of_nhds]
  -- pieces
  have hA : Δ (fun w : ℂ ↦ ‖w - η‖ ^ 2 * greenLog η w) z =
      4 * greenLog η z + 4 * fderiv ℝ (greenLog η) z (z - η) := by
    have hΨ : ContDiffAt ℝ 2 (fun x : ℂ ↦ greenLog η (x + η)) (z - η) := by
      have h' : ContDiffAt ℝ 2 (greenLog η) (z - η + η) := by simpa using hL
      exact ContDiffAt.comp (g := greenLog η) (f := fun x : ℂ ↦ x + η) (z - η) h'
        (contDiff_id.add contDiff_const).contDiffAt
    have key := laplacian_comp_normSq_mul (c := fun t : ℝ ↦ t) (ζ := z - η) contDiff_id hΨ
    have e1 : Δ (fun x : ℂ ↦ greenLog η (x + η)) (z - η) = 0 := by
      have := laplacian_comp_sub_right (greenLog η) (-η) (z - η)
      simp only [sub_neg_eq_add, sub_add_cancel] at this
      rw [this]
      exact laplacian_greenLog hzη h
    have e2 : fderiv ℝ (fun x : ℂ ↦ greenLog η (x + η)) (z - η) =
        fderiv ℝ (greenLog η) z := by
      rw [fderiv_comp_add_right, sub_add_cancel]
    have e3 : (fun w : ℂ ↦ ‖w - η‖ ^ 2 * greenLog η w) =
        fun w ↦ (fun x : ℂ ↦ (fun t : ℝ ↦ t) (‖x‖ ^ 2) * greenLog η (x + η)) (w - η) := by
      ext w; simp
    rw [e3]
    refine (laplacian_comp_sub_right
      (fun x : ℂ ↦ (fun t : ℝ ↦ t) (‖x‖ ^ 2) * greenLog η (x + η)) η z).trans ?_
    rw [key, e1, e2]
    simp
  have hB : Δ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2) : ℝ)) z = -4 * (1 - ‖η‖ ^ 2) := by
    have e : (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2) : ℝ)) =
        fun w : ℂ ↦ (1 - ‖η‖ ^ 2) + (-(1 - ‖η‖ ^ 2)) * ‖w‖ ^ 2 := by
      ext w; ring
    have hlap : OC.lap (fun w : ℂ ↦ (1 - ‖η‖ ^ 2) + (-(1 - ‖η‖ ^ 2)) * ‖w‖ ^ 2) z =
        -(1 - ‖η‖ ^ 2) := by
      rw [OC.lap_add contDiffAt_const
        ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt),
        OC.lap_const_mul_normSq]
      simp [OC.lap]
    rw [e, OC.laplacian_eq_four_mul_lap, hlap]
    ring
  have hAc : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w - η‖ ^ 2 * greenLog η w) z :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt).mul hL
  have hBc : ContDiffAt ℝ 2 (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2) : ℝ)) z :=
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const).contDiffAt
  have hsum : Δ (fun w : ℂ ↦ (c * (‖w - η‖ ^ 2 * greenLog η w +
      (1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2)) : ℝ)) z =
      c * (Δ (fun w : ℂ ↦ ‖w - η‖ ^ 2 * greenLog η w) z +
        Δ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2) : ℝ)) z) := by
    change Δ (c • ((fun w : ℂ ↦ ‖w - η‖ ^ 2 * greenLog η w) +
      (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2) : ℝ)))) z = _
    have hAB : ContDiffAt ℝ 2 ((fun w : ℂ ↦ ‖w - η‖ ^ 2 * greenLog η w) +
      (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2) : ℝ))) z := hAc.add hBc
    rw [InnerProductSpace.laplacian_smul c hAB, hAc.laplacian_add hBc]
    rfl
  rw [hsum, hA, hB, fderiv_greenLog_self hzη h]
  have hq := re_aux_green z η h
  have hDz : ‖z - η‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hzη
  have hDz' : ‖1 - conj η * z‖ ^ 2 ≠ 0 := by simpa using h
  have hLz : greenLog η z = Real.log (‖η - z‖ ^ 2 / ‖1 - conj η * z‖ ^ 2) := by
    unfold greenLog
    rw [← Real.log_div hDz hDz', norm_sub_rev z η]
  unfold discKernel
  rw [hLz]
  have h4 : 4 * c = (4 * Real.pi)⁻¹ := by rw [hc]; field_simp; ring
  linear_combination (4 * c) * hq + (Real.log (‖η - z‖ ^ 2 / ‖1 - conj η * z‖ ^ 2) +
    ((1 - ‖η‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj η * z‖ ^ 2 +
      ‖z‖ ^ 2 * ((1 - ‖η‖ ^ 2) / ‖1 - conj η * z‖) ^ 2)) * h4

/-! ## §5 The regularized Green function -/

/-- `G(·, η)` with `|x|² log |x|²` replaced by `|x|² (−S_s(|x|²))` (`S_s = OC.sFun (s²/4) s²`),
which is smooth and agrees with it for `|x| ≥ s`. -/
def regGreen (s : ℝ) (z η : ℂ) : ℝ :=
  (16 * Real.pi)⁻¹ *
    (‖z - η‖ ^ 2 * (-OC.sFun (s ^ 2 / 4) (s ^ 2) (‖z - η‖ ^ 2)) -
        ‖z - η‖ ^ 2 * Real.log (‖1 - conj η * z‖ ^ 2) + (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2))

theorem contDiffOn_regGreen {s : ℝ} (hs : 0 < s) (η : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ regGreen s z η) {z | 1 - conj η * z ≠ 0} := by
  have ha : 0 < s ^ 2 / 4 := by positivity
  have hab : s ^ 2 / 4 < s ^ 2 := by nlinarith [sq_pos_of_pos hs]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ‖z - η‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ OC.sFun (s ^ 2 / 4) (s ^ 2) (‖z - η‖ ^ 2)) :=
    (OC.contDiff_sFun ha hab).comp h1
  have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ Real.log (‖1 - conj η * z‖ ^ 2))
      {z | 1 - conj η * z ≠ 0} := by
    refine ContDiffOn.log ?_ (fun z hz ↦ by simpa using hz)
    exact (((contDiff_norm_sq ℝ).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))).contDiffOn
  have h4 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * (1 - ‖η‖ ^ 2)) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const
  unfold regGreen
  exact contDiffOn_const.mul (((h1.mul h2.neg).contDiffOn.sub (h1.contDiffOn.mul h3)).add
    h4.contDiffOn)

theorem regGreen_eq_of_le {s : ℝ} (hs : 0 < s) {z η : ℂ} (hsz : s ≤ ‖z - η‖)
    (h : 1 - conj η * z ≠ 0) : regGreen s z η = biharmonicGreen z η := by
  have ha : 0 < s ^ 2 / 4 := by positivity
  have hab : s ^ 2 / 4 < s ^ 2 := by nlinarith [sq_pos_of_pos hs]
  have hge : s ^ 2 ≤ ‖z - η‖ ^ 2 := pow_le_pow_left₀ hs.le hsz 2
  have hpos : 0 < ‖z - η‖ := hs.trans_le hsz
  have hx : ‖z - η‖ ^ 2 ≠ 0 := by positivity
  have hD : ‖1 - conj η * z‖ ^ 2 ≠ 0 := by simpa using h
  unfold regGreen biharmonicGreen
  rw [OC.sFun_of_ge ha hab hge, Real.log_div hx hD]
  ring

theorem regGreen_self (s : ℝ) (η : ℂ) : regGreen s η η = biharmonicGreen η η := by
  simp [regGreen, biharmonicGreen]

/-- `|regGreen s z η − G(z, η)| ≤ C` on `𝔻 × 𝔻`, uniformly in `0 < s ≤ 1`. -/
theorem exists_abs_regGreen_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z ∈ disc, ∀ η ∈ disc,
      |regGreen s z η - biharmonicGreen z η| ≤ C := by
  obtain ⟨C0, hC0, hC⟩ := OC.exists_abs_wFun_bump_le
  have hc : (0 : ℝ) ≤ (16 * Real.pi)⁻¹ := by positivity
  refine ⟨(16 * Real.pi)⁻¹ * (Real.exp (-1) + C0), by positivity, ?_⟩
  intro s hs hs1 z hz η hη
  by_cases hzη : z = η
  · subst hzη
    rw [regGreen_self]
    simp only [sub_self, abs_zero]
    positivity
  have h := OC.one_sub_conj_mul_ne_zero_of_mem hη hz
  have hx : z - η ≠ 0 := sub_ne_zero.2 hzη
  rcases le_or_gt s ‖z - η‖ with hsz | hsz
  · rw [regGreen_eq_of_le hs hsz h, sub_self, abs_zero]
    positivity
  · have hxs : ‖z - η‖ ^ 2 ≠ 0 := by positivity
    have hD : ‖1 - conj η * z‖ ^ 2 ≠ 0 := by simpa using h
    have hdiff : regGreen s z η - biharmonicGreen z η =
        -((16 * Real.pi)⁻¹ * (‖z - η‖ ^ 2 * OC.wFun (s ^ 2 / 4) (s ^ 2) (z - η))) := by
      have hW : OC.wFun (s ^ 2 / 4) (s ^ 2) (z - η) =
          Real.log (‖z - η‖ ^ 2) + OC.sFun (s ^ 2 / 4) (s ^ 2) (‖z - η‖ ^ 2) := rfl
      unfold regGreen biharmonicGreen
      rw [hW, Real.log_div hxs hD]
      ring
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hc, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have h1 := hC s hs hs1 (z - η) hx
    have ht1 : ‖z - η‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - η)]
    have h2 := mul_abs_log_le (t := ‖z - η‖ ^ 2) (by positivity) ht1
    calc ‖z - η‖ ^ 2 * |OC.wFun (s ^ 2 / 4) (s ^ 2) (z - η)|
        ≤ ‖z - η‖ ^ 2 * (|Real.log (‖z - η‖ ^ 2)| + C0) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖z - η‖ ^ 2 * |Real.log (‖z - η‖ ^ 2)| + ‖z - η‖ ^ 2 * C0 := by ring
      _ ≤ Real.exp (-1) + 1 * C0 := by
          gcongr
      _ = Real.exp (-1) + C0 := by ring

/-- `regGreen s · η` is flat for `0 < s ≤ (1 − |η|)/2`. -/
theorem isFlat_regGreen {s : ℝ} (hs : 0 < s) {η : ℂ} (hη : η ∈ disc)
    (hsη : s ≤ (1 - ‖η‖) / 2) : IsFlat fun z ↦ regGreen s z η := by
  have hη1 : ‖η‖ < 1 := OC.norm_lt_one_of_mem_disc hη
  have hη0 := norm_nonneg η
  have hU : IsOpen {z : ℂ | 1 - conj η * z ≠ 0} :=
    isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - conj η * z ≠ 0 := by
    intro z hz
    refine OC.one_sub_conj_mul_ne_zero ?_
    nlinarith [norm_nonneg z]
  have hcont := (contDiffOn_regGreen hs η)
  set r0 : ℝ := (1 + ‖η‖) / 2 with hr0
  have hsub : closedBall (0 : ℂ) r0 ⊆ {z : ℂ | 1 - conj η * z ≠ 0} := fun z hz ↦
    hmem z (by rw [mem_closedBall_zero_iff] at hz; rw [hr0] at hz; linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r0).exists_bound_of_continuousOn
    ((hcont.continuousOn).mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [hr0]; linarith))
  refine ⟨{z : ℂ | 1 - conj η * z ≠ 0}, hU, fun z hz ↦ hmem z (by simpa using hz), hcont,
    Real.pi⁻¹ + 4 * M / (1 - ‖η‖) ^ 2, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := OC.norm_lt_one_of_mem_disc hz
  have hd : 0 < 1 - ‖η‖ := by linarith
  have hpi : 0 ≤ Real.pi⁻¹ := by positivity
  have hq : 0 ≤ 4 * M / (1 - ‖η‖) ^ 2 := by positivity
  rcases le_or_gt r0 ‖z‖ with hzr | hzr
  · have hsz : s ≤ ‖z - η‖ := by
      have := norm_sub_norm_le z η
      rw [hr0] at hzr
      linarith
    change |regGreen s z η| ≤ _
    rw [regGreen_eq_of_le hs hsz (hmem z hz1.le), abs_of_pos (biharmonicGreen_pos hz hη)]
    calc biharmonicGreen z η ≤ Real.pi⁻¹ * (1 - ‖z‖) ^ 2 := biharmonicGreen_le hz hη
      _ ≤ (Real.pi⁻¹ + 4 * M / (1 - ‖η‖) ^ 2) * (1 - ‖z‖) ^ 2 := by
        nlinarith [sq_nonneg (1 - ‖z‖)]
  · have h1 := hM z (mem_closedBall_zero_iff.2 hzr.le)
    rw [Real.norm_eq_abs] at h1
    have h2 : (1 - ‖η‖) / 2 ≤ 1 - ‖z‖ := by rw [hr0] at hzr; linarith
    have h3 : (1 - ‖η‖) ^ 2 / 4 ≤ (1 - ‖z‖) ^ 2 := by nlinarith [h2]
    have h4 : M ≤ 4 * M / (1 - ‖η‖) ^ 2 * (1 - ‖z‖) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd 2)]
      nlinarith
    change |regGreen s z η| ≤ _
    calc |regGreen s z η| ≤ M := h1
      _ ≤ 4 * M / (1 - ‖η‖) ^ 2 * (1 - ‖z‖) ^ 2 := h4
      _ ≤ (Real.pi⁻¹ + 4 * M / (1 - ‖η‖) ^ 2) * (1 - ‖z‖) ^ 2 := by
        nlinarith [sq_nonneg (1 - ‖z‖)]

/-- `Δ_z regGreen s z η = K(z, η)` for `|z − η| > s`. -/
theorem laplacian_regGreen_eq {s : ℝ} (hs : 0 < s) {z η : ℂ} (hsz : s < ‖z - η‖)
    (h : 1 - conj η * z ≠ 0) : Δ (fun w ↦ regGreen s w η) z = discKernel z η := by
  have hzη : z ≠ η := by
    intro e; rw [e, sub_self, norm_zero] at hsz; linarith
  have h1 : ∀ᶠ w in 𝓝 z, s < ‖w - η‖ :=
    (isOpen_lt continuous_const
      (continuous_norm.comp (continuous_id.sub continuous_const))).mem_nhds hsz
  have h2 : ∀ᶠ w in 𝓝 z, 1 - conj η * w ≠ 0 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne h
  have hev : (fun w ↦ regGreen s w η) =ᶠ[𝓝 z] fun w ↦ biharmonicGreen w η := by
    filter_upwards [h1, h2] with w hw1 hw2
    exact regGreen_eq_of_le hs hw1.le hw2
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
  exact laplacian_biharmonicGreen hzη h

/-- `Θ_s(x) = |x|² (−S_s(|x|²))`, the smoothing of `|x|² log |x|²` used in `regGreen`. -/
def regSq (s : ℝ) (x : ℂ) : ℝ :=
  ‖x‖ ^ 2 * -OC.sFun (s ^ 2 / 4) (s ^ 2) (‖x‖ ^ 2)

theorem contDiff_regSq {s : ℝ} (hs : 0 < s) : ContDiff ℝ (⊤ : ℕ∞) (regSq s) := by
  have ha : 0 < s ^ 2 / 4 := by positivity
  have hab : s ^ 2 / 4 < s ^ 2 := by nlinarith [sq_pos_of_pos hs]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  exact h1.mul ((OC.contDiff_sFun ha hab).comp h1).neg

/-- `Δ(|x|² log |x|²) = 4 log |x|² + 8` for `x ≠ 0`. -/
theorem laplacian_normSq_mul_log {x : ℂ} (hx : x ≠ 0) :
    Δ (fun y : ℂ ↦ ‖y‖ ^ 2 * Real.log (‖y‖ ^ 2)) x = 4 * Real.log (‖x‖ ^ 2) + 8 := by
  have ht : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hF : ContDiffAt ℝ 2 (fun t : ℝ ↦ t * Real.log t) (‖x‖ ^ 2) :=
    contDiffAt_id.mul (Real.contDiffAt_log.2 ht)
  have e := OC.lap_comp_normSq hF
  have dd : ∀ t : ℝ, t ≠ 0 → deriv (fun t : ℝ ↦ t * Real.log t) t = Real.log t + 1 := by
    intro t htt
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_log htt)
    rw [hd.deriv]
    field_simp
  have d1 := dd _ ht
  have d2 : deriv (deriv fun t : ℝ ↦ t * Real.log t) (‖x‖ ^ 2) = (‖x‖ ^ 2)⁻¹ := by
    have hd : deriv (fun t : ℝ ↦ t * Real.log t) =ᶠ[𝓝 (‖x‖ ^ 2)] fun t ↦ Real.log t + 1 := by
      filter_upwards [isOpen_ne.mem_nhds ht] with t htt
      exact dd t htt
    rw [hd.deriv_eq]
    simp
  have : Δ (fun y : ℂ ↦ ‖y‖ ^ 2 * Real.log (‖y‖ ^ 2)) x =
      4 * OC.lap (fun y : ℂ ↦ (fun t : ℝ ↦ t * Real.log t) (‖y‖ ^ 2)) x :=
    OC.laplacian_eq_four_mul_lap _ _
  rw [this, e, d1, d2]
  field_simp
  ring

/-- Scaling: `Θ_s(x) = s² Θ_1(x/s) + log(s²) |x|²`. -/
theorem regSq_scale {s : ℝ} (hs : 0 < s) (x : ℂ) :
    regSq s x = s ^ 2 * regSq 1 (s⁻¹ • x) + Real.log (s ^ 2) * ‖x‖ ^ 2 := by
  have h := OC.sFun_scale (a := 1 / 4) (b := 1) (by norm_num) (by norm_num) hs (‖x‖ ^ 2)
  rw [show s ^ 2 * (1 / 4) = s ^ 2 / 4 by ring, mul_one] at h
  have hn : ‖s⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / s ^ 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, mul_pow, inv_pow]
    ring
  unfold regSq
  rw [hn, h]
  norm_num
  field_simp
  ring

theorem laplacian_regSq_scale {s : ℝ} (hs : 0 < s) (x : ℂ) :
    Δ (regSq s) x = Δ (regSq 1) (s⁻¹ • x) + 4 * Real.log (s ^ 2) := by
  have h1 : ContDiffAt ℝ 2 (fun y : ℂ ↦ regSq 1 (s⁻¹ • y)) x :=
    (((contDiff_regSq one_pos).of_le (by simp)).comp (contDiff_const_smul s⁻¹)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun y : ℂ ↦ s ^ 2 * regSq 1 (s⁻¹ • y)) x := contDiffAt_const.mul h1
  have h3 : ContDiffAt ℝ 2 (fun y : ℂ ↦ Real.log (s ^ 2) * ‖y‖ ^ 2) x :=
    contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt
  have e : regSq s = fun y : ℂ ↦ s ^ 2 * regSq 1 (s⁻¹ • y) + Real.log (s ^ 2) * ‖y‖ ^ 2 := by
    ext y; exact regSq_scale hs y
  have hl : Δ (fun y : ℂ ↦ Real.log (s ^ 2) * ‖y‖ ^ 2) x = 4 * Real.log (s ^ 2) := by
    rw [OC.laplacian_eq_four_mul_lap, OC.lap_const_mul_normSq]
  have hm : Δ (fun y : ℂ ↦ s ^ 2 * regSq 1 (s⁻¹ • y)) x = Δ (regSq 1) (s⁻¹ • x) := by
    change Δ (s ^ 2 • fun y : ℂ ↦ regSq 1 (s⁻¹ • y)) x = _
    rw [InnerProductSpace.laplacian_smul _ h1, smul_eq_mul, laplacian_comp_smul]
    field_simp
  rw [e]
  change Δ ((fun y : ℂ ↦ s ^ 2 * regSq 1 (s⁻¹ • y)) +
    (fun y : ℂ ↦ Real.log (s ^ 2) * ‖y‖ ^ 2)) x = _
  rw [h2.laplacian_add h3, hm, hl]

/-- `|ΔΘ_s(x) − (4 log |x|² + 8)| ≤ C (1 + |log s| + |log |x||)` for `0 < |x| < s ≤ 1`
(scaling `OC.sFun_scale`). -/
theorem exists_abs_laplacian_regSq_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x : ℂ, x ≠ 0 → ‖x‖ < s →
      |Δ (regSq s) x - (4 * Real.log (‖x‖ ^ 2) + 8)| ≤
        C * (1 + |Real.log s| + |Real.log ‖x‖|) := by
  have hc : ContinuousOn (Δ (regSq 1)) (closedBall (0 : ℂ) 1) :=
    (continuousOn_laplacian isOpen_univ
      (((contDiff_regSq one_pos).of_le (by simp)).contDiffOn)).mono (subset_univ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M + 8, by positivity, fun s hs _ x _ hxs ↦ ?_⟩
  have hb : ‖s⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs]
    linarith
  have h1 := hM _ (mem_closedBall_zero_iff.2 hb)
  rw [Real.norm_eq_abs] at h1
  rw [laplacian_regSq_scale hs]
  have hlog1 : Real.log (s ^ 2) = 2 * Real.log s := by
    rw [Real.log_pow]; norm_num
  have hlog2 : Real.log (‖x‖ ^ 2) = 2 * Real.log ‖x‖ := by
    rw [Real.log_pow]; norm_num
  rw [hlog1, hlog2]
  have := abs_nonneg (Real.log s)
  have := abs_nonneg (Real.log ‖x‖)
  have h2 : |Δ (regSq 1) (s⁻¹ • x) + 4 * (2 * Real.log s) - (4 * (2 * Real.log ‖x‖) + 8)| ≤
      |Δ (regSq 1) (s⁻¹ • x)| + 8 * |Real.log s| + 8 * |Real.log ‖x‖| + 8 := by
    have e : Δ (regSq 1) (s⁻¹ • x) + 4 * (2 * Real.log s) - (4 * (2 * Real.log ‖x‖) + 8) =
        Δ (regSq 1) (s⁻¹ • x) + 8 * Real.log s + (-(8 * Real.log ‖x‖)) + (-8) := by ring
    rw [e]
    calc _ ≤ |Δ (regSq 1) (s⁻¹ • x) + 8 * Real.log s + (-(8 * Real.log ‖x‖))| + |(-8 : ℝ)| :=
          abs_add_le _ _
      _ ≤ (|Δ (regSq 1) (s⁻¹ • x) + 8 * Real.log s| + |-(8 * Real.log ‖x‖)|) + |(-8 : ℝ)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ ((|Δ (regSq 1) (s⁻¹ • x)| + |8 * Real.log s|) + |-(8 * Real.log ‖x‖)|) + |(-8 : ℝ)| := by
          gcongr; exact abs_add_le _ _
      _ = _ := by
          rw [abs_neg, abs_mul, abs_mul, abs_neg]; norm_num
  nlinarith [mul_nonneg hM0 (abs_nonneg (Real.log s)),
    mul_nonneg hM0 (abs_nonneg (Real.log ‖x‖))]

theorem laplacian_const_mul_add {f g : ℂ → ℝ} {z : ℂ} (c : ℝ) (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    Δ (fun w : ℂ ↦ (c * (f w + g w) : ℝ)) z = c * (Δ f z + Δ g z) := by
  change Δ (c • (f + g)) z = _
  have hfg : ContDiffAt ℝ 2 (f + g) z := hf.add hg
  rw [InnerProductSpace.laplacian_smul c hfg, hf.laplacian_add hg]
  rfl

/-- The smooth remainder `S_η(w) = −|w − η|² log |1 − η̄ w|² + (1 − |w|²)(1 − |η|²)`. -/
def greenRem (η w : ℂ) : ℝ :=
  -(‖w - η‖ ^ 2 * Real.log (‖1 - conj η * w‖ ^ 2)) + (1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2)

theorem contDiffAt_greenRem {η z : ℂ} (h : 1 - conj η * z ≠ 0) :
    ContDiffAt ℝ 2 (greenRem η) z := by
  have h1 : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w - η‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have h2 := contDiffAt_log_norm_one_sub h
  have h4 : ContDiff ℝ 2 (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2)) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const
  exact (h1.contDiffAt.mul h2).neg.add h4.contDiffAt

theorem regGreen_eq_regSq_add (s : ℝ) (η w : ℂ) :
    regGreen s w η = (16 * Real.pi)⁻¹ * (regSq s (w - η) + greenRem η w) := by
  unfold regGreen regSq greenRem
  ring

/-- For `z ≠ η` in `𝔻`:
`Δ_z regGreen s z η − K(z, η) = (16π)⁻¹ (ΔΘ_s(z − η) − (4 log |z − η|² + 8))`. -/
theorem laplacian_regGreen_sub_eq {s : ℝ} (hs : 0 < s) {z η : ℂ} (hz : z ∈ disc)
    (hη : η ∈ disc) (hzη : z ≠ η) :
    Δ (fun w ↦ regGreen s w η) z - discKernel z η =
      (16 * Real.pi)⁻¹ * (Δ (regSq s) (z - η) - (4 * Real.log (‖z - η‖ ^ 2) + 8)) := by
  have h := OC.one_sub_conj_mul_ne_zero_of_mem hη hz
  have hx : z - η ≠ 0 := sub_ne_zero.2 hzη
  have hS := contDiffAt_greenRem (η := η) h
  have hΘ : ContDiffAt ℝ 2 (fun w : ℂ ↦ regSq s (w - η)) z :=
    ((contDiff_regSq hs).of_le (by simp)).contDiffAt.comp z
      (contDiff_id.sub contDiff_const).contDiffAt
  have hT : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w - η‖ ^ 2 * Real.log (‖w - η‖ ^ 2)) z :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt).mul
      (contDiffAt_log_norm_sub hzη)
  have e1 : (fun w ↦ regGreen s w η) =
      fun w ↦ (16 * Real.pi)⁻¹ * (regSq s (w - η) + greenRem η w) := by
    ext w; exact regGreen_eq_regSq_add s η w
  have hev : (fun w ↦ biharmonicGreen w η) =ᶠ[𝓝 z]
      fun w ↦ (16 * Real.pi)⁻¹ *
        (‖w - η‖ ^ 2 * Real.log (‖w - η‖ ^ 2) + greenRem η w) := by
    have h1 : ∀ᶠ w in 𝓝 z, w ≠ η := isOpen_ne.mem_nhds hzη
    have h2 : ∀ᶠ w in 𝓝 z, 1 - conj η * w ≠ 0 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne h
    filter_upwards [h1, h2] with w hw1 hw2
    unfold biharmonicGreen greenRem
    rw [Real.log_div (by simpa [sub_eq_zero] using hw1) (by simpa using hw2)]
    ring
  have hK := laplacian_biharmonicGreen hzη h
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    laplacian_const_mul_add _ hT hS] at hK
  rw [e1, laplacian_const_mul_add _ hΘ hS, ← hK]
  have e2 : Δ (fun w : ℂ ↦ regSq s (w - η)) z = Δ (regSq s) (z - η) :=
    laplacian_comp_sub_right (regSq s) η z
  have e3 : Δ (fun w : ℂ ↦ ‖w - η‖ ^ 2 * Real.log (‖w - η‖ ^ 2)) z =
      4 * Real.log (‖z - η‖ ^ 2) + 8 :=
    (laplacian_comp_sub_right (fun y : ℂ ↦ ‖y‖ ^ 2 * Real.log (‖y‖ ^ 2)) η z).trans
      (laplacian_normSq_mul_log hx)
  rw [e2, e3]
  ring

/-- Near the pole: `|Δ_z regGreen s z η − K(z, η)| ≤ C (1 + |log s| + |log |z − η||)` for
`0 < |z − η| < s ≤ 1`, `z, η ∈ 𝔻` (`C` does not depend on `η`). -/
theorem exists_abs_laplacian_regGreen_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ η ∈ disc, ∀ z ∈ disc, z ≠ η → ‖z - η‖ < s →
      |Δ (fun w ↦ regGreen s w η) z - discKernel z η| ≤
        C * (1 + |Real.log s| + |Real.log ‖z - η‖|) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_laplacian_regSq_sub_le
  have hc : (0 : ℝ) ≤ (16 * Real.pi)⁻¹ := by positivity
  refine ⟨(16 * Real.pi)⁻¹ * C, by positivity, fun s hs hs1 η hη z hz hzη hzs ↦ ?_⟩
  rw [laplacian_regGreen_sub_eq hs hz hη hzη, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC s hs hs1 (z - η) (sub_ne_zero.2 hzη) hzs) hc

/-- Cauchy–Schwarz in `L²`: `∫ f g ≤ ‖f‖₂ ‖g‖₂`. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ x, f x * g x ∂ν ≤ √(∫ x, f x ^ 2 ∂ν) * √(∫ x, g x ^ 2 ∂ν) := by
  have hfg : Integrable (fun x ↦ f x * g x) ν := hf.integrable_mul hg
  have hf2 : Integrable (fun x ↦ f x ^ 2) ν := hf.integrable_sq
  have hg2 : Integrable (fun x ↦ g x ^ 2) ν := hg.integrable_sq
  set A := ∫ x, f x ^ 2 ∂ν
  set B := ∫ x, g x ^ 2 ∂ν
  set C := ∫ x, f x * g x ∂ν
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  have key : ∀ t : ℝ, 0 ≤ A * t * t + (2 * C) * t + B := by
    intro t
    have : ∫ x, (t * f x + g x) ^ 2 ∂ν = A * t * t + (2 * C) * t + B := by
      have e : (fun x ↦ (t * f x + g x) ^ 2) =
          fun x ↦ t * t * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by ext x; ring
      have i1 : Integrable (fun x ↦ t * t * f x ^ 2) ν := hf2.const_mul _
      have i2 : Integrable (fun x ↦ 2 * t * (f x * g x)) ν := hfg.const_mul _
      have i12 : Integrable (fun x ↦ t * t * f x ^ 2 + 2 * t * (f x * g x)) ν := i1.add i2
      rw [e, integral_add i12 hg2, integral_add i1 i2, integral_const_mul,
        integral_const_mul]
      ring
    rw [← this]
    exact integral_nonneg fun x ↦ sq_nonneg _
  have hd := discrim_le_zero (a := A) (b := 2 * C) (c := B) (fun t ↦ by nlinarith [key t])
  rw [discrim] at hd
  rw [← Real.sqrt_mul hA]
  apply Real.le_sqrt_of_sq_le
  nlinarith

/-- `|∫ f g| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |∫ x, f x * g x ∂ν| ≤ √(∫ x, f x ^ 2 ∂ν) * √(∫ x, g x ^ 2 ∂ν) := by
  refine abs_le.2 ⟨?_, integral_mul_le_sqrt_mul_sqrt hf hg⟩
  have := integral_mul_le_sqrt_mul_sqrt hf hg.neg
  simp only [Pi.neg_apply, mul_neg, integral_neg, neg_sq] at this
  linarith

/-- `∫_{B(η, s)} (c₁ + c₂ |z − η|⁻¹) dA = c₁ π s² + 2π c₂ s`. -/
theorem integrableOn_ball_const_add_inv (η : ℂ) {s : ℝ} (hs : 0 < s) (c₁ c₂ : ℝ) :
    IntegrableOn (fun z : ℂ ↦ c₁ + c₂ * ‖z - η‖⁻¹) (ball η s) ∧
      ∫ z in ball η s, (c₁ + c₂ * ‖z - η‖⁻¹) = c₁ * (Real.pi * s ^ 2) + c₂ * (2 * Real.pi * s) := by
  have hi : IntegrableOn (fun z : ℂ ↦ ‖z - η‖⁻¹) (ball η s) := by
    have := (OC.integrableOn_inv_sub_ball η s).norm
    simp only [norm_inv] at this
    exact this
  have hI : ∫ z in ball η s, ‖z - η‖⁻¹ = 2 * Real.pi * s := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ by positivity) hi.aestronglyMeasurable,
      OC.lintegral_inv_norm_sub_ball, ENNReal.toReal_ofReal (by positivity)]
  have hc : IntegrableOn (fun _ : ℂ ↦ c₁) (ball η s) := integrableOn_const measure_ball_lt_top.ne
  refine ⟨hc.add (hi.const_mul c₂), ?_⟩
  rw [integral_add hc (hi.const_mul c₂), integral_const_mul, hI, setIntegral_const,
    Measure.real, OC.volume_ball_complex η hs.le, ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  ring

/-- `Δ_z regGreen s z η` is square integrable on `𝔻` for `|η| < 1` (it is continuous on the
closed unit disc, where `1 − η̄z ≠ 0`). -/
private theorem memLp_two_laplacian_regGreen {s : ℝ} (hs : 0 < s) {η : ℂ} (hη1 : ‖η‖ < 1) :
    MemLp (Δ (fun w ↦ regGreen s w η)) 2 (volume.restrict disc) := by
  have hΩ : IsOpen {z : ℂ | 1 - conj η * z ≠ 0} :=
    isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - conj η * z ≠ 0 := by
    intro z hz
    refine OC.one_sub_conj_mul_ne_zero ?_
    nlinarith [norm_nonneg z, norm_nonneg η]
  have hcl : ContinuousOn (Δ (fun w ↦ regGreen s w η)) {z : ℂ | 1 - conj η * z ≠ 0} :=
    continuousOn_laplacian hΩ
      (((contDiffOn_regGreen hs η)).of_le (by simp))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hcl.mono fun z hz ↦ hmem z (by simpa using hz))
  refine MemLp.of_bound ?_ B ?_
  · exact (hcl.mono fun z hz ↦ hmem z (mem_ball_zero_iff.1 hz).le).aestronglyMeasurable
      measurableSet_ball
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hB z (ball_subset_closedBall hz)

/-- If `|x| ≤ C (1 + |log s| + |log r|)` with `0 < r ≤ 2`, then
`x² ≤ 3C² (1 + log² s) + 12 C² r⁻¹` (by `log² r ≤ 4/r`). -/
private theorem sq_le_of_abs_le_log {C s r x : ℝ} (hr : 0 < r) (hr2 : r ≤ 2)
    (hx : |x| ≤ C * (1 + |Real.log s| + |Real.log r|)) :
    x ^ 2 ≤ 3 * C ^ 2 * (1 + Real.log s ^ 2) + 12 * C ^ 2 * r⁻¹ := by
  have hlog := sq_log_le_four_div hr hr2
  have h3 : (1 + |Real.log s| + |Real.log r|) ^ 2 ≤
      3 * (1 + Real.log s ^ 2 + Real.log r ^ 2) := by
    nlinarith [sq_abs (Real.log s), sq_abs (Real.log r), sq_nonneg (1 - |Real.log s|),
      sq_nonneg (1 - |Real.log r|), sq_nonneg (|Real.log s| - |Real.log r|)]
  have hsq : x ^ 2 ≤ (C * (1 + |Real.log s| + |Real.log r|)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  refine hsq.trans ?_
  rw [mul_pow]
  have h4 : 4 / r = 4 * r⁻¹ := by ring
  calc C ^ 2 * (1 + |Real.log s| + |Real.log r|) ^ 2
      ≤ C ^ 2 * (3 * (1 + Real.log s ^ 2 + Real.log r ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ ≤ C ^ 2 * (3 * (1 + Real.log s ^ 2 + 4 * r⁻¹)) := by
        gcongr
        rw [← h4]; exact hlog
    _ = 3 * C ^ 2 * (1 + Real.log s ^ 2) + 12 * C ^ 2 * r⁻¹ := by ring

/-- The a.e. bound `(Δ regGreen s · η − K(·, η))² ≤ 1_{B(η, s)} (c₁ + c₂ |· − η|⁻¹)` on `𝔻`, from
the near-diagonal estimate `hC` (off `B̄(η, s)` the difference vanishes). -/
private theorem ae_sq_laplacian_regGreen_sub_le {C : ℝ}
    (hC : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ η ∈ disc, ∀ z ∈ disc, z ≠ η → ‖z - η‖ < s →
      |Δ (fun w ↦ regGreen s w η) z - discKernel z η| ≤
        C * (1 + |Real.log s| + |Real.log ‖z - η‖|))
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {η : ℂ} (hη : η ∈ disc) :
    ∀ᵐ z ∂(volume.restrict disc), (Δ (fun w ↦ regGreen s w η) z - discKernel z η) ^ 2 ≤
      (ball η s).indicator
        (fun z ↦ 3 * C ^ 2 * (1 + Real.log s ^ 2) + 12 * C ^ 2 * ‖z - η‖⁻¹) z := by
  have hsph : ∀ᵐ z ∂(volume : Measure ℂ), ‖z - η‖ ≠ s := by
    have : (volume : Measure ℂ) (sphere η s) = 0 := Measure.addHaar_sphere volume η s
    rw [measure_eq_zero_iff_ae_notMem] at this
    filter_upwards [this] with z hz
    simpa [mem_sphere_iff_norm] using hz
  have hne : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ η := by
    filter_upwards [(Set.countable_singleton η).ae_notMem (volume : Measure ℂ)] with z hz
    simpa using hz
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hsph,
    ae_restrict_of_ae hne] with z hz hz1 hz2
  rcases lt_or_gt_of_ne hz1 with hlt | hgt
  · -- inside the ball
    have hr : 0 < ‖z - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hz2)
    rw [indicator_of_mem (mem_ball_iff_norm.2 hlt)]
    exact sq_le_of_abs_le_log hr (by linarith) (hC s hs hs1 η hη z hz hz2 hlt)
  · -- outside the ball
    have h := OC.one_sub_conj_mul_ne_zero_of_mem hη hz
    rw [indicator_of_notMem (by rw [mem_ball_iff_norm]; exact not_lt.2 hgt.le),
      laplacian_regGreen_eq hs hgt h]
    simp

/-- The quantitative step of `tendsto_integral_mul_laplacian_regGreen`: for `0 < s ≤ 1`,
`s ≤ (1 − |η|)/2`, `|∫_𝔻 u Δ regGreen s · η − ∫_𝔻 u K(·, η)| ≤ ‖u‖₂ (E s)^{1/2}` with
`E s = 3C²π (s² + (s log s)²) + 24π C² s` (Cauchy–Schwarz and the a.e. bound above). -/
private theorem norm_integral_mul_laplacian_regGreen_sub_le {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) {η : ℂ} (hη : η ∈ disc) {C : ℝ}
    (hC : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ η ∈ disc, ∀ z ∈ disc, z ≠ η → ‖z - η‖ < s →
      |Δ (fun w ↦ regGreen s w η) z - discKernel z η| ≤
        C * (1 + |Real.log s| + |Real.log ‖z - η‖|))
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hsη : s ≤ (1 - ‖η‖) / 2) :
    ‖(∫ z in disc, u z * Δ (fun w ↦ regGreen s w η) z) - ∫ z in disc, u z * discKernel z η‖ ≤
      √(∫ z in disc, u z ^ 2) *
        √(3 * C ^ 2 * Real.pi * (s ^ 2 + (s * Real.log s) ^ 2) + 24 * Real.pi * C ^ 2 * s) := by
  set ν : Measure ℂ := volume.restrict disc with hν
  have hη1 : ‖η‖ < 1 := OC.norm_lt_one_of_mem_disc hη
  have hball : ball η s ⊆ disc := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le z η
    linarith
  have hK : MemLp (fun z ↦ discKernel z η) 2 ν := memLp_two_discKernel_left hη
  have hlapL2 := memLp_two_laplacian_regGreen hs hη1
  have hd : MemLp (fun z ↦ Δ (fun w ↦ regGreen s w η) z - discKernel z η) 2 ν :=
    hlapL2.sub hK
  have hi1 : Integrable (fun z ↦ u z * Δ (fun w ↦ regGreen s w η) z) ν :=
    hu.integrable_mul hlapL2
  have hi2 : Integrable (fun z ↦ u z * discKernel z η) ν := hu.integrable_mul hK
  have hdiff : (∫ z, u z * Δ (fun w ↦ regGreen s w η) z ∂ν) -
      ∫ z, u z * discKernel z η ∂ν =
      ∫ z, u z * (Δ (fun w ↦ regGreen s w η) z - discKernel z η) ∂ν := by
    rw [← integral_sub hi1 hi2]
    congr 1; ext z; ring
  rw [hdiff, Real.norm_eq_abs]
  refine (abs_integral_mul_le_sqrt_mul_sqrt hu hd).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  set c₁ : ℝ := 3 * C ^ 2 * (1 + Real.log s ^ 2) with hc₁
  set c₂ : ℝ := 12 * C ^ 2 with hc₂
  obtain ⟨hHi, hHint⟩ := integrableOn_ball_const_add_inv η hs c₁ c₂
  set H : ℂ → ℝ := (ball η s).indicator (fun z ↦ c₁ + c₂ * ‖z - η‖⁻¹) with hH
  have hν' : ν.restrict (ball η s) = volume.restrict (ball η s) := by
    rw [hν, Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hball]
  have hHi' : Integrable H ν := by
    rw [hH, integrable_indicator_iff measurableSet_ball, IntegrableOn, hν']
    exact hHi
  have hHint' : ∫ z, H z ∂ν =
      3 * C ^ 2 * Real.pi * (s ^ 2 + (s * Real.log s) ^ 2) + 24 * Real.pi * C ^ 2 * s := by
    rw [hH, integral_indicator measurableSet_ball, hν', hHint]
    simp only [hc₁, hc₂]
    ring
  rw [← hHint']
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ sq_nonneg _) hHi'
    (ae_sq_laplacian_regGreen_sub_le hC hs hs1 hη)

/-- For `u ∈ L²(𝔻)`: `∫_𝔻 u Δ_z regGreen s · η → ∫_𝔻 u K(·, η)` as `s → 0⁺`. -/
theorem tendsto_integral_mul_laplacian_regGreen {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) {η : ℂ} (hη : η ∈ disc) :
    Tendsto (fun s ↦ ∫ z in disc, u z * Δ (fun w ↦ regGreen s w η) z) (𝓝[>] 0)
      (𝓝 (∫ z in disc, u z * discKernel z η)) := by
  have hη1 : ‖η‖ < 1 := OC.norm_lt_one_of_mem_disc hη
  obtain ⟨C, -, hC⟩ := exists_abs_laplacian_regGreen_sub_le
  set E : ℝ → ℝ := fun s ↦
    3 * C ^ 2 * Real.pi * (s ^ 2 + (s * Real.log s) ^ 2) + 24 * Real.pi * C ^ 2 * s with hE
  have hEc : Continuous E := by
    have := Real.continuous_mul_log
    simp only [hE]
    fun_prop
  have hE0 : E 0 = 0 := by simp [hE]
  set s1 : ℝ := min 1 ((1 - ‖η‖) / 2)
  have hs1pos : 0 < s1 := lt_min one_pos (by linarith)
  have hlim : Tendsto (fun s ↦ √(∫ z in disc, u z ^ 2) * √(E s)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
      have := hEc.tendsto 0
      rw [hE0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa using h2.const_mul (√(∫ z in disc, u z ^ 2))
  refine tendsto_sub_nhds_zero_iff.1 ?_
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT hs1pos] with s hs
  exact norm_integral_mul_laplacian_regGreen_sub_le hu hη hC hs.1
    (hs.2.trans (min_le_left _ _)) (hs.2.trans (min_le_right _ _))

/-! ## §6 Lemma 4.3 -/

/-- **The pairing `𝕂*u = 𝔾μ`.** If `u ∈ L²(𝔻)` and `Δu = μ` weakly (`μ` locally finite on `𝔻`),
then for every `η ∈ 𝔻`: `G(η, ·) ∈ L¹(μ|𝔻)` and `∫_𝔻 K(z, η) u(z) dA(z) = ∫_𝔻 G(η, ζ) dμ(ζ)`. -/
theorem integral_discKernel_mul_eq_integral_green {μ : Measure ℂ}
    (hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → μ K < ∞) {u : ℂ → ℝ}
    (hu : MemLp u 2 (volume.restrict disc)) (hΔ : IsWeakLaplacian disc u μ) {η : ℂ}
    (hη : η ∈ disc) :
    Integrable (fun ζ ↦ biharmonicGreen η ζ) (μ.restrict disc) ∧
      ∫ z in disc, discKernel z η * u z = ∫ ζ in disc, biharmonicGreen η ζ ∂μ := by
  have hv : IntegrableOn u disc := hu.integrable one_le_two
  have hfin := lintegral_one_sub_normSq_sq_lt_top hv hμ hΔ
  have hIntSq : Integrable (fun ζ : ℂ ↦ (1 - ‖ζ‖ ^ 2) ^ 2) (μ.restrict disc) :=
    isFlat_one_sub_normSq_sq.integrable hfin
  have hη1 : ‖η‖ < 1 := OC.norm_lt_one_of_mem_disc hη
  have hmeas : Measurable fun ζ : ℂ ↦ biharmonicGreen ζ η := by
    unfold biharmonicGreen
    fun_prop
  -- integrability of `G(·, η)`
  have hGint : Integrable (fun ζ ↦ biharmonicGreen ζ η) (μ.restrict disc) := by
    refine (hIntSq.const_mul Real.pi⁻¹).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    have hζ1 : ‖ζ‖ < 1 := OC.norm_lt_one_of_mem_disc hζ
    rw [Real.norm_of_nonneg (biharmonicGreen_pos hζ hη).le]
    refine (biharmonicGreen_le hζ hη).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h0 : 0 ≤ 1 - ‖ζ‖ := by linarith
    have h1 : 1 - ‖ζ‖ ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    exact pow_le_pow_left₀ h0 h1 2
  have hGint' : Integrable (fun ζ ↦ biharmonicGreen η ζ) (μ.restrict disc) := by
    simpa only [biharmonicGreen_comm η] using hGint
  refine ⟨hGint', ?_⟩
  obtain ⟨C, -, hC⟩ := exists_abs_regGreen_sub_le
  set s1 : ℝ := min 1 ((1 - ‖η‖) / 2) with hs1
  have hs1pos : 0 < s1 := lt_min one_pos (by linarith)
  have hs1' : s1 ≤ 1 := min_le_left _ _
  have hs1η : s1 ≤ (1 - ‖η‖) / 2 := min_le_right _ _
  have hclosed : closedBall η s1 ⊆ disc := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le z η
    linarith
  have hμball : μ (ball η s1) < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt (hμ _ (isCompact_closedBall η s1) hclosed)
  have hGreen : ∀ s : ℝ, 0 < s → s ≤ s1 →
      Integrable (fun ζ ↦ regGreen s ζ η) (μ.restrict disc) ∧
        ∫ ζ in disc, regGreen s ζ η ∂μ = ∫ ζ in disc, u ζ * Δ (fun w ↦ regGreen s w η) ζ :=
    fun s hs hss ↦ integral_eq_integral_mul_laplacian_of_isFlat hv hμ hΔ
      (isFlat_regGreen hs hη (hss.trans hs1η))
  -- the left side converges to `∫ G`
  have hA : Tendsto (fun s : ℝ ↦ ∫ ζ in disc, regGreen s ζ η ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ζ in disc, biharmonicGreen ζ η ∂μ)) := by
    have hbint : Integrable (fun ζ ↦ biharmonicGreen ζ η +
        (ball η s1).indicator (fun _ ↦ C) ζ) (μ.restrict disc) := by
      refine hGint.add ?_
      rw [integrable_indicator_iff measurableSet_ball]
      refine integrableOn_const ?_
      rw [Measure.restrict_apply measurableSet_ball]
      exact ((measure_mono inter_subset_left).trans_lt hμball).ne
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbint ?_
    · filter_upwards [Ioc_mem_nhdsGT hs1pos] with s hs
      exact (hGreen s hs.1 hs.2).1.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT hs1pos] with s hs
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hGpos := biharmonicGreen_pos hζ hη
      by_cases hb : ζ ∈ ball η s1
      · rw [indicator_of_mem hb, Real.norm_eq_abs]
        have h1 := hC s hs.1 (hs.2.trans hs1') ζ hζ η hη
        have h2 := abs_sub_abs_le_abs_sub (regGreen s ζ η) (biharmonicGreen ζ η)
        rw [abs_of_pos hGpos] at h2
        linarith
      · rw [indicator_of_notMem hb, Real.norm_eq_abs]
        have hsz : s ≤ ‖ζ - η‖ := by
          rw [mem_ball_iff_norm, not_lt] at hb
          exact hs.2.trans hb
        rw [regGreen_eq_of_le hs.1 hsz (OC.one_sub_conj_mul_ne_zero_of_mem hη hζ),
          abs_of_pos hGpos, add_zero]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      by_cases hzη : ζ = η
      · subst hzη
        simp only [regGreen_self]
        exact tendsto_const_nhds
      · have hr : 0 < ‖ζ - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hzη)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hr] with s hs
        exact (regGreen_eq_of_le hs.1 hs.2.le
          (OC.one_sub_conj_mul_ne_zero_of_mem hη hζ)).symm
  -- the right side converges to `∫ u K`
  have hB := tendsto_integral_mul_laplacian_regGreen hu hη
  have hA' : Tendsto (fun s : ℝ ↦ ∫ ζ in disc, regGreen s ζ η ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z in disc, u z * discKernel z η)) := by
    refine hB.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hs1pos] with s hs
    exact (hGreen s hs.1 hs.2).2.symm
  have := tendsto_nhds_unique hA' hA
  calc ∫ z in disc, discKernel z η * u z = ∫ z in disc, u z * discKernel z η := by
        congr 1; ext z; ring
    _ = _ := this
    _ = ∫ ζ in disc, biharmonicGreen η ζ ∂μ := by
        congr 1; ext ζ; exact biharmonicGreen_comm ζ η

end Disc

/-- **Lemma 4.3** (p. 584). For `ζ, η ∈ 𝔻`,
`H(ζ, η) = ∫_𝔻 K(z, ζ) K(z, η) dA(z)
  = (16π)⁻¹ {|ζ − η|² log |(ζ − η)/(1 − ζ̄ η)|² + (1 − |ζ|²)(1 − |η|²)}`,
the Green function of the bilaplacian (with `K` normalized by `1/4π`). -/
theorem lemma4_3 {ζ η : ℂ} (hζ : ζ ∈ disc) (hη : η ∈ disc) :
    ∫ z in disc, discKernel z ζ * discKernel z η =
      (16 * Real.pi)⁻¹ *
        (‖ζ - η‖ ^ 2 * Real.log (‖ζ - η‖ ^ 2 / ‖1 - conj ζ * η‖ ^ 2) +
          (1 - ‖ζ‖ ^ 2) * (1 - ‖η‖ ^ 2)) := by
  have hμ : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → (Measure.dirac ζ) K < ∞ :=
    fun K _ _ ↦ measure_lt_top _ K
  have h := (Disc.integral_discKernel_mul_eq_integral_green hμ (Disc.memLp_two_discKernel_left hζ)
    (Disc.isWeakLaplacian_discKernel hζ) hη).2
  classical
  rw [setIntegral_dirac] at h
  simp only [hζ, ↓reduceIte] at h
  have e : ∫ z in disc, discKernel z ζ * discKernel z η =
      ∫ z in disc, discKernel z η * discKernel z ζ := by
    congr 1; ext z; ring
  rw [e, h]
  unfold Disc.biharmonicGreen
  rw [norm_sub_rev η ζ]
  ring

namespace Disc

/-- **`Δ²_z G(·, η) = δ_η`** on `𝔻` ("`H` is the Green function for the bilaplacian"). -/
theorem integral_biharmonicGreen_mul_bilaplacian {η : ℂ} (hη : η ∈ disc) {Φ : ℂ → ℝ}
    (hΦ : IsTestFunction disc Φ) :
    ∫ z, biharmonicGreen z η * Δ (Δ Φ) z = Φ η := by
  have hχ : IsTestFunction disc (Δ Φ) := hΦ.laplacian
  have hχ' : IsTestFunction disc (Δ (Δ Φ)) := hχ.laplacian
  have hη1 : ‖η‖ < 1 := OC.norm_lt_one_of_mem_disc hη
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.1.of_le (by simp)
  have hχ2 : ContDiff ℝ 2 (Δ Φ) := hχ.1.of_le (by simp)
  obtain ⟨C, hC0, hC⟩ := exists_abs_regGreen_sub_le
  set s1 : ℝ := min 1 ((1 - ‖η‖) / 2) with hs1
  have hs1pos : 0 < s1 := lt_min one_pos (by linarith)
  have hs1' : s1 ≤ 1 := min_le_left _ _
  have hs1η : s1 ≤ (1 - ‖η‖) / 2 := min_le_right _ _
  have hΩ : IsOpen {z : ℂ | 1 - conj η * z ≠ 0} :=
    isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - conj η * z ≠ 0 := by
    intro z hz
    refine OC.one_sub_conj_mul_ne_zero ?_
    nlinarith [norm_nonneg z, norm_nonneg η]
  have hdisc_sub : disc ⊆ {z : ℂ | 1 - conj η * z ≠ 0} := fun z hz ↦
    hmem z (OC.norm_lt_one_of_mem_disc hz).le
  -- bounds on the test functions
  obtain ⟨B, hB⟩ := hχ'.2.1.exists_bound_of_continuous hχ'.1.continuous
  obtain ⟨B', hB'⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  have hzero : ∀ {f : ℂ → ℝ}, IsTestFunction disc f → ∀ z, z ∉ disc → f z = 0 := fun hf z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hf.2.2 h)
  -- the identity for fixed `s`
  have hid : ∀ s : ℝ, 0 < s → ∫ z, regGreen s z η * Δ (Δ Φ) z =
      ∫ z in disc, Δ Φ z * Δ (fun w ↦ regGreen s w η) z := by
    intro s hs
    rw [OC.integral_mul_laplacian_of_contDiffOn hΩ
      ((contDiffOn_regGreen hs η).of_le (by simp)) hχ2 hχ.2.1 (hχ.2.2.trans hdisc_sub)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1; ext z; ring
    · intro z hz
      rw [hzero hχ z hz, zero_mul]
  -- left side: dominated convergence
  have hA : Tendsto (fun s : ℝ ↦ ∫ z, regGreen s z η * Δ (Δ Φ) z) (𝓝[>] 0)
      (𝓝 (∫ z, biharmonicGreen z η * Δ (Δ Φ) z)) := by
    have hbint : Integrable (disc.indicator fun _ : ℂ ↦ (Real.pi⁻¹ + C) * B) := by
      rw [integrable_indicator_iff measurableSet_ball]
      exact integrableOn_const measure_ball_lt_top.ne
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbint ?_
    · filter_upwards [Ioc_mem_nhdsGT hs1pos] with s hs
      have hsF : Measurable (OC.sFun (s ^ 2 / 4) (s ^ 2)) :=
        (OC.contDiff_sFun (by have := hs.1; positivity)
          (by nlinarith [sq_pos_of_pos hs.1])).continuous.measurable
      have : Measurable fun z : ℂ ↦ regGreen s z η := by
        unfold regGreen
        fun_prop
      exact (this.mul hχ'.1.continuous.measurable).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT hs1pos] with s hs
      refine Filter.Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ disc
      · rw [indicator_of_mem hz, norm_mul]
        have h1 := hC s hs.1 (hs.2.trans hs1') z hz η hη
        have hGpos := biharmonicGreen_pos hz hη
        have hG1 : biharmonicGreen z η ≤ Real.pi⁻¹ := by
          refine (biharmonicGreen_le hz hη).trans ?_
          have hz1 : ‖z‖ < 1 := OC.norm_lt_one_of_mem_disc hz
          have : (1 - ‖z‖) ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
          nlinarith [Real.pi_pos, inv_pos.2 Real.pi_pos]
        have h2 := abs_sub_abs_le_abs_sub (regGreen s z η) (biharmonicGreen z η)
        rw [abs_of_pos hGpos] at h2
        rw [Real.norm_eq_abs]
        refine mul_le_mul (by linarith) (hB z) (norm_nonneg _) (add_nonneg (by positivity) hC0)
      · rw [indicator_of_notMem hz, hzero hχ' z hz]
        simp
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ disc
      · refine Tendsto.mul ?_ tendsto_const_nhds
        by_cases hzη : z = η
        · subst hzη
          simp only [regGreen_self]
          exact tendsto_const_nhds
        · have hr : 0 < ‖z - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hzη)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hr] with s hs
          exact (regGreen_eq_of_le hs.1 hs.2.le
            (OC.one_sub_conj_mul_ne_zero_of_mem hη hz)).symm
      · simp [hzero hχ' z hz]
  -- right side
  have hL2 : MemLp (Δ Φ) 2 (volume.restrict disc) :=
    MemLp.of_bound hχ.1.continuous.aestronglyMeasurable B'
      (Filter.Eventually.of_forall fun z ↦ hB' z)
  have hB2 := tendsto_integral_mul_laplacian_regGreen hL2 hη
  have hA' : Tendsto (fun s : ℝ ↦ ∫ z, regGreen s z η * Δ (Δ Φ) z) (𝓝[>] 0)
      (𝓝 (∫ z in disc, Δ Φ z * discKernel z η)) := by
    refine hB2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hid s hs).symm
  have hlim := tendsto_nhds_unique hA hA'
  rw [hlim, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← integral_discKernel_mul_laplacian hη hΦ2 hΦ.2.1 hΦ.2.2]
    congr 1; ext z; ring
  · intro z hz
    rw [hzero hχ z hz, zero_mul]

end Disc

end BrOC
