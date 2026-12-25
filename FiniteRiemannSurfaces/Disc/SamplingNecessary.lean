/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SamplingAux

/-!
# Sampling in the disc: the necessary condition (blueprint M13, part E6)

The average over the circle of hyperbolic radius `1/2` turns a bound of the Green potential of
`μ - Σ δ_λ` into a bound of the mass by the sum over `Λ`, also at a centre close to `Λ`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex InnerProductSpace
open scoped Manifold ENNReal NNReal ComplexConjugate
open AnalysisToolkit

namespace FRS.Disc

/-- `log ‖w‖` is integrable with respect to `μ` on the discs `‖w‖ < t < 1`. -/
private theorem integrable_log_norm_restrict {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsDW c C φ μ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun w : ℂ ↦ Real.log ‖w‖) (μ.restrict (ball 0 t)) := by
  obtain ⟨M, hM⟩ := restrict_le_volume h.upper ht
  have := integrable_log_norm_sub hM (ae_restrict_mem measurableSet_ball) 0
  simpa using this

/-- `log (1 / tanh (1/4)) ≤ 2`. -/
private theorem neg_log_tR_half_le : -Real.log (tR (1 / 2)) ≤ 2 := by
  have h1 : Real.exp (-2) ≤ tR (1 / 2) := by
    have h2 : Real.exp (-2) ≤ 1 / 5 := by
      have h3 : (5 : ℝ) ≤ Real.exp 2 := by
        have := Real.quadratic_le_exp_of_nonneg (x := 2) zero_le_two
        linarith
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h3
    have h4 : (1 : ℝ) / 5 ≤ tR (1 / 2) := by
      have h5 : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ)
        linarith
      have h6 : Real.exp (1 / 4) * Real.exp (1 / 4) = Real.exp (1 / 2) := by
        rw [← Real.exp_add]
        norm_num
      have h7 := Real.exp_pos (1 / 4 : ℝ)
      have e : (1 : ℝ) / 2 / 2 = 1 / 4 := by norm_num
      rw [tR, e, Real.tanh_eq, Real.exp_neg, le_div_iff₀ (by positivity)]
      have h8 : Real.exp (1 / 4) * (Real.exp (1 / 4))⁻¹ = 1 := mul_inv_cancel₀ h7.ne'
      have h9 := inv_pos.2 h7
      nlinarith
    exact h2.trans h4
  have := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at this
  linarith

/-- The kernel of `discMass` at the origin is at most `log (t / max s ‖w‖)` on `‖w‖ < t` and
vanishes outside, where `t` and `s` are the radii of the hyperbolic radii `R` and `1/2`. -/
private theorem ofReal_kap_zero_le {R : ℝ} (hR : 1 ≤ R) {w : ℂ} (hw : w ∈ 𝔻) :
    ENNReal.ofReal (kap R 0 w) ≤ (ball (0 : ℂ) (tR R)).indicator
      (fun w ↦ ENNReal.ofReal (Real.log (tR R / max (tR (1 / 2)) ‖w‖))) w := by
  have hR0 : 0 < R := by linarith
  set t : ℝ := tR R with ht
  set s : ℝ := tR (1 / 2) with hs
  have htI := tR_mem_Ioo hR0
  have hsI := tR_mem_Ioo (R := 1 / 2) (by norm_num)
  rw [← ht] at htI
  rw [← hs] at hsI
  have hst : s < t := tR_lt_tR (by norm_num) (by linarith)
  by_cases hwt : w ∈ ball (0 : ℂ) t
  swap
  · have h1 : gR R (dd 0 w) = 0 := by
      rw [gR_dd_zero_of_norm_lt R (mem_ball_zero_iff.1 hw), ← ht]
      exact max_eq_left (sub_nonpos.2 (Real.log_le_log htI.1
        (not_lt.1 fun h ↦ hwt (mem_ball_zero_iff.2 h))))
    rw [kap, h1, ite_self, ENNReal.ofReal_zero]
    exact zero_le
  rw [indicator_of_mem hwt]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp0 : 0 ≤ Real.log (t / max s ‖w‖) :=
    Real.log_nonneg ((one_le_div (lt_max_of_lt_left hsI.1)).2
      (max_le hst.le (mem_ball_zero_iff.1 hwt).le))
  rw [kap]
  split_ifs with hd
  swap
  · exact hp0
  have hsw : s < ‖w‖ := by
    refine lt_of_not_ge fun hle ↦ ?_
    have h1 : Real.artanh ‖w‖ ≤ Real.artanh s :=
      Real.artanh_le_artanh (by linarith [norm_nonneg w]) hsI.2 hle
    rw [hs, tR, Real.artanh_tanh] at h1
    rw [dd_zero_left] at hd
    linarith
  rw [gR_dd_zero_of_norm_lt R (mem_ball_zero_iff.1 hw), ← ht]
  refine max_le hp0 (le_of_eq ?_)
  rw [max_eq_right hsw.le, Real.log_div htI.1.ne' (hsI.1.trans hsw).ne']

/-- The mass of the kernel at the origin is at most the difference between the Green potential of
`μ` at `0` and its average over the circle of hyperbolic radius `1/2`. -/
private theorem discMass_le_ofReal_potential {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsDW c C φ μ) {R : ℝ} (hR : 1 ≤ R) :
    discMass R μ 0 ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ *
      ((∫ w in ball (0 : ℂ) (tR R), Gt (tR R) 0 w ∂μ) -
        ∫ w in ball (0 : ℂ) (tR (1 / 2)), Real.log (tR (1 / 2) / ‖w‖) ∂μ)) := by
  have hR0 : 0 < R := by linarith
  set t : ℝ := tR R with ht
  set s : ℝ := tR (1 / 2) with hs
  have htI := tR_mem_Ioo hR0
  have hsI := tR_mem_Ioo (R := 1 / 2) (by norm_num)
  rw [← ht] at htI
  rw [← hs] at hsI
  have hst : s < t := tR_lt_tR (by norm_num) (by linarith)
  have htball : closedBall (0 : ℂ) t ⊆ 𝔻 := closedBall_subset_ball htI.2
  set ν := μ.restrict (ball (0 : ℂ) t)
  have hfinν : IsFiniteMeasure ν := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top (h.weight.measure_lt_top _ htball (isCompact_closedBall _ _)).ne
      (measure_mono ball_subset_closedBall))
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set I₀ := ∫ w in ball (0 : ℂ) t, Gt t 0 w ∂μ
  set I₁ := ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ with hI₁
  have hae : ∀ᵐ w ∂μ.restrict (ball (0 : ℂ) t), w ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have h1 : areaDisc {(0 : ℂ)} = 0 := by
      have h3 : hyperbolicArea {(0 : ℂ)} = 0 :=
        (withDensity_absolutelyContinuous _ _).trans
          Measure.absolutelyContinuous_restrict (measure_singleton 0)
      rw [areaDisc, _root_.smul_apply, h3, smul_zero]
    have h2 : μ {(0 : ℂ)} = 0 := nonpos_iff_eq_zero.1 ((h.upper _).trans_eq (by
      rw [_root_.smul_apply, h1, smul_zero]))
    exact measure_eq_zero_iff_ae_notMem.1 h2
  set p : ℂ → ℝ := fun w ↦ Real.log (t / max s ‖w‖)
  have hp0 : ∀ w ∈ ball (0 : ℂ) t, 0 ≤ p w := fun w hw ↦ by
    have h1 : 0 < max s ‖w‖ := lt_max_of_lt_left hsI.1
    exact Real.log_nonneg ((one_le_div h1).2 (max_le hst.le (mem_ball_zero_iff.1 hw).le))
  have hpm : Measurable p :=
    Real.measurable_log.comp (measurable_const.div (measurable_const.max measurable_norm))
  have hpi : Integrable p ν := by
    refine Integrable.of_bound hpm.aestronglyMeasurable (Real.log (t / s)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_of_nonneg (hp0 w hw)]
    have h1 : 0 < max s ‖w‖ := lt_max_of_lt_left hsI.1
    exact Real.log_le_log (div_pos htI.1 h1)
      (div_le_div_of_nonneg_left htI.1.le hsI.1 (le_max_left _ _))
  set q : ℂ → ℝ := (ball (0 : ℂ) s).indicator fun w ↦ Real.log (s / ‖w‖) with hq
  have hI : I₁ = ∫ w, q w ∂ν := by
    rw [hq, integral_indicator measurableSet_ball, hI₁,
      Measure.restrict_restrict_of_subset (ball_subset_ball hst.le)]
  have hG0 : ∀ᵐ w ∂ν, Gt t 0 w = p w + q w := by
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with w hw0 _
    have hn := norm_pos_iff.2 hw0
    have hG : Gt t 0 w = Real.log (t / ‖w‖) := by
      rw [Gt, mul_zero, sub_zero, zero_sub, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg htI.1.le]
      congr 1
      have := htI.1.ne'
      field_simp
    rw [hG, hq]
    by_cases hws : w ∈ ball (0 : ℂ) s
    · have hws' := (mem_ball_zero_iff.1 hws).le
      rw [indicator_of_mem hws]
      change _ = Real.log (t / max s ‖w‖) + _
      rw [max_eq_left hws', Real.log_div htI.1.ne' hn.ne', Real.log_div htI.1.ne' hsI.1.ne',
        Real.log_div hsI.1.ne' hn.ne']
      ring
    · rw [indicator_of_notMem hws, add_zero]
      change _ = Real.log (t / max s ‖w‖)
      rw [max_eq_right (not_lt.1 fun h ↦ hws (mem_ball_zero_iff.2 h))]
  -- the value of the potential at `0` is finite
  have hGi0 : Integrable (fun w ↦ Gt t 0 w) ν := by
    obtain ⟨M, hMν⟩ : ∃ M : ℝ, ∀ᵐ w ∂ν, ‖q w‖ ≤ ‖Real.log ‖w‖‖ + M := by
      refine ⟨‖Real.log s‖, ?_⟩
      filter_upwards [hae] with w hw0
      rw [hq]
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.log_div hsI.1.ne' (norm_ne_zero_iff.2 hw0), add_comm]
      exact norm_sub_le _ _
    have hlog : Integrable (fun w : ℂ ↦ Real.log ‖w‖) ν := integrable_log_norm_restrict h htI
    have hqm : Measurable q := by
      rw [hq]
      exact (Real.measurable_log.comp (measurable_const.div measurable_norm)).indicator
        measurableSet_ball
    have hqi : Integrable q ν :=
      (hlog.norm.add (integrable_const M)).mono' hqm.aestronglyMeasurable hMν
    exact (hpi.add hqi).congr (hG0.mono fun w hw ↦ hw.symm)
  have hqi : Integrable q ν := (hGi0.sub hpi).congr (hG0.mono fun w hw ↦ by
    rw [Pi.sub_apply, hw, add_sub_cancel_left])
  have hdiff : I₀ - I₁ = ∫ w, p w ∂ν := by
    have h1 : I₀ = ∫ w, p w ∂ν + ∫ w, q w ∂ν := by
      rw [← integral_add hpi hqi]
      exact integral_congr_ae hG0
    rw [hI, h1, add_sub_cancel_right]
  rw [hdiff, ENNReal.ofReal_mul (inv_nonneg.2 hπ.le), ENNReal.ofReal_inv_of_pos hπ, mul_comm,
    ← div_eq_mul_inv, discMass]
  refine ENNReal.div_le_div_right ?_ _
  rw [ofReal_integral_eq_lintegral_ofReal hpi
    ((ae_restrict_mem measurableSet_ball).mono hp0), ← lintegral_indicator measurableSet_ball,
    ← lintegral_indicator measurableSet_ball]
  exact lintegral_mono fun w ↦ indicator_apply_le fun hw ↦ ofReal_kap_zero_le hR hw

/-- The logarithmic sum over finitely many points of `Λ` is at most the sum of the kernel plus
twice the number of points close to the origin. -/
private theorem ofReal_sum_log_le {Λ : Set ℂ} (hΛ : LocFin Λ) {R : ℝ} (hR0 : 0 < R)
    (Z : Finset ℂ) (hmemZ : ∀ l ∈ Z, l ∈ Λ ∧ l ∈ ball (0 : ℂ) (tR R))
    (hst : tR (1 / 2) < tR R) :
    ENNReal.ofReal (∑ l ∈ Z, Real.log (tR R / max (tR (1 / 2)) ‖l‖)) ≤
      discSum R Λ 0 + ENNReal.ofReal (2 * (Λ ∩ {w | dd 0 w ≤ 1 / 2}).ncard) := by
  classical
  set t : ℝ := tR R with ht
  set s : ℝ := tR (1 / 2) with hs
  have htI := tR_mem_Ioo hR0
  have hsI := tR_mem_Ioo (R := 1 / 2) (by norm_num)
  rw [← ht] at htI
  rw [← hs] at hsI
  have hZt : ∀ l ∈ Z, ‖l‖ < t := fun l hl ↦ mem_ball_zero_iff.1 (hmemZ l hl).2
  have hZ𝔻 : ∀ l ∈ Z, l ∈ 𝔻 := fun l hl ↦ hΛ.1 (hmemZ l hl).1
  set near := Z.filter fun l ↦ ‖l‖ ≤ s with hnear
  set far := Z.filter fun l ↦ ¬‖l‖ ≤ s with hfar
  have hnearfin : (Λ ∩ {w | dd 0 w ≤ 1 / 2}).Finite := by
    refine (hΛ.2 _ (closedBall_subset_ball hsI.2) (isCompact_closedBall _ _)).subset ?_
    rintro w ⟨hw, hd⟩
    refine ⟨hw, mem_closedBall_zero_iff.2 (not_lt.1 fun hlt ↦ ?_)⟩
    have h1 := Real.artanh_le_artanh_iff (x := ‖w‖) (y := s)
      ⟨by linarith [norm_nonneg w], mem_ball_zero_iff.1 (hΛ.1 hw)⟩
      ⟨by linarith [hsI.1], hsI.2⟩
    rw [hs, tR, Real.artanh_tanh, ← tR, ← hs] at h1
    change dd 0 w ≤ 1 / 2 at hd
    rw [dd_zero_left] at hd
    exact (not_le.2 hlt) (h1.1 (by linarith))
  have hcard : near.card ≤ (Λ ∩ {w | dd 0 w ≤ 1 / 2}).ncard := by
    rw [ncard_eq_toFinset_card _ hnearfin]
    refine Finset.card_le_card fun l hl ↦ ?_
    obtain ⟨hlZ, hls⟩ := Finset.mem_filter.1 hl
    refine hnearfin.mem_toFinset.2 ⟨(hmemZ l hlZ).1, ?_⟩
    have h1 : Real.artanh ‖l‖ ≤ Real.artanh s :=
      Real.artanh_le_artanh (by linarith [norm_nonneg l]) hsI.2 hls
    rw [hs, tR, Real.artanh_tanh] at h1
    change dd 0 l ≤ 1 / 2
    rw [dd_zero_left]
    linarith
  have h1 : ∑ l ∈ near, Real.log (t / max s ‖l‖) ≤ 2 * (Λ ∩ {w | dd 0 w ≤ 1 / 2}).ncard := by
    have h2 : ∀ l ∈ near, Real.log (t / max s ‖l‖) ≤ 2 := fun l hl ↦ by
      rw [max_eq_left (Finset.mem_filter.1 hl).2, Real.log_div htI.1.ne' hsI.1.ne']
      have h3 := neg_log_tR_half_le
      rw [← hs] at h3
      linarith [Real.log_nonpos htI.1.le htI.2.le]
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) zero_le_two
  have h4 : ENNReal.ofReal (∑ l ∈ far, Real.log (t / max s ‖l‖)) ≤ discSum R Λ 0 := by
    have hfarΛ : ∀ l ∈ far, l ∈ Λ := fun l hl ↦ (hmemZ l (Finset.mem_filter.1 hl).1).1
    rw [ENNReal.ofReal_sum_of_nonneg fun l hl ↦ Real.log_nonneg
      ((one_le_div (lt_max_of_lt_left hsI.1)).2
        (max_le hst.le (hZt l (Finset.mem_filter.1 hl).1).le))]
    refine le_trans ?_ (_root_.sum_le_tsum (far.subtype (· ∈ Λ)))
    rw [Finset.sum_subtype_eq_sum_filter (s := far) (p := (· ∈ Λ))
      (f := fun l ↦ ENNReal.ofReal (kap R 0 l)), Finset.filter_true_of_mem hfarΛ]
    refine Finset.sum_le_sum fun l hl ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hlZ, hls⟩ := Finset.mem_filter.1 hl
    rw [not_le] at hls
    have hd : 1 / 2 < dd 0 l := by
      have h5 := Real.artanh_le_artanh_iff (x := ‖l‖) (y := s)
        ⟨by linarith [norm_nonneg l], mem_ball_zero_iff.1 (hZ𝔻 l hlZ)⟩
        ⟨by linarith [hsI.1], hsI.2⟩
      rw [hs, tR, Real.artanh_tanh, ← tR, ← hs] at h5
      rw [dd_zero_left]
      refine lt_of_not_ge fun hle ↦ ?_
      exact (not_le.2 hls) (h5.1 (by linarith))
    rw [kap, ite_eq_left hd, gR_dd_zero_of_norm_lt R (mem_ball_zero_iff.1 (hZ𝔻 l hlZ)), ← ht,
      max_eq_right hls.le,
      Real.log_div htI.1.ne' (hsI.1.trans hls).ne']
    exact le_max_right _ _
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun l ↦ ‖l‖ ≤ s), ← hnear, ← hfar, add_comm]
  exact ENNReal.ofReal_add_le.trans (add_le_add h4 (ENNReal.ofReal_le_ofReal h1))

/-- E6 at the origin: if the Green potential of `μ` on the disc of hyperbolic radius `R` exceeds
the one of the points of `Λ` by at most `m₀`, then the mass is at most the sum over `Λ`. -/
theorem discMass_le_of_green_bound {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ)
    {Λ : Set ℂ} (hΛ : LocFin Λ) {R : ℝ} (hR : 1 ≤ R) {m₀ : ℝ} (hm : 0 ≤ m₀)
    (hM : ∀ ζ ∈ ball (0 : ℂ) (tR R) \ Λ,
      (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) (tR R), Gt (tR R) ζ w ∂μ -
        ∑' l : ↥(Λ ∩ ball (0 : ℂ) (tR R)), Gt (tR R) ζ l ≤ m₀) :
    discMass R μ 0 ≤ discSum R Λ 0 +
      ENNReal.ofReal (m₀ + 2 * (Λ ∩ {w | dd 0 w ≤ 1 / 2}).ncard) := by
  classical
  have hR0 : 0 < R := by linarith
  set t : ℝ := tR R with ht
  set s : ℝ := tR (1 / 2) with hs
  have htI := tR_mem_Ioo hR0
  have hsI := tR_mem_Ioo (R := 1 / 2) (by norm_num)
  rw [← ht] at htI
  rw [← hs] at hsI
  have hst : s < t := tR_lt_tR (by norm_num) (by linarith)
  have htball : closedBall (0 : ℂ) t ⊆ 𝔻 := closedBall_subset_ball htI.2
  -- the points
  have hfin : (Λ ∩ ball (0 : ℂ) t).Finite :=
    (hΛ.2 _ htball (isCompact_closedBall _ _)).subset
      (inter_subset_inter_right _ ball_subset_closedBall)
  set Z := hfin.toFinset
  have hZco : (Z : Set ℂ) = Λ ∩ ball (0 : ℂ) t := hfin.coe_toFinset
  have hmemZ : ∀ l, l ∈ Z ↔ l ∈ Λ ∧ l ∈ ball (0 : ℂ) t := fun l ↦ by
    rw [← Finset.mem_coe, hZco, mem_inter_iff]
  have hZt : ∀ l ∈ Z, ‖l‖ < t := fun l hl ↦ mem_ball_zero_iff.1 ((hmemZ l).1 hl).2
  obtain ⟨H, hH, hHre⟩ := greenRep h.weight h.upper htI
  have hsum : ∀ ζ, ∑' l : ↥(Λ ∩ ball (0 : ℂ) t), Gt t ζ l = ∑ l ∈ Z, Gt t ζ l := fun ζ ↦ by
    rw [← hZco]
    exact Finset.tsum_subtype' Z fun l ↦ Gt t ζ l
  have hsph : sphere (0 : ℂ) |s| ⊆ ball 0 t := by
    rw [abs_of_pos hsI.1]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball hst)
  -- the three averages
  have hharm : ∀ z ∈ closedBall (0 : ℂ) |s|, HarmonicAt (fun z ↦ (H z).re) z := by
    intro z hz
    rw [abs_of_pos hsI.1] at hz
    exact (hH.analyticAt (isOpen_ball.mem_nhds (closedBall_subset_ball hst hz))).harmonicAt_re
  have hHi : CircleIntegrable (fun z ↦ (H z).re) 0 s :=
    ContinuousOn.circleIntegrable' fun z hz ↦
      (hharm z (sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  have hφi : CircleIntegrable φ 0 s := ContinuousOn.circleIntegrable'
    (h.weight.continuousOn.mono (hsph.trans (ball_subset_closedBall.trans htball)))
  have hGi : CircleIntegrable (∑ l ∈ Z, fun z ↦ Gt t z l) 0 s :=
    CircleIntegrable.sum Z fun l hl ↦ (circleAverage_Gt hsI.1 hst (hZt l hl)).1
  have hGav : Real.circleAverage (∑ l ∈ Z, fun z ↦ Gt t z l) 0 s =
      ∑ l ∈ Z, Real.log (t / max s ‖l‖) := by
    have e : (∑ l ∈ Z, fun z ↦ Gt t z l) = fun z ↦ ∑ l ∈ Z, Gt t z l := by
      funext z
      rw [Finset.sum_apply]
    rw [e, Real.circleAverage_fun_sum fun l hl ↦ (circleAverage_Gt hsI.1 hst (hZt l hl)).1]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [(circleAverage_Gt hsI.1 hst (hZt l hl)).2,
      Real.log_div htI.1.ne' (lt_max_of_lt_left hsI.1).ne']
  have hav : Real.circleAverage (fun z ↦ (H z).re) 0 s - Real.circleAverage φ 0 s -
      ∑ l ∈ Z, Real.log (t / max s ‖l‖) ≤ m₀ := by
    have hFi := (hHi.sub hφi).sub hGi
    have h1 := circleAverage_mono_of_countable hsI.1.ne' hFi (circleIntegrable_const m₀ 0 s)
      Z.countable_toSet fun x hx hxZ ↦ by
        have hxt := hsph hx
        have hxΛ : x ∉ Λ := fun hxΛ ↦ hxZ ((hmemZ x).2 ⟨hxΛ, hxt⟩)
        have h2 := hM x ⟨hxt, hxΛ⟩
        rw [hsum] at h2
        rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, hHre x hxt]
        linarith
    rwa [Real.circleAverage_sub (hHi.sub hφi) hGi, Real.circleAverage_sub hHi hφi, hGav,
      Real.circleAverage_const] at h1
  -- the potential of `μ`
  have hHs := InnerProductSpace.HarmonicOnNhd.circleAverage_eq hharm
  have hW := jensen_weight h.weight h.upper hsI
  have h00 := hHre 0 (mem_ball_self htI.1)
  set I₀ := ∫ w in ball (0 : ℂ) t, Gt t 0 w ∂μ
  set I₁ := ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ with hI₁
  have hkey : (2 * Real.pi)⁻¹ * (I₀ - I₁) ≤ m₀ + ∑ l ∈ Z, Real.log (t / max s ‖l‖) := by
    rw [mul_sub]
    linarith
  -- the mass
  have hmass := discMass_le_ofReal_potential h hR
  rw [← ht, ← hs, ← hI₁] at hmass
  have hpts := ofReal_sum_log_le hΛ hR0 Z (fun l hl ↦ (hmemZ l).1 hl) (tR_lt_tR (by norm_num)
    (by linarith))
  rw [← ht, ← hs] at hpts
  calc discMass R μ 0 ≤ ENNReal.ofReal (m₀ + ∑ l ∈ Z, Real.log (t / max s ‖l‖)) :=
        hmass.trans (ENNReal.ofReal_le_ofReal hkey)
    _ ≤ ENNReal.ofReal m₀ + (discSum R Λ 0 +
          ENNReal.ofReal (2 * (Λ ∩ {w | dd 0 w ≤ 1 / 2}).ncard)) :=
      ENNReal.ofReal_add_le.trans (add_le_add le_rfl hpts)
    _ = _ := by
      rw [ENNReal.ofReal_add hm (by positivity), add_left_comm]

end FRS.Disc
