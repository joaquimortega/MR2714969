/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Dbar.Hormander
import BerndtssonOrtegaCerda.Uniform.Canonical
import BerndtssonOrtegaCerda.Plane.SamplingAux

/-!
# M21 (auxiliary) — tools for the proof of Theorem F

See `blueprint/M21_TheoremF.md`.

* Bounds for weights with logarithmic poles `logPoleWeight ψ₀ S`.
* The twist `η = -2 log(1 + b|z - z₀|²)`: smoothness, Laplacian, `∂̄η`, `∫ e^η`.
* The product rule for weak solutions, and the minimality (Pythagoras) inequality.

Deviation from the blueprint: the twist is `-2 log(1 + b|z-z₀|²)` (instead of
`-ε√(1+|z-z₀|²)`), so that `e^η = (1 + b|z-z₀|²)^{-2}` is integrable by an elementary
computation; and the extension of Hörmander's solution across `S` is done for the difference
`V - v` of two solutions (right-hand side `0`), so that `IsWeakDbarSol.of_diff_finset` applies
and no new removability lemma is needed.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Weights with logarithmic poles -/

section LogPole

/-- `logPoleWeight ψ₀ S ≤ ψ₀ + ∑ ‖z - s‖²` (using `log x ≤ x`, also at the poles). -/
theorem tf_logPoleWeight_le (ψ₀ : ℂ → ℝ) (S : Finset ℂ) (z : ℂ) :
    logPoleWeight ψ₀ S z ≤ ψ₀ z + ∑ s ∈ S, ‖z - s‖ ^ 2 := by
  unfold logPoleWeight
  gcongr with _ _
  exact Real.log_le_self (sq_nonneg _)

theorem tf_measurable_logPoleWeight {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) :
    Measurable (logPoleWeight ψ₀ S) :=
  hψ₀.measurable.add (Finset.measurable_sum S fun _ _ ↦
    ((continuous_id.sub continuous_const).norm.pow 2).measurable.log)

/-- `logPoleWeight ψ₀ S` is bounded above on compact sets. -/
theorem tf_logPoleWeight_bdd {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) {K : Set ℂ}
    (hK : IsCompact K) : ∃ M, ∀ z ∈ K, logPoleWeight ψ₀ S z ≤ M := by
  have hc : Continuous (fun z ↦ ψ₀ z + ∑ s ∈ S, ‖z - s‖ ^ 2) := by fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.continuousOn
  exact ⟨M, fun z hz ↦ (tf_logPoleWeight_le ψ₀ S z).trans (hM ⟨z, hz, rfl⟩)⟩

theorem tf_bddAbove_supBall {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) (z : ℂ) (R : ℝ) :
    BddAbove (range fun ζ : ball z R ↦ logPoleWeight ψ₀ S ζ) := by
  obtain ⟨M, hM⟩ := tf_logPoleWeight_bdd hψ₀ S (isCompact_closedBall z R)
  exact ⟨M, by rintro _ ⟨ζ, rfl⟩; exact hM ζ (ball_subset_closedBall ζ.2)⟩

theorem tf_le_supBall {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) {z ζ : ℂ} {R : ℝ}
    (hζ : ζ ∈ ball z R) : logPoleWeight ψ₀ S ζ ≤ supBall (logPoleWeight ψ₀ S) R z :=
  le_ciSup (f := fun ζ : ball z R ↦ logPoleWeight ψ₀ S ζ) (tf_bddAbove_supBall hψ₀ S z R)
    ⟨ζ, hζ⟩

/-- A continuous positive lower bound for `e^{-ψ}`. -/
theorem tf_exp_neg_ge (ψ₀ : ℂ → ℝ) (S : Finset ℂ) (z : ℂ) :
    Real.exp (-(ψ₀ z + ∑ s ∈ S, ‖z - s‖ ^ 2)) ≤ Real.exp (-logPoleWeight ψ₀ S z) :=
  Real.exp_le_exp.2 (neg_le_neg (tf_logPoleWeight_le ψ₀ S z))

/-- Functions in `L²(e^{-ψ})` are locally integrable. -/
theorem tf_locallyIntegrable {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) (S : Finset ℂ) {F : ℂ → ℂ}
    (hF : AEStronglyMeasurable F volume)
    (hfin : ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) < ∞) :
    LocallyIntegrableOn F univ := by
  have hv : Continuous fun z : ℂ ↦ Real.exp (-(ψ₀ z + ∑ s ∈ S, ‖z - s‖ ^ 2)) := by fun_prop
  refine locallyIntegrableOn_of_lintegral_lt_top isOpen_univ
    (v := fun z ↦ Real.exp (-(ψ₀ z + ∑ s ∈ S, ‖z - s‖ ^ 2))) hv.continuousOn
    (fun z _ ↦ Real.exp_pos _) (by rwa [Measure.restrict_univ]) ?_
  rw [Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_) hfin
  exact mul_le_mul_of_nonneg_left (tf_exp_neg_ge ψ₀ S z) (by positivity)

/-- Near a pole `s`: `ψ ≤ M + log |z - s|²`. -/
theorem tf_logPoleWeight_le_near {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) {S : Finset ℂ} {s : ℂ}
    (hs : s ∈ S) : ∃ M, ∀ z ∈ closedBall s 1,
      logPoleWeight ψ₀ S z ≤ M + Real.log (‖z - s‖ ^ 2) := by
  have hc : Continuous (fun z ↦ ψ₀ z + ∑ t ∈ S.erase s, ‖z - t‖ ^ 2) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_closedBall s 1).bddAbove_image hc.continuousOn
  refine ⟨M, fun z hz ↦ ?_⟩
  have h1 := hM ⟨z, hz, rfl⟩
  have h2 : ∑ t ∈ S.erase s, Real.log (‖z - t‖ ^ 2) ≤ ∑ t ∈ S.erase s, ‖z - t‖ ^ 2 :=
    Finset.sum_le_sum fun t _ ↦ Real.log_le_self (sq_nonneg _)
  unfold logPoleWeight
  rw [← Finset.add_sum_erase S _ hs]
  dsimp only at h1
  linarith

/-- Near a pole `s`, `|z - s|^{-2} ≲ e^{-ψ}`, so `L²(e^{-ψ}) ⊆ L²(|z - s|^{-2})` there. -/
theorem tf_lintegral_div_normSq_lt_top {ψ₀ : ℂ → ℝ} (hψ₀ : Continuous ψ₀) {S : Finset ℂ}
    {s : ℂ} (hs : s ∈ S) {F : ℂ → ℂ}
    (hfin : ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) < ∞) :
    ∫⁻ z in ball s 1, ENNReal.ofReal (‖F z‖ ^ 2 / ‖z - s‖ ^ 2) < ∞ := by
  obtain ⟨M, hM⟩ := tf_logPoleWeight_le_near hψ₀ hs
  calc ∫⁻ z in ball s 1, ENNReal.ofReal (‖F z‖ ^ 2 / ‖z - s‖ ^ 2)
      ≤ ∫⁻ z in ball s 1, ENNReal.ofReal (Real.exp M) *
          ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases eq_or_ne z s with rfl | hzs
        · simp only [sub_self, norm_zero]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]; positivity
        have hd : 0 < ‖z - s‖ ^ 2 := by
          have : z - s ≠ 0 := sub_ne_zero.2 hzs
          positivity
        have h1 := hM z (ball_subset_closedBall hz)
        have h2 : (‖z - s‖ ^ 2)⁻¹ ≤ Real.exp M * Real.exp (-logPoleWeight ψ₀ S z) := by
          rw [← Real.exp_add, ← Real.exp_log (inv_pos.2 hd), Real.log_inv]
          exact Real.exp_le_exp.2 (by linarith)
        calc ‖F z‖ ^ 2 / ‖z - s‖ ^ 2 = ‖F z‖ ^ 2 * (‖z - s‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ ‖F z‖ ^ 2 * (Real.exp M * Real.exp (-logPoleWeight ψ₀ S z)) := by gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal (Real.exp M) *
          ∫⁻ z in ball s 1, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp M) *
          ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) := by
        gcongr; exact Measure.restrict_le_self
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

theorem tf_contDiffAt_log_normSq_sub {s z : ℂ} (hz : z ≠ s) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun w ↦ Real.log (‖w - s‖ ^ 2)) z := by
  have h1 : ContDiffAt ℝ n (fun w : ℂ ↦ ‖w - s‖ ^ 2) z :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  refine h1.log ?_
  have : z - s ≠ 0 := sub_ne_zero.2 hz
  positivity

theorem tf_contDiffAt_logPoleWeight {ψ₀ : ℂ → ℝ} (hψ₀ : ContDiff ℝ 2 ψ₀) {S : Finset ℂ} {z : ℂ}
    (hz : z ∉ S) : ContDiffAt ℝ 2 (logPoleWeight ψ₀ S) z := by
  change ContDiffAt ℝ 2 (fun z ↦ ψ₀ z + ∑ s ∈ S, Real.log (‖z - s‖ ^ 2)) z
  exact hψ₀.contDiffAt.add (ContDiffAt.sum fun s hs ↦
    tf_contDiffAt_log_normSq_sub (fun h : z = s ↦ hz (h ▸ hs)))

theorem tf_contDiffOn_logPoleWeight {ψ₀ : ℂ → ℝ} (hψ₀ : ContDiff ℝ 2 ψ₀) (S : Finset ℂ) :
    ContDiffOn ℝ 2 (logPoleWeight ψ₀ S) (↑S : Set ℂ)ᶜ :=
  fun _ hz ↦ (tf_contDiffAt_logPoleWeight hψ₀ hz).contDiffWithinAt

/-- Off the poles, the logarithmic terms are harmonic. -/
theorem tf_lap_logPoleWeight {ψ₀ : ℂ → ℝ} (hψ₀ : ContDiff ℝ 2 ψ₀) {S : Finset ℂ} {z : ℂ}
    (hz : z ∉ S) : lap (logPoleWeight ψ₀ S) z = lap ψ₀ z := by
  have hL : ∀ s ∈ S, ContDiffAt ℝ 2 (fun w ↦ Real.log (‖w - s‖ ^ 2)) z := fun s hs ↦
    tf_contDiffAt_log_normSq_sub (fun h : z = s ↦ hz (h ▸ hs))
  change lap (fun w ↦ ψ₀ w + ∑ s ∈ S, Real.log (‖w - s‖ ^ 2)) z = lap ψ₀ z
  rw [lap_add hψ₀.contDiffAt (ContDiffAt.sum hL), lap_sum_finset S hL]
  have h0 : ∀ s ∈ S, lap (fun w ↦ Real.log (‖w - s‖ ^ 2)) z = 0 := fun s hs ↦
    (lap_comp_sub (fun w ↦ Real.log (‖w‖ ^ 2)) s z).trans
      (lap_log_normSq (sub_ne_zero.2 fun h ↦ hz (h ▸ hs)))
  rw [Finset.sum_eq_zero h0, add_zero]

end LogPole

/-! ### The twist `η = -2 log(1 + b|z - z₀|²)` -/

section Twist

/-- The radial profile `F(t) = -2 log(1 + b t)` of the twist. -/
def tfProf (b t : ℝ) : ℝ := -2 * Real.log (1 + b * t)

/-- The twist `η(z) = -2 log(1 + b|z - z₀|²)`, so that `e^η = (1 + b|z - z₀|²)^{-2}`. -/
def tfEta (b : ℝ) (z₀ z : ℂ) : ℝ := tfProf b (‖z - z₀‖ ^ 2)

variable {b : ℝ}

theorem tf_one_add_pos (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + b * t := by positivity

theorem tf_contDiff_eta (hb : 0 < b) (z₀ : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (tfEta b z₀) := by
  have h1 : ContDiff ℝ n (fun z : ℂ ↦ 1 + b * ‖z - z₀‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  exact contDiff_const.mul (h1.log fun z ↦ (tf_one_add_pos hb (sq_nonneg _)).ne')

theorem tf_eta_nonpos (hb : 0 < b) (z₀ z : ℂ) : tfEta b z₀ z ≤ 0 := by
  have h0 : 0 ≤ b * ‖z - z₀‖ ^ 2 := by positivity
  have : 0 ≤ Real.log (1 + b * ‖z - z₀‖ ^ 2) := Real.log_nonneg (by linarith)
  simp only [tfEta, tfProf]; linarith

theorem tf_exp_eta (hb : 0 < b) (z₀ z : ℂ) :
    Real.exp (tfEta b z₀ z) = ((1 + b * ‖z - z₀‖ ^ 2) ^ 2)⁻¹ := by
  rw [tfEta, tfProf, show (-2 : ℝ) * Real.log (1 + b * ‖z - z₀‖ ^ 2) =
      -Real.log ((1 + b * ‖z - z₀‖ ^ 2) ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (by positivity)]

/-- On `ball z₀ 1`, `e^η ≥ (1 + b)^{-2}`. -/
theorem tf_exp_eta_ge (hb : 0 < b) {z₀ z : ℂ} (hz : z ∈ ball z₀ 1) :
    ((1 + b) ^ 2)⁻¹ ≤ Real.exp (tfEta b z₀ z) := by
  rw [tf_exp_eta hb]
  have h1 : ‖z - z₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
  have h2 : ‖z - z₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - z₀)]
  have hp := tf_one_add_pos hb (sq_nonneg ‖z - z₀‖)
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le (by nlinarith) 2)

theorem tf_hasDerivAt_lin (b t : ℝ) : HasDerivAt (fun t ↦ 1 + b * t) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add 1

theorem tf_hasDerivAt_prof {t : ℝ} (ht : 0 < 1 + b * t) :
    HasDerivAt (tfProf b) (-2 * (b / (1 + b * t))) t :=
  ((tf_hasDerivAt_lin b t).log ht.ne').const_mul (-2)

theorem tf_hasDerivAt_dprof {t : ℝ} (ht : 0 < 1 + b * t) :
    HasDerivAt (fun s ↦ -2 * (b / (1 + b * s))) (2 * b ^ 2 / (1 + b * t) ^ 2) t := by
  have h2 := ((tf_hasDerivAt_lin b t).inv ht.ne').const_mul (-2 * b)
  convert h2 using 1
  · ext s; simp only [Pi.inv_apply]; ring
  · ring

/-- `Δη ≥ -2b`. -/
theorem tf_lap_eta_ge (hb : 0 < b) (z₀ z : ℂ) : -(2 * b) ≤ lap (tfEta b z₀) z := by
  have he := lap_comp_sub (fun w ↦ tfProf b (‖w‖ ^ 2)) z₀ z
  rw [show lap (tfEta b z₀) z = lap (fun w ↦ tfProf b (‖w‖ ^ 2)) (z - z₀) from he]
  set t := ‖z - z₀‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have hpos : 0 < 1 + b * t := tf_one_add_pos hb ht
  have hC : ContDiffAt ℝ 2 (tfProf b) t := by
    have : ContDiffAt ℝ 2 (fun t ↦ 1 + b * t) t := by fun_prop
    exact contDiffAt_const.mul (this.log hpos.ne')
  rw [lap_comp_normSq hC]
  have hcont : Continuous (fun s : ℝ ↦ 1 + b * s) := by fun_prop
  have hev : ∀ᶠ s in 𝓝 t, 0 < 1 + b * s :=
    continuousAt_const.eventually_lt hcont.continuousAt hpos
  have hd : deriv (tfProf b) =ᶠ[𝓝 t] fun s ↦ -2 * (b / (1 + b * s)) :=
    hev.mono fun s hs ↦ (tf_hasDerivAt_prof hs).deriv
  rw [hd.deriv_eq, (tf_hasDerivAt_prof hpos).deriv, (tf_hasDerivAt_dprof hpos).deriv]
  have h1 : 0 ≤ t * (2 * b ^ 2 / (1 + b * t) ^ 2) := by positivity
  have h2 : b / (1 + b * t) ≤ b := div_le_self hb.le (by nlinarith)
  linarith

theorem tf_dbar_eta (hb : 0 < b) (z₀ z : ℂ) :
    dbar (cplx (tfEta b z₀)) z =
      (((-2 * (b / (1 + b * ‖z - z₀‖ ^ 2))) : ℝ) : ℂ) * (z - z₀) := by
  have hpos := tf_one_add_pos hb (sq_nonneg ‖z - z₀‖)
  have h1 := dbar_comp_sub (cplx (fun u ↦ tfProf b (‖u‖ ^ 2))) z₀ z
  have h2 := dbar_cplx_comp_normSq (G := tfProf b) (w := z - z₀)
    (tf_hasDerivAt_prof hpos).differentiableAt
  rw [(tf_hasDerivAt_prof hpos).deriv] at h2
  exact h1.trans h2

/-- `|∂̄η|² ≤ b`. -/
theorem tf_norm_dbar_eta_sq_le (hb : 0 < b) (z₀ z : ℂ) :
    ‖dbar (cplx (tfEta b z₀)) z‖ ^ 2 ≤ b := by
  rw [tf_dbar_eta hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpos := tf_one_add_pos hb (sq_nonneg ‖z - z₀‖)
  set t := ‖z - z₀‖ ^ 2
  rw [show (-2 * (b / (1 + b * t))) ^ 2 * t = 4 * b ^ 2 * t / (1 + b * t) ^ 2 by
    field_simp; ring, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hb.le (sq_nonneg (1 - b * t))]

/-- `∫₀^∞ (1 + b t)^{-2} dt < ∞`. -/
theorem tf_integrableOn_prof (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ ((1 + b * t) ^ 2)⁻¹) (Ioi 0) := by
  set g : ℝ → ℝ := fun t ↦ -(b * (1 + b * t))⁻¹ with hg
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (((1 + b * t) ^ 2)⁻¹) t := by
    intro t ht
    have hpos : 0 < 1 + b * t := tf_one_add_pos hb (le_of_lt ht)
    have h1 : HasDerivAt (fun t ↦ b * (1 + b * t)) (b * b) t :=
      (tf_hasDerivAt_lin b t).const_mul b
    have h2 := (h1.inv (by positivity)).neg
    convert h2 using 1
    field_simp
  refine integrableOn_Ioi_deriv_of_nonneg (g := g) (l := 0) ?_ hderiv
    (fun t _ ↦ by positivity) ?_
  · have hc : Continuous (fun t : ℝ ↦ b * (1 + b * t)) := by fun_prop
    exact (hc.continuousAt.inv₀
      (by simp only [mul_zero, add_zero, mul_one, ne_eq]; exact hb.ne')).neg.continuousWithinAt
  · have h1 : Tendsto (fun t : ℝ ↦ b * (1 + b * t)) atTop atTop :=
      Tendsto.const_mul_atTop hb
        (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hb))
    rw [show (0 : ℝ) = -0 by simp]
    exact (tendsto_inv_atTop_zero.comp h1).neg

/-- The constant `∫_ℂ e^η dm = π ∫₀^∞ (1 + b t)^{-2} dt` (independent of the centre). -/
def tfEtaInt (b : ℝ) : ℝ := Real.pi * ∫ t in Ioi (0 : ℝ), ((1 + b * t) ^ 2)⁻¹

theorem tf_lintegral_exp_eta (hb : 0 < b) (z₀ : ℂ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (tfEta b z₀ z)) = ENNReal.ofReal (tfEtaInt b) := by
  have hI := tf_integrableOn_prof hb
  have e : (fun z ↦ Real.exp (tfEta b z₀ z)) =
      fun z ↦ (fun t : ℝ ↦ ((1 + b * t) ^ 2)⁻¹) (‖z - z₀‖ ^ 2) := by
    ext z; exact tf_exp_eta hb z₀ z
  have hint : Integrable (fun z ↦ Real.exp (tfEta b z₀ z)) := by
    have h := integrable_comp_normSq_sub z₀ hI
    rw [e]; exact h
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z ↦ (Real.exp_pos _).le), e,
    integral_comp_normSq_sub z₀ hI, tfEtaInt]

end Twist

/-! ### Product rule for weak solutions, and minimality -/

section Weak

/-- **Product rule** for a weak solution on `ℂ` and a smooth function `E`:
`∂̄(u E) = f E + u ∂̄E`. -/
theorem tf_isWeakDbarSol_mul {u f E : ℂ → ℂ} (hu : IsWeakDbarSol univ u f)
    (hE : ContDiff ℝ (⊤ : ℕ∞) E) :
    IsWeakDbarSol univ (fun z ↦ u z * E z) (fun z ↦ f z * E z + u z * dbar E z) := by
  have hEc : Continuous E := hE.continuous
  have hdE : Continuous (dbar E) := (contDiff_dbar (contDiff_two_of_contDiff_top hE)).continuous
  refine ⟨hu.1.mul_continuousOn hEc.continuousOn isOpen_univ.isLocallyClosed, ?_,
    fun α hα hc _ ↦ ?_⟩
  · exact (hu.2.1.mul_continuousOn hEc.continuousOn isOpen_univ.isLocallyClosed).add
      (hu.1.mul_continuousOn hdE.continuousOn isOpen_univ.isLocallyClosed)
  set β : ℂ → ℂ := fun z ↦ E z * α z with hβdef
  have hβ : ContDiff ℝ (⊤ : ℕ∞) β := hE.mul hα
  have hβc : HasCompactSupport β := hc.mul_left
  have key := hu.2.2 β hβ hβc (subset_univ _)
  have hdβ : ∀ z, dbar β z = dbar E z * α z + E z * dbar α z := fun z ↦
    dbar_mul (hE.differentiable (by simp) z) (hα.differentiable (by simp) z)
  have hα1 := contDiff_one_of_top hα
  have i1 : Integrable (fun z ↦ u z * dbar β z) :=
    integrable_mul_dbar_of_locallyIntegrableOn hu.1 (contDiff_one_of_top hβ) hβc (subset_univ _)
  have i2 : Integrable (fun z ↦ u z * (dbar E z * α z)) :=
    integrable_mul_of_locallyIntegrableOn hu.1 (hdE.mul hα1.continuous) hc.mul_left
      (subset_univ _)
  have i3 : Integrable (fun z ↦ f z * β z) :=
    integrable_mul_of_locallyIntegrableOn hu.2.1 hβ.continuous hβc (subset_univ _)
  calc ∫ z, u z * E z * dbar α z = ∫ z, (u z * dbar β z - u z * (dbar E z * α z)) := by
        congr 1; ext z; rw [hdβ]; ring
    _ = (∫ z, u z * dbar β z) - ∫ z, u z * (dbar E z * α z) := integral_sub i1 i2
    _ = -((∫ z, f z * β z) + ∫ z, u z * (dbar E z * α z)) := by rw [key]; ring
    _ = -∫ z, (f z * E z + u z * dbar E z) * α z := by
        rw [← integral_add i3 i2]; congr 2; ext z; simp only [hβdef]; ring

/-- **Minimality** (Pythagoras in `L²(e^{-φ})`): if `v ⊥ H`, then `‖v‖ ≤ ‖v + H‖`. -/
theorem tf_lintegral_le_of_orth {φ : ℂ → ℝ} (hφ : Measurable φ) {v H : ℂ → ℂ}
    (hv : AEStronglyMeasurable v volume) (hH : AEStronglyMeasurable H volume)
    (hvfin : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-φ z)) < ∞)
    (hHfin : ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-φ z)) < ∞)
    (horth : ∫ z, v z * conj (H z) * ((Real.exp (-φ z) : ℝ) : ℂ) = 0) :
    ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-φ z)) ≤
      ∫⁻ z, ENNReal.ofReal (‖v z + H z‖ ^ 2 * Real.exp (-φ z)) := by
  have hvL : MemLp v 2 (c4Wmeas univ φ) := c4_memLp (Ω := univ) hφ
    (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ])
  have hHL : MemLp H 2 (c4Wmeas univ φ) := c4_memLp (Ω := univ) hφ
    (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ])
  set Lv := hvL.toLp v
  set LH := hHL.toLp H
  have hinner : inner ℂ LH Lv = 0 := by
    rw [c4_inner_eq hφ LH Lv (MemLp.coeFn_toLp hHL) (MemLp.coeFn_toLp hvL),
      Measure.restrict_univ]
    exact horth
  have hsum : (Lv + LH : Lp ℂ 2 (c4Wmeas univ φ)) =ᵐ[c4Wmeas univ φ] fun z ↦ v z + H z := by
    filter_upwards [Lp.coeFn_add Lv LH, MemLp.coeFn_toLp hvL, MemLp.coeFn_toLp hHL]
      with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  have e1 := c4_ofReal_norm_sq hφ Lv (MemLp.coeFn_toLp hvL)
  have e2 := c4_ofReal_norm_sq hφ (Lv + LH) hsum
  rw [Measure.restrict_univ] at e1 e2
  rw [← e1, ← e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) Lv LH
    (by rw [inner_eq_zero_symm]; exact hinner)
  nlinarith [mul_self_nonneg ‖LH‖]

end Weak

/-! ### Step 1: the twisted `L²` estimate -/

section Step1

theorem tf_norm_add_sq_le (a c : ℂ) : ‖a + c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have := norm_add_le a c
  nlinarith [norm_nonneg (a + c), norm_nonneg a, norm_nonneg c, sq_nonneg (‖a‖ - ‖c‖)]

theorem tf_norm_sub_sq_le (a c : ℂ) : ‖a - c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have := tf_norm_add_sq_le a (-c)
  rwa [← sub_eq_add_neg, norm_neg] at this

/-- `∫ (aF + cG) ≤ a ∫ F + c ∫ G` for nonnegative constants (one function a.e.-measurable). -/
theorem tf_lintegral_add_le {F G : ℂ → ℝ} (hF : AEMeasurable F volume) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) :
    ∫⁻ z, ENNReal.ofReal (a * F z + c * G z) ≤
      ENNReal.ofReal a * (∫⁻ z, ENNReal.ofReal (F z)) +
        ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (G z) := by
  calc ∫⁻ z, ENNReal.ofReal (a * F z + c * G z)
      ≤ ∫⁻ z, (ENNReal.ofReal a * ENNReal.ofReal (F z) +
          ENNReal.ofReal c * ENNReal.ofReal (G z)) := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_add_le
    _ = ENNReal.ofReal a * (∫⁻ z, ENNReal.ofReal (F z)) +
          ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (G z) := by
        rw [lintegral_add_left' (hF.ennreal_ofReal.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The twist factor `e^η` changes the weight additively. -/
theorem tf_twist_norm_sq (c : ℂ) (a p p' : ℝ) (h : p' = p + a) :
    ‖c * Complex.exp (a : ℂ)‖ ^ 2 * Real.exp (-p') = ‖c‖ ^ 2 * Real.exp (a - p) := by
  have hn : ‖Complex.exp (a : ℂ)‖ = Real.exp a := by simp [Complex.norm_exp]
  rw [norm_mul, hn, h, mul_pow, mul_assoc, sq (Real.exp a), ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- The twist factor `e^η` against the weights. -/
theorem tf_twist_mul_exp (a p p' : ℝ) (h : p' = p + a) :
    Complex.exp (a : ℂ) * ((Real.exp (-p') : ℝ) : ℂ) = ((Real.exp (-p) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add, h]
  congr 2; ring

/-- A weak solution on `ℂ` has a.e. strongly measurable right-hand side. -/
theorem tf_aesm_of_sol {u f : ℂ → ℂ} (h : IsWeakDbarSol univ u f) :
    AEStronglyMeasurable f volume := by
  have := h.2.1.aestronglyMeasurable
  rwa [Measure.restrict_univ] at this

/-- Monotonicity of the weighted `L²` norm in the weight. -/
theorem tf_lintegral_mono_weight {F : ℂ → ℂ} {p q : ℂ → ℝ} (hpq : ∀ z, p z ≤ q z) :
    ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (p z)) ≤
      ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (q z)) :=
  lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hpq z)) (by positivity))

/-- Hörmander's estimate on `ℂ ∖ S` for the weight `logPoleWeight ψ₁ S`. -/
theorem tf_hormander_off {δ : ℝ} (hδ : 0 < δ) {ψ₁ : ℂ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁)
    {S : Finset ℂ} {g : ℂ → ℂ}
    (hlap : ∀ z ∈ (↑S : Set ℂ)ᶜ, δ / 2 ≤ lap (logPoleWeight ψ₁ S) z)
    (hgm : AEStronglyMeasurable g volume) {R : ℝ≥0∞}
    (hIb : ∫⁻ z, ENNReal.ofReal
      (‖g z‖ ^ 2 * Real.exp (-logPoleWeight ψ₁ S z) / (δ / 2)) ≤ R) (hR : R < ∞) :
    ∃ V : ℂ → ℂ, AEStronglyMeasurable V volume ∧ IsWeakDbarSol (↑S : Set ℂ)ᶜ V g ∧
      ∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2 * Real.exp (-logPoleWeight ψ₁ S z)) ≤ R := by
  have hΩ : IsOpen (↑S : Set ℂ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  have hnull : volume (↑S : Set ℂ) = 0 := S.finite_toSet.measure_zero _
  have hrestr : volume.restrict (↑S : Set ℂ)ᶜ = volume :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 hnull)
  obtain ⟨V, hV, hVsol⟩ := hormander (Λ := fun _ ↦ δ / 2) hΩ
    (tf_contDiffOn_logPoleWeight hψ₁ S) continuousOn_const (fun _ _ ↦ by positivity) hlap
    (hgm.mono_measure Measure.restrict_le_self) (by rw [hrestr]; exact hIb.trans_lt hR)
  rw [hrestr] at hV
  refine ⟨V, ?_, hVsol, hV.trans hIb⟩
  have := hVsol.1.aestronglyMeasurable
  rwa [hrestr] at this

/-- The pointwise bound for the right-hand side `f + u ∂̄η` of the twisted problem. -/
theorem tf_twist_pt_bound {δ x : ℝ} (hδ : 0 < δ) (f u D : ℂ) (hD : ‖D‖ ^ 2 ≤ δ / 8) :
    ‖f + u * D‖ ^ 2 * Real.exp x / (δ / 2) ≤
      4 / δ * (‖f‖ ^ 2 * Real.exp x) + 1 / 2 * (‖u‖ ^ 2 * Real.exp x) := by
  have h1 := tf_norm_add_sq_le f (u * D)
  have h2 : ‖u * D‖ ^ 2 ≤ ‖u‖ ^ 2 * (δ / 8) := by
    rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
  calc ‖f + u * D‖ ^ 2 * Real.exp x / (δ / 2)
      ≤ (2 * ‖f‖ ^ 2 + 2 * (‖u‖ ^ 2 * (δ / 8))) * Real.exp x / (δ / 2) := by
        gcongr; linarith
    _ = 4 / δ * (‖f‖ ^ 2 * Real.exp x) + 1 / 2 * (‖u‖ ^ 2 * Real.exp x) := by
        field_simp; ring

/-- Extension across the poles: if `V` solves `∂̄V = g` off `S`, `v` solves it everywhere, both
have finite weighted `L²` norm, then `V - v` is a.e. an entire function of finite weighted norm. -/
theorem tf_exists_entire {ψ₁ : ℂ → ℝ} (hψ₁ : Continuous ψ₁) {S : Finset ℂ} {V v g : ℂ → ℂ}
    (hVm : AEStronglyMeasurable V volume)
    (hVfin : ∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2 * Real.exp (-logPoleWeight ψ₁ S z)) < ∞)
    (hvfin : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-logPoleWeight ψ₁ S z)) < ∞)
    (hVsol : IsWeakDbarSol (↑S : Set ℂ)ᶜ V g) (hvsol : IsWeakDbarSol univ v g) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H univ ∧ (∀ᵐ z, (V - v) z = H z) ∧
      ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-logPoleWeight ψ₁ S z)) < ∞ := by
  set ψ' := logPoleWeight ψ₁ S
  have hψ'm : Measurable ψ' := tf_measurable_logPoleWeight hψ₁ S
  have hΩ : IsOpen (↑S : Set ℂ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  have hem' : Measurable (fun z ↦ Real.exp (-ψ' z)) := Real.measurable_exp.comp hψ'm.neg
  have hWfin : ∫⁻ z, ENNReal.ofReal (‖(V - v) z‖ ^ 2 * Real.exp (-ψ' z)) < ∞ := by
    have hFm : AEMeasurable (fun z ↦ ‖V z‖ ^ 2 * Real.exp (-ψ' z)) volume :=
      (hVm.norm.aemeasurable.pow_const 2).mul hem'.aemeasurable
    have hsum := tf_lintegral_add_le (G := fun z ↦ ‖v z‖ ^ 2 * Real.exp (-ψ' z)) hFm
      zero_le_two zero_le_two
    refine lt_of_le_of_lt ((lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_).trans hsum)
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVfin,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvfin⟩)
    have := mul_le_mul_of_nonneg_right (tf_norm_sub_sq_le (V z) (v z)) (Real.exp_pos (-ψ' z)).le
    simp only [Pi.sub_apply]
    linarith
  have hWsol : IsWeakDbarSol (↑S : Set ℂ)ᶜ (V - v) 0 :=
    (hVsol.sub (hvsol.mono (subset_univ _))).congr hΩ (fun z _ ↦ by simp)
  have hWuniv : IsWeakDbarSol univ (V - v) 0 := by
    refine IsWeakDbarSol.of_diff_finset isOpen_univ (S := S)
      (by rw [← compl_eq_univ_sdiff]; exact hWsol)
      ((tf_locallyIntegrable hψ₁ S hVm hVfin).sub hvsol.1)
      (locallyIntegrable_zero.locallyIntegrableOn _)
      fun s hs _ ↦ ⟨1, one_pos, fun z _ ↦ rfl, tf_lintegral_div_normSq_lt_top hψ₁ hs hWfin⟩
  obtain ⟨H, hH, hHae⟩ := hWuniv.exists_holomorphic isOpen_univ
  rw [Measure.restrict_univ] at hHae
  refine ⟨H, hH, hHae, lt_of_eq_of_lt (lintegral_congr_ae ?_) hWfin⟩
  filter_upwards [hHae] with z hz
  rw [hz]

/-- Absorbing the term `½ ∫ |u|² e^{η-ψ}` in the twisted estimate. -/
theorem tf_absorb {A Fv : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ) (hA : A ≠ ∞) (hF : Fv ≠ ∞)
    (h : A ≤ ENNReal.ofReal (4 / δ) * Fv + ENNReal.ofReal (1 / 2) * A) :
    A ≤ ENNReal.ofReal (8 / δ) * Fv := by
  have hA' : A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
  have hF' : Fv = ENNReal.ofReal Fv.toReal := (ENNReal.ofReal_toReal hF).symm
  rw [hA', hF'] at h ⊢
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 8 / δ * Fv.toReal = 2 * (4 / δ * Fv.toReal) := by ring
  linarith

/-- **Step 1** (the twisted `L²` estimate): if `u` is the canonical solution of `∂̄u = f` for the
weight `ψ = logPoleWeight ψ₀ S` with `Δψ₀ ≥ δ`, and `η ≤ 0` is a smooth twist with `Δη ≥ -δ/2`
and `|∂̄η|² ≤ δ/8`, then `∫ |u|² e^{η-ψ} ≤ (8/δ) ∫ |f|² e^{η-ψ}`. -/
theorem tf_twisted_L2 {δ : ℝ} (hδ : 0 < δ) {ψ₀ : ℂ → ℝ} {S : Finset ℂ} (hψ₀ : ContDiff ℝ 2 ψ₀)
    (hlap : ∀ z, δ ≤ lap ψ₀ z) {η : ℂ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη0 : ∀ z, η z ≤ 0)
    (hηlap : ∀ z, -(δ / 2) ≤ lap η z) (hηd : ∀ z, ‖dbar (cplx η) z‖ ^ 2 ≤ δ / 8)
    {f u : ℂ → ℂ} (hu : IsCanonicalSol univ (logPoleWeight ψ₀ S) u f) :
    ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (η z - logPoleWeight ψ₀ S z)) ≤
      ENNReal.ofReal (8 / δ) *
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (η z - logPoleWeight ψ₀ S z)) := by
  set ψ := logPoleWeight ψ₀ S with hψdef
  set Fv := ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (η z - ψ z))
  set A := ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (η z - ψ z))
  by_cases hFtop : Fv = ∞
  · rw [hFtop, ENNReal.mul_top (by simp [hδ])]; exact le_top
  have hFfin : Fv < ∞ := lt_top_iff_ne_top.2 hFtop
  obtain ⟨hsol, hum, hufin, horth⟩ := hu
  rw [Measure.restrict_univ] at hum hufin
  -- basic facts
  have hψ₀c : Continuous ψ₀ := hψ₀.continuous
  have hηc : Continuous η := hη.continuous
  have hη2 : ContDiff ℝ 2 η := hη.of_le (WithTop.coe_le_coe.2 le_top)
  have hψm : Measurable ψ := tf_measurable_logPoleWeight hψ₀c S
  have hψ₀'c : Continuous (fun z ↦ ψ₀ z + η z) := hψ₀c.add hηc
  have hψ₀'2 : ContDiff ℝ 2 (fun z ↦ ψ₀ z + η z) := hψ₀.add hη2
  set ψ' := logPoleWeight (fun z ↦ ψ₀ z + η z) S with hψ'def
  have hψ'eq : ∀ z, ψ' z = ψ z + η z := fun z ↦ by
    simp only [hψ'def, hψdef, logPoleWeight]; ring
  have hψ'm : Measurable ψ' := tf_measurable_logPoleWeight hψ₀'c S
  have hfm : AEStronglyMeasurable f volume := tf_aesm_of_sol hsol
  have hem : Measurable (fun z ↦ Real.exp (η z - ψ z)) :=
    Real.measurable_exp.comp (hηc.measurable.sub hψm)
  -- the twist factor `E = e^η`
  set E : ℂ → ℂ := fun z ↦ Complex.exp (cplx η z)
  have hE : ContDiff ℝ (⊤ : ℕ∞) E := (contDiff_cplx hη).cexp
  have hdE : ∀ z, dbar E z = E z * dbar (cplx η) z := fun z ↦
    dbar_cexp ((contDiff_cplx hη).differentiable (by simp) z)
  have hw1 : ∀ z (c : ℂ), ‖c * E z‖ ^ 2 * Real.exp (-ψ' z) =
      ‖c‖ ^ 2 * Real.exp (η z - ψ z) := fun z c ↦ tf_twist_norm_sq c (η z) (ψ z) (ψ' z) (hψ'eq z)
  have hEw : ∀ z, E z * ((Real.exp (-ψ' z) : ℝ) : ℂ) = ((Real.exp (-ψ z) : ℝ) : ℂ) := fun z ↦
    tf_twist_mul_exp (η z) (ψ z) (ψ' z) (hψ'eq z)
  -- the twisted function `v = u e^η` and its equation `∂̄v = g`
  set v : ℂ → ℂ := fun z ↦ u z * E z with hvdef
  set g : ℂ → ℂ := fun z ↦ f z * E z + u z * dbar E z with hgdef
  have hvsol : IsWeakDbarSol univ v g := tf_isWeakDbarSol_mul hsol hE
  have hg_eq : ∀ z, g z = (f z + u z * dbar (cplx η) z) * E z := fun z ↦ by
    simp only [hgdef, hdE]; ring
  have hvm : AEStronglyMeasurable v volume := hum.mul hE.continuous.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g volume := tf_aesm_of_sol hvsol
  have hvA : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-ψ' z)) = A :=
    lintegral_congr fun z ↦ by rw [hvdef]; dsimp only; rw [hw1]
  have hAfin : A < ∞ :=
    (tf_lintegral_mono_weight (F := u) fun z ↦ by linarith [hη0 z]).trans_lt hufin
  have hvfin : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-ψ' z)) < ∞ := hvA ▸ hAfin
  -- Hörmander on `ℂ ∖ S`
  have hlap' : ∀ z ∈ (↑S : Set ℂ)ᶜ, δ / 2 ≤ lap ψ' z := by
    intro z hz
    rw [hψ'def, tf_lap_logPoleWeight hψ₀'2 hz, lap_add hψ₀.contDiffAt hη2.contDiffAt]
    linarith [hlap z, hηlap z]
  have hgb : ∀ z, ‖g z‖ ^ 2 * Real.exp (-ψ' z) / (δ / 2) ≤
      4 / δ * (‖f z‖ ^ 2 * Real.exp (η z - ψ z)) +
        1 / 2 * (‖u z‖ ^ 2 * Real.exp (η z - ψ z)) := fun z ↦ by
    rw [hg_eq, hw1]
    exact tf_twist_pt_bound hδ (f z) (u z) _ (hηd z)
  have hIb : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-ψ' z) / (δ / 2)) ≤
      ENNReal.ofReal (4 / δ) * Fv + ENNReal.ofReal (1 / 2) * A :=
    (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hgb z)).trans
      (tf_lintegral_add_le ((hfm.norm.aemeasurable.pow_const 2).mul hem.aemeasurable)
        (by positivity) (by norm_num))
  have hRfin : ENNReal.ofReal (4 / δ) * Fv + ENNReal.ofReal (1 / 2) * A < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFfin,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAfin⟩
  obtain ⟨V, hVm, hVsol, hVb⟩ := tf_hormander_off hδ hψ₀'2 hlap' hgm hIb hRfin
  have hVfin := hVb.trans_lt hRfin
  -- `V - v` is weakly holomorphic on `ℂ ∖ S`, and extends across `S`
  obtain ⟨H, hH, hHae, hHfin'⟩ := tf_exists_entire hψ₀'c hVm hVfin hvfin hVsol hvsol
  have hHm : AEStronglyMeasurable H volume :=
    (differentiableOn_univ.1 hH).continuous.aestronglyMeasurable
  have hHfinψ : (∫⁻ z in univ, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-ψ z))) < ∞ := by
    rw [Measure.restrict_univ]
    refine (tf_lintegral_mono_weight (F := H) (p := fun z ↦ -ψ z) (q := fun z ↦ -ψ' z)
      fun z ↦ ?_).trans_lt hHfin'
    rw [hψ'eq]; linarith [hη0 z]
  have horthH := horth H hH hHfinψ
  rw [Measure.restrict_univ] at horthH
  have horthv : ∫ z, v z * conj (H z) * ((Real.exp (-ψ' z) : ℝ) : ℂ) = 0 := by
    rw [← horthH]
    congr 1; ext z
    rw [← hEw z, hvdef]; ring
  -- minimality and absorption
  have hmin := tf_lintegral_le_of_orth hψ'm hvm hHm hvfin hHfin' horthv
  have hVeq : ∫⁻ z, ENNReal.ofReal (‖v z + H z‖ ^ 2 * Real.exp (-ψ' z)) =
      ∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2 * Real.exp (-ψ' z)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hHae] with z hz
    rw [← hz, Pi.sub_apply, add_sub_cancel]
  rw [hvA, hVeq] at hmin
  exact tf_absorb hδ hAfin.ne hFfin.ne (hmin.trans hVb)

end Step1

/-! ### Step 2: the local `L²` bound -/

section Step2

/-- The constant of the local `L²` bound: `K₁(δ) = (1 + b)² (8/δ) ∫ e^η`, `b = δ/8`. -/
def tfK1 (δ : ℝ) : ℝ := (1 + δ / 8) ^ 2 * (8 / δ) * tfEtaInt (δ / 8)

theorem tf_etaInt_nonneg {b : ℝ} : 0 ≤ tfEtaInt b :=
  mul_nonneg Real.pi_pos.le (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity)

theorem tf_K1_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ tfK1 δ :=
  mul_nonneg (by positivity) tf_etaInt_nonneg

theorem tf_exp_sub_eq (x p : ℝ) :
    Real.exp (x - p) = Real.exp (-p / 2) ^ 2 * Real.exp x := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

/-- **Step 2** (local `L²` bound): `∫_{B(z₀,1)} |u|² e^{-ψ} ≤ K₁(δ) B²`. -/
theorem tf_local_L2 {δ : ℝ} (hδ : 0 < δ) {ψ₀ : ℂ → ℝ} {S : Finset ℂ} (hψ₀ : ContDiff ℝ 2 ψ₀)
    (hlap : ∀ z, δ ≤ lap ψ₀ z) {f u : ℂ → ℂ} {B : ℝ}
    (hfB : ∀ z, ‖f z‖ * Real.exp (-logPoleWeight ψ₀ S z / 2) ≤ B)
    (hu : IsCanonicalSol univ (logPoleWeight ψ₀ S) u f) (z₀ : ℂ) :
    ∫⁻ z in ball z₀ 1, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) ≤
      ENNReal.ofReal (tfK1 δ * B ^ 2) := by
  set b := δ / 8 with hbdef
  have hb : 0 < b := by positivity
  set ψ := logPoleWeight ψ₀ S
  set η := tfEta b z₀
  have h1 := tf_twisted_L2 hδ hψ₀ hlap (η := η) (tf_contDiff_eta hb z₀) (tf_eta_nonpos hb z₀)
    (fun z ↦ by linarith [tf_lap_eta_ge hb z₀ z]) (fun z ↦ tf_norm_dbar_eta_sq_le hb z₀ z) hu
  have hfB2 : ∀ z, ‖f z‖ ^ 2 * Real.exp (η z - ψ z) ≤ B ^ 2 * Real.exp (η z) := by
    intro z
    have h0 : 0 ≤ ‖f z‖ * Real.exp (-ψ z / 2) := by positivity
    have h2 : (‖f z‖ * Real.exp (-ψ z / 2)) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 (hfB z) 2
    rw [tf_exp_sub_eq]
    calc ‖f z‖ ^ 2 * (Real.exp (-ψ z / 2) ^ 2 * Real.exp (η z))
        = (‖f z‖ * Real.exp (-ψ z / 2)) ^ 2 * Real.exp (η z) := by ring
      _ ≤ B ^ 2 * Real.exp (η z) := by gcongr
  have h2 : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (η z - ψ z)) ≤
      ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (tfEtaInt b) := by
    calc ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (η z - ψ z))
        ≤ ∫⁻ z, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (Real.exp (η z)) := by
          refine lintegral_mono fun z ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hfB2 z)
      _ = ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (tfEtaInt b) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tf_lintegral_exp_eta hb z₀]
  have h3 : ∫⁻ z in ball z₀ 1, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) ≤
      ENNReal.ofReal ((1 + b) ^ 2) *
        ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (η z - ψ z)) := by
    calc ∫⁻ z in ball z₀ 1, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z))
        ≤ ∫⁻ z in ball z₀ 1, ENNReal.ofReal ((1 + b) ^ 2) *
            ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (η z - ψ z)) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have he := tf_exp_eta_ge hb hz
          have hp : 0 < (1 + b) ^ 2 := by positivity
          have hexp : Real.exp (-ψ z) ≤ (1 + b) ^ 2 * Real.exp (η z - ψ z) := by
            rw [sub_eq_add_neg, Real.exp_add]
            have hc : (1 + b) ^ 2 * ((1 + b) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
            calc Real.exp (-ψ z) = (1 + b) ^ 2 * ((1 + b) ^ 2)⁻¹ * Real.exp (-ψ z) := by
                  rw [hc, one_mul]
              _ ≤ (1 + b) ^ 2 * Real.exp (η z) * Real.exp (-ψ z) := by gcongr
              _ = _ := by ring
          calc ‖u z‖ ^ 2 * Real.exp (-ψ z) ≤ ‖u z‖ ^ 2 * ((1 + b) ^ 2 * Real.exp (η z - ψ z)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal ((1 + b) ^ 2) *
            ∫⁻ z in ball z₀ 1, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (η z - ψ z)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  calc ∫⁻ z in ball z₀ 1, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z))
      ≤ ENNReal.ofReal ((1 + b) ^ 2) * (ENNReal.ofReal (8 / δ) *
          (ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (tfEtaInt b))) := by
        refine h3.trans ?_
        gcongr
        exact h1.trans (by gcongr)
    _ = ENNReal.ofReal (tfK1 δ * B ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), tfK1, ← hbdef]
        congr 1; ring

end Step2

/-! ### Step 3: the pointwise bound, and the covering -/

section Step3

theorem tf_le_sqrt_of_sq_le {x p A : ℝ} (hx : 0 ≤ x) (h : x ^ 2 * Real.exp (-p) ≤ A) :
    x * Real.exp (-p / 2) ≤ Real.sqrt A := by
  rw [Real.le_sqrt (by positivity) (le_trans (by positivity) h)]
  calc (x * Real.exp (-p / 2)) ^ 2 = x ^ 2 * Real.exp (-p) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        ring_nf
    _ ≤ A := h

theorem tf_le_mul_exp_of_mul_exp_le {x p C : ℝ} (h : x * Real.exp (-p / 2) ≤ C) :
    x ≤ C * Real.exp (p / 2) := by
  have e : x = x * Real.exp (-p / 2) * Real.exp (p / 2) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
    rw [Real.exp_zero, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem tf_sq_le_exp_mul {x p S : ℝ} (hp : p ≤ S) :
    x ^ 2 ≤ Real.exp S * (x ^ 2 * Real.exp (-p)) := by
  have h1 : 1 ≤ Real.exp S * Real.exp (-p) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  calc x ^ 2 = x ^ 2 * 1 := (mul_one _).symm
    _ ≤ x ^ 2 * (Real.exp S * Real.exp (-p)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = Real.exp S * (x ^ 2 * Real.exp (-p)) := by ring

/-- The cut-off of Step 3: `= 1` on `B(z₀, 1/2)`, supported in `B̄(z₀, 3/4)`. -/
def tfBump (z₀ : ℂ) : ContDiffBump z₀ := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- Ball inclusions used in Step 3. -/
theorem tf_ball_subsets {z₀ z : ℂ} (hz : z ∈ ball z₀ (1 / 4)) :
    closedBall z₀ (3 / 4) ⊆ ball z 1 ∧ ball z (1 / 4) ⊆ ball z₀ (1 / 2) ∧
      ball z (1 / 4) ⊆ ball z₀ 1 ∧ ball z₀ (1 / 2) ⊆ closedBall z₀ (3 / 4) := by
  have hdz : dist z z₀ < 1 / 4 := hz
  have hbz : ball z (1 / 4) ⊆ ball z₀ (1 / 2) := by
    intro ζ hζ; rw [mem_ball] at hζ ⊢
    calc dist ζ z₀ ≤ dist ζ z + dist z z₀ := dist_triangle _ _ _
      _ < 1 / 2 := by linarith
  refine ⟨?_, hbz, hbz.trans (ball_subset_ball (by norm_num)),
    (ball_subset_ball (by norm_num)).trans ball_subset_closedBall⟩
  intro ζ hζ
  rw [mem_closedBall] at hζ
  rw [mem_ball]
  calc dist ζ z ≤ dist ζ z₀ + dist z₀ z := dist_triangle _ _ _
    _ < 1 := by rw [dist_comm z₀ z]; linarith

/-- The `L²` bound of `H` on `B(z, 1/4)` from `H = u - T` and the bounds on `u` and `T`. -/
theorem tf_lintegral_H_le {ψ : ℂ → ℝ} {u T H : ℂ → ℂ} {z : ℂ} {Sz M K B : ℝ}
    (hHae : ∀ᵐ ζ ∂(volume.restrict (ball z (1 / 4))), (u - T) ζ = H ζ)
    (hψ4 : ∀ ζ ∈ ball z (1 / 4), ψ ζ ≤ Sz) (hT4 : ∀ ζ ∈ ball z (1 / 4), ‖T ζ‖ ≤ 3 * M)
    (hK : ∫⁻ ζ in ball z (1 / 4), ENNReal.ofReal (‖u ζ‖ ^ 2 * Real.exp (-ψ ζ)) ≤
      ENNReal.ofReal (K * B ^ 2)) :
    ∫⁻ ζ in ball z (1 / 4), ENNReal.ofReal (‖H ζ‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.exp Sz) * ENNReal.ofReal (K * B ^ 2) +
        ENNReal.ofReal (18 * M ^ 2) * ENNReal.ofReal (Real.pi * (1 / 4) ^ 2) := by
  calc ∫⁻ ζ in ball z (1 / 4), ENNReal.ofReal (‖H ζ‖ ^ 2)
      ≤ ∫⁻ ζ in ball z (1 / 4), (ENNReal.ofReal (2 * Real.exp Sz) *
          ENNReal.ofReal (‖u ζ‖ ^ 2 * Real.exp (-ψ ζ)) + ENNReal.ofReal (18 * M ^ 2)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hHae, ae_restrict_mem measurableSet_ball] with ζ hζ hζb
        rw [← hζ, Pi.sub_apply, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := tf_norm_sub_sq_le (u ζ) (T ζ)
        have h2 : ‖u ζ‖ ^ 2 ≤ Real.exp Sz * (‖u ζ‖ ^ 2 * Real.exp (-ψ ζ)) :=
          tf_sq_le_exp_mul (hψ4 ζ hζb)
        have h4 : ‖T ζ‖ ^ 2 ≤ (3 * M) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hT4 ζ hζb) 2
        nlinarith
    _ = ENNReal.ofReal (2 * Real.exp Sz) *
          (∫⁻ ζ in ball z (1 / 4), ENNReal.ofReal (‖u ζ‖ ^ 2 * Real.exp (-ψ ζ))) +
        ENNReal.ofReal (18 * M ^ 2) * volume (ball z (1 / 4)) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
    _ ≤ _ := by
        gcongr
        exact (volume_ball_complex z (by norm_num)).le

/-- Real arithmetic: the bound for `|H z|²` from the mean value inequality. -/
theorem tf_Hz_aux {Hn K B Sz M : ℝ} (hM2 : M ^ 2 = B ^ 2 * Real.exp Sz)
    (hreal : Real.pi * (1 / 4) ^ 2 * Hn ^ 2 ≤
      2 * Real.exp Sz * (K * B ^ 2) + 18 * M ^ 2 * (Real.pi * (1 / 4) ^ 2)) :
    Hn ^ 2 ≤ (32 * K / Real.pi + 18) * (B ^ 2 * Real.exp Sz) := by
  have hpi := Real.pi_pos
  rw [hM2] at hreal
  have h1 : Hn ^ 2 ≤ (2 * Real.exp Sz * (K * B ^ 2) +
      18 * (B ^ 2 * Real.exp Sz) * (Real.pi * (1 / 4) ^ 2)) / (Real.pi * (1 / 4) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine h1.trans (le_of_eq ?_)
  field_simp; ring

/-- Real arithmetic: the final pointwise bound for `u = T + H`. -/
theorem tf_pointwise_arith {K B Sz : ℝ} (hK0 : 0 ≤ K) (hB0 : 0 ≤ B) {uz Tz Hz : ℂ}
    (hu : uz = Tz + Hz) (hHz : ‖Hz‖ ^ 2 ≤ (32 * K / Real.pi + 18) * (B ^ 2 * Real.exp Sz))
    (hTz : ‖Tz‖ ^ 2 ≤ 9 * (B ^ 2 * Real.exp Sz)) :
    ‖uz‖ * Real.exp (-Sz / 2) ≤ Real.sqrt (54 + 64 * K / Real.pi) * B := by
  have huz : ‖uz‖ ^ 2 ≤ (54 + 64 * K / Real.pi) * (B ^ 2 * Real.exp Sz) := by
    have := tf_norm_add_sq_le Tz Hz
    rw [← hu] at this
    have : 64 * K / Real.pi * (B ^ 2 * Real.exp Sz) =
        2 * (32 * K / Real.pi * (B ^ 2 * Real.exp Sz)) := by ring
    nlinarith
  refine (tf_le_sqrt_of_sq_le (A := (54 + 64 * K / Real.pi) * B ^ 2) (norm_nonneg _) ?_).trans
    (le_of_eq ?_)
  · calc ‖uz‖ ^ 2 * Real.exp (-Sz)
        ≤ (54 + 64 * K / Real.pi) * (B ^ 2 * Real.exp Sz) * Real.exp (-Sz) := by gcongr
      _ = (54 + 64 * K / Real.pi) * B ^ 2 := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]; simp
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB0]

/-- **Step 3** (pointwise bound near `z₀`), from the local `L²` bound: write `u = T + H` on
`B(z₀, 1/2)` with `T = C[χ f]` (Cauchy transform) and `H` holomorphic, and use the mean value
inequality for `H` on `B(z, 1/4)`. -/
theorem tf_pointwise {ψ₀ : ℂ → ℝ} (hψ₀c : Continuous ψ₀) {S : Finset ℂ} {f u : ℂ → ℂ}
    {B K : ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfB : ∀ z, ‖f z‖ * Real.exp (-logPoleWeight ψ₀ S z / 2) ≤ B)
    (hsol : IsWeakDbarSol univ u f) (hK0 : 0 ≤ K) (z₀ : ℂ)
    (hK : ∫⁻ z in ball z₀ 1, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-logPoleWeight ψ₀ S z)) ≤
      ENNReal.ofReal (K * B ^ 2)) :
    ∀ᵐ z, z ∈ ball z₀ (1 / 4) →
      ‖u z‖ * Real.exp (-supBall (logPoleWeight ψ₀ S) 1 z / 2) ≤
        Real.sqrt (54 + 64 * K / Real.pi) * B := by
  set ψ := logPoleWeight ψ₀ S
  have hB0 : 0 ≤ B := le_trans (by positivity) (hfB 0)
  -- the cut-off and the Cauchy transform
  set χ := tfBump z₀
  have hrIn : χ.rIn = 1 / 2 := rfl
  have hrOut : χ.rOut = 3 / 4 := rfl
  set χf : ℂ → ℂ := fun z ↦ ((χ z : ℝ) : ℂ) * f z with hχfdef
  have hχf : ContDiff ℝ (⊤ : ℕ∞) χf := (contDiff_cplx χ.contDiff).mul hf
  have hχfc : HasCompactSupport χf := hfc.mul_left
  have hχfs : tsupport χf ⊆ closedBall z₀ (3 / 4) := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    have hχz : χ z ≠ 0 := fun h ↦ hz (by simp [hχfdef, h])
    have : z ∈ Function.support χ := hχz
    rw [χ.support_eq, hrOut] at this
    exact ball_subset_closedBall this
  set T := cauchyTransform χf
  have hT : IsWeakDbarSol univ T χf := isWeakDbarSol_cauchyTransform hχf.continuous hχfc
  have hD : IsWeakDbarSol (ball z₀ (1 / 2)) (u - T) 0 := by
    refine ((hsol.sub hT).mono (subset_univ _)).congr isOpen_ball fun z hz ↦ ?_
    have : χ z = 1 := χ.one_of_mem_closedBall (by rw [hrIn]; exact ball_subset_closedBall hz)
    simp [hχfdef, this]
  obtain ⟨H, hH, hHae⟩ := hD.exists_holomorphic isOpen_ball
  have hHae' : ∀ᵐ z, z ∈ ball z₀ (1 / 2) → (u - T) z = H z :=
    (ae_restrict_iff' measurableSet_ball).1 hHae
  filter_upwards [hHae'] with z hzH hz
  have hz2 : z ∈ ball z₀ (1 / 2) := ball_subset_ball (by norm_num) hz
  have hzH' := hzH hz2
  set Sz := supBall ψ 1 z
  set M := B * Real.exp (Sz / 2) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨hcb, hbz, hbz1, hbz3⟩ := tf_ball_subsets hz
  have hψle : ∀ ζ ∈ ball z 1, ψ ζ ≤ Sz := fun ζ hζ ↦ tf_le_supBall hψ₀c S hζ
  -- bounds for `f`, `χ f` and `T`
  have hfle : ∀ ζ ∈ ball z 1, ‖f ζ‖ ≤ M := by
    intro ζ hζ
    have h1 : ‖f ζ‖ ≤ B * Real.exp (ψ ζ / 2) := tf_le_mul_exp_of_mul_exp_le (hfB ζ)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [hψle ζ hζ])) hB0)
  have hχfle : ∀ ζ, ‖χf ζ‖ ≤ M := by
    intro ζ
    by_cases hζ : ζ ∈ closedBall z₀ (3 / 4)
    · rw [hχfdef]; dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      calc χ ζ * ‖f ζ‖ ≤ 1 * ‖f ζ‖ :=
            mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
        _ ≤ M := by rw [one_mul]; exact hfle ζ (hcb hζ)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hζ (hχfs h)), norm_zero]; exact hM0
  have hTle : ∀ w ∈ closedBall z₀ (3 / 4), ‖T w‖ ≤ 3 * M := by
    intro w hw
    have := norm_cauchyTransform_le hχfle hχfs hw
    linarith
  -- mean value inequality for `H` on `B(z, 1/4)`
  have hmv := norm_sq_le_lintegral_ball (by norm_num : (0 : ℝ) < 1 / 4) (hH.mono hbz)
  have hHae2 : ∀ᵐ ζ ∂(volume.restrict (ball z (1 / 4))), (u - T) ζ = H ζ :=
    ae_restrict_of_ae_restrict_of_subset hbz hHae
  have hKB : 0 ≤ K * B ^ 2 := mul_nonneg hK0 (sq_nonneg B)
  have hint := tf_lintegral_H_le hHae2 (fun ζ hζ ↦ hψle ζ (ball_subset_ball (by norm_num) hζ))
    (fun ζ hζ ↦ hTle ζ (hbz3 (hbz hζ))) ((lintegral_mono_set hbz1).trans hK)
  -- from `ℝ≥0∞` to `ℝ`
  have hreal : Real.pi * (1 / 4) ^ 2 * ‖H z‖ ^ 2 ≤
      2 * Real.exp Sz * (K * B ^ 2) + 18 * M ^ 2 * (Real.pi * (1 / 4) ^ 2) := by
    have := hmv.trans hint
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) hKB) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by positivity) hKB)
        (by positivity))] at this
    exact this
  have hM2 : M ^ 2 = B ^ 2 * Real.exp Sz := by
    rw [hM, mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have hHz := tf_Hz_aux hM2 hreal
  have hTz : ‖T z‖ ^ 2 ≤ 9 * (B ^ 2 * Real.exp Sz) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hTle z (hbz3 hz2)) 2
    rw [← hM2]; nlinarith
  have e : u z = T z + H z := by rw [← hzH', Pi.sub_apply]; ring
  exact tf_pointwise_arith hK0 hB0 e hHz hTz

/-- A property holding a.e. on every ball `ball a r` holds a.e. (countably many centres). -/
theorem tf_ae_of_forall_ball {p : ℂ → Prop} {r : ℝ} (hr : 0 < r)
    (h : ∀ a : ℂ, ∀ᵐ z, z ∈ ball a r → p z) : ∀ᵐ z, p z := by
  obtain ⟨A, hAc, hAd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hall : ∀ᵐ z, ∀ a ∈ A, z ∈ ball a r → p z := (ae_ball_iff hAc).2 fun a _ ↦ h a
  filter_upwards [hall] with z hz
  obtain ⟨a, haA, hza⟩ := hAd.exists_dist_lt z hr
  exact hz a haA (by rwa [mem_ball])

end Step3

end BOC
