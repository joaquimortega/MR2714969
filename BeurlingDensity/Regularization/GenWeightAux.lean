/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Regularization.RadialAux

/-!
# M01 General Weight Reduction Helpers (`BeurlingDensity.Regularization.GenWeightAux`)

Internal Riesz–Jensen uniform ball, logarithmic integral, and covering helpers for §2 general
weights.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Section 2 remark: reduction of general weights (pp. 249–250) -/

theorem genWeight_singleton_zero {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsGenSubharmonicWeight φ μ) (z : ℂ) : μ {z} = 0 := by
  obtain ⟨C₀', hlogPot⟩ := hφ.bdd_logPot
  set C₀ : ℝ := max C₀' 0
  have hlog_le : ∫⁻ ζ in ball z 1,
      (if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)) ∂μ ≤ ENNReal.ofReal C₀ :=
    (hlogPot z).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  by_contra hnz
  have htop : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal C₀ := by
    calc (⊤ : ℝ≥0∞) = (⊤ : ℝ≥0∞) * μ {z} := (ENNReal.top_mul hnz).symm
      _ = ∫⁻ _ in {z}, (⊤ : ℝ≥0∞) ∂μ := (setLIntegral_const {z} ⊤).symm
      _ = ∫⁻ ζ in {z}, (if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)) ∂μ := by
          refine setLIntegral_congr_fun (measurableSet_singleton z) (fun ζ hζ ↦ ?_)
          simp [mem_singleton_iff.1 hζ]
      _ ≤ ∫⁻ ζ in ball z 1,
            (if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)) ∂μ :=
          lintegral_mono_set (singleton_subset_iff.2 (mem_ball_self one_pos))
      _ ≤ ENNReal.ofReal C₀ := hlog_le
  exact not_top_lt (htop.trans_lt ENNReal.ofReal_lt_top)

theorem genWeight_halfBall_le {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsGenSubharmonicWeight φ μ) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ z : ℂ, μ (ball z (1 / 2)) ≤ ENNReal.ofReal A₀ := by
  obtain ⟨C₀', hlogPot⟩ := hφ.bdd_logPot
  set C₀ : ℝ := max C₀' 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ / Real.log 2, div_nonneg hC₀ hlog2.le, fun z ↦ ?_⟩
  have hμS : μ (ball z (1 / 2)) = μ (ball z (1 / 2) \ {z}) :=
    (measure_sdiff_null (genWeight_singleton_zero hφ z)).symm
  have hS_meas : MeasurableSet (ball z (1 / 2) \ {z}) :=
    measurableSet_ball.diff (measurableSet_singleton z)
  have hS_sub : ball z (1 / 2) \ {z} ⊆ ball z 1 :=
    sdiff_subset.trans (ball_subset_ball (by norm_num))
  have hlog_le : ∫⁻ ζ in ball z 1,
      (if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)) ∂μ ≤ ENNReal.ofReal C₀ :=
    (hlogPot z).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hmul : ENNReal.ofReal (Real.log 2) * μ (ball z (1 / 2)) ≤
      ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (C₀ / Real.log 2) := by
    calc ENNReal.ofReal (Real.log 2) * μ (ball z (1 / 2))
        = ∫⁻ _ in ball z (1 / 2) \ {z}, ENNReal.ofReal (Real.log 2) ∂μ := by
          rw [hμS, setLIntegral_const]
      _ ≤ ∫⁻ ζ in ball z (1 / 2) \ {z},
            (if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)) ∂μ := by
          refine setLIntegral_mono_ae' hS_meas (ae_of_all _ fun ζ hζ ↦ ?_)
          have hne : ζ ≠ z := hζ.2
          have hdz : 0 < dist z ζ := dist_pos.2 hne.symm
          have hlt : dist z ζ < 1 / 2 := by simpa [dist_comm] using mem_ball.1 hζ.1
          have h2lt : (2 : ℝ) ≤ (dist z ζ)⁻¹ := by
            rw [le_inv_comm₀ (by norm_num) hdz]; linarith
          simp only [hne, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by norm_num) h2lt)
      _ ≤ ∫⁻ ζ in ball z 1,
            (if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)) ∂μ :=
          lintegral_mono_set hS_sub
      _ ≤ ENNReal.ofReal C₀ := hlog_le
      _ = ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (C₀ / Real.log 2) := by
          rw [← ENNReal.ofReal_mul hlog2.le, mul_div_cancel₀ _ hlog2.ne']
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hlog2).ne'
    ENNReal.ofReal_ne_top).1 hmul

theorem genWeight_ball_le {μ : Measure ℂ} {A₀ ρ : ℝ} (hA₀ : 0 ≤ A₀)
    (hhalf : ∀ z : ℂ, μ (ball z (1 / 2)) ≤ ENNReal.ofReal A₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, μ (ball z ρ) ≤ ENNReal.ofReal K := by
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : ℂ) ρ).elim_finite_subcover
    (fun x ↦ ball x (1 / 2)) (fun _ ↦ isOpen_ball)
    (fun y _ ↦ mem_iUnion.2 ⟨y, mem_ball_self (by norm_num)⟩)
  refine ⟨(s.card : ℝ) * A₀, mul_nonneg (Nat.cast_nonneg _) hA₀, fun z ↦ ?_⟩
  have hsub : ball z ρ ⊆ ⋃ x ∈ s, ball (z + x) (1 / 2) := fun w hw ↦ by
    have hw0 : w - z ∈ closedBall (0 : ℂ) ρ := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 hw).le
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hs hw0)
    obtain ⟨hxs, hwx⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hxs, ?_⟩⟩
    rw [mem_ball, dist_eq_norm] at hwx ⊢
    simpa [sub_sub] using hwx
  calc μ (ball z ρ) ≤ μ (⋃ x ∈ s, ball (z + x) (1 / 2)) := measure_mono hsub
    _ ≤ ∑ x ∈ s, μ (ball (z + x) (1 / 2)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ s, ENNReal.ofReal A₀ := Finset.sum_le_sum fun x _ ↦ hhalf (z + x)
    _ = ENNReal.ofReal ((s.card : ℝ) * A₀) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- Layer-cake identity: `μ(D(z,t))/t` as a lower integral of `t⁻¹` over the ball of radius `R₀`. -/
private lemma ofReal_toReal_div_eq_lintegral {μ : Measure ℂ} (z : ℂ) {R₀ t : ℝ}
    (hμR_fin : μ (ball z R₀) < ∞) (ht : t ∈ Ioo 0 R₀) :
    ENNReal.ofReal ((μ (ball z t)).toReal / t) =
      ∫⁻ ζ in ball z R₀, (if dist z ζ < t then ENNReal.ofReal t⁻¹ else 0) ∂μ := by
  have hfin_t : μ (ball z t) ≠ ∞ :=
    ((measure_mono (ball_subset_ball ht.2.le)).trans_lt hμR_fin).ne
  rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin_t]
  have hset : (fun ζ : ℂ ↦ if dist z ζ < t then ENNReal.ofReal t⁻¹ else 0) =
      (ball z t).indicator (fun _ ↦ ENNReal.ofReal t⁻¹) := by
    ext ζ; by_cases hζ : ζ ∈ ball z t
    · have hlt : dist z ζ < t := by simpa [mem_ball, dist_comm] using hζ
      simp [hζ, hlt]
    · have hnot : ¬ dist z ζ < t := fun h ↦ hζ (by simpa [mem_ball, dist_comm] using h)
      simp [hζ, hnot]
  rw [setLIntegral_congr_fun measurableSet_ball (fun ζ _ ↦ congrFun hset ζ),
    lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.2 (ball_subset_ball ht.2.le), setLIntegral_const, mul_comm]

/-- `∫₀^{R₀} 1_{d < t} t⁻¹ dt = log R₀ + log d⁻¹` for `0 < d < R₀`. -/
private lemma lintegral_Ioo_ite_inv {d R₀ : ℝ} (hd : 0 < d) (hR₀ : 0 < R₀) (hdR : d < R₀) :
    (∫⁻ t in Ioo 0 R₀, if d < t then ENNReal.ofReal t⁻¹ else 0) =
      ENNReal.ofReal (Real.log R₀ + Real.log d⁻¹) := by
  have hsplit : (∫⁻ t in Ioo 0 R₀, if d < t then ENNReal.ofReal t⁻¹ else 0) =
      ∫⁻ t in Ioo d R₀, ENNReal.ofReal t⁻¹ := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht1 : t ∈ Ioo d R₀
    · have ht0 : t ∈ Ioo 0 R₀ := ⟨hd.trans ht1.1, ht1.2⟩
      simp [ht1, ht0, ht1.1]
    · by_cases ht0 : t ∈ Ioo 0 R₀
      · have hnot : ¬ d < t := fun h ↦ ht1 ⟨h, ht0.2⟩
        simp [ht1, ht0, hnot]
      · simp [ht1, ht0]
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo d R₀) :=
    ((continuousOn_id (s := Icc d R₀)).inv₀ fun t ht ↦
      (hd.trans_le ht.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hval : ∫ t in Ioo d R₀, t⁻¹ = Real.log R₀ + Real.log d⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hdR.le,
      integral_inv_of_pos hd hR₀, div_eq_mul_inv, Real.log_mul hR₀.ne' (inv_ne_zero hd.ne')]
  rw [hsplit, ← hval]
  exact (ofReal_integral_eq_lintegral_ofReal hint_inv (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inv_nonneg.2 (hd.trans ht.1).le)).symm

/-- Pointwise bound of `log R₀ + log d⁻¹` by the logarithmic potential integrand. -/
private lemma ofReal_log_add_le_indicator {z ζ : ℂ} (R₀ : ℝ) (hζz : ζ ≠ z) :
    ENNReal.ofReal (Real.log R₀ + Real.log (dist z ζ)⁻¹) ≤
      ENNReal.ofReal (max (Real.log R₀) 0) + (ball z 1).indicator
        (fun ζ ↦ if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)) ζ := by
  have hd : 0 < dist z ζ := dist_pos.2 hζz.symm
  by_cases hζ1 : ζ ∈ ball z 1
  · have hd1 : dist z ζ < 1 := by simpa [mem_ball, dist_comm] using hζ1
    have hlog_inv_nn : 0 ≤ Real.log (dist z ζ)⁻¹ :=
      Real.log_nonneg ((one_lt_inv₀ hd).2 hd1).le
    calc ENNReal.ofReal (Real.log R₀ + Real.log (dist z ζ)⁻¹)
        ≤ ENNReal.ofReal (max (Real.log R₀) 0 + Real.log (dist z ζ)⁻¹) :=
          ENNReal.ofReal_le_ofReal (add_le_add (le_max_left _ _) le_rfl)
      _ = ENNReal.ofReal (max (Real.log R₀) 0) + ENNReal.ofReal (Real.log (dist z ζ)⁻¹) :=
          ENNReal.ofReal_add (le_max_right _ _) hlog_inv_nn
      _ = _ := by simp [hζ1, hζz]
  · have hd1 : 1 ≤ dist z ζ := by
      rw [mem_ball, dist_comm, not_lt] at hζ1; exact hζ1
    have hlog_inv_np : Real.log (dist z ζ)⁻¹ ≤ 0 :=
      Real.log_nonpos (inv_nonneg.2 hd.le) (inv_le_one_of_one_le₀ hd1)
    calc ENNReal.ofReal (Real.log R₀ + Real.log (dist z ζ)⁻¹)
        ≤ ENNReal.ofReal (max (Real.log R₀) 0) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_max_left (Real.log R₀) 0])
      _ ≤ _ := le_self_add

/-- From a lower-integral bound on `μ(D(z,t))/t` to integrability and a bound on the integral. -/
private lemma integrableOn_div_and_le_of_lintegral_le {μ : Measure ℂ} [IsLocallyFiniteMeasure μ]
    (z : ℂ) {R₀ B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hlint_le : ∫⁻ t in Ioo 0 R₀, ENNReal.ofReal ((μ (ball z t)).toReal / t) ≤
      ENNReal.ofReal B₀) :
    IntegrableOn (fun t : ℝ ↦ (μ (ball z t)).toReal / t) (Ioo 0 R₀) ∧
      ∫ t in Ioo 0 R₀, (μ (ball z t)).toReal / t ≤ B₀ := by
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ (μ (ball z t)).toReal / t)
      (volume.restrict (Ioo 0 R₀)) :=
    ((monotone_toReal_measure_ball (μ := μ) z).measurable.div measurable_id).aestronglyMeasurable
  have hint : IntegrableOn (fun t : ℝ ↦ (μ (ball z t)).toReal / t) (Ioo 0 R₀) := by
    refine ⟨haesm, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t : ℝ ↦ ‖(μ (ball z t)).toReal / t‖ₑ) =ᵐ[volume.restrict (Ioo 0 R₀)]
        fun t ↦ ENNReal.ofReal ((μ (ball z t)).toReal / t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ht.1.le)]
    rw [lintegral_congr_ae heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal_int : ENNReal.ofReal (∫ t in Ioo 0 R₀, (μ (ball z t)).toReal / t) =
      ∫⁻ t in Ioo 0 R₀, ENNReal.ofReal ((μ (ball z t)).toReal / t) :=
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_ae (ae_of_all _ fun t ↦ by
        rcases le_or_gt t 0 with ht0 | ht0
        · simp [ball_eq_empty.2 ht0]
        · exact div_nonneg ENNReal.toReal_nonneg ht0.le))
  exact (ENNReal.ofReal_le_ofReal_iff hB₀).1 (hofReal_int.symm ▸ hlint_le)

theorem genWeight_logIntegral_bound {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsGenSubharmonicWeight φ μ) {R₀ K₀ : ℝ} (hR₀ : 0 < R₀) (hK₀_nn : 0 ≤ K₀)
    (hK₀ : ∀ z : ℂ, μ (ball z R₀) ≤ ENNReal.ofReal K₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ,
      IntegrableOn (fun t : ℝ ↦ (μ (ball z t)).toReal / t) (Ioo 0 R₀) ∧
      (2 / Real.pi) * ∫ t in Ioo 0 R₀, (μ (ball z t)).toReal / t ≤ B := by
  have : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  obtain ⟨C₀', hlogPot⟩ := hφ.bdd_logPot
  set C₀ : ℝ := max C₀' 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  set B₀ : ℝ := max (Real.log R₀) 0 * K₀ + C₀
  have hB₀ : 0 ≤ B₀ := add_nonneg (mul_nonneg (le_max_right _ _) hK₀_nn) hC₀
  refine ⟨(2 / Real.pi) * B₀, mul_nonneg (by positivity) hB₀, fun z ↦ ?_⟩
  have hμR_fin : μ (ball z R₀) < ∞ := (hK₀ z).trans_lt ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (μ.restrict (ball z R₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμR_fin⟩
  let g : ℂ → ℝ≥0∞ := fun ζ ↦ if ζ = z then ∞ else ENNReal.ofReal (Real.log (dist z ζ)⁻¹)
  have hlint_le : ∫⁻ t in Ioo 0 R₀, ENNReal.ofReal ((μ (ball z t)).toReal / t) ≤
      ENNReal.ofReal B₀ := by
    rw [setLIntegral_congr_fun measurableSet_Ioo
      (fun t ht ↦ ofReal_toReal_div_eq_lintegral z hμR_fin ht)]
    have hm_prod : Measurable (fun p : ℝ × ℂ ↦
        if dist z p.2 < p.1 then ENNReal.ofReal p.1⁻¹ else 0) :=
      Measurable.ite (isOpen_lt (continuous_dist.comp (continuous_const.prodMk continuous_snd))
        continuous_fst).measurableSet
        (ENNReal.measurable_ofReal.comp measurable_fst.inv) measurable_const
    rw [lintegral_lintegral_swap hm_prod.aemeasurable]
    have hlog_le : ∫⁻ ζ in ball z 1, g ζ ∂μ ≤ ENNReal.ofReal C₀ :=
      (hlogPot z).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hae_bound : ∀ᵐ ζ ∂(μ.restrict (ball z R₀)),
        (∫⁻ t in Ioo 0 R₀, if dist z ζ < t then ENNReal.ofReal t⁻¹ else 0) ≤
          ENNReal.ofReal (max (Real.log R₀) 0) + (ball z 1).indicator g ζ := by
      have hne : ∀ᵐ ζ ∂(μ.restrict (ball z R₀)), ζ ≠ z :=
        ae_restrict_of_ae (ae_iff.2 (by simpa using genWeight_singleton_zero hφ z))
      filter_upwards [ae_restrict_mem measurableSet_ball, hne] with ζ hζR hζz
      have hd : 0 < dist z ζ := dist_pos.2 hζz.symm
      have hdR : dist z ζ < R₀ := by simpa [mem_ball, dist_comm] using hζR
      rw [lintegral_Ioo_ite_inv hd hR₀ hdR]
      exact ofReal_log_add_le_indicator R₀ hζz
    calc ∫⁻ ζ in ball z R₀, (∫⁻ t in Ioo 0 R₀, if dist z ζ < t then ENNReal.ofReal t⁻¹ else 0) ∂μ
        ≤ ∫⁻ ζ in ball z R₀, (ENNReal.ofReal (max (Real.log R₀) 0) + (ball z 1).indicator g ζ) ∂μ :=
          lintegral_mono_ae hae_bound
      _ = (∫⁻ _ in ball z R₀, ENNReal.ofReal (max (Real.log R₀) 0) ∂μ) +
            ∫⁻ ζ in ball z R₀, (ball z 1).indicator g ζ ∂μ :=
          lintegral_add_left measurable_const _
      _ ≤ ENNReal.ofReal (max (Real.log R₀) 0) * μ (ball z R₀) + ∫⁻ ζ in ball z 1, g ζ ∂μ := by
          rw [setLIntegral_const (ball z R₀) (ENNReal.ofReal (max (Real.log R₀) 0))]
          refine add_le_add le_rfl ?_
          conv_rhs => rw [← lintegral_indicator measurableSet_ball]
          exact setLIntegral_le_lintegral (ball z R₀) ((ball z 1).indicator g)
      _ ≤ ENNReal.ofReal (max (Real.log R₀) 0) * ENNReal.ofReal K₀ + ENNReal.ofReal C₀ :=
          add_le_add (mul_le_mul_of_nonneg_left (hK₀ z) bot_le) hlog_le
      _ = ENNReal.ofReal B₀ := by
          rw [← ENNReal.ofReal_mul (le_max_right _ _),
            ← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hK₀_nn) hC₀]
  obtain ⟨hint, hint_le⟩ := integrableOn_div_and_le_of_lintegral_le z hB₀ hlint_le
  exact ⟨hint, mul_le_mul_of_nonneg_left hint_le (by positivity)⟩

/-- The grid point `z + 3R (i + j I)` of the lattice `3R ℤ²` centred at `z`. -/
private def gridPt (z : ℂ) (R : ℝ) (p : ℤ × ℤ) : ℂ :=
  z + (⟨3 * R * (p.1 : ℝ), 3 * R * (p.2 : ℝ)⟩ : ℂ)

/-- Grid points with indices in `[-N, N]²` lie within `6 R N` of the centre. -/
private lemma dist_gridPt_le {z : ℂ} {R : ℝ} (hR : 0 < R) {N : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) :
    dist (gridPt z R p) z ≤ 6 * R * N := by
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  rw [Finset.mem_Icc] at hp1 hp2
  have h1abs : |(p.1 : ℝ)| ≤ N := abs_le.2
    ⟨by exact_mod_cast hp1.1, by exact_mod_cast hp1.2⟩
  have h2abs : |(p.2 : ℝ)| ≤ N := abs_le.2
    ⟨by exact_mod_cast hp2.1, by exact_mod_cast hp2.2⟩
  have heq : (⟨3 * R * (p.1 : ℝ), 3 * R * (p.2 : ℝ)⟩ : ℂ) =
      (3 * R * (p.1 : ℝ) : ℂ) + (3 * R * (p.2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [dist_eq_norm, show gridPt z R p - z = ⟨3 * R * (p.1 : ℝ), 3 * R * (p.2 : ℝ)⟩ by
    simp [gridPt], heq]
  calc ‖(3 * R * (p.1 : ℝ) : ℂ) + (3 * R * (p.2 : ℝ) : ℂ) * I‖
      ≤ ‖(3 * R * (p.1 : ℝ) : ℂ)‖ + ‖(3 * R * (p.2 : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |3 * R * (p.1 : ℝ)| + |3 * R * (p.2 : ℝ)| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
    _ = 3 * R * |(p.1 : ℝ)| + 3 * R * |(p.2 : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * R),
          abs_mul, abs_of_pos (by positivity : 0 < 3 * R)]
    _ ≤ 3 * R * N + 3 * R * N := by gcongr
    _ = 6 * R * N := by ring

/-- Distinct grid points are at distance at least `3R`. -/
private lemma three_mul_le_dist_gridPt {z : ℂ} {R : ℝ} (hR : 0 < R) {p₁ p₂ : ℤ × ℤ}
    (hpne : p₁ ≠ p₂) : 3 * R ≤ dist (gridPt z R p₁) (gridPt z R p₂) := by
  have hsub : gridPt z R p₁ - gridPt z R p₂ =
      ⟨3 * R * ((p₁.1 - p₂.1 : ℤ) : ℝ), 3 * R * ((p₁.2 - p₂.2 : ℤ) : ℝ)⟩ := by
    apply Complex.ext <;> simp [gridPt] <;> ring
  have hcases : (1 : ℝ) ≤ |((p₁.1 - p₂.1 : ℤ) : ℝ)| ∨
      (1 : ℝ) ≤ |((p₁.2 - p₂.2 : ℤ) : ℝ)| := by
    by_contra hnot
    push Not at hnot
    have h1 : p₁.1 = p₂.1 := by
      have hlt := abs_lt.1 hnot.1
      have ha : (-1 : ℤ) < p₁.1 - p₂.1 := by exact_mod_cast hlt.1
      have hb : p₁.1 - p₂.1 < (1 : ℤ) := by exact_mod_cast hlt.2
      omega
    have h2 : p₁.2 = p₂.2 := by
      have hlt := abs_lt.1 hnot.2
      have ha : (-1 : ℤ) < p₁.2 - p₂.2 := by exact_mod_cast hlt.1
      have hb : p₁.2 - p₂.2 < (1 : ℤ) := by exact_mod_cast hlt.2
      omega
    exact hpne (Prod.ext h1 h2)
  rw [dist_eq_norm, hsub]
  rcases hcases with hc1 | hc2
  · calc 3 * R ≤ 3 * R * |((p₁.1 - p₂.1 : ℤ) : ℝ)| := le_mul_of_one_le_right (by positivity) hc1
      _ = |(⟨3 * R * ((p₁.1 - p₂.1 : ℤ) : ℝ),
          3 * R * ((p₁.2 - p₂.2 : ℤ) : ℝ)⟩ : ℂ).re| := by
          simp [abs_mul, abs_of_pos (by positivity : 0 < 3 * R)]
      _ ≤ ‖(⟨3 * R * ((p₁.1 - p₂.1 : ℤ) : ℝ),
          3 * R * ((p₁.2 - p₂.2 : ℤ) : ℝ)⟩ : ℂ)‖ := Complex.abs_re_le_norm _
  · calc 3 * R ≤ 3 * R * |((p₁.2 - p₂.2 : ℤ) : ℝ)| := le_mul_of_one_le_right (by positivity) hc2
      _ = |(⟨3 * R * ((p₁.1 - p₂.1 : ℤ) : ℝ),
          3 * R * ((p₁.2 - p₂.2 : ℤ) : ℝ)⟩ : ℂ).im| := by
          simp [abs_mul, abs_of_pos (by positivity : 0 < 3 * R)]
      _ ≤ ‖(⟨3 * R * ((p₁.1 - p₂.1 : ℤ) : ℝ),
          3 * R * ((p₁.2 - p₂.2 : ℤ) : ℝ)⟩ : ℂ)‖ := Complex.abs_im_le_norm _

/-- With `N = ⌊(r - R₀ - R)/(6R)⌋`, one has `r/(12 R) ≤ N` for `r ≥ 2(R₀ + 9R)`. -/
private lemma le_natFloor_grid {R R₀ r : ℝ} (hR : 0 < R) (hr1 : 2 * (R₀ + 9 * R) ≤ r) :
    r / (12 * R) ≤ (⌊(r - R₀ - R) / (6 * R)⌋₊ : ℝ) := by
  have hlt : (r - R₀ - R) / (6 * R) < (⌊(r - R₀ - R) / (6 * R)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h1 : r / (12 * R) ≤ (r - R₀ - R) / (6 * R) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have hdiv : (r / (12 * R) + 1) * (6 * R) = r / 2 + 6 * R := by
      field_simp [hR.ne']; ring
    rw [hdiv]; linarith
  linarith

/-- The grid cardinality bound `(r/(12R))² ≤ (2N+1)²`. -/
private lemma sq_le_card_grid {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r) {N : ℕ}
    (hN_ge : r / (12 * R) ≤ (N : ℝ)) :
    (r / (12 * R)) ^ 2 ≤
      ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).card : ℝ) := by
  have hcard_eq : ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).card : ℝ) =
      (2 * (N : ℝ) + 1) ^ 2 := by
    simp only [Finset.card_product, Int.card_Icc]
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    push_cast [this]; ring
  rw [hcard_eq]
  have hr_div : 0 ≤ r / (12 * R) := by positivity
  exact pow_le_pow_left₀ hr_div (by linarith) 2

theorem genWeight_lower_quad {μ : Measure ℂ} {R c R₀ : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hR₀ : 0 < R₀)
    (hpos_ball : ∀ z : ℂ, ENNReal.ofReal c ≤ μ (ball z R)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ r in atTop, ∀ z : ℂ,
      ENNReal.ofReal (c₁ * r ^ 2) ≤ μ (ball z (r - R₀)) := by
  refine ⟨c / (144 * R ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (2 * (R₀ + 9 * R)) (R₀ + 9 * R))] with r hr z
  have hr1 : 2 * (R₀ + 9 * R) ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 ≤ r := by linarith
  set N : ℕ := ⌊(r - R₀ - R) / (6 * R)⌋₊
  have hN_ge : r / (12 * R) ≤ (N : ℝ) := le_natFloor_grid hR hr1
  have hN_le : 6 * R * (N : ℝ) ≤ r - R₀ - R := by
    have h6R : (0 : ℝ) < 6 * R := by positivity
    have hfl := Nat.floor_le (div_nonneg (by linarith) h6R.le : 0 ≤ (r - R₀ - R) / (6 * R))
    rw [le_div_iff₀ h6R] at hfl
    linarith
  set S : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  have hw_sub : ∀ p ∈ S, ball (gridPt z R p) R ⊆ ball z (r - R₀) := fun p hp x hx ↦ by
    have hdist_wz := dist_gridPt_le (z := z) hR hp
    rw [mem_ball] at hx ⊢
    exact (dist_triangle x (gridPt z R p) z).trans_lt (by linarith)
  have hdisj : (S : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ ball (gridPt z R p) R) :=
    fun p₁ _ p₂ _ hpne ↦ Metric.ball_disjoint_ball
      (by linarith [three_mul_le_dist_gridPt (z := z) hR hpne])
  have hcard := sq_le_card_grid hR hr0 hN_ge
  calc ENNReal.ofReal (c / (144 * R ^ 2) * r ^ 2)
      = ENNReal.ofReal ((r / (12 * R)) ^ 2 * c) := by congr 1; ring
    _ = ENNReal.ofReal ((r / (12 * R)) ^ 2) * ENNReal.ofReal c :=
        ENNReal.ofReal_mul (sq_nonneg _)
    _ ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal c := by
        refine mul_le_mul_of_nonneg_right ?_ bot_le
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard
    _ ≤ ∑ p ∈ S, μ (ball (gridPt z R p) R) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun p _ ↦ hpos_ball _
    _ = μ (⋃ p ∈ S, ball (gridPt z R p) R) :=
        (measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)).symm
    _ ≤ μ (ball z (r - R₀)) := measure_mono (iUnion₂_subset hw_sub)

/-- Internal helper definition. -/
noncomputable def halfCell (p : ℤ × ℤ) : Set ℂ :=
  {u : ℂ | (p.1 : ℝ) / 2 ≤ u.re ∧ u.re < ((p.1 : ℝ) + 1) / 2 ∧
    (p.2 : ℝ) / 2 ≤ u.im ∧ u.im < ((p.2 : ℝ) + 1) / 2}

theorem measurableSet_halfCell (p : ℤ × ℤ) : MeasurableSet (halfCell p) := by
  have heq : halfCell p =
      (Complex.reCLM ⁻¹' Ico ((p.1 : ℝ) / 2) (((p.1 : ℝ) + 1) / 2)) ∩
      (Complex.imCLM ⁻¹' Ico ((p.2 : ℝ) / 2) (((p.2 : ℝ) + 1) / 2)) := by
    ext u; simp [halfCell, mem_Ico, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ico.preimage Complex.continuous_im.measurable)

theorem volume_halfCell (p : ℤ × ℤ) : volume (halfCell p) = ENNReal.ofReal (1 / 4) := by
  have heq : halfCell p =
      Complex.measurableEquivRealProd ⁻¹'
        (Ico ((p.1 : ℝ) / 2) (((p.1 : ℝ) + 1) / 2) ×ˢ
          Ico ((p.2 : ℝ) / 2) (((p.2 : ℝ) + 1) / 2)) := by
    ext u; simp [halfCell, mem_prod, mem_Ico, and_assoc]
  rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have h1 : ((p.1 : ℝ) + 1) / 2 - (p.1 : ℝ) / 2 = 1 / 2 := by ring
  have h2 : ((p.2 : ℝ) + 1) / 2 - (p.2 : ℝ) / 2 = 1 / 2 := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Centre of the half-cell `halfCell p`. -/
private def cellCenter (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ) / 2 + 1 / 4, (p.2 : ℝ) / 2 + 1 / 4⟩

/-- Points of `halfCell p` are within `1/2` of its centre. -/
private lemma norm_sub_cellCenter_lt (p : ℤ × ℤ) {u : ℂ} (hu : u ∈ halfCell p) :
    ‖u - cellCenter p‖ < 1 / 2 := by
  have hre : |u.re - ((p.1 : ℝ) / 2 + 1 / 4)| ≤ 1 / 4 := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2.1]
  have him : |u.im - ((p.2 : ℝ) / 2 + 1 / 4)| ≤ 1 / 4 := by
    rw [abs_le]; constructor <;> linarith [hu.2.2.1, hu.2.2.2]
  have hsq : ‖u - cellCenter p‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : (u - cellCenter p).re ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      simpa [cellCenter, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 : (u - cellCenter p).im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      simpa [cellCenter, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 hsq

/-- The half-cells whose centres lie in the annulus `r - R₀ - 1/2 < ‖·‖ < r + R₀ + 1/2`. -/
private noncomputable def annulusCells (r R₀ : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-⌈2 * (r + R₀ + 1)⌉) ⌈2 * (r + R₀ + 1)⌉ ×ˢ
    Finset.Icc (-⌈2 * (r + R₀ + 1)⌉) ⌈2 * (r + R₀ + 1)⌉).filter
    (fun p ↦ r - R₀ - 1 / 2 < ‖cellCenter p‖ ∧ ‖cellCenter p‖ < r + R₀ + 1 / 2)

/-- The annulus `D(z, r + R₀) \ D(z, r - R₀)` is covered by the half-cells of `annulusCells`. -/
private lemma annulus_subset_cells (z : ℂ) (r R₀ : ℝ) :
    ball z (r + R₀) \ ball z (r - R₀) ⊆
      ⋃ p ∈ annulusCells r R₀, {w : ℂ | w - z ∈ halfCell p} := fun w hw ↦ by
  obtain ⟨hw_in, hw_out⟩ := hw
  rw [mem_ball, dist_eq_norm] at hw_in
  rw [mem_ball, dist_eq_norm, not_lt] at hw_out
  set M : ℤ := ⌈2 * (r + R₀ + 1)⌉
  set p : ℤ × ℤ := (⌊2 * (w - z).re⌋, ⌊2 * (w - z).im⌋)
  have hwp : w - z ∈ halfCell p := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := Int.floor_le (2 * (w - z).re); linarith
    · have := Int.lt_floor_add_one (2 * (w - z).re); linarith
    · have := Int.floor_le (2 * (w - z).im); linarith
    · have := Int.lt_floor_add_one (2 * (w - z).im); linarith
  have hdist_c : ‖(w - z) - cellCenter p‖ < 1 / 2 := norm_sub_cellCenter_lt p hwp
  have hctr_lt : ‖cellCenter p‖ < r + R₀ + 1 / 2 := by
    have := norm_sub_norm_le (cellCenter p) (w - z)
    rw [norm_sub_rev (cellCenter p)] at this
    linarith
  have hctr_gt : r - R₀ - 1 / 2 < ‖cellCenter p‖ := by
    have := norm_sub_norm_le (w - z) (cellCenter p)
    linarith
  have hM : 2 * (r + R₀ + 1) ≤ M := Int.le_ceil _
  have hp1 : p.1 ∈ Finset.Icc (-M) M := by
    have hre := (Complex.abs_re_le_norm (cellCenter p)).trans hctr_lt.le
    rw [Finset.mem_Icc]
    have hle : |((p.1 : ℝ) / 2 + 1 / 4)| ≤ r + R₀ + 1 / 2 := by simpa [cellCenter] using hre
    rw [abs_le] at hle
    constructor
    · exact_mod_cast (by linarith : (-M : ℝ) ≤ p.1)
    · exact_mod_cast (by linarith : (p.1 : ℝ) ≤ M)
  have hp2 : p.2 ∈ Finset.Icc (-M) M := by
    have him := (Complex.abs_im_le_norm (cellCenter p)).trans hctr_lt.le
    rw [Finset.mem_Icc]
    have hle : |((p.2 : ℝ) / 2 + 1 / 4)| ≤ r + R₀ + 1 / 2 := by simpa [cellCenter] using him
    rw [abs_le] at hle
    constructor
    · exact_mod_cast (by linarith : (-M : ℝ) ≤ p.2)
    · exact_mod_cast (by linarith : (p.2 : ℝ) ≤ M)
  exact mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨hp1, hp2⟩, hctr_gt, hctr_lt⟩, hwp⟩⟩

/-- Distinct half-cells are disjoint. -/
private lemma pairwiseDisjoint_halfCell (S : Set (ℤ × ℤ)) : S.PairwiseDisjoint halfCell := by
  intro p₁ _ p₂ _ hpne
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro u hu1 hu2
  have hcases : p₁.1 < p₂.1 ∨ p₂.1 < p₁.1 ∨ p₁.2 < p₂.2 ∨ p₂.2 < p₁.2 := by
    by_contra hnot
    push Not at hnot
    exact hpne (Prod.ext (le_antisymm hnot.2.1 hnot.1) (le_antisymm hnot.2.2.2 hnot.2.2.1))
  rcases hcases with h | h | h | h
  · have : (p₁.1 : ℝ) + 1 ≤ p₂.1 := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [hu1.2.1, hu2.1]
  · have : (p₂.1 : ℝ) + 1 ≤ p₁.1 := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [hu2.2.1, hu1.1]
  · have : (p₁.2 : ℝ) + 1 ≤ p₂.2 := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [hu1.2.2.2, hu2.2.2.1]
  · have : (p₂.2 : ℝ) + 1 ≤ p₁.2 := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [hu2.2.2.2, hu1.2.2.1]

/-- Area count: the number of half-cells in `annulusCells r R₀` is at most `16 π (R₀+1) r`. -/
private lemma card_annulusCells_le {r R₀ : ℝ} (hR₀ : 0 < R₀) (hr : R₀ + 1 < r) :
    ((annulusCells r R₀).card : ℝ≥0∞) ≤ ENNReal.ofReal (16 * Real.pi * (R₀ + 1) * r) := by
  have hr0 : 0 < r := by linarith
  set S := annulusCells r R₀
  have hcell_sub : ∀ p ∈ S, halfCell p ⊆ ball 0 (r + R₀ + 1) \ ball 0 (r - R₀ - 1) := by
    intro p hp u hu
    obtain ⟨_, hgt, hlt⟩ := Finset.mem_filter.1 hp
    have hdc := norm_sub_cellCenter_lt p hu
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      calc ‖u‖ ≤ ‖u - cellCenter p‖ + ‖cellCenter p‖ := norm_le_norm_sub_add u (cellCenter p)
        _ < r + R₀ + 1 := by linarith
    · rw [mem_ball_zero_iff, not_lt]
      have := norm_sub_norm_le (cellCenter p) u
      rw [norm_sub_rev] at this
      linarith
  have hvol_S : (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / 4) ≤
      ENNReal.ofReal (4 * Real.pi * (R₀ + 1) * r) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / 4)
        = ∑ _ ∈ S, ENNReal.ofReal (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ S, volume (halfCell p) := Finset.sum_congr rfl fun p _ ↦ (volume_halfCell p).symm
      _ = volume (⋃ p ∈ S, halfCell p) :=
          (measure_biUnion_finset (pairwiseDisjoint_halfCell _)
            (fun p _ ↦ measurableSet_halfCell p)).symm
      _ ≤ volume (ball 0 (r + R₀ + 1) \ ball 0 (r - R₀ - 1)) :=
          measure_mono (iUnion₂_subset hcell_sub)
      _ = ENNReal.ofReal (4 * Real.pi * (R₀ + 1) * r) := by
          have hsub : ball (0 : ℂ) (r - R₀ - 1) ⊆ ball 0 (r + R₀ + 1) :=
            ball_subset_ball (by linarith)
          rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
            BOC.volume_ball_complex 0 (by linarith), BOC.volume_ball_complex 0 (by linarith),
            ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (sq_nonneg _))]
          congr 1; ring
  have h4 : ENNReal.ofReal (1 / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have h4t : ENNReal.ofReal (1 / 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / 4) ≤
      ENNReal.ofReal (16 * Real.pi * (R₀ + 1) * r) * ENNReal.ofReal (1 / 4) := by
    refine hvol_S.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  exact (ENNReal.mul_le_mul_iff_left h4 h4t).1 h1

theorem genWeight_annulus_upper {μ : Measure ℂ} {A₀ R₀ : ℝ} (hA₀ : 0 ≤ A₀) (hR₀ : 0 < R₀)
    (hhalf : ∀ z : ℂ, μ (ball z (1 / 2)) ≤ ENNReal.ofReal A₀) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ r in atTop, ∀ z : ℂ,
      μ (ball z (r + R₀) \ ball z (r - R₀)) ≤ ENNReal.ofReal (C₂ * r) := by
  refine ⟨16 * Real.pi * (R₀ + 1) * (A₀ + 1), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (R₀ + 1)] with r hr z
  have hr0 : 0 < r := by linarith
  have hcard_le := card_annulusCells_le hR₀ hr
  calc μ (ball z (r + R₀) \ ball z (r - R₀))
      ≤ μ (⋃ p ∈ annulusCells r R₀, {w : ℂ | w - z ∈ halfCell p}) :=
        measure_mono (annulus_subset_cells z r R₀)
    _ ≤ ∑ p ∈ annulusCells r R₀, μ {w : ℂ | w - z ∈ halfCell p} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ annulusCells r R₀, ENNReal.ofReal A₀ := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hsub : {w : ℂ | w - z ∈ halfCell p} ⊆ ball (z + cellCenter p) (1 / 2) :=
          fun w hw ↦ by
            rw [mem_ball, dist_eq_norm,
              show w - (z + cellCenter p) = (w - z) - cellCenter p by ring]
            exact norm_sub_cellCenter_lt p hw
        exact (measure_mono hsub).trans (hhalf (z + cellCenter p))
    _ = ((annulusCells r R₀).card : ℝ≥0∞) * ENNReal.ofReal A₀ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (16 * Real.pi * (R₀ + 1) * r) * ENNReal.ofReal (A₀ + 1) :=
        mul_le_mul' hcard_le (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ENNReal.ofReal (16 * Real.pi * (R₀ + 1) * (A₀ + 1) * r) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring


end BD
