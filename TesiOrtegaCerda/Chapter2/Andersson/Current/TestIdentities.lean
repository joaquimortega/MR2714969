/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.Terms
public import TesiOrtegaCerda.Chapter2.Andersson.Current.Regularization
public import TesiOrtegaCerda.Chapter2.Andersson.Current.SliceFubini
public import ZeroSetsBidisk.MainTheorem
public import ZeroSetsBidisk.Sufficiency.LpBound

/-!
# Andersson's formula for currents: the identities against a test function

The weighted Blaschke condition for the coefficients of the current, and Fubini's theorem for the
regularisations and for the slice term (blueprint `M50_GeneralData.md`, steps C0 and C4).
-/

public noncomputable section

open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff

namespace Tesi.Andersson

open ZB

variable {u : ℂ × ℂ → ℝ} {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)}
  {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} {κ₁ κ₂ : Kernel ℂ ℂ} {r : ℝ} {φ : ℂ × ℂ → ℂ}

/-- A measure that is finite on the compact subsets of the bidisc is σ-finite. -/
lemma sigmaFinite_of_isDensity (hH : IsDensity Θ σ H) : SigmaFinite σ := by
  set ρ : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2)
  have hρ : ∀ n, ρ n < 1 := fun n ↦ by
    have : (0 : ℝ) < 1 / (n + 2) := by positivity
    simp only [ρ]; linarith
  refine Measure.sigmaFinite_of_countable
    (S := insert (bidisc : Set (ℂ × ℂ))ᶜ (range fun n ↦ box (ρ n)))
    ((countable_range _).insert _) ?_ ?_
  · rintro s (rfl | ⟨n, rfl⟩)
    · rw [hH.measure_compl]; exact ENNReal.zero_lt_top
    · exact hH.lt_top _ (box_subset_bidisc (hρ n)) (isCompact_box _)
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hz : z ∈ (bidisc : Set (ℂ × ℂ))
  · have h1 := norm_lt_one_of_mem_disc hz.1
    have h2 := norm_lt_one_of_mem_disc hz.2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (max_lt h1 h2))
    have h3 : max ‖z.1‖ ‖z.2‖ ≤ ρ n := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      simp only [ρ]; linarith
    exact ⟨box (ρ n), Or.inr ⟨n, rfl⟩,
      mem_closedBall_zero_iff.2 ((le_max_left _ _).trans h3),
      mem_closedBall_zero_iff.2 ((le_max_right _ _).trans h3)⟩
  · exact ⟨_, Or.inl rfl, hz⟩

/-- **Step C0**: the weighted Blaschke condition for the coefficients of the current. -/
lemma integrable_weight_coeff (hu : IsSolution Θ u)
    (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) (hH : IsDensity Θ σ H)
    (hκ : IsSlicing Θ κ₁ κ₂) (i : Fin 7) :
    Integrable (fun ζ ↦ weight (lTerm i).p (lTerm i).q ζ * ‖H (lj i) (lk i) ζ‖) σ := by
  have hσ := ae_mem_bidisc_of_compl hH.measure_compl
  have hB := (theorem24 hκ).1 ⟨u, hu, hi⟩
  rw [ENNReal.add_lt_top] at hB
  have hw : ∀ a b, Measurable (weight a b) := fun a b ↦ by unfold weight rho; fun_prop
  have hmeas : ∀ a b j k, AEStronglyMeasurable (fun ζ ↦ weight a b ζ * ‖H j k ζ‖) σ :=
    fun a b j k ↦ ((hw a b).mul (hH.measurable j k).norm).aestronglyMeasurable
  have hρ1 : Measurable fun ζ : ℂ × ℂ ↦ ENNReal.ofReal ((1 - ‖ζ.1‖ ^ 2) ^ 2) := by fun_prop
  have hρ2 : Measurable fun ζ : ℂ × ℂ ↦ ENNReal.ofReal ((1 - ‖ζ.2‖ ^ 2) ^ 2) := by fun_prop
  have h00 : Integrable (fun ζ ↦ weight 2 0 ζ * ‖H 0 0 ζ‖) σ := by
    refine ⟨hmeas 2 0 0 0, ?_⟩
    have h := hκ.lintegral_left hH hρ1
    refine lt_of_le_of_lt (lintegral_mono fun ζ ↦ ?_) (h.trans_lt hB.1)
    rw [eNorm_mul, eNorm_norm, weight, pow_zero, mul_one,
      Real.eNorm_of_nonneg (sq_nonneg _), rho]
  have h11 : Integrable (fun ζ ↦ weight 0 2 ζ * ‖H 1 1 ζ‖) σ := by
    refine ⟨hmeas 0 2 1 1, ?_⟩
    have h := hκ.lintegral_right hH hρ2
    refine lt_of_le_of_lt (lintegral_mono fun ζ ↦ ?_) (h.trans_lt hB.2)
    rw [eNorm_mul, eNorm_norm, weight, pow_zero, one_mul,
      Real.eNorm_of_nonneg (sq_nonneg _), rho]
  have h01 : Integrable (fun ζ ↦ weight 1 1 ζ * ‖H 0 1 ζ‖) σ := by
    refine Integrable.mono' (h00.add h11) (hmeas 1 1 0 1) (hσ.mono fun ζ hζ ↦ ?_)
    have hw0 : 0 ≤ weight 1 1 ζ * ‖H 0 1 ζ‖ := mul_nonneg (weight_nonneg hζ) (norm_nonneg _)
    rw [Real.norm_of_nonneg hw0]
    have h := hH.two_mul_norm_le (rho ζ.1) (rho ζ.2) ζ
    simp only [weight, pow_one, pow_zero, mul_one, one_mul, Pi.add_apply] at hw0 ⊢
    linarith
  have h10 : Integrable (fun ζ ↦ weight 1 1 ζ * ‖H 1 0 ζ‖) σ :=
    h01.congr (ae_of_all _ fun ζ ↦ by
      beta_reduce
      rw [← hH.conj_symm 0 1, RCLike.norm_conj])
  fin_cases i <;> assumption

/-- Almost every point for the restricted measure is in the bidisc. -/
lemma ae_mem_restrict_bidisc :
    ∀ᵐ ζ ∂volume.restrict (bidisc : Set (ℂ × ℂ)), ζ ∈ (bidisc : Set (ℂ × ℂ)) :=
  ae_restrict_mem measurableSet_bidisc

/-- `u` satisfies the integrability condition of the terms of `Π`. -/
lemma integrable_weight_potential (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ)))
    (i : Fin 3) : Integrable (fun ζ ↦ weight (piTerm i).p (piTerm i).q ζ * ‖(u ζ : ℂ)‖)
      (volume.restrict (bidisc : Set (ℂ × ℂ))) := by
  have h : (piTerm i).p = 0 ∧ (piTerm i).q = 0 := by fin_cases i <;> exact ⟨rfl, rfl⟩
  have h' := (Integrable.ofReal (𝕜 := ℂ) hi).norm
  simpa [weight, h.1, h.2] using h'

/-- A continuous function satisfies the weighted integrability condition. -/
lemma integrable_weight_cont {G : ℂ × ℂ → ℂ} (hG : Continuous G) (p q : ℕ) :
    Integrable (fun ζ ↦ weight p q ζ * ‖G ζ‖) (volume.restrict (bidisc : Set (ℂ × ℂ))) := by
  have hc : Continuous fun ζ ↦ weight p q ζ * ‖G ζ‖ := by unfold weight rho; fun_prop
  exact ((hc.continuousOn.integrableOn_compact
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))).mono_set
    bidisc_subset_cbidisc)

/-- The currents of the regularisations are continuous. -/
lemma continuous_theta (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) (n : ℕ)
    (j k : Fin 2) : Continuous (dz j (dzbar k fun ζ ↦ (uReg u n ζ : ℂ))) := by
  have h : ContDiff ℝ ∞ fun ζ ↦ (uReg u n ζ : ℂ) := contDiff_ofReal_uReg hi n
  have h1 : ContDiff ℝ ∞ (dzbar k fun ζ ↦ (uReg u n ζ : ℂ)) := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ fun ζ ↦ (uReg u n ζ : ℂ)) := h.fderiv_right (by simp)
    exact ((hd.clm_apply contDiff_const).add
      (contDiff_const.mul (hd.clm_apply contDiff_const))).div_const 2
  have hd := h1.continuous_fderiv (by simp)
  exact ((hd.clm_apply continuous_const).sub
    (continuous_const.mul (hd.clm_apply continuous_const))).div_const 2

/-- The Tonelli bound of the slice term for the regularisations. -/
lemma lintegral_slice_const_lt_top (hr0 : 0 ≤ r) (hr : r < 1) {G : ℂ × ℂ → ℂ}
    (hG : Continuous G) :
    ∫⁻ z in box r, ∫⁻ w in disc, ‖(mKer w z.1 : ℂ) * G (w, z.2)‖ₑ < ⊤ := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨C, hC⟩ := niceKer_mKer.bound r hr0 hr
  have h1 : ∀ z ∈ box r, ∫⁻ w in disc, ‖(mKer w z.1 : ℂ) * G (w, z.2)‖ₑ
      ≤ ENNReal.ofReal M * ∫⁻ w in disc, ‖(mKer w z.1 : ℂ)‖ₑ := by
    intro z hz
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_disc).mono fun w hw ↦ ?_)
    rw [eNorm_mul, mul_comm, ← ofReal_norm (G _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM (w, z.2) ⟨disc_subset_closedBall hw,
      closedBall_subset_closedBall hr.le hz.2⟩)) _
  refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_box' r) h1) ?_
  have hm : Measurable (Function.uncurry fun x w : ℂ ↦ ‖(mKer w x : ℂ)‖ₑ) :=
    (niceKer_mKer.meas.comp measurable_swap).eNorm
  have h2 : ∫⁻ x in closedBall (0 : ℂ) r, ∫⁻ w in disc, ‖(mKer w x : ℂ)‖ₑ < ⊤ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ ↦ (C : ℝ≥0∞))
      ((ae_restrict_mem measurableSet_disc).mono fun w hw ↦ (hC w hw).trans
        (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (pow_le_one₀ (rho_pos hw).le
          (by simp only [rho]; nlinarith [norm_nonneg w])))))) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top
  have h3 : Measurable fun x : ℂ ↦ ∫⁻ w in disc, ‖(mKer w x : ℂ)‖ₑ := hm.lintegral_prod_right'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have h4 := lintegral_box_mul h3 (measurable_const (a := (1 : ℝ≥0∞))) r
  simp only [mul_one] at h4
  rw [h4, setLIntegral_const, one_mul]
  exact ENNReal.mul_lt_top h2 measure_closedBall_lt_top

/-- **Step C4**, level of the regularisations: the formula against a test function. -/
lemma integral_mul_uReg (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) (hr0 : 0 ≤ r)
    (hr : r < 1) (hφ : Continuous φ) (hs : ∀ z ∉ box r, φ z = 0) (n : ℕ) :
    ∫ z in (bidisc : Set (ℂ × ℂ)), φ z * (uReg u n z : ℂ)
      = (∑ i, ∫ ζ in (bidisc : Set (ℂ × ℂ)),
          kerInt (piTerm i).a (piTerm i).b φ ζ * (uReg u n ζ : ℂ))
        + ((∑ i, ∫ ζ in (bidisc : Set (ℂ × ℂ)), kerInt (lTerm i).a (lTerm i).b φ ζ *
            dz (lj i) (dzbar (lk i) fun ζ ↦ (uReg u n ζ : ℂ)) ζ)
          + ∫ ζ in (bidisc : Set (ℂ × ℂ)), sliceInt (fun w x ↦ (mKer w x : ℂ)) φ ζ *
            dz 0 (dzbar 0 fun ζ ↦ (uReg u n ζ : ℂ)) ζ) := by
  set v : ℂ × ℂ → ℂ := fun ζ ↦ (uReg u n ζ : ℂ)
  have hvc : Continuous v := (contDiff_ofReal_uReg hi n).continuous
  have hθ := continuous_theta hi n
  have hν := ae_mem_restrict_bidisc
  have hpi : ∀ i, IntegrableOn (fun z ↦ φ z * ∫ ζ, (piTerm i).a ζ.1 z.1 * (piTerm i).b ζ.2 z.2 *
      v ζ ∂(volume.restrict (bidisc : Set (ℂ × ℂ)))) (box r) := fun i ↦
    IntegrableOn.continuousOn_mul hφ.continuousOn (integrableOn_ker (piTerm i).ha (piTerm i).hb
      hr0 hr hν hvc.aestronglyMeasurable (integrable_weight_cont hvc _ _)) (isCompact_box r)
  have hl : ∀ i, IntegrableOn (fun z ↦ φ z * ∫ ζ, (lTerm i).a ζ.1 z.1 * (lTerm i).b ζ.2 z.2 *
      dz (lj i) (dzbar (lk i) v) ζ ∂(volume.restrict (bidisc : Set (ℂ × ℂ)))) (box r) := fun i ↦
    IntegrableOn.continuousOn_mul hφ.continuousOn (integrableOn_ker (lTerm i).ha (lTerm i).hb
      hr0 hr hν (hθ _ _).aestronglyMeasurable (integrable_weight_cont (hθ _ _) _ _))
      (isCompact_box r)
  have hfin := lintegral_slice_const_lt_top hr0 hr (hθ 0 0)
  have hsl : IntegrableOn (fun z : ℂ × ℂ ↦ φ z * ∫ w in disc, (mKer w z.1 : ℂ) *
      dz 0 (dzbar 0 v) (w, z.2)) (box r) :=
    IntegrableOn.continuousOn_mul hφ.continuousOn (integrableOn_slice
      (κ := Kernel.const ℂ (volume.restrict disc)) niceKer_mKer (hθ 0 0).measurable hfin)
      (isCompact_box r)
  have e : ∫ z in (bidisc : Set (ℂ × ℂ)), φ z * v z = ∫ z in box r, φ z * v z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_bidisc (box_subset_bidisc hr)
      fun z hz ↦ by rw [hs z hz.2, zero_mul]
  have e' : ∫ z in box r, φ z * v z = ∫ z in box r,
      ((∑ i, φ z * ∫ ζ, (piTerm i).a ζ.1 z.1 * (piTerm i).b ζ.2 z.2 * v ζ
        ∂(volume.restrict (bidisc : Set (ℂ × ℂ))))
      + ((∑ i, φ z * ∫ ζ, (lTerm i).a ζ.1 z.1 * (lTerm i).b ζ.2 z.2 * dz (lj i) (dzbar (lk i) v) ζ
          ∂(volume.restrict (bidisc : Set (ℂ × ℂ))))
        + φ z * ∫ w in disc, (mKer w z.1 : ℂ) * dz 0 (dzbar 0 v) (w, z.2))) := by
    refine setIntegral_congr_fun (measurableSet_box' r) fun z hz ↦ ?_
    have hz' := box_subset_bidisc hr hz
    have hipi : ∀ i, IntegrableOn (fun ζ ↦ (piTerm i).ker ζ z * v ζ)
        (bidisc : Set (ℂ × ℂ)) := fun i ↦ by
      have h : (piTerm i).p = 0 := by fin_cases i <;> rfl
      have hint : IntegrableOn (fun x ↦ (piTerm i).a x z.1) disc ∧
          IntegrableOn (fun x ↦ (piTerm i).b x z.2) disc := by
        fin_cases i
        · exact ⟨integrableOn_bK hz'.1, integrableOn_bK hz'.2⟩
        · exact ⟨integrableOn_bcK hz'.1, integrableOn_bcK hz'.2⟩
        · exact ⟨integrableOn_disc_of_continuousOn continuousOn_const,
            integrableOn_disc_of_continuousOn continuousOn_const⟩
      exact integrable_tensor hint.1 hint.2 hvc.continuousOn
    have h1 : v z = pluriharmonicPart v z + anderssonSolution v z := uReg_formula hi n hz'
    change φ z * v z = _
    rw [h1, pluriharmonicPart_eq_sum hipi,
      anderssonSolution_eq_sum hz' (fun j k ↦ (hθ j k).continuousOn), mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    rfl
  have hS1 := integrable_finsetSum Finset.univ fun i _ ↦ hpi i
  have hS2 := integrable_finsetSum Finset.univ fun i _ ↦ hl i
  have hS23 : IntegrableOn (fun z ↦ (∑ i, φ z * ∫ ζ, (lTerm i).a ζ.1 z.1 *
      (lTerm i).b ζ.2 z.2 * dz (lj i) (dzbar (lk i) v) ζ
        ∂(volume.restrict (bidisc : Set (ℂ × ℂ))))
      + φ z * ∫ w in disc, (mKer w z.1 : ℂ) * dz 0 (dzbar 0 v) (w, z.2)) (box r) := hS2.add hsl
  rw [e, e', integral_add hS1 hS23, integral_add hS2 hsl,
    integral_finsetSum _ fun i _ ↦ hpi i, integral_finsetSum _ fun i _ ↦ hl i]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_mul_ker (piTerm i).ha (piTerm i).hb hr0 hr hν hvc.aestronglyMeasurable
      (integrable_weight_cont hvc _ _) hφ hs
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_mul_ker (lTerm i).ha (lTerm i).hb hr0 hr hν (hθ _ _).aestronglyMeasurable
      (integrable_weight_cont (hθ _ _) _ _) hφ hs
  refine (integral_mul_slice (κ := Kernel.const ℂ (volume.restrict disc)) niceKer_mKer
    (hθ 0 0).measurable hφ hs hr hfin).trans ?_
  simp only [Kernel.const_apply]
  obtain ⟨C, hC0, hC⟩ := exists_norm_sliceInt_le niceKer_mKer hr0 hr hφ hs
  have hint : IntegrableOn (fun ζ ↦ sliceInt (fun w x ↦ (mKer w x : ℂ)) φ ζ *
      dz 0 (dzbar 0 v) ζ) (bidisc : Set (ℂ × ℂ)) := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn (hθ 0 0).continuousOn
    have hfinite : IsFiniteMeasure (volume.restrict (bidisc : Set (ℂ × ℂ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono bidisc_subset_cbidisc).trans_lt
        ((isCompact_closedBall (0 : ℂ) 1).prod
          (isCompact_closedBall (0 : ℂ) 1)).measure_lt_top).ne
    refine Integrable.of_bound (((continuousOn_sliceInt niceKer_mKer hr0 hr hφ
      hs).aestronglyMeasurable measurableSet_bidisc).mul (hθ 0 0).aestronglyMeasurable)
      (C * M) (ae_mem_restrict_bidisc.mono fun ζ hζ ↦ ?_)
    have hw : weight 2 0 ζ ≤ 1 := by
      rw [weight, pow_zero, mul_one]
      exact pow_le_one₀ (rho_pos hζ.1).le (by simp only [rho]; nlinarith [norm_nonneg ζ.1])
    rw [norm_mul]
    exact mul_le_mul ((hC ζ hζ).trans (mul_le_of_le_one_right hC0 hw))
      (hM _ (bidisc_subset_cbidisc hζ)) (norm_nonneg _) hC0
  rw [IntegrableOn, restrict_bidisc] at hint
  rw [restrict_bidisc, integral_prod_symm _ hint]

/-- The bound of the slice term for the current. -/
lemma lintegral_slice_one_lt_top (hr0 : 0 ≤ r) (hr : r < 1) (hH : IsDensity Θ σ H)
    (hκ : IsSlicing Θ κ₁ κ₂) (hFi : Integrable (fun ζ ↦ weight 2 0 ζ * ‖H 0 0 ζ‖) σ) :
    ∫⁻ z in box r, ∫⁻ w, ‖(mKer w z.1 : ℂ) * 1‖ₑ ∂(κ₁ z.2) < ⊤ := by
  simp only [mul_one]
  exact lintegral_slice_lt_top niceKer_mKer hr0 hr hH hκ
    (ae_mem_bidisc_of_compl hH.measure_compl) hFi

/-- **Step C4**, the current: Fubini for the slice term. -/
lemma integral_mul_slice_current {a : ℂ → ℂ → ℂ} {p : ℕ} (ha : NiceKer a p)
    (hr0 : 0 ≤ r) (hr : r < 1) (hφ : Continuous φ) (hs : ∀ z ∉ box r, φ z = 0)
    (hH : IsDensity Θ σ H) (hκ : IsSlicing Θ κ₁ κ₂)
    (hFi : Integrable (fun ζ ↦ weight p 0 ζ * ‖H 0 0 ζ‖) σ) :
    ∫ z in box r, φ z * ∫ w, a w z.1 * 1 ∂(κ₁ z.2) = ∫ ζ, sliceInt a φ ζ * H 0 0 ζ ∂σ := by
  have := hκ.left.isSFiniteKernel
  have hσ := ae_mem_bidisc_of_compl hH.measure_compl
  have hfin : ∫⁻ z in box r, ∫⁻ w, ‖a w z.1 * 1‖ₑ ∂(κ₁ z.2) < ⊤ := by
    simp only [mul_one]
    exact lintegral_slice_lt_top ha hr0 hr hH hκ hσ hFi
  have e := integral_mul_slice (G := fun _ ↦ (1 : ℂ)) (κ := κ₁) ha measurable_const hφ hs hr hfin
  refine e.trans ?_
  simp only [mul_one]
  have hSm : StronglyMeasurable (sliceInt a φ) := by
    have h : StronglyMeasurable fun q : (ℂ × ℂ) × ℂ ↦ a q.1.1 q.2 * φ (q.2, q.1.2) := by
      have h1 : Measurable fun q : (ℂ × ℂ) × ℂ ↦ a q.1.1 q.2 :=
        ha.meas.comp (measurable_fst.fst.prodMk measurable_snd)
      exact (h1.mul (hφ.measurable.comp
        (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable
    exact h.integral_prod_right'
  refine integral_integral_slice hH hκ ⟨(hSm.comp_measurable
    measurable_swap).aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖sliceInt a φ x.swap‖ₑ ∂(volume.restrict disc ⊗ₘ κ₁) < ⊤
  obtain ⟨C, hC0, hC⟩ := exists_norm_sliceInt_le ha hr0 hr hφ hs
  have hm : Measurable fun x : ℂ × ℂ ↦ ‖sliceInt a φ x.swap‖ₑ :=
    (hSm.comp_measurable measurable_swap).eNorm
  have hw : Measurable fun ζ : ℂ × ℂ ↦ ENNReal.ofReal (rho ζ.1 ^ p) := by unfold rho; fun_prop
  rw [Measure.lintegral_compProd hm]
  have h1 : ∫⁻ y in disc, ∫⁻ w, ‖sliceInt a φ (w, y)‖ₑ ∂(κ₁ y)
      ≤ ∫⁻ y in disc, ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (rho w ^ p) ∂(κ₁ y) := by
    refine setLIntegral_mono' measurableSet_disc fun y hy ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h3 : ∀ᵐ w ∂(κ₁ y), w ∈ disc :=
      measure_eq_zero_iff_ae_notMem.1 (hκ.left.measure_compl y) |>.mono fun _ h ↦ not_not.1 h
    refine lintegral_mono_ae (h3.mono fun w hw ↦ ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ((hC (w, y) ⟨hw, hy⟩).trans_eq ?_)
    rw [weight, pow_zero, mul_one]
  refine h1.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [show ∫⁻ y in disc, ∫⁻ w, ENNReal.ofReal (rho w ^ p) ∂(κ₁ y) = _ from
    (hκ.lintegral_left hH hw).symm]
  refine lt_of_le_of_lt (lintegral_mono_ae (hσ.mono fun ζ hζ ↦ ?_)) hFi.hasFiniteIntegral
  rw [eNorm_mul, eNorm_norm, weight, pow_zero, mul_one,
    Real.eNorm_of_nonneg (pow_nonneg (rho_pos hζ.1).le _)]

end Tesi.Andersson
