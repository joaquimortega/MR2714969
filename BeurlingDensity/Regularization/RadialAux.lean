/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Potential.Radial

/-!
# M01 Radial & Density Helpers (`BeurlingDensity.Regularization.RadialAux`)

Internal radial potential, smooth mollification kernel, Riesz–Jensen, and density comparison
helpers.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

private theorem paperLap_eq_boc_lap' (φ : ℂ → ℝ) (z : ℂ) : paperLap φ z = BOC.lap φ z := rfl

/-- The mass of balls `t ↦ μ(D(z,t))` is monotone. -/
theorem monotone_toReal_measure_ball {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] (z : ℂ) :
    Monotone (fun t : ℝ ↦ (μ (ball z t)).toReal) := fun s t hst ↦ by
  rcases le_or_gt t 0 with ht0 | _ht0
  · simp [ball_eq_empty.2 (hst.trans ht0), ball_eq_empty.2 ht0]
  · exact ENNReal.toReal_mono ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall z t).measure_lt_top).ne (measure_mono (ball_subset_ball hst))

theorem integrable_continuous_compactSupport {f : ℂ → ℝ} {ν : Measure ℂ}
    [IsLocallyFiniteMeasure ν] (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport hfc

theorem isSubharmonicWeight_zero : IsSubharmonicWeight (fun _ ↦ 0) 0 where
  continuous := continuous_const
  locallyFinite := inferInstance
  laplacian_eq χ _ _ := by simp

theorem hasCompactSupport_paperLap {χ : ℂ → ℝ} (hχc : HasCompactSupport χ) :
    HasCompactSupport (paperLap χ) := by
  refine HasCompactSupport.of_support_subset_isCompact hχc fun z hz ↦ ?_
  by_contra hzt
  rw [notMem_tsupport_iff_eventuallyEq] at hzt
  have h0 : paperLap (fun _ ↦ (0 : ℝ)) z = 0 := by
    simpa [paperLap_eq_boc_lap'] using BOC.lap_const_mul_normSq 0 z
  exact hz ((BOC.lap_congr hzt).trans h0)

theorem continuous_paperLap {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) :
    Continuous (paperLap χ) :=
  continuousOn_univ.mp (BOC.continuousOn_lap isOpen_univ hχ.contDiffOn)


theorem rnDeriv_ae_bounds {μ : Measure ℂ} {m M : ℝ} (hm : 0 < m)
    (hge : ∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal m * volume E ≤ μ E)
    (hle : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E)
    (hμ_eq : volume.withDensity (μ.rnDeriv volume) = μ) :
    (∀ᵐ z ∂volume, ENNReal.ofReal m ≤ μ.rnDeriv volume z) ∧
    (∀ᵐ z ∂volume, μ.rnDeriv volume z ≤ ENNReal.ofReal M) := by
  set f := μ.rnDeriv volume
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μ volume
  constructor
  · have hsub : {z : ℂ | ENNReal.ofReal m ≤ f z}ᶜ ⊆
        ⋃ (n : ℕ) (k : ℕ), ball (0 : ℂ) n ∩ {z | f z ≤ ENNReal.ofReal (m - 1 / (k + 1 : ℝ))} := by
      intro z hz
      rw [mem_compl_iff, mem_ofPred_eq, not_le] at hz
      obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
      have hfz_lt : f z < ⊤ := hz.trans ENNReal.ofReal_lt_top
      have htoReal : (f z).toReal < m := by
        rw [← ENNReal.ofReal_toReal hfz_lt.ne] at hz
        exact (ENNReal.ofReal_lt_ofReal_iff hm).1 hz
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 htoReal)
      refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 hn, ?_⟩⟩
      change f z ≤ ENNReal.ofReal (m - 1 / (k + 1 : ℝ))
      rw [← ENNReal.ofReal_toReal hfz_lt.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ measure_iUnion_null fun k ↦ ?_)
    set B := ball (0 : ℂ) n ∩ {z | f z ≤ ENNReal.ofReal (m - 1 / (k + 1 : ℝ))}
    have hB : MeasurableSet B := measurableSet_ball.inter (hf_meas measurableSet_Iic)
    have h1 : ENNReal.ofReal m * volume B ≤ ENNReal.ofReal (m - 1 / (k + 1 : ℝ)) * volume B := by
      calc ENNReal.ofReal m * volume B ≤ μ B := hge B hB
        _ = volume.withDensity f B := by rw [hμ_eq]
        _ = ∫⁻ z in B, f z := withDensity_apply _ hB
        _ ≤ ∫⁻ _ in B, ENNReal.ofReal (m - 1 / (k + 1 : ℝ)) :=
            setLIntegral_mono_ae' hB (ae_of_all _ fun z hz ↦ hz.2)
        _ = ENNReal.ofReal (m - 1 / (k + 1 : ℝ)) * volume B := setLIntegral_const _ _
    have hfin : volume B ≠ ⊤ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top |>.ne
    have hlt : ENNReal.ofReal (m - 1 / (k + 1 : ℝ)) < ENNReal.ofReal m :=
      (ENNReal.ofReal_lt_ofReal_iff hm).2
        (by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
    by_contra hnz
    exact absurd h1 (not_le_of_gt (ENNReal.mul_lt_mul_left hnz hfin hlt))
  · have hM_pos : 0 < M := by
      have hb := hge (ball 0 1) measurableSet_ball
      have hlt := hle (ball 0 1) measurableSet_ball
      have hv0 : volume (ball (0 : ℂ) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
      have hvt : volume (ball (0 : ℂ) 1) ≠ ⊤ := measure_ball_lt_top.ne
      have hle' := (ENNReal.mul_le_mul_iff_left hv0 hvt).1 (hb.trans hlt)
      by_contra hM
      rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hM)] at hle'
      exact absurd hle' (not_le.2 (ENNReal.ofReal_pos.2 hm))
    have hsub : {z : ℂ | f z ≤ ENNReal.ofReal M}ᶜ ⊆
        ⋃ (n : ℕ) (k : ℕ), ball (0 : ℂ) n ∩ {z | ENNReal.ofReal (M + 1 / (k + 1 : ℝ)) ≤ f z} := by
      intro z hz
      rw [mem_compl_iff, mem_ofPred_eq, not_le] at hz
      obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
      rcases eq_or_ne (f z) ⊤ with htop | hne
      · refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨0, mem_ball_zero_iff.2 hn, ?_⟩⟩
        change ENNReal.ofReal (M + 1 / (0 + 1 : ℝ)) ≤ f z
        simp [htop]
      · have htoReal : M < (f z).toReal := by
          by_contra hle'
          have h1 : f z ≤ ENNReal.ofReal M := by
            rw [← ENNReal.ofReal_toReal hne]
            exact ENNReal.ofReal_le_ofReal (le_of_not_gt hle')
          exact absurd hz (not_lt.2 h1)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 htoReal)
        refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 hn, ?_⟩⟩
        change ENNReal.ofReal (M + 1 / (k + 1 : ℝ)) ≤ f z
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ measure_iUnion_null fun k ↦ ?_)
    set B := ball (0 : ℂ) n ∩ {z | ENNReal.ofReal (M + 1 / (k + 1 : ℝ)) ≤ f z}
    have hB : MeasurableSet B := measurableSet_ball.inter (hf_meas measurableSet_Ici)
    have h1 : ENNReal.ofReal (M + 1 / (k + 1 : ℝ)) * volume B ≤ ENNReal.ofReal M * volume B := by
      calc ENNReal.ofReal (M + 1 / (k + 1 : ℝ)) * volume B
          = ∫⁻ _ in B, ENNReal.ofReal (M + 1 / (k + 1 : ℝ)) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in B, f z := setLIntegral_mono_ae' hB (ae_of_all _ fun z hz ↦ hz.2)
        _ = volume.withDensity f B := (withDensity_apply _ hB).symm
        _ = μ B := by rw [hμ_eq]
        _ ≤ ENNReal.ofReal M * volume B := hle B hB
    have hfin : volume B ≠ ⊤ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top |>.ne
    have hpos : 0 < M + 1 / (k + 1 : ℝ) := by positivity
    have hlt : ENNReal.ofReal M < ENNReal.ofReal (M + 1 / (k + 1 : ℝ)) :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).2
        (by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
    by_contra hnz
    exact absurd h1 (not_le_of_gt (ENNReal.mul_lt_mul_left hnz hfin hlt))


/-- Internal helper definition. -/
def ennrealMulOrderIso (c : ℝ≥0∞) (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) :
    ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun x := c * x
  invFun x := c⁻¹ * x
  left_inv x := by dsimp; rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
  map_rel_iff' := @fun _ _ ↦ ENNReal.mul_le_mul_iff_right hc0 hc_top

theorem ennreal_mul_liminf {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤)
    (u : ℝ → ℝ≥0∞) :
    c * liminf u atTop = liminf (fun r ↦ c * u r) atTop := by
  change (ennrealMulOrderIso c hc0 hc_top) (liminf u atTop) =
    liminf (fun r ↦ (ennrealMulOrderIso c hc0 hc_top) (u r)) atTop
  exact (ennrealMulOrderIso c hc0 hc_top).liminf_apply

theorem ennreal_mul_limsup {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤)
    (u : ℝ → ℝ≥0∞) :
    c * limsup u atTop = limsup (fun r ↦ c * u r) atTop := by
  change (ennrealMulOrderIso c hc0 hc_top) (limsup u atTop) =
    limsup (fun r ↦ (ennrealMulOrderIso c hc0 hc_top) (u r)) atTop
  exact (ennrealMulOrderIso c hc0 hc_top).limsup_apply

theorem lowerDensity_le_of_eventually_quot_le {μ₁ μ₂ : Measure ℂ} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (Γ : Set ℂ)
    (h : ∀ᶠ r in atTop, ∀ z : ℂ, densityQuot μ₁ Γ r z ≤ c * densityQuot μ₂ Γ r z) :
    lowerDensity μ₁ Γ ≤ c * lowerDensity μ₂ Γ := by
  unfold lowerDensity
  rw [ennreal_mul_liminf hc0 hc_top]
  refine Filter.liminf_le_liminf (h.mono fun r hr ↦ ?_)
  rw [ENNReal.mul_iInf_of_ne hc0 hc_top]
  exact iInf_mono fun z ↦ hr z

theorem upperDensity_le_of_eventually_quot_le {μ₁ μ₂ : Measure ℂ} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (Γ : Set ℂ)
    (h : ∀ᶠ r in atTop, ∀ z : ℂ, densityQuot μ₁ Γ r z ≤ c * densityQuot μ₂ Γ r z) :
    upperDensity μ₁ Γ ≤ c * upperDensity μ₂ Γ := by
  unfold upperDensity
  rw [ennreal_mul_limsup hc0 hc_top]
  refine Filter.limsup_le_limsup (h.mono fun r hr ↦ ?_)
  rw [ENNReal.mul_iSup]
  exact iSup_le fun z ↦ (hr z).trans (le_iSup (fun z ↦ c * densityQuot μ₂ Γ r z) z)

theorem densityQuot_le_mul_of_measure_le {μ₁ μ₂ : Measure ℂ} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (Γ : Set ℂ) (r : ℝ) (z : ℂ)
    (hμ : μ₂ (ball z r) ≤ c * μ₁ (ball z r)) :
    densityQuot μ₁ Γ r z ≤ c * densityQuot μ₂ Γ r z := by
  unfold densityQuot
  calc ((Γ ∩ ball z r).encard : ℝ≥0∞) / μ₁ (ball z r)
      = (c * ((Γ ∩ ball z r).encard : ℝ≥0∞)) / (c * μ₁ (ball z r)) :=
        (ENNReal.mul_div_mul_left _ _ hc0 hc_top).symm
    _ ≤ (c * ((Γ ∩ ball z r).encard : ℝ≥0∞)) / μ₂ (ball z r) :=
        ENNReal.div_le_div_left hμ _
    _ = c * (((Γ ∩ ball z r).encard : ℝ≥0∞) / μ₂ (ball z r)) := by
        rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

theorem hasCompactSupport_sub_left {G : ℂ → ℝ} (hc : HasCompactSupport G) (z : ℂ) :
    HasCompactSupport (fun w ↦ G (z - w)) :=
  hc.comp_homeomorph (Homeomorph.subLeft z)

theorem isProfile_of_le {p : ℝ → ℝ} {b B : ℝ} (hp : BOC.IsProfile p b) (hbB : b ≤ B) :
    BOC.IsProfile p B := by
  refine ⟨hp.pos.trans_le hbB, hp.smooth, hp.nonneg, fun t ht ↦ hp.vanish t (hbB.trans ht),
    hp.const_near_zero, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
    (hp.continuous.intervalIntegrable _ _) (hp.continuous.intervalIntegrable _ _), hp.mass]
  have hzero : ∫ t in b..B, p t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro t ht; rw [uIcc_of_le hbB] at ht; exact hp.vanish t ht.1
  rw [hzero, add_zero]

theorem massFn_planeProfile_le {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁)
    (hb : b₁ ≤ a₂) (hab₂ : a₂ < b₂) {t : ℝ} (ht : 0 ≤ t) :
    BOC.massFn (BOC.planeProfile a₂ b₂) t ≤ BOC.massFn (BOC.planeProfile a₁ b₁) t := by
  have hp₁ := BOC.isProfile_planeProfile ha₁ hab₁
  have ha₂ : 0 < a₂ := (ha₁.trans hab₁).trans_le hb
  have hp₂ := BOC.isProfile_planeProfile ha₂ hab₂
  rcases le_total b₁ t with hbt | htb
  · rw [hp₁.massFn_of_ge hbt]; exact hp₂.massFn_le_one ht
  · have hm₂ : BOC.massFn (BOC.planeProfile a₂ b₂) t = t * (BOC.profMass a₂ b₂)⁻¹ := by
      unfold BOC.massFn
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (BOC.profMass a₂ b₂)⁻¹) fun τ hτ ↦ by
        rw [uIcc_of_le ht] at hτ
        simp [BOC.planeProfile, BOC.cutProfile_of_le hab₂ (hτ.2.trans (htb.trans hb))]]
      simp
    have hm₂_le : BOC.massFn (BOC.planeProfile a₂ b₂) t ≤ t * b₁⁻¹ := by
      rw [hm₂]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ ha₂ (BOC.le_profMass ha₂ hab₂)).trans
        (inv_anti₀ (ha₁.trans hab₁) hb)) ht
    have hanti := BOC.antitone_planeProfile ha₁ hab₁
    have hlow : t * BOC.planeProfile a₁ b₁ t ≤ BOC.massFn (BOC.planeProfile a₁ b₁) t := by
      unfold BOC.massFn
      calc t * BOC.planeProfile a₁ b₁ t = ∫ _ in (0 : ℝ)..t, BOC.planeProfile a₁ b₁ t := by simp
        _ ≤ ∫ τ in (0 : ℝ)..t, BOC.planeProfile a₁ b₁ τ :=
            intervalIntegral.integral_mono_on ht intervalIntegrable_const
              (hp₁.continuous.intervalIntegrable _ _) (fun τ hτ ↦ hanti hτ.2)
    have hhigh : 1 - BOC.massFn (BOC.planeProfile a₁ b₁) t ≤
        (b₁ - t) * BOC.planeProfile a₁ b₁ t := by
      have hsplit : BOC.massFn (BOC.planeProfile a₁ b₁) t +
          ∫ τ in t..b₁, BOC.planeProfile a₁ b₁ τ = 1 := by
        unfold BOC.massFn
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hp₁.continuous.intervalIntegrable _ _) (hp₁.continuous.intervalIntegrable _ _)]
        exact hp₁.mass
      have hint : ∫ τ in t..b₁, BOC.planeProfile a₁ b₁ τ ≤
          ∫ _ in t..b₁, BOC.planeProfile a₁ b₁ t :=
        intervalIntegral.integral_mono_on htb (hp₁.continuous.intervalIntegrable _ _)
          intervalIntegrable_const (fun τ hτ ↦ hanti hτ.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hint
      linarith
    have hb₁_pos : 0 < b₁ := ha₁.trans hab₁
    have hprod : t ≤ b₁ * BOC.massFn (BOC.planeProfile a₁ b₁) t := by
      have h1 := mul_le_mul_of_nonneg_left hlow (sub_nonneg.2 htb)
      have h2 := mul_le_mul_of_nonneg_left hhigh ht
      linarith
    exact hm₂_le.trans (by rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hb₁_pos]; linarith)

theorem sFn_sub_sFn_eq_integral {p₁ p₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp₁ : BOC.IsProfile p₁ (R ^ 2)) (hp₂ : BOC.IsProfile p₂ (R ^ 2)) (z : ℂ) :
    (BOC.sFn p₁ (R ^ 2) (‖z‖ ^ 2) - BOC.sFn p₂ (R ^ 2) (‖z‖ ^ 2)) / Real.pi =
      (2 / Real.pi) *
        ∫ t in Ioo ‖z‖ R, (BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t := by
  rcases le_or_gt R ‖z‖ with hzR | hzR
  · have hz2 : R ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
    rw [hp₁.sFn_of_ge hz2, hp₂.sFn_of_ge hz2, sub_self, zero_div,
      Ioo_eq_empty (not_lt.2 hzR), setIntegral_empty, mul_zero]
  · have hsub : BOC.sFn p₁ (R ^ 2) (‖z‖ ^ 2) - BOC.sFn p₂ (R ^ 2) (‖z‖ ^ 2) =
        ∫ τ in ‖z‖ ^ 2..R ^ 2, (BOC.gFn p₁ τ - BOC.gFn p₂ τ) := by
      simp only [BOC.sFn]
      rw [show (-Real.log (R ^ 2) + ∫ τ in ‖z‖ ^ 2..R ^ 2, BOC.gFn p₁ τ) -
          (-Real.log (R ^ 2) + ∫ τ in ‖z‖ ^ 2..R ^ 2, BOC.gFn p₂ τ) =
          (∫ τ in ‖z‖ ^ 2..R ^ 2, BOC.gFn p₁ τ) -
          (∫ τ in ‖z‖ ^ 2..R ^ 2, BOC.gFn p₂ τ) by ring,
        ← intervalIntegral.integral_sub (hp₁.continuous_gFn.intervalIntegrable _ _)
          (hp₂.continuous_gFn.intervalIntegrable _ _)]
    have hcomp : ∫ τ in ‖z‖ ^ 2..R ^ 2, (BOC.gFn p₁ τ - BOC.gFn p₂ τ) =
        ∫ t in ‖z‖..R, (BOC.gFn p₁ (t ^ 2) - BOC.gFn p₂ (t ^ 2)) * (2 * t) := by
      symm
      exact intervalIntegral.integral_comp_mul_deriv (f := fun t : ℝ ↦ t ^ 2) (f' := fun t ↦ 2 * t)
        (g := fun τ ↦ BOC.gFn p₁ τ - BOC.gFn p₂ τ)
        (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
        (continuous_const.mul continuous_id).continuousOn
        (hp₁.continuous_gFn.sub hp₂.continuous_gFn)
    rw [hsub, hcomp, intervalIntegral.integral_of_le hzR.le, integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn (fun t ↦ (BOC.gFn p₁ (t ^ 2) - BOC.gFn p₂ (t ^ 2)) * (2 * t))
        (fun t ↦ 2 * ((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t)) (Ioo ‖z‖ R) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt (norm_nonneg z) ht.1
      have ht2_ne : t ^ 2 ≠ 0 := (pow_pos ht_pos 2).ne'
      dsimp only
      rw [BOC.gFn_eq_inv_mul_massFn p₁ ht2_ne, BOC.gFn_eq_inv_mul_massFn p₂ ht2_ne]
      field_simp [ht_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
    ring

theorem chi_compactSupport_lap {p₁ p₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp₁ : BOC.IsProfile p₁ (R ^ 2)) (hp₂ : BOC.IsProfile p₂ (R ^ 2)) :
    let χ := fun u : ℂ ↦ (BOC.sFn p₁ (R ^ 2) (‖u‖ ^ 2) - BOC.sFn p₂ (R ^ 2) (‖u‖ ^ 2)) / Real.pi
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      ∀ u, paperLap χ u = p₂ (‖u‖ ^ 2) / Real.pi - p₁ (‖u‖ ^ 2) / Real.pi := by
  intro χ
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ BOC.sFn p₁ (R ^ 2) (‖u‖ ^ 2)) :=
    hp₁.contDiff_sFn.comp (contDiff_norm_sq ℝ)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ BOC.sFn p₂ (R ^ 2) (‖u‖ ^ 2)) :=
    hp₂.contDiff_sFn.comp (contDiff_norm_sq ℝ)
  refine ⟨(h1.sub h2).div_const Real.pi, ?_, fun u ↦ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun u hu ↦ ?_
    by_contra huR
    rw [mem_closedBall_zero_iff, not_le] at huR
    have hu2 : R ^ 2 ≤ ‖u‖ ^ 2 := by gcongr
    exact hu (by simp [χ, hp₁.sFn_of_ge hu2, hp₂.sFn_of_ge hu2])
  · rw [paperLap_eq_boc_lap']
    have h2' : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ ↦ (-1 : ℝ) * BOC.sFn p₂ (R ^ 2) (‖u‖ ^ 2)) :=
      contDiff_const.mul h2
    have hχ_eq : χ = fun w ↦ Real.pi⁻¹ *
        (BOC.sFn p₁ (R ^ 2) (‖w‖ ^ 2) + (-1) * BOC.sFn p₂ (R ^ 2) (‖w‖ ^ 2)) := by
      ext w; simp only [χ]; ring
    rw [hχ_eq, BOC.lap_const_mul _ ((h1.add h2').contDiffAt.of_le (by simp)),
      BOC.lap_add (h1.contDiffAt.of_le (by simp)) (h2'.contDiffAt.of_le (by simp)),
      BOC.lap_const_mul (-1) (h2.contDiffAt.of_le (by simp)),
      hp₁.lap_sFn_normSq, hp₂.lap_sFn_normSq]
    ring

theorem integrableOn_g_master {p₁ p₂ : ℝ → ℝ} {R : ℝ}
    (hp₁ : BOC.IsProfile p₁ (R ^ 2)) (hp₂ : BOC.IsProfile p₂ (R ^ 2)) :
    IntegrableOn
      (fun t ↦ (2 / Real.pi) * ((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t))
      (Ioo 0 R) := by
  have hc : Continuous
      (fun t : ℝ ↦ (2 / Real.pi) * ((BOC.gFn p₁ (t ^ 2) - BOC.gFn p₂ (t ^ 2)) * t)) :=
    continuous_const.mul (((hp₁.continuous_gFn.comp (continuous_pow 2)).sub
      (hp₂.continuous_gFn.comp (continuous_pow 2))).mul continuous_id)
  refine ((hc.integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioo
  have ht2_ne : t ^ 2 ≠ 0 := (pow_pos ht.1 2).ne'
  dsimp only
  rw [BOC.gFn_eq_inv_mul_massFn p₁ ht2_ne, BOC.gFn_eq_inv_mul_massFn p₂ ht2_ne]
  field_simp [ht.1.ne']

theorem integrableOn_master_rhs {p₁ p₂ : ℝ → ℝ} {R : ℝ} {μ : Measure ℂ} (z : ℂ)
    (hμ : IsLocallyFiniteMeasure μ) (hp₁ : BOC.IsProfile p₁ (R ^ 2))
    (hp₂ : BOC.IsProfile p₂ (R ^ 2))
    (hM : ∀ t ∈ Ioo 0 R, BOC.massFn p₂ (t ^ 2) ≤ BOC.massFn p₁ (t ^ 2)) :
    IntegrableOn
      (fun t ↦ ((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t) * (μ (ball z t)).toReal)
      (Ioo 0 R) := by
  have hg_int := integrableOn_g_master hp₁ hp₂
  have := hμ
  have hmono_meas := monotone_toReal_measure_ball (μ := μ) z
  have hprod : IntegrableOn (fun t ↦ (2 / Real.pi *
      ((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t)) * (μ (ball z t)).toReal)
      (Ioo 0 R) := by
    refine Integrable.mono' (hg_int.mul_const (μ (closedBall z R)).toReal)
      (hg_int.aestronglyMeasurable.mul hmono_meas.measurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hnn : 0 ≤ 2 / Real.pi * ((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t) :=
      mul_nonneg (by positivity) (div_nonneg (sub_nonneg.2 (hM t ht)) ht.1.le)
    rw [Real.norm_of_nonneg (mul_nonneg hnn ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      (isCompact_closedBall z R).measure_lt_top.ne
      (measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall ht.2.le)))) hnn
  have hprod' : IntegrableOn (fun t ↦ Real.pi / 2 * ((2 / Real.pi *
      ((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t)) * (μ (ball z t)).toReal))
      (Ioo 0 R) := hprod.const_mul (Real.pi / 2)
  refine hprod'.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
  dsimp only
  field_simp [Real.pi_pos.ne']

/-- The compactly supported test function `χ` of the master radial potential formula, written in
terms of the profiles `p₁, p₂`. -/
abbrev masterChi (p₁ p₂ : ℝ → ℝ) (R : ℝ) (u : ℂ) : ℝ :=
  (BOC.sFn p₁ (R ^ 2) (‖u‖ ^ 2) - BOC.sFn p₂ (R ^ 2) (‖u‖ ^ 2)) / Real.pi

/-- The radial density `g(t) = (2/π) (m₁(t²) - m₂(t²)) / t` representing `χ`. -/
abbrev masterDens (p₁ p₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 / Real.pi) * ((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t)

/-- `masterDens` is nonnegative on `(0, R)`. -/
lemma masterDens_nonneg {p₁ p₂ : ℝ → ℝ} {R : ℝ}
    (hM : ∀ t ∈ Ioo 0 R, BOC.massFn p₂ (t ^ 2) ≤ BOC.massFn p₁ (t ^ 2)) {t : ℝ}
    (ht : t ∈ Ioo 0 R) : 0 ≤ masterDens p₁ p₂ t :=
  mul_nonneg (by positivity) (div_nonneg (sub_nonneg.2 (hM t ht)) ht.1.le)

/-- `masterDens` is nonnegative on all of `(0, ∞)` (it vanishes beyond `R`). -/
lemma masterDens_nonneg_of_pos {p₁ p₂ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hp₁ : BOC.IsProfile p₁ (R ^ 2))
    (hp₂ : BOC.IsProfile p₂ (R ^ 2))
    (hM : ∀ t ∈ Ioo 0 R, BOC.massFn p₂ (t ^ 2) ≤ BOC.massFn p₁ (t ^ 2)) {t : ℝ}
    (ht0 : 0 < t) : 0 ≤ masterDens p₁ p₂ t := by
  by_cases htR : t < R
  · exact masterDens_nonneg hM ⟨ht0, htR⟩
  · have hR2 : R ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hR (not_lt.1 htR) 2
    simp [masterDens, hp₁.massFn_of_ge hR2, hp₂.massFn_of_ge hR2]

/-- `χ(u)` is the integral of `g` over `(‖u‖, R)`. -/
lemma masterChi_eq_integral {p₁ p₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp₁ : BOC.IsProfile p₁ (R ^ 2)) (hp₂ : BOC.IsProfile p₂ (R ^ 2)) (u : ℂ) :
    masterChi p₁ p₂ R u = ∫ t in Ioo 0 R, (Ioi ‖u‖).indicator (masterDens p₁ p₂) t := by
  rw [masterChi, sFn_sub_sFn_eq_integral hR hp₁ hp₂, ← integral_const_mul,
    show Ioo ‖u‖ R = Ioo 0 R ∩ Ioi ‖u‖ by
      ext t
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(norm_nonneg _).trans_lt h1, h2⟩, h1⟩,
        fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩,
    ← setIntegral_indicator measurableSet_Ioi]

/-- `χ ≥ 0`. -/
lemma masterChi_nonneg {p₁ p₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp₁ : BOC.IsProfile p₁ (R ^ 2)) (hp₂ : BOC.IsProfile p₂ (R ^ 2))
    (hM : ∀ t ∈ Ioo 0 R, BOC.massFn p₂ (t ^ 2) ≤ BOC.massFn p₁ (t ^ 2)) (u : ℂ) :
    0 ≤ masterChi p₁ p₂ R u := by
  rw [masterChi, sFn_sub_sFn_eq_integral hR hp₁ hp₂]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_)
  exact div_nonneg (sub_nonneg.2 (hM t ⟨lt_of_le_of_lt (norm_nonneg _) ht.1, ht.2⟩))
    (lt_of_le_of_lt (norm_nonneg _) ht.1).le

/-- Layer-cake representation of `χ(w - z)` as a lower integral. -/
lemma ofReal_masterChi_eq_lintegral {p₁ p₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp₁ : BOC.IsProfile p₁ (R ^ 2)) (hp₂ : BOC.IsProfile p₂ (R ^ 2))
    (hM : ∀ t ∈ Ioo 0 R, BOC.massFn p₂ (t ^ 2) ≤ BOC.massFn p₁ (t ^ 2)) (w z : ℂ) :
    ENNReal.ofReal (masterChi p₁ p₂ R (w - z)) =
      ∫⁻ t in Ioo 0 R, (if ‖w - z‖ < t then ENNReal.ofReal (masterDens p₁ p₂ t) else 0) := by
  have hg_int : IntegrableOn (masterDens p₁ p₂) (Ioo 0 R) := integrableOn_g_master hp₁ hp₂
  rw [masterChi_eq_integral hR hp₁ hp₂,
    ofReal_integral_eq_lintegral_ofReal (hg_int.indicator measurableSet_Ioi)
    (ae_restrict_of_ae (ae_of_all _ fun t ↦ ?_))]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    by_cases hwt : ‖w - z‖ < t <;> simp [hwt]
  · by_cases hwt : t ∈ Ioi ‖w - z‖
    · rw [indicator_of_mem hwt]
      exact masterDens_nonneg_of_pos hR.le hp₁ hp₂ hM
        (lt_of_le_of_lt (norm_nonneg _) (mem_Ioi.1 hwt))
    · simp [indicator_of_notMem hwt]

/-- The lower integral of a constant over the ball indicator. -/
lemma lintegral_ite_norm_sub_lt {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] (z : ℂ) {c : ℝ}
    (hc : 0 ≤ c) (t : ℝ) :
    (∫⁻ w, (if ‖w - z‖ < t then ENNReal.ofReal c else 0) ∂μ) =
      ENNReal.ofReal (c * (μ (ball z t)).toReal) := by
  have hset : (fun w : ℂ ↦ if ‖w - z‖ < t then ENNReal.ofReal c else 0) =
      (ball z t).indicator (fun _ ↦ ENNReal.ofReal c) := by
    ext w; by_cases hw : w ∈ ball z t
    · rw [indicator_of_mem hw, ite_eq_left_iff]
      intro h; exact absurd (by simpa [mem_ball, dist_eq_norm] using hw) h
    · rw [indicator_of_notMem hw, ite_eq_right_iff]
      intro h; exact absurd (by simpa [mem_ball, dist_eq_norm] using h) hw
  rw [hset, lintegral_indicator measurableSet_ball, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hfin : μ (ball z t) ≠ ∞ :=
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall z t).measure_lt_top).ne
  conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_mul hc]

/-- Fubini step of the master radial potential formula: `∫ χ(w - z) dμ(w)` equals
`(2/π) ∫₀ᴿ (m₁(t²) - m₂(t²)) / t · μ(D(z,t)) dt`. -/
lemma integral_masterChi_sub {p₁ p₂ : ℝ → ℝ} {R : ℝ} {μ : Measure ℂ} [IsLocallyFiniteMeasure μ]
    (hR : 0 < R) (hp₁ : BOC.IsProfile p₁ (R ^ 2)) (hp₂ : BOC.IsProfile p₂ (R ^ 2))
    (hM : ∀ t ∈ Ioo 0 R, BOC.massFn p₂ (t ^ 2) ≤ BOC.massFn p₁ (t ^ 2)) (z : ℂ) :
    ∫ w, masterChi p₁ p₂ R (w - z) ∂μ =
      (2 / Real.pi) * ∫ t in Ioo 0 R, ((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t) *
        (μ (ball z t)).toReal := by
  obtain ⟨hχ_cd, hχ_cs, _⟩ := chi_compactSupport_lap hR hp₁ hp₂
  have hχz_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ masterChi p₁ p₂ R (w - z)) :=
    hχ_cd.comp (contDiff_id.sub contDiff_const)
  have hχz_cs : HasCompactSupport (fun w ↦ masterChi p₁ p₂ R (w - z)) :=
    hχ_cs.comp_homeomorph (Homeomorph.subRight z)
  have hg_nonneg : ∀ t ∈ Ioo 0 R, 0 ≤ masterDens p₁ p₂ t := fun t ht ↦ masterDens_nonneg hM ht
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun w ↦ masterChi_nonneg hR hp₁ hp₂ hM (w - z))
    (integrable_continuous_compactSupport hχz_cd.continuous hχz_cs).aestronglyMeasurable]
  simp_rw [ofReal_masterChi_eq_lintegral hR hp₁ hp₂ hM _ z]
  have hmeas_prod : Measurable (fun p : ℂ × ℝ ↦
      if ‖p.1 - z‖ < p.2 then ENNReal.ofReal (masterDens p₁ p₂ p.2) else 0) := by
    refine Measurable.ite
      (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const))
        continuous_snd).measurableSet
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul
        (((hp₁.contDiff_massFn.continuous.comp (continuous_pow 2)).measurable.sub
          (hp₂.contDiff_massFn.continuous.comp (continuous_pow 2)).measurable).div
          measurable_id)).comp measurable_snd)) measurable_const
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      lintegral_ite_norm_sub_lt z (hg_nonneg t ht) t]
  have hbound : IntegrableOn (fun t ↦ masterDens p₁ p₂ t * (μ (ball z t)).toReal) (Ioo 0 R) := by
    have hmul : IntegrableOn (fun t ↦ (2 / Real.pi) *
        (((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t) * (μ (ball z t)).toReal))
        (Ioo 0 R) :=
      (integrableOn_master_rhs z inferInstance hp₁ hp₂ hM).const_mul (2 / Real.pi)
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only [masterDens]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hbound (ae_restrict_of_ae (ae_of_all _ fun t ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · simp [ball_eq_empty.2 ht0]
    · exact mul_nonneg (masterDens_nonneg_of_pos hR.le hp₁ hp₂ hM ht0) ENNReal.toReal_nonneg))]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (hg_nonneg t ht) ENNReal.toReal_nonneg)]
  simp only [masterDens, mul_assoc]
  rw [integral_const_mul]

/-- Integrability of `φ · (p(‖z - ·‖²) / π)` for a continuous `φ` and a profile `p`. -/
lemma integrable_mul_profile {φ : ℂ → ℝ} (hφ : Continuous φ) {p : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hp : BOC.IsProfile p (R ^ 2)) (z : ℂ) :
    Integrable (fun w ↦ φ w * (p (‖z - w‖ ^ 2) / Real.pi)) := by
  refine (hφ.mul ((hp.continuous.comp
    (continuous_norm.comp (continuous_const.sub continuous_id) |>.pow 2)).div_const
    _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z R) fun w hw ↦ ?_)
  by_contra hwR
  rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hwR
  have hp0 : p (‖z - w‖ ^ 2) = 0 := hp.vanish _ (by gcongr)
  simp [hp0] at hw

theorem master_radial_potential {p₁ p₂ : ℝ → ℝ} {R : ℝ} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hR : 0 < R) (hp₁ : BOC.IsProfile p₁ (R ^ 2)) (hp₂ : BOC.IsProfile p₂ (R ^ 2))
    (hM : ∀ t ∈ Ioo 0 R, BOC.massFn p₂ (t ^ 2) ≤ BOC.massFn p₁ (t ^ 2))
    (hsub : IsSubharmonicWeight φ μ) (z : ℂ) :
    (∫ w, φ w * (p₂ (‖z - w‖ ^ 2) / Real.pi)) - (∫ w, φ w * (p₁ (‖z - w‖ ^ 2) / Real.pi)) =
      (2 / Real.pi) *
        ∫ t in Ioo 0 R, ((BOC.massFn p₁ (t ^ 2) - BOC.massFn p₂ (t ^ 2)) / t) *
          (μ (ball z t)).toReal := by
  have hloc : IsLocallyFiniteMeasure μ := hsub.locallyFinite
  obtain ⟨hχ_cd, hχ_cs, hχ_lap⟩ := chi_compactSupport_lap hR hp₁ hp₂
  have hχz_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ masterChi p₁ p₂ R (w - z)) :=
    hχ_cd.comp (contDiff_id.sub contDiff_const)
  have hχz_cs : HasCompactSupport (fun w ↦ masterChi p₁ p₂ R (w - z)) :=
    hχ_cs.comp_homeomorph (Homeomorph.subRight z)
  have hlap_eq := hsub.laplacian_eq (fun w ↦ masterChi p₁ p₂ R (w - z)) hχz_cd hχz_cs
  have hlap_rw : (fun w ↦ φ w * paperLap (fun u ↦ masterChi p₁ p₂ R (u - z)) w) =
      fun w ↦ φ w * (p₂ (‖z - w‖ ^ 2) / Real.pi) - φ w * (p₁ (‖z - w‖ ^ 2) / Real.pi) := by
    ext w; rw [paperLap_eq_boc_lap', BOC.lap_comp_sub, ← paperLap_eq_boc_lap', hχ_lap, norm_sub_rev]
    ring
  rw [hlap_rw, integral_sub (integrable_mul_profile hsub.continuous hR.le hp₂ z)
    (integrable_mul_profile hsub.continuous hR.le hp₁ z)] at hlap_eq
  rw [hlap_eq]
  exact integral_masterChi_sub hR hp₁ hp₂ hM z

theorem fderiv_conv_apply {φ G : ℂ → ℝ} (hφ : Continuous φ) (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (z v : ℂ) :
    fderiv ℝ (fun x ↦ ∫ w, φ w * G (x - w)) z v = ∫ w, φ w * fderiv ℝ G (z - w) v := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℂ)
  set R' : ℝ := max R 1
  have hts : tsupport G ⊆ ball 0 R' := hR.trans (ball_subset_ball (le_max_left R 1))
  obtain ⟨Cφ, hCφ⟩ := (isCompact_closedBall z (R' + 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  obtain ⟨CG, hCG⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
    (hG.continuous_fderiv one_ne_zero).continuousOn
  set F : ℂ → ℂ → ℝ := fun x w ↦ φ w * G (x - w)
  set F' : ℂ → ℂ → (ℂ →L[ℝ] ℝ) := fun x w ↦ φ w • fderiv ℝ G (x - w)
  have h_zero : ∀ x ∈ ball z 1, ∀ w ∉ closedBall z (R' + 1),
      G (x - w) = 0 ∧ fderiv ℝ G (x - w) = 0 := fun x hx w hw ↦ by
    rw [mem_closedBall, not_le, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm] at hx
    have hxw : x - w ∉ tsupport G := fun hmem ↦ by
      have h1 : ‖x - w‖ < R' := by simpa [dist_zero_right] using hts hmem
      have h2 : ‖w - z‖ ≤ ‖x - w‖ + ‖x - z‖ := by
        simpa [dist_eq_norm, norm_sub_rev w x] using dist_triangle w x z
      linarith
    rw [notMem_tsupport_iff_eventuallyEq] at hxw
    exact ⟨hxw.eq_of_nhds, hxw.fderiv_eq.trans (by simp)⟩
  have hF_meas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦
      (hφ.mul (hG.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F z) volume := by
    refine (hφ.mul (hG.continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (R' + 1))
        fun w hw ↦ ?_)
    by_contra hwn
    simp only [Function.mem_support, ne_eq, Pi.mul_apply, Function.comp_apply, Pi.sub_apply,
      id_eq] at hw
    rw [(h_zero z (mem_ball_self one_pos) w hwn).1, mul_zero] at hw
    exact hw rfl
  have hF'_meas : AEStronglyMeasurable (F' z) volume :=
    (hφ.smul ((hG.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂volume, ∀ x ∈ ball z 1,
      ‖F' x w‖ ≤ (closedBall z (R' + 1)).indicator (fun _ ↦ max Cφ 0 * max CG 0) w := by
    refine ae_of_all _ fun w x hx ↦ ?_
    by_cases hw : w ∈ closedBall z (R' + 1)
    · rw [indicator_of_mem hw, norm_smul]
      by_cases hxw : x - w ∈ closedBall (0 : ℂ) R'
      · exact mul_le_mul ((hCφ w hw).trans (le_max_left _ _))
          ((hCG (x - w) hxw).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      · have hxw' : x - w ∉ tsupport G := fun hmem ↦ hxw (ball_subset_closedBall (hts hmem))
        rw [notMem_tsupport_iff_eventuallyEq] at hxw'
        have hfd0 : fderiv ℝ G (x - w) = 0 := hxw'.fderiv_eq.trans (by simp)
        simp only [hfd0, norm_zero, mul_zero]
        exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
    · rw [indicator_of_notMem hw]
      simp [F', (h_zero x hx w hw).2]
  have hbound_int : Integrable
      ((closedBall z (R' + 1)).indicator (fun _ ↦ max Cφ 0 * max CG 0)) volume :=
    (integrableOn_const
      (hs := (isCompact_closedBall z (R' + 1)).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hdiff : ∀ᵐ w ∂volume, ∀ x ∈ ball z 1, HasFDerivAt (fun x ↦ F x w) (F' x w) x := by
    refine ae_of_all _ fun w x _ ↦ ?_
    have hd : HasFDerivAt (fun x ↦ G (x - w)) (fderiv ℝ G (x - w)) x :=
      (hG.differentiable one_ne_zero (x - w)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const w)
    exact hd.const_mul (φ w)
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int hdiff
  have hF'_int : Integrable (F' z) volume :=
    Integrable.mono' hbound_int hF'_meas (h_bound.mono fun w hw ↦ hw z (mem_ball_self one_pos))
  rw [hfd.fderiv, ContinuousLinearMap.integral_apply hF'_int]
  simp [F']

theorem paperLap_even {G : ℂ → ℝ} (hG : ContDiff ℝ 2 G) (hrad : ∀ u, G (-u) = G u)
    (u : ℂ) : paperLap G (-u) = paperLap G u := by
  have hderiv1 : ∀ v x, fderiv ℝ (fun y ↦ G (-y)) x v = -fderiv ℝ G (-x) v := fun v x ↦ by
    have hd : fderiv ℝ (fun y ↦ G (-y)) x =
        (fderiv ℝ G (-x)).comp (-ContinuousLinearMap.id ℝ ℂ) :=
      ((hG.differentiable (by norm_num) (-x)).hasFDerivAt.comp x
        (hasFDerivAt_id x).neg).fderiv
    simp [hd]
  have hderiv2 : ∀ v x, fderiv ℝ (fun y ↦ fderiv ℝ G (-y) v) x v =
      -fderiv ℝ (fun y ↦ fderiv ℝ G y v) (-x) v := fun v x ↦ by
    have hG1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ G y v) :=
      (hG.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hd : fderiv ℝ (fun y ↦ fderiv ℝ G (-y) v) x =
        (fderiv ℝ (fun y ↦ fderiv ℝ G y v) (-x)).comp (-ContinuousLinearMap.id ℝ ℂ) :=
      ((hG1.differentiable one_ne_zero (-x)).hasFDerivAt.comp x
        (hasFDerivAt_id x).neg).fderiv
    simp [hd]
  have hcomp : ∀ v, fderiv ℝ (fun y ↦ fderiv ℝ G y v) u v =
      fderiv ℝ (fun y ↦ fderiv ℝ G y v) (-u) v := fun v ↦ by
    have hfun1 : (fun y ↦ fderiv ℝ (fun x ↦ G (-x)) y v) = fun y ↦ fderiv ℝ G y v := by
      ext y; simp [funext hrad]
    have hfun2 : (fun y ↦ fderiv ℝ (fun x ↦ G (-x)) y v) = fun y ↦ -fderiv ℝ G (-y) v :=
      funext (hderiv1 v)
    have h1 := congrArg (fun f ↦ fderiv ℝ f u v) hfun1
    rw [hfun2] at h1
    have hneg : fderiv ℝ (fun y ↦ -fderiv ℝ G (-y) v) u v =
        -fderiv ℝ (fun y ↦ fderiv ℝ G (-y) v) u v := by
      rw [fderiv_fun_neg]; simp
    rw [hneg, hderiv2 v u, neg_neg] at h1
    exact h1.symm
  have hda : DifferentiableAt ℝ (fderiv ℝ G) u :=
    BOC.differentiableAt_fderiv_of_contDiffAt hG.contDiffAt
  have hda' : DifferentiableAt ℝ (fderiv ℝ G) (-u) :=
    BOC.differentiableAt_fderiv_of_contDiffAt hG.contDiffAt
  simp only [paperLap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← BOC.fderiv_fderiv_apply_const hda 1 1, ← BOC.fderiv_fderiv_apply_const hda I I,
    ← BOC.fderiv_fderiv_apply_const hda' 1 1, ← BOC.fderiv_fderiv_apply_const hda' I I,
    hcomp 1, hcomp I]

theorem lap_conv_kernel {φ : ℂ → ℝ} {μ : Measure ℂ} (hsub : IsSubharmonicWeight φ μ)
    {G : ℂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) (hrad : ∀ u, G (-u) = G u)
    (z : ℂ) :
    paperLap (fun x ↦ ∫ w, φ w * G (x - w)) z = ∫ w, G (z - w) ∂μ := by
  set ψ : ℂ → ℝ := fun x ↦ ∫ w, φ w * G (x - w)
  have hG2 : ContDiff ℝ 2 G := hG.of_le (by simp)
  have hψ_cd : ContDiff ℝ 2 ψ := by
    have heq : ψ = MeasureTheory.convolution φ G (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      ext x; simp [ψ, MeasureTheory.convolution]
    rw [heq]
    exact hc.contDiff_convolution_right (n := 2) (ContinuousLinearMap.lsmul ℝ ℝ)
      hsub.continuous.locallyIntegrable hG2
  have hG1 : ∀ v : ℂ, ContDiff ℝ 1 (fun u ↦ fderiv ℝ G u v) := fun v ↦
    (hG2.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hGc1 : ∀ v : ℂ, HasCompactSupport (fun u ↦ fderiv ℝ G u v) := fun v ↦
    hc.fderiv_apply (𝕜 := ℝ) v
  have hfd_ψ : ∀ v : ℂ, (fun x ↦ fderiv ℝ ψ x v) = fun x ↦ ∫ w, φ w * fderiv ℝ G (x - w) v :=
    fun v ↦ funext fun x ↦ fderiv_conv_apply hsub.continuous (hG2.of_le (by norm_num)) hc x v
  have hlap_ψ : paperLap ψ z = ∫ w, φ w * paperLap G (z - w) := by
    have hψ_da := BOC.differentiableAt_fderiv_of_contDiffAt (hψ_cd.contDiffAt (x := z))
    have hG_da : ∀ w, DifferentiableAt ℝ (fderiv ℝ G) (z - w) := fun w ↦
      BOC.differentiableAt_fderiv_of_contDiffAt hG2.contDiffAt
    rw [paperLap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← BOC.fderiv_fderiv_apply_const hψ_da 1 1, ← BOC.fderiv_fderiv_apply_const hψ_da I I,
      hfd_ψ 1, hfd_ψ I,
      fderiv_conv_apply hsub.continuous (hG1 1) (hGc1 1) z 1,
      fderiv_conv_apply hsub.continuous (hG1 I) (hGc1 I) z I]
    have hi : ∀ v : ℂ,
        Integrable (fun w ↦ φ w * fderiv ℝ (fun u ↦ fderiv ℝ G u v) (z - w) v) := fun v ↦
      (hsub.continuous.mul ((hG1 v).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
        |>.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((hasCompactSupport_sub_left ((hGc1 v).fderiv_apply (𝕜 := ℝ) v) z).mul_left)
    rw [← integral_add (hi 1) (hi I), ← integral_const_mul]
    congr 1; ext w
    rw [paperLap, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← BOC.fderiv_fderiv_apply_const (hG_da w) 1 1,
      ← BOC.fderiv_fderiv_apply_const (hG_da w) I I]
    ring
  have hlap_sub := hsub.laplacian_eq (fun w ↦ G (w - z))
    (hG.comp (contDiff_id.sub contDiff_const)) (hc.comp_homeomorph (Homeomorph.subRight z))
  have heq1 : (fun w ↦ φ w * paperLap G (z - w)) =
      fun w ↦ φ w * paperLap (fun u ↦ G (u - z)) w := by
    ext w
    rw [paperLap_eq_boc_lap' (fun u ↦ G (u - z)) w, BOC.lap_comp_sub,
      ← paperLap_eq_boc_lap', ← neg_sub z w, paperLap_even hG2 hrad]
  have heq2 : (fun w ↦ G (w - z)) = fun w ↦ G (z - w) :=
    funext fun w ↦ by rw [← neg_sub, hrad]
  rw [hlap_ψ, heq1, hlap_sub, heq2]

theorem hasCompactSupport_kernel {a b : ℝ} (hab : a < b) :
    HasCompactSupport (BOC.kernel a b) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) (Real.sqrt (max b 0))) fun z hz ↦ ?_
  by_contra hzb
  rw [mem_closedBall_zero_iff, not_le] at hzb
  have hz2 : b ≤ ‖z‖ ^ 2 := by
    have h1 : Real.sqrt (max b 0) ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
    rw [Real.sq_sqrt (le_max_right b 0)] at h1
    exact (le_max_left b 0).trans h1
  exact hz (BOC.kernel_eq_zero hab hz2)

theorem tendsto_conv_kernel {φ : ℂ → ℝ} (hφ : Continuous φ) (z : ℂ) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ w, φ w * BOC.kernel ((ε n / 2) ^ 2) (ε n ^ 2) (z - w))
      atTop (𝓝 (φ z)) := by
  rw [Metric.tendsto_atTop]
  intro τ hτ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hφ.continuousAt (τ / 2) (half_pos hτ)
  rw [Metric.tendsto_atTop] at hε_lim
  obtain ⟨N, hN⟩ := hε_lim δ hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hεn : 0 < ε n := hε_pos n
  have hε_lt : ε n < δ := by simpa [Real.dist_eq, abs_of_pos hεn] using hN n hn
  have ha : 0 < (ε n / 2) ^ 2 := by positivity
  have hab : (ε n / 2) ^ 2 < ε n ^ 2 := by nlinarith
  set η := BOC.kernel ((ε n / 2) ^ 2) (ε n ^ 2)
  have hη_cs : HasCompactSupport η := hasCompactSupport_kernel hab
  have hη_cont : Continuous η := (BOC.contDiff_kernel _ _).continuous
  have hη_int1 : ∫ w, η (z - w) = 1 := by
    have heq : (fun w ↦ η (z - w)) = fun w ↦ η (w - z) := by
      ext w; simp [η, BOC.kernel, norm_sub_rev]
    rw [heq, integral_sub_right_eq_self η z]
    exact BOC.integral_kernel ha hab
  have hη_int_prod : Integrable (fun w ↦ φ w * η (z - w)) :=
    (hφ.mul (hη_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_sub_left hη_cs z).mul_left
  have hη_int_c : Integrable (fun w ↦ φ z * η (z - w)) :=
    (continuous_const.mul (hη_cont.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_sub_left hη_cs z).mul_left
  have hdiff : (∫ w, φ w * η (z - w)) - φ z = ∫ w, (φ w - φ z) * η (z - w) := by
    conv_lhs => rw [← mul_one (φ z), ← hη_int1, ← integral_const_mul]
    rw [← integral_sub hη_int_prod hη_int_c]
    congr 1; ext w; ring
  have hτ_int : Integrable (fun w ↦ (τ / 2) * η (z - w)) :=
    (continuous_const.mul (hη_cont.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_sub_left hη_cs z).mul_left
  rw [Real.dist_eq, hdiff]
  calc |∫ w, (φ w - φ z) * η (z - w)|
      ≤ ∫ w, |(φ w - φ z) * η (z - w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, (τ / 2) * η (z - w) := by
        refine integral_mono (by simpa [sub_mul] using (hη_int_prod.sub hη_int_c).abs)
          hτ_int fun w ↦ ?_
        rw [abs_mul, abs_of_nonneg (BOC.kernel_nonneg ha hab _)]
        by_cases hw : dist w z < ε n
        · exact mul_le_mul_of_nonneg_right (le_of_lt (hδ (hw.trans hε_lt)))
            (BOC.kernel_nonneg ha hab _)
        · have hw2 : ε n ^ 2 ≤ ‖z - w‖ ^ 2 := by
            rw [not_lt, dist_comm, dist_eq_norm] at hw; gcongr
          simp [η, BOC.kernel_eq_zero hab hw2]
    _ = τ / 2 := by rw [integral_const_mul, hη_int1, mul_one]
    _ < τ := half_lt_self hτ

theorem ball_sandwiched_of_kernel {μ : Measure ℂ} (hμ : IsLocallyFiniteMeasure μ)
    {G : ℂ → ℝ} {R₀ : ℝ} (hG_cont : Continuous G)
    (hG_nonneg : ∀ u, 0 ≤ G u) (hG_supp : ∀ u, R₀ ≤ ‖u‖ → G u = 0)
    (hG_cs : HasCompactSupport G) (hG_int : ∫ u, G u = 1) (z : ℂ) {r : ℝ} :
    μ (ball z (r - R₀)) ≤
        volume.withDensity (fun x ↦ ENNReal.ofReal (∫ w, G (x - w) ∂μ)) (ball z r) ∧
      volume.withDensity (fun x ↦ ENNReal.ofReal (∫ w, G (x - w) ∂μ)) (ball z r) ≤
        μ (ball z (r + R₀)) := by
  set g : ℂ → ℝ := fun x ↦ ∫ w, G (x - w) ∂μ
  have hG_ofReal_int : ∀ x : ℂ,
      ENNReal.ofReal (g x) = ∫⁻ w, ENNReal.ofReal (G (x - w)) ∂μ := fun x ↦ by
    have hint : Integrable (fun w ↦ G (x - w)) μ :=
      (hG_cont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hasCompactSupport_sub_left hG_cs x)
    exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w ↦ hG_nonneg (x - w))
  have hvol1 : ∫⁻ u : ℂ, ENNReal.ofReal (G u) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hG_cont.integrable_of_hasCompactSupport hG_cs)
      (ae_of_all _ hG_nonneg), hG_int, ENNReal.ofReal_one]
  have hswap : volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) (ball z r) =
      ∫⁻ w, (∫⁻ x in ball z r, ENNReal.ofReal (G (x - w))) ∂μ := by
    rw [withDensity_apply _ measurableSet_ball,
      setLIntegral_congr_fun measurableSet_ball (fun x _ ↦ hG_ofReal_int x)]
    have hm : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (G (p.1 - p.2))) :=
      ENNReal.measurable_ofReal.comp
        (hG_cont.measurable.comp (measurable_fst.sub measurable_snd))
    exact lintegral_lintegral_swap hm.aemeasurable
  rw [hswap]
  have hinner_le1 : ∀ w : ℂ, ∫⁻ x in ball z r, ENNReal.ofReal (G (x - w)) ≤ 1 := fun w ↦
    (setLIntegral_le_lintegral _ _).trans_eq (by
      rw [lintegral_sub_right_eq_self (f := fun x ↦ ENNReal.ofReal (G x)) w, hvol1])
  constructor
  · calc μ (ball z (r - R₀))
        = ∫⁻ _ in ball z (r - R₀), (1 : ℝ≥0∞) ∂μ := (setLIntegral_one _).symm
      _ ≤ ∫⁻ w in ball z (r - R₀),
            (∫⁻ x in ball z r, ENNReal.ofReal (G (x - w))) ∂μ := by
          refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun w hw ↦ ?_)
          have hcompl : ∀ x ∉ ball z r, ENNReal.ofReal (G (x - w)) = 0 := fun x hxr ↦ by
            rw [mem_ball, not_lt, dist_eq_norm] at hxr
            rw [mem_ball, dist_eq_norm] at hw
            have hdxw : R₀ ≤ ‖x - w‖ := by
              have htri : ‖x - z‖ ≤ ‖x - w‖ + ‖w - z‖ := by
                simpa [dist_eq_norm] using dist_triangle x w z
              linarith
            simp [hG_supp _ hdxw]
          have hfull : ∫⁻ x in ball z r, ENNReal.ofReal (G (x - w)) =
              ∫⁻ x, ENNReal.ofReal (G (x - w)) := by
            rw [← lintegral_indicator measurableSet_ball]
            congr 1; ext x
            by_cases hx : x ∈ ball z r <;> simp [hx, hcompl x]
          rw [hfull, lintegral_sub_right_eq_self (f := fun x ↦ ENNReal.ofReal (G x)) w, hvol1]
      _ ≤ ∫⁻ w, (∫⁻ x in ball z r, ENNReal.ofReal (G (x - w))) ∂μ :=
          setLIntegral_le_lintegral _ _
  · calc ∫⁻ w, (∫⁻ x in ball z r, ENNReal.ofReal (G (x - w))) ∂μ
        = ∫⁻ w in ball z (r + R₀),
            (∫⁻ x in ball z r, ENNReal.ofReal (G (x - w))) ∂μ := by
          rw [← lintegral_indicator measurableSet_ball]
          congr 1; ext w
          by_cases hw : w ∈ ball z (r + R₀)
          · simp [indicator_of_mem hw]
          · rw [indicator_of_notMem hw]
            rw [mem_ball, not_lt] at hw
            have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (G (x - w)))
                (volume.restrict (ball z r)) :=
              (ENNReal.measurable_ofReal.comp
                (hG_cont.measurable.comp (measurable_id.sub measurable_const))).aemeasurable
            have hzero : ∫⁻ x in ball z r, ENNReal.ofReal (G (x - w)) = 0 := by
              rw [setLIntegral_eq_zero_iff' measurableSet_ball hmeas]
              refine ae_of_all _ fun x hx ↦ ?_
              have hx' : x ∈ ball z r := hx
              rw [mem_ball] at hx'
              have hdxw : R₀ ≤ ‖x - w‖ := by
                have htri : dist w z ≤ dist x w + dist x z := by
                  simpa [dist_comm w x] using dist_triangle w x z
                rw [← dist_eq_norm x w]; linarith
              simp [hG_supp _ hdxw]
            exact hzero
      _ ≤ ∫⁻ _ in ball z (r + R₀), (1 : ℝ≥0∞) ∂μ :=
          setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun w _ ↦ hinner_le1 w)
      _ = μ (ball z (r + R₀)) := setLIntegral_one _

theorem le_of_forall_gt_one_mul_le {a b : ℝ≥0∞}
    (h : ∀ c : ℝ, 1 < c → a ≤ ENNReal.ofReal c * b) : a ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact le_top
  · rcases eq_or_ne b 0 with rfl | hb0
    · simpa using h 2 one_lt_two
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb_top
      have hε_pos : (0 : ℝ) < ε := hε
      set c : ℝ := 1 + (ε : ℝ) / b.toReal
      have hc : 1 < c := lt_add_of_pos_right 1 (div_pos hε_pos hb_pos)
      have hc_nn : 0 ≤ c := by linarith
      calc a ≤ ENNReal.ofReal c * b := h c hc
        _ = ENNReal.ofReal c * ENNReal.ofReal b.toReal := by rw [ENNReal.ofReal_toReal hb_top]
        _ = ENNReal.ofReal (c * b.toReal) := (ENNReal.ofReal_mul hc_nn).symm
        _ = ENNReal.ofReal (b.toReal + ε) := by
            congr 1; simp only [c]; field_simp [hb_pos.ne']
        _ = b + ε := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg,
              ENNReal.ofReal_toReal hb_top, ENNReal.ofReal_coe_nnreal]

theorem density_eq_of_ball_sandwiched {μ ν : Measure ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsand : ∀ z : ℂ, ∀ r > R₀,
      μ (ball z (r - R₀)) ≤ ν (ball z r) ∧ ν (ball z r) ≤ μ (ball z (r + R₀)))
    (hratio : ∀ c : ℝ, 1 < c → ∀ᶠ r in atTop, ∀ z : ℂ,
      μ (ball z (r + R₀)) ≤ ENNReal.ofReal c * μ (ball z (r - R₀)))
    (Γ : Set ℂ) :
    lowerDensity ν Γ = lowerDensity μ Γ ∧ upperDensity ν Γ = upperDensity μ Γ := by
  have hle_c : ∀ c : ℝ, 1 < c →
      lowerDensity ν Γ ≤ ENNReal.ofReal c * lowerDensity μ Γ ∧
      lowerDensity μ Γ ≤ ENNReal.ofReal c * lowerDensity ν Γ ∧
      upperDensity ν Γ ≤ ENNReal.ofReal c * upperDensity μ Γ ∧
      upperDensity μ Γ ≤ ENNReal.ofReal c * upperDensity ν Γ := fun c hc ↦ by
    have hc_pos : 0 < c := zero_lt_one.trans hc
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc_pos).ne'
    have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hμ_le_cν : ∀ᶠ r in atTop, ∀ z : ℂ,
        densityQuot ν Γ r z ≤ ENNReal.ofReal c * densityQuot μ Γ r z := by
      filter_upwards [eventually_gt_atTop R₀, hratio c hc] with r hr hrat z
      refine densityQuot_le_mul_of_measure_le hc0 hc_top Γ r z ?_
      calc μ (ball z r) ≤ μ (ball z (r + R₀)) := measure_mono (ball_subset_ball (by linarith))
        _ ≤ ENNReal.ofReal c * μ (ball z (r - R₀)) := hrat z
        _ ≤ ENNReal.ofReal c * ν (ball z r) := mul_le_mul_of_nonneg_left (hsand z r hr).1 bot_le
    have hν_le_cμ : ∀ᶠ r in atTop, ∀ z : ℂ,
        densityQuot μ Γ r z ≤ ENNReal.ofReal c * densityQuot ν Γ r z := by
      filter_upwards [eventually_gt_atTop R₀, hratio c hc] with r hr hrat z
      refine densityQuot_le_mul_of_measure_le hc0 hc_top Γ r z ?_
      calc ν (ball z r) ≤ μ (ball z (r + R₀)) := (hsand z r hr).2
        _ ≤ ENNReal.ofReal c * μ (ball z (r - R₀)) := hrat z
        _ ≤ ENNReal.ofReal c * μ (ball z r) :=
            mul_le_mul_of_nonneg_left (measure_mono (ball_subset_ball (by linarith))) bot_le
    exact ⟨lowerDensity_le_of_eventually_quot_le hc0 hc_top Γ hμ_le_cν,
      lowerDensity_le_of_eventually_quot_le hc0 hc_top Γ hν_le_cμ,
      upperDensity_le_of_eventually_quot_le hc0 hc_top Γ hμ_le_cν,
      upperDensity_le_of_eventually_quot_le hc0 hc_top Γ hν_le_cμ⟩
  refine ⟨le_antisymm (le_of_forall_gt_one_mul_le fun c hc ↦ (hle_c c hc).1)
      (le_of_forall_gt_one_mul_le fun c hc ↦ (hle_c c hc).2.1),
    le_antisymm (le_of_forall_gt_one_mul_le fun c hc ↦ (hle_c c hc).2.2.1)
      (le_of_forall_gt_one_mul_le fun c hc ↦ (hle_c c hc).2.2.2)⟩

theorem lipschitz_conv_kernel {μ : Measure ℂ} [IsLocallyFiniteMeasure μ]
    {m M R₀ : ℝ}
    (hle : ∀ E : Set ℂ, MeasurableSet E → μ E ≤ ENNReal.ofReal M * volume E)
    (hm : 0 < m) (hmM : m ≤ M) (hR₀ : 0 < R₀) {η : ℂ → ℝ}
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (hη_supp : ∀ u, R₀ ≤ ‖u‖ → η u = 0)
    (hη_int_μ : ∀ z, Integrable (fun w ↦ η (z - w)) μ)
    (hbounds : ∀ z, m ≤ ∫ w, η (z - w) ∂μ ∧ ∫ w, η (z - w) ∂μ ≤ M) :
    ∃ L : ℝ, ∀ z w, |∫ ζ, η (z - ζ) ∂μ - ∫ ζ, η (w - ζ) ∂μ| ≤ L * dist z w := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (hη_cd.continuous_fderiv (by simp)).continuousOn
  set L₀ : ℝ := max C 0
  set L : ℝ := max M (L₀ * M * Real.pi * (R₀ + 1) ^ 2)
  refine ⟨L, fun z w ↦ ?_⟩
  rcases le_or_gt 1 (dist z w) with hzw | hzw
  · have hdiff_le : |∫ ζ, η (z - ζ) ∂μ - ∫ ζ, η (w - ζ) ∂μ| ≤ M := by
      rw [abs_le]; constructor <;> linarith [(hbounds z).1, (hbounds z).2,
        (hbounds w).1, (hbounds w).2]
    exact hdiff_le.trans ((le_mul_of_one_le_right (hm.le.trans hmM) hzw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
  · have hlip_η : ∀ u v : ℂ, |η u - η v| ≤ L₀ * ‖u - v‖ := fun u v ↦ by
      have hfd : ∀ x ∈ univ, ‖fderiv ℝ η x‖ ≤ L₀ := fun x _ ↦ by
        by_cases hx : x ∈ closedBall (0 : ℂ) R₀
        · exact (hC x hx).trans (le_max_left _ _)
        · rw [mem_closedBall_zero_iff, not_le] at hx
          have h0 : η =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds
              (show R₀ < ‖x‖ from hx)] with y hy
            exact hη_supp y (mem_Ioi.1 hy).le
          have hfd0 : fderiv ℝ η x = 0 := h0.fderiv_eq.trans (by simp)
          simp [hfd0, L₀]
      simpa [Real.norm_eq_abs, norm_sub_rev, abs_sub_comm] using
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ hη_cd.differentiable (by simp) x) hfd
          convex_univ (mem_univ v) (mem_univ u)
    have hsupp_zw : ∀ ζ ∉ ball z (R₀ + 1), η (z - ζ) - η (w - ζ) = 0 := fun ζ hζ ↦ by
      rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hζ
      have h2 : R₀ ≤ ‖w - ζ‖ := by
        have htri : ‖z - ζ‖ ≤ ‖z - w‖ + ‖w - ζ‖ := by
          simpa [dist_eq_norm] using dist_triangle z w ζ
        rw [← dist_eq_norm z w] at htri; linarith
      rw [hη_supp _ (by linarith), hη_supp _ h2, sub_zero]
    rw [← integral_sub (hη_int_μ z) (hη_int_μ w)]
    calc |∫ ζ, (η (z - ζ) - η (w - ζ)) ∂μ|
        ≤ ∫ ζ, |η (z - ζ) - η (w - ζ)| ∂μ := abs_integral_le_integral_abs
      _ = ∫ ζ in ball z (R₀ + 1), |η (z - ζ) - η (w - ζ)| ∂μ := by
          rw [← integral_indicator measurableSet_ball]
          congr 1; ext ζ
          by_cases hζ : ζ ∈ ball z (R₀ + 1)
          · simp [indicator_of_mem hζ]
          · simp [indicator_of_notMem hζ, hsupp_zw ζ hζ]
      _ ≤ ∫ _ in ball z (R₀ + 1), L₀ * dist z w ∂μ := by
          refine setIntegral_mono_on (((hη_int_μ z).sub (hη_int_μ w)).abs.integrableOn)
            (integrableOn_const (hs := ((measure_mono ball_subset_closedBall).trans_lt
              (isCompact_closedBall z (R₀ + 1)).measure_lt_top).ne))
            measurableSet_ball fun ζ _ ↦ ?_
          calc |η (z - ζ) - η (w - ζ)| ≤ L₀ * ‖(z - ζ) - (w - ζ)‖ := hlip_η _ _
            _ = L₀ * dist z w := by simp [dist_eq_norm]
      _ = (L₀ * dist z w) * (μ (ball z (R₀ + 1))).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ (L₀ * dist z w) * (M * Real.pi * (R₀ + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_max_right _ _) dist_nonneg)
          have hm_le := hle (ball z (R₀ + 1)) measurableSet_ball
          rw [BOC.volume_ball_complex z (by positivity),
            ← ENNReal.ofReal_mul (hm.le.trans hmM)] at hm_le
          have hfin : μ (ball z (R₀ + 1)) ≠ ∞ := (hm_le.trans_lt ENNReal.ofReal_lt_top).ne
          rw [← ENNReal.ofReal_toReal hfin] at hm_le
          have := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hm.le.trans hmM)
            (by positivity))).1 hm_le
          linarith
      _ ≤ L * dist z w := by
          have heq : (L₀ * dist z w) * (M * Real.pi * (R₀ + 1) ^ 2) =
              (L₀ * M * Real.pi * (R₀ + 1) ^ 2) * dist z w := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

theorem conv_planeProfile_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} {a b R₀ B : ℝ}
    (hsub : IsSubharmonicWeight φ μ) (ha : 0 < a) (hab : a < b) (hR₀ : 0 < R₀)
    (hb_eq : b = R₀ ^ 2) (z : ℂ)
    (hlog_int : IntegrableOn (fun t : ℝ ↦ (μ (ball z t)).toReal / t) (Ioo 0 R₀))
    (hlog_le : (2 / Real.pi) * ∫ t in Ioo 0 R₀, (μ (ball z t)).toReal / t ≤ B) :
    0 ≤ (∫ w, φ w * BOC.kernel a b (z - w)) - φ z ∧
      (∫ w, φ w * BOC.kernel a b (z - w)) - φ z ≤ B := by
  have hloc : IsLocallyFiniteMeasure μ := hsub.locallyFinite
  set r₀ : ℝ := Real.sqrt a
  have hr₀ : 0 < r₀ := Real.sqrt_pos.2 ha
  set ε : ℕ → ℝ := fun n ↦ r₀ / (3 * (n + 1 : ℝ))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have : ε = fun n : ℕ ↦ (r₀ / 3) * (1 / ((n : ℝ) + 1)) := by
      ext n; dsimp only [ε]; rw [div_eq_mul_inv, mul_inv]; ring
    rw [this]
    simpa [one_div] using (tendsto_const_nhds (x := r₀ / 3)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hker : ∀ a' b' u, BOC.planeProfile a' b' (‖u‖ ^ 2) / Real.pi = BOC.kernel a' b' u :=
    fun _ _ _ ↦ rfl
  have hbound_n : ∀ n : ℕ,
      0 ≤ (∫ w, φ w * BOC.kernel a b (z - w)) -
        (∫ w, φ w * BOC.kernel ((ε n / 2) ^ 2) (ε n ^ 2) (z - w)) ∧
      (∫ w, φ w * BOC.kernel a b (z - w)) -
        (∫ w, φ w * BOC.kernel ((ε n / 2) ^ 2) (ε n ^ 2) (z - w)) ≤ B := fun n ↦ by
    have hε_lt : ε n < r₀ / 2 :=
      div_lt_div_of_pos_left hr₀ (by positivity)
        (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have ha₁ : 0 < (ε n / 2) ^ 2 := by positivity
    have hab₁ : (ε n / 2) ^ 2 < ε n ^ 2 := by nlinarith [hε_pos n]
    have hb₁_le : ε n ^ 2 ≤ a := by
      have h1 : ε n ^ 2 < r₀ ^ 2 := by nlinarith [hε_pos n]
      exact (by rwa [Real.sq_sqrt ha.le] at h1 : ε n ^ 2 < a).le
    have hp₁ := isProfile_of_le (BOC.isProfile_planeProfile ha₁ hab₁) (hb₁_le.trans hab.le)
    have hp₂ := BOC.isProfile_planeProfile ha hab
    have hp₁' : BOC.IsProfile (BOC.planeProfile ((ε n / 2) ^ 2) (ε n ^ 2)) (R₀ ^ 2) := by
      rwa [← hb_eq]
    have hp₂' : BOC.IsProfile (BOC.planeProfile a b) (R₀ ^ 2) := by rwa [← hb_eq]
    have hM : ∀ t ∈ Ioo 0 R₀, BOC.massFn (BOC.planeProfile a b) (t ^ 2) ≤
        BOC.massFn (BOC.planeProfile ((ε n / 2) ^ 2) (ε n ^ 2)) (t ^ 2) := fun t _ ↦
      massFn_planeProfile_le ha₁ hab₁ hb₁_le hab (sq_nonneg t)
    have hmaster := master_radial_potential hR₀ hp₁' hp₂' hM hsub z
    simp only [hker] at hmaster
    rw [hmaster]
    constructor
    · refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_)
      exact mul_nonneg (div_nonneg (sub_nonneg.2 (hM t ht)) ht.1.le) ENNReal.toReal_nonneg
    · have hint_mono :
          ∫ t in Ioo 0 R₀,
            ((BOC.massFn (BOC.planeProfile ((ε n / 2) ^ 2) (ε n ^ 2)) (t ^ 2) -
              BOC.massFn (BOC.planeProfile a b) (t ^ 2)) / t) * (μ (ball z t)).toReal ≤
            ∫ t in Ioo 0 R₀, (μ (ball z t)).toReal / t := by
        refine setIntegral_mono_on (integrableOn_master_rhs z hloc hp₁' hp₂' hM) hlog_int
          measurableSet_Ioo fun t ht ↦ ?_
        have hm_le1 : BOC.massFn (BOC.planeProfile ((ε n / 2) ^ 2) (ε n ^ 2)) (t ^ 2) -
            BOC.massFn (BOC.planeProfile a b) (t ^ 2) ≤ 1 := by
          linarith [(BOC.isProfile_planeProfile ha₁ hab₁).massFn_le_one (sq_nonneg t),
            hp₂.massFn_nonneg (sq_nonneg t)]
        calc ((BOC.massFn (BOC.planeProfile ((ε n / 2) ^ 2) (ε n ^ 2)) (t ^ 2) -
                BOC.massFn (BOC.planeProfile a b) (t ^ 2)) / t) * (μ (ball z t)).toReal
            ≤ (1 / t) * (μ (ball z t)).toReal :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_le1 ht.1.le)
                ENNReal.toReal_nonneg
          _ = (μ (ball z t)).toReal / t := by ring
      exact (mul_le_mul_of_nonneg_left hint_mono (by positivity)).trans hlog_le
  have htend := (tendsto_const_nhds (x := ∫ w, φ w * BOC.kernel a b (z - w))).sub
    (tendsto_conv_kernel hsub.continuous z hε_pos hε_lim)
  exact ⟨ge_of_tendsto htend (Eventually.of_forall fun n ↦ (hbound_n n).1),
    le_of_tendsto' htend (fun n ↦ (hbound_n n).2)⟩


/-- Internal helper definition. -/
noncomputable def annularRaw (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / ((2 * a + b) / 3 - a)) * BOC.cutProfile ((a + 2 * b) / 3) b t

/-- Internal helper definition. -/
noncomputable def annularProfile (a b t : ℝ) : ℝ :=
  annularRaw a b t / ∫ τ in (0 : ℝ)..b, annularRaw a b τ

theorem isProfile_annularProfile {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    BOC.IsProfile (annularProfile a b) b ∧ ∀ t ≤ a, annularProfile a b t = 0 := by
  set m₁ : ℝ := (2 * a + b) / 3
  set m₂ : ℝ := (a + 2 * b) / 3
  have hm1 : a < m₁ := by simp only [m₁]; linarith
  have hm12 : m₁ < m₂ := by simp only [m₁, m₂]; linarith
  have hm2 : m₂ < b := by simp only [m₂]; linarith
  have hraw_cd : ContDiff ℝ (⊤ : ℕ∞) (annularRaw a b) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (BOC.contDiff_cutProfile m₂ b)
  have hraw_nn : ∀ t, 0 ≤ annularRaw a b t := fun t ↦
    mul_nonneg (Real.smoothTransition.nonneg _) (BOC.cutProfile_mem_Icc m₂ b t).1
  have hraw_le : ∀ t ≤ a, annularRaw a b t = 0 := fun t ht ↦ by
    unfold annularRaw
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), zero_mul]
  have hraw_ge : ∀ t, b ≤ t → annularRaw a b t = 0 := fun t ht ↦ by
    unfold annularRaw
    rw [BOC.cutProfile_of_ge hm2 ht, mul_zero]
  have hraw_one : ∀ t ∈ uIcc m₁ m₂, annularRaw a b t = 1 := fun t ht ↦ by
    rw [uIcc_of_le hm12.le] at ht
    unfold annularRaw
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.2 hm1)]; linarith [ht.1]),
      BOC.cutProfile_of_le hm2 ht.2, mul_one]
  have hmass_pos : 0 < ∫ τ in (0 : ℝ)..b, annularRaw a b τ := by
    have hcont := hraw_cd.continuous
    have h1 : (∫ τ in m₁..m₂, annularRaw a b τ) ≤ ∫ τ in (0 : ℝ)..b, annularRaw a b τ :=
      intervalIntegral.integral_mono_interval (ha.le.trans hm1.le) hm12.le hm2.le
        (ae_of_all _ hraw_nn) (hcont.intervalIntegrable _ _)
    have h2 : ∫ τ in m₁..m₂, annularRaw a b τ = m₂ - m₁ := by
      rw [intervalIntegral.integral_congr hraw_one, intervalIntegral.integral_const, smul_eq_mul,
        mul_one]
    linarith [sub_pos.2 hm12]
  have h0 : annularRaw a b 0 = 0 := hraw_le 0 ha.le
  refine ⟨⟨ha.trans hab, hraw_cd.div_const _, fun t ↦ div_nonneg (hraw_nn t) hmass_pos.le,
    fun t ht ↦ by simp [annularProfile, hraw_ge t ht], ⟨a, ha, fun t ht ↦ by
      simp [annularProfile, hraw_le t ht.le, h0]⟩, ?_⟩,
    fun t ht ↦ by simp [annularProfile, hraw_le t ht]⟩
  unfold annularProfile
  rw [intervalIntegral.integral_div, div_self hmass_pos.ne']

theorem continuous_circleAverage {φ : ℂ → ℝ} (hφ : Continuous φ) (z : ℂ) :
    Continuous (fun s : ℝ ↦ Real.circleAverage φ z s) := by
  rw [continuous_iff_continuousAt]
  intro R
  rw [Metric.continuousAt_iff]
  intro τ hτ
  have huc : UniformContinuousOn φ (closedBall z (|R| + 1)) :=
    (isCompact_closedBall z (|R| + 1)).uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (τ / 2) (half_pos hτ)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun {s} hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hs1 : |s - R| < 1 := hs.trans_le (min_le_right _ _)
  have hsd : |s - R| < δ := hs.trans_le (min_le_left _ _)
  have hdiff : Real.circleAverage φ z s - Real.circleAverage φ z R =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (φ (circleMap z s θ) - φ (circleMap z R θ)) := by
    simp only [Real.circleAverage_def, smul_eq_mul, ← mul_sub]
    congr 1
    exact (intervalIntegral.integral_sub
      ((hφ.comp (continuous_circleMap z s)).intervalIntegrable _ _)
      ((hφ.comp (continuous_circleMap z R)).intervalIntegrable _ _)).symm
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  have hint : |∫ θ in (0 : ℝ)..2 * Real.pi, (φ (circleMap z s θ) - φ (circleMap z R θ))| ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, τ / 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((hφ.comp (continuous_circleMap z s)).sub
        (hφ.comp (continuous_circleMap z R))).abs.intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ ↦ ?_
    have hms : circleMap z s θ ∈ closedBall z (|R| + 1) := by
      rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero]
      linarith [abs_sub_abs_le_abs_sub s R]
    have hmR : circleMap z R θ ∈ closedBall z (|R| + 1) := by
      rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero]
      linarith
    have hdist : dist (circleMap z s θ) (circleMap z R θ) < δ := by
      rw [dist_eq_norm]
      have heq : circleMap z s θ - circleMap z R θ = ((s - R : ℝ) : ℂ) * Complex.exp (θ * I) := by
        simp [circleMap]; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
        mul_one]
      exact hsd
    exact (hδ _ hms _ hmR hdist).le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  calc (2 * Real.pi)⁻¹ *
        |∫ θ in (0 : ℝ)..2 * Real.pi, (φ (circleMap z s θ) - φ (circleMap z R θ))|
      ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (τ / 2)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = τ / 2 := by field_simp [Real.pi_pos.ne']
    _ < τ := half_lt_self hτ

/-- Circle average of `φ · β(‖z - ·‖²)/π` on the circle of radius `s > 0`. -/
private lemma circleAverage_mul_profile_smul {φ : ℂ → ℝ} (β : ℝ → ℝ) (z : ℂ) {s : ℝ}
    (hs : 0 < s) :
    (2 * Real.pi * s) • Real.circleAverage (fun w ↦ φ w * (β (‖z - w‖ ^ 2) / Real.pi)) z s =
      (2 * s * β (s ^ 2)) * Real.circleAverage φ z s := by
  have hcongr : Real.circleAverage (fun w ↦ φ w * (β (‖z - w‖ ^ 2) / Real.pi)) z s =
      (β (s ^ 2) / Real.pi) * Real.circleAverage φ z s := by
    have h1 : Real.circleAverage (fun w ↦ φ w * (β (‖z - w‖ ^ 2) / Real.pi)) z s =
        Real.circleAverage (fun w ↦ (β (s ^ 2) / Real.pi) * φ w) z s := by
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      rw [mem_sphere, dist_eq_norm, abs_of_pos hs] at hw
      rw [norm_sub_rev, hw, mul_comm]
    rw [h1, Real.circleAverage_def, Real.circleAverage_def]
    simp only [smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  rw [smul_eq_mul, hcongr]
  field_simp [Real.pi_pos.ne']

/-- The weight `s ↦ 2 s β(s²)` of the annular profile `β` is supported in `(R - ε, R)`, so
integrals over `(0, ∞)` reduce to integrals over `(R - ε, R)`. -/
private lemma integral_Ioi_annular_eq {R ε : ℝ} (hεn : 0 < ε) (hεR : ε < R / 4) (h : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), (2 * s * annularProfile ((R - ε) ^ 2) (R ^ 2) (s ^ 2)) * h s =
      ∫ s in Ioo (R - ε) R, (2 * s * annularProfile ((R - ε) ^ 2) (R ^ 2) (s ^ 2)) * h s := by
  have ha : 0 < (R - ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hab : (R - ε) ^ 2 < R ^ 2 := by nlinarith
  obtain ⟨hp, hp_le⟩ := isProfile_annularProfile ha hab
  have hsub : Ioo (R - ε) R ⊆ Ioi (0 : ℝ) :=
    Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith))
  have hzero : ∀ s ∈ Ioi (0 : ℝ), s ∉ Ioo (R - ε) R →
      (2 * s * annularProfile ((R - ε) ^ 2) (R ^ 2) (s ^ 2)) * h s = 0 := fun s hs hsn ↦ by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hsn
    rcases hsn with hle | hge
    · have hs0 : 0 ≤ s := (mem_Ioi.1 hs).le
      simp [hp_le (s ^ 2) (by nlinarith)]
    · simp [hp.vanish (s ^ 2) (by gcongr; linarith)]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1; ext s
  by_cases hs : s ∈ Ioo (R - ε) R
  · simp [indicator_of_mem hs, indicator_of_mem (hsub hs)]
  · by_cases hs0 : s ∈ Ioi (0 : ℝ)
    · simp [indicator_of_notMem hs, indicator_of_mem hs0, hzero s hs0 hs]
    · simp [indicator_of_notMem hs, indicator_of_notMem hs0]

/-- The weight `2 s β(s²)` of the annular profile has total mass `1`. -/
private lemma integral_Ioo_annular_mass {R ε : ℝ} (hR : 0 < R) (hεn : 0 < ε) (hεR : ε < R / 4) :
    ∫ s in Ioo (R - ε) R, 2 * s * annularProfile ((R - ε) ^ 2) (R ^ 2) (s ^ 2) = 1 := by
  have ha : 0 < (R - ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hab : (R - ε) ^ 2 < R ^ 2 := by nlinarith
  obtain ⟨hp, hp_le⟩ := isProfile_annularProfile ha hab
  set β := annularProfile ((R - ε) ^ 2) (R ^ 2)
  have h1 : ∫ s in (0 : ℝ)..R, β (s ^ 2) * (2 * s) = ∫ τ in (0 : ℝ)..R ^ 2, β τ := by
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := R)
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s) (g := β)
      (fun s _ ↦ (by simpa using hasDerivAt_pow 2 s : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s))
      (continuous_const.mul continuous_id).continuousOn hp.continuous
    simpa using hsub
  rw [hp.mass] at h1
  rw [← h1, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  symm
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1; ext s
  by_cases hs : s ∈ Ioo (R - ε) R
  · have hs0 : s ∈ Ioo 0 R := ⟨by linarith [hs.1], hs.2⟩
    simp [indicator_of_mem hs, indicator_of_mem hs0, mul_comm]
  · by_cases hs0 : s ∈ Ioo 0 R
    · have hsle : s ≤ R - ε := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
        exact hs.resolve_right (not_le.2 hs0.2)
      simp [indicator_of_notMem hs, indicator_of_mem hs0,
        hp_le (s ^ 2) (by nlinarith [hs0.1.le])]
    · simp [indicator_of_notMem hs, indicator_of_notMem hs0]

theorem tendsto_conv_annularProfile {φ : ℂ → ℝ} (hφ : Continuous φ) (z : ℂ) {R : ℝ}
    (hR : 0 < R) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lt : ∀ n, ε n < R / 4)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ w, φ w * (annularProfile ((R - ε n) ^ 2) (R ^ 2) (‖z - w‖ ^ 2) / Real.pi))
      atTop (𝓝 (Real.circleAverage φ z R)) := by
  rw [Metric.tendsto_atTop]
  intro τ hτ
  have hca := Metric.continuousAt_iff.1 ((continuous_circleAverage hφ z).continuousAt (x := R))
    (τ / 2) (half_pos hτ)
  obtain ⟨δ, hδ_pos, hδ⟩ := hca
  rw [Metric.tendsto_atTop] at hε_lim
  obtain ⟨N, hN⟩ := hε_lim δ hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hεn : 0 < ε n := hε_pos n
  have hεnR : ε n < R / 4 := hε_lt n
  have hε_δ : ε n < δ := by simpa [Real.dist_eq, abs_of_pos hεn] using hN n hn
  set a : ℝ := (R - ε n) ^ 2
  set b : ℝ := R ^ 2
  have ha : 0 < a := sq_pos_of_pos (by linarith)
  have hab : a < b := by simp only [a, b]; nlinarith
  obtain ⟨hp, hp_le⟩ := isProfile_annularProfile ha hab
  set β := annularProfile a b
  have hint_w : Integrable (fun w ↦ φ w * (β (‖z - w‖ ^ 2) / Real.pi)) :=
    integrable_mul_profile hφ hR.le hp z
  have hpolar := BOC.integral_eq_integral_circleAverage z hint_w
  have hca_eq : ∀ s ∈ Ioi (0 : ℝ),
      (2 * Real.pi * s) • Real.circleAverage (fun w ↦ φ w * (β (‖z - w‖ ^ 2) / Real.pi)) z s =
        (2 * s * β (s ^ 2)) * Real.circleAverage φ z s := fun s hs ↦
    circleAverage_mul_profile_smul β z hs
  have hIoo_eq := integral_Ioi_annular_eq hεn hεnR (fun s ↦ Real.circleAverage φ z s)
  have hmass_s := integral_Ioo_annular_mass hR hεn hεnR
  have hcont_ca := continuous_circleAverage hφ z
  have hwt_int : IntegrableOn (fun s ↦ 2 * s * β (s ^ 2)) (Ioo (R - ε n) R) :=
    (((continuous_const.mul continuous_id).mul
      (hp.continuous.comp (continuous_pow 2))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hprod_int : IntegrableOn (fun s ↦ (2 * s * β (s ^ 2)) * Real.circleAverage φ z s)
      (Ioo (R - ε n) R) :=
    (((continuous_const.mul continuous_id).mul (hp.continuous.comp (continuous_pow 2))).mul
      hcont_ca).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hconst_int : IntegrableOn (fun s ↦ (2 * s * β (s ^ 2)) * Real.circleAverage φ z R)
      (Ioo (R - ε n) R) := hwt_int.mul_const _
  rw [hpolar, setIntegral_congr_fun measurableSet_Ioi hca_eq, hIoo_eq, Real.dist_eq]
  have hdiff_int : (∫ s in Ioo (R - ε n) R, (2 * s * β (s ^ 2)) * Real.circleAverage φ z s) -
      Real.circleAverage φ z R =
      ∫ s in Ioo (R - ε n) R,
        (2 * s * β (s ^ 2)) * (Real.circleAverage φ z s - Real.circleAverage φ z R) := by
    conv_lhs => rw [← one_mul (Real.circleAverage φ z R), ← hmass_s, ← integral_mul_const]
    rw [← integral_sub hprod_int hconst_int]
    congr 1; ext s; ring
  rw [hdiff_int]
  calc |∫ s in Ioo (R - ε n) R,
        (2 * s * β (s ^ 2)) * (Real.circleAverage φ z s - Real.circleAverage φ z R)|
      ≤ ∫ s in Ioo (R - ε n) R,
          |(2 * s * β (s ^ 2)) * (Real.circleAverage φ z s - Real.circleAverage φ z R)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ s in Ioo (R - ε n) R, (2 * s * β (s ^ 2)) * (τ / 2) := by
        refine setIntegral_mono_on ?_ (hwt_int.mul_const _) measurableSet_Ioo fun s hs ↦ ?_
        · have habs := (hprod_int.sub hconst_int).abs
          exact Integrable.congr habs (ae_of_all _ fun s ↦ by simp only [Pi.sub_apply]; ring_nf)
        · have hwt_nn : 0 ≤ 2 * s * β (s ^ 2) :=
            mul_nonneg (mul_nonneg zero_le_two (by linarith [hs.1])) (hp.nonneg _)
          rw [abs_mul, abs_of_nonneg hwt_nn]
          refine mul_le_mul_of_nonneg_left ?_ hwt_nn
          have hsR : dist s R < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs.2), neg_sub]
            linarith [hs.1]
          exact (hδ hsR).le
    _ = τ / 2 := by rw [integral_mul_const, hmass_s, one_mul]
    _ < τ := half_lt_self hτ


end BD
