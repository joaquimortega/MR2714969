/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization.RadialAux
import BeurlingDensity.Regularization.GenWeightAux

/-!
# M01 — Weight regularization, Riesz–Jensen formula, and space/density transfer

Bridge between `BD` distributional weights (`IsBoundedLapWeight`, `IsGenSubharmonicWeight`) and
`BOC` smooth weights, smooth radial mollification `φ_δ = φ * η_δ`, the Riesz–Jensen formula,
equivalence of weighted Fock/sequence norms under bounded perturbations of `φ`, and the §2 remarks
on general weights with bounded local logarithmic potential.

See `blueprint/M01_Regularization.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Definitional bridges to `BOC` -/

/-- `BD.paperLap` coincides definitionally with `BOC.lap`. -/
theorem paperLap_eq_boc_lap (φ : ℂ → ℝ) (z : ℂ) : paperLap φ z = BOC.lap φ z := rfl

/-- `BD.dbar` coincides definitionally with `BOC.dbar`. -/
theorem dbar_eq_boc_dbar (f : ℂ → ℂ) (z : ℂ) : dbar f z = BOC.dbar f z := rfl

/-- `BD.IsWeakDbarSol` coincides definitionally with `BOC.IsWeakDbarSol`. -/
theorem isWeakDbarSol_iff_boc (Ω : Set ℂ) (u g : ℂ → ℂ) :
    IsWeakDbarSol Ω u g ↔ BOC.IsWeakDbarSol Ω u g := Iff.rfl


/-- A `C²` function with paper-Laplacian bounded between `0 < m ≤ M` defines a bounded-Laplacian
weight with measure `paperLap φ · dm`. -/
theorem isBoundedLapWeight_of_contDiff {φ : ℂ → ℝ} {m M : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hm : 0 < m) (hmM : m ≤ M) (hbounds : ∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) :
    IsBoundedLapWeight φ (volume.withDensity fun z ↦ ENNReal.ofReal (paperLap φ z)) m M := by
  set ρ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (paperLap φ z)
  have hlap_cont : Continuous (paperLap φ) := continuous_paperLap hφ
  have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp hlap_cont.measurable
  have hρ_ge : ∀ z, ENNReal.ofReal m ≤ ρ z := fun z ↦ ENNReal.ofReal_le_ofReal (hbounds z).1
  have hρ_le : ∀ z, ρ z ≤ ENNReal.ofReal M := fun z ↦ ENNReal.ofReal_le_ofReal (hbounds z).2
  have hge : ∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal m * volume E ≤ volume.withDensity ρ E :=
    fun E hE ↦ by
      rw [withDensity_apply _ hE, ← setLIntegral_const]
      exact setLIntegral_mono_ae hρ_meas.aemeasurable (ae_of_all _ fun z _ ↦ hρ_ge z)
  have hle : ∀ E : Set ℂ, MeasurableSet E → volume.withDensity ρ E ≤ ENNReal.ofReal M * volume E :=
    fun E hE ↦ by
      rw [withDensity_apply _ hE, ← setLIntegral_const]
      exact setLIntegral_mono_ae' hE (ae_of_all _ fun z _ ↦ hρ_le z)
  have hloc : IsLocallyFiniteMeasure (volume.withDensity ρ) := by
    refine ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
    calc volume.withDensity ρ (ball x 1)
        ≤ ENNReal.ofReal M * volume (ball x 1) := hle _ measurableSet_ball
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  refine ⟨⟨hφ.continuous, hloc, ?_⟩, hm, hmM, hge, hle⟩
  intro χ hχ hχc
  have hlt : ∀ᵐ z ∂volume, ρ z < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hlt]
  have htoReal : ∀ z, (ρ z).toReal • χ z = χ z * paperLap φ z := fun z ↦ by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hm.le.trans (hbounds z).1), mul_comm]
  simp_rw [htoReal]
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  simpa only [paperLap_eq_boc_lap, mul_comm] using (BOC.integral_mul_lap hχ2 hχc hφ).symm

/-- Classical Fock weight `φ(z) = α |z|²` (`α > 0`): concrete witness for `IsBoundedLapWeight`. -/
theorem isBoundedLapWeight_quadratic {α : ℝ} (hα : 0 < α) :
    IsBoundedLapWeight (fun z ↦ α * ‖z‖ ^ 2) (ENNReal.ofReal α • volume) α α := by
  have hφ : ContDiff ℝ 2 (fun z : ℂ ↦ α * ‖z‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hlap : ∀ z, paperLap (fun w : ℂ ↦ α * ‖w‖ ^ 2) z = α :=
    fun z ↦ BOC.lap_const_mul_normSq α z
  have h := isBoundedLapWeight_of_contDiff hφ hα le_rfl (fun z ↦ ⟨(hlap z).ge, (hlap z).le⟩)
  simpa only [hlap, withDensity_const] using h

private theorem isSubharmonicWeight_quadratic_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    IsSubharmonicWeight (fun z ↦ ε * ‖z‖ ^ 2) (ENNReal.ofReal ε • volume) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simpa using isSubharmonicWeight_zero
  · exact (isBoundedLapWeight_quadratic hε_pos).subharmonic

/-- Adding `ε |z|²` (`ε ≥ 0`) shifts the Laplacian bounds by `+ε`. -/
theorem isBoundedLapWeight_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 ≤ ε) :
    IsBoundedLapWeight (fun z ↦ φ z + ε * ‖z‖ ^ 2) (μ + ENNReal.ofReal ε • volume)
      (m + ε) (M + ε) := by
  have : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  have hq := isSubharmonicWeight_quadratic_nonneg hε
  have : IsLocallyFiniteMeasure (ENNReal.ofReal ε • volume) := hq.locallyFinite
  have hadd_loc : IsLocallyFiniteMeasure (μ + ENNReal.ofReal ε • volume) := by
    refine ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
    rw [add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.2
      ⟨(measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall x 1).measure_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩
  refine ⟨⟨hφ.subharmonic.continuous.add hq.continuous, hadd_loc, ?_⟩,
    by linarith [hφ.hm], by linarith [hφ.hmM], ?_, ?_⟩
  · intro χ hχ hχc
    have hlap_cont : Continuous (paperLap χ) := continuous_paperLap (hχ.of_le (by simp))
    have hlap_cs : HasCompactSupport (paperLap χ) := hasCompactSupport_paperLap hχc
    have hi1 : Integrable (fun z ↦ φ z * paperLap χ z) :=
      (hφ.subharmonic.continuous.mul hlap_cont).integrable_of_hasCompactSupport hlap_cs.mul_left
    have hi2 : Integrable (fun z ↦ (ε * ‖z‖ ^ 2) * paperLap χ z) :=
      (hq.continuous.mul hlap_cont).integrable_of_hasCompactSupport hlap_cs.mul_left
    have hiχ1 : Integrable χ μ := integrable_continuous_compactSupport hχ.continuous hχc
    have hiχ2 : Integrable χ (ENNReal.ofReal ε • volume) :=
      integrable_continuous_compactSupport hχ.continuous hχc
    simp_rw [add_mul]
    rw [integral_add hi1 hi2, hφ.subharmonic.laplacian_eq χ hχ hχc,
      hq.laplacian_eq χ hχ hχc, integral_add_measure hiχ1 hiχ2]
  · intro E hE
    rw [add_apply, smul_apply, smul_eq_mul,
      ENNReal.ofReal_add hφ.hm.le hε, add_mul]
    exact add_le_add (hφ.measure_ge E hE) le_rfl
  · intro E hE
    rw [add_apply, smul_apply, smul_eq_mul,
      ENNReal.ofReal_add (hφ.hm.le.trans hφ.hmM) hε, add_mul]
    exact add_le_add (hφ.measure_le E hE) le_rfl


/-- Subtracting `ε |z|²` (`0 ≤ ε < m`) yields a bounded-Laplacian weight with bounds
`m - ε` and `M - ε` whose measure satisfies `ν + ε · vol = μ`. -/
theorem exists_isBoundedLapWeight_sub_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε0 : 0 ≤ ε) (hεm : ε < m) :
    ∃ ν : Measure ℂ, IsBoundedLapWeight (fun z ↦ φ z - ε * ‖z‖ ^ 2) ν (m - ε) (M - ε) ∧
      μ = ν + ENNReal.ofReal ε • volume := by
  have : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  have hac : μ ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have h0 : volume (toMeasurable volume s) = 0 := by rw [measure_toMeasurable]; exact hs
    have hle := hφ.measure_le (toMeasurable volume s) (measurableSet_toMeasurable volume s)
    rw [h0, mul_zero, nonpos_iff_eq_zero] at hle
    exact measure_mono_null (subset_toMeasurable volume s) hle
  set f := μ.rnDeriv volume
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μ volume
  have hμ_eq : volume.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ volume hac
  obtain ⟨hfa_ge, hfa_le⟩ := rnDeriv_ae_bounds hφ.hm hφ.measure_ge hφ.measure_le hμ_eq
  set g : ℂ → ℝ≥0∞ := fun z ↦ f z - ENNReal.ofReal ε
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  set ν := volume.withDensity g
  have hsplit : μ = ν + ENNReal.ofReal ε • volume := by
    ext E hE
    rw [add_apply, withDensity_apply _ hE, smul_apply, smul_eq_mul,
      ← setLIntegral_const, ← lintegral_add_left hg_meas, ← hμ_eq, withDensity_apply _ hE]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hfa_ge] with z hz
    exact (tsub_add_cancel_of_le ((ENNReal.ofReal_le_ofReal hεm.le).trans hz)).symm
  have hge : ∀ E : Set ℂ, MeasurableSet E → ENNReal.ofReal (m - ε) * volume E ≤ ν E := by
    intro E hE
    rw [withDensity_apply _ hE, ← setLIntegral_const]
    refine setLIntegral_mono_ae' hE ?_
    filter_upwards [hfa_ge] with z hz _
    rw [ENNReal.ofReal_sub _ hε0]
    exact tsub_le_tsub_right hz _
  have hle : ∀ E : Set ℂ, MeasurableSet E → ν E ≤ ENNReal.ofReal (M - ε) * volume E := by
    intro E hE
    rw [withDensity_apply _ hE, ← setLIntegral_const]
    refine setLIntegral_mono_ae' hE ?_
    filter_upwards [hfa_le] with z hz _
    rw [ENNReal.ofReal_sub _ hε0]
    exact tsub_le_tsub_right hz _
  have hloc : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
    calc ν (ball x 1) ≤ ENNReal.ofReal (M - ε) * volume (ball x 1) := hle _ measurableSet_ball
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hq := isSubharmonicWeight_quadratic_nonneg hε0
  have hq_loc : IsLocallyFiniteMeasure (ENNReal.ofReal ε • volume) := hq.locallyFinite
  refine ⟨ν, ⟨⟨hφ.subharmonic.continuous.sub hq.continuous, hloc, ?_⟩,
    sub_pos.2 hεm, sub_le_sub_right hφ.hmM ε, hge, hle⟩, hsplit⟩
  intro χ hχ hχc
  have hlap_cont : Continuous (paperLap χ) := continuous_paperLap (hχ.of_le (by simp))
  have hlap_cs : HasCompactSupport (paperLap χ) := hasCompactSupport_paperLap hχc
  have hi1 : Integrable (fun z ↦ φ z * paperLap χ z) :=
    (hφ.subharmonic.continuous.mul hlap_cont).integrable_of_hasCompactSupport hlap_cs.mul_left
  have hi2 : Integrable (fun z ↦ (ε * ‖z‖ ^ 2) * paperLap χ z) :=
    (hq.continuous.mul hlap_cont).integrable_of_hasCompactSupport hlap_cs.mul_left
  have hiχ1 : Integrable χ ν := integrable_continuous_compactSupport hχ.continuous hχc
  have hiχ2 : Integrable χ (ENNReal.ofReal ε • volume) :=
    integrable_continuous_compactSupport hχ.continuous hχc
  simp_rw [sub_mul]
  rw [integral_sub hi1 hi2, hφ.subharmonic.laplacian_eq χ hχ hχc,
    hq.laplacian_eq χ hχ hχc, hsplit, integral_add_measure hiχ1 hiχ2, add_sub_cancel_right]


/-- If `a ≤ b + x` and `x ≤ (c - 1) b` with `1 < c`, then `a ≤ c b`. -/
private lemma le_mul_of_le_add_of_le {a b x : ℝ≥0∞} {c : ℝ} (hc : 1 < c) (h : a ≤ b + x)
    (hx : x ≤ ENNReal.ofReal (c - 1) * b) : a ≤ ENNReal.ofReal c * b := by
  refine h.trans ((add_le_add le_rfl hx).trans_eq ?_)
  nth_rw 1 [← one_mul b]
  rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hc.le)]
  ring_nf

/-- Upper mass bound `μ(D(z,t)) ≤ M π t²` for a measure with density at most `M`. -/
private lemma toReal_measure_ball_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (μ (ball z t)).toReal ≤ M * Real.pi * t ^ 2 := by
  have hm_le := hφ.measure_le (ball z t) measurableSet_ball
  rw [BOC.volume_ball_complex z ht, ← ENNReal.ofReal_mul (hφ.hm.le.trans hφ.hmM)] at hm_le
  have hfin : μ (ball z t) ≠ ∞ := (hm_le.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hfin] at hm_le
  have := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hφ.hm.le.trans hφ.hmM)
    (mul_nonneg Real.pi_pos.le (sq_nonneg t)))).1 hm_le
  linarith

/-- A continuous compactly supported kernel, reflected and translated, is integrable against
any locally finite measure. -/
private lemma integrable_kernel_sub {η : ℂ → ℝ} (hη : Continuous η) (hs : HasCompactSupport η)
    (ν : Measure ℂ) [IsLocallyFiniteMeasure ν] (z : ℂ) : Integrable (fun w ↦ η (z - w)) ν :=
  (hη.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (hasCompactSupport_sub_left hs z)

/-- A radial kernel of integral `1` has translates `w ↦ η (z - w)` of integral `1`. -/
private lemma integral_kernel_sub_eq_one {η : ℂ → ℝ} (hη_rad : ∀ u, η (-u) = η u)
    (hη_int : ∫ u, η u = 1) (z : ℂ) : ∫ w, η (z - w) = 1 := by
  have heq : (fun w ↦ η (z - w)) = fun w ↦ η (w - z) := funext fun w ↦ by
    rw [← neg_sub, hη_rad]
  rw [heq, integral_sub_right_eq_self η z, hη_int]

/-- Integrating a nonnegative, radial, continuous kernel of integral `1` against a measure with
density between `m` and `M` gives a value in `[m, M]`. -/
private lemma integral_kernel_sub_mem_Icc {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {η : ℂ → ℝ} (hη_cont : Continuous η)
    (hη_cs : HasCompactSupport η) (hη_nonneg : ∀ u, 0 ≤ η u) (hη_rad : ∀ u, η (-u) = η u)
    (hη_int : ∫ u, η u = 1) (z : ℂ) :
    m ≤ ∫ w, η (z - w) ∂μ ∧ ∫ w, η (z - w) ∂μ ≤ M := by
  have : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  have hη_int_μ := integrable_kernel_sub hη_cont hη_cs μ z
  have hη_int_vol := integrable_kernel_sub hη_cont hη_cs volume z
  have hm_le : ENNReal.ofReal m • volume ≤ μ :=
    Measure.le_iff.2 fun E hE ↦ by rw [smul_apply, smul_eq_mul]; exact hφ.measure_ge E hE
  have hM_ge : μ ≤ ENNReal.ofReal M • volume :=
    Measure.le_iff.2 fun E hE ↦ by rw [smul_apply, smul_eq_mul]; exact hφ.measure_le E hE
  have h1 := lintegral_mono' hm_le (le_refl fun w ↦ ENNReal.ofReal (η (z - w)))
  have h2 := lintegral_mono' hM_ge (le_refl fun w ↦ ENNReal.ofReal (η (z - w)))
  have hvol : ∫⁻ w, ENNReal.ofReal (η (z - w)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hη_int_vol
      (ae_of_all _ fun w ↦ hη_nonneg (z - w)), integral_kernel_sub_eq_one hη_rad hη_int z,
      ENNReal.ofReal_one]
  have hμ_int : ∫⁻ w, ENNReal.ofReal (η (z - w)) ∂μ = ENNReal.ofReal (∫ w, η (z - w) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hη_int_μ
      (ae_of_all _ fun w ↦ hη_nonneg (z - w))).symm
  rw [lintegral_smul_measure, smul_eq_mul, hvol, mul_one, hμ_int] at h1 h2
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun w ↦ hη_nonneg (z - w))).1 h1,
    (ENNReal.ofReal_le_ofReal_iff (hφ.hm.le.trans hφ.hmM)).1 h2⟩

/-- The logarithmic integral `∫₀^δ μ(D(z,t))/t dt` of a bounded-Laplacian measure exists and is
at most `(π/2) M δ²`. -/
private lemma integrableOn_measure_ball_div_and_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M δ : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hδ : 0 < δ) (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (μ (ball z t)).toReal / t) (Ioo 0 δ) ∧
      (2 / Real.pi) * ∫ t in Ioo 0 δ, (μ (ball z t)).toReal / t ≤ M * δ ^ 2 := by
  have : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  have hmono_meas := monotone_toReal_measure_ball (μ := μ) z
  have hμ_le : ∀ t ∈ Ioo 0 δ, (μ (ball z t)).toReal / t ≤ M * Real.pi * t := fun t ht ↦ by
    calc (μ (ball z t)).toReal / t ≤ (M * Real.pi * t ^ 2) / t :=
          div_le_div_of_nonneg_right (toReal_measure_ball_le hφ z ht.1.le) ht.1.le
      _ = M * Real.pi * t := by field_simp [ht.1.ne']
  have hbound_int : IntegrableOn (fun t : ℝ ↦ M * Real.pi * t) (Ioo 0 δ) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc (a := 0) (b := δ)).mono_set
      Ioo_subset_Icc_self
  have hlog_int : IntegrableOn (fun t : ℝ ↦ (μ (ball z t)).toReal / t) (Ioo 0 δ) := by
    refine Integrable.mono' hbound_int
      ((hmono_meas.measurable.div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (div_nonneg ENNReal.toReal_nonneg ht.1.le)]
    exact hμ_le t ht
  refine ⟨hlog_int, ?_⟩
  have hint_mono := setIntegral_mono_on hlog_int hbound_int measurableSet_Ioo hμ_le
  have hint_val : ∫ t in Ioo 0 δ, M * Real.pi * t = M * Real.pi * (δ ^ 2 / 2) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hδ.le, integral_id]
    ring_nf
  calc (2 / Real.pi) * ∫ t in Ioo 0 δ, (μ (ball z t)).toReal / t
      ≤ (2 / Real.pi) * (M * Real.pi * (δ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (hint_mono.trans_eq hint_val) (by positivity)
    _ = M * δ ^ 2 := by field_simp [Real.pi_pos.ne']

/-- The ratio `4 M δ r / (m (r - δ)²)` tends to `0` as `r → ∞`. -/
private lemma tendsto_ratio_sub_sq {m : ℝ} (M δ : ℝ) (hm : m ≠ 0) :
    Tendsto (fun r : ℝ ↦ 4 * M * δ * r / (m * (r - δ) ^ 2)) atTop (𝓝 0) := by
  have h1 : ∀ᶠ r : ℝ in atTop,
      4 * M * δ * r / (m * (r - δ) ^ 2) = (4 * M * δ / m) * (r / (r - δ) ^ 2) := by
    filter_upwards [eventually_gt_atTop δ] with r hr
    have : r - δ ≠ 0 := sub_ne_zero.2 hr.ne'
    field_simp
  rw [tendsto_congr' h1]
  have h2 : Tendsto (fun r : ℝ ↦ r / (r - δ) ^ 2) atTop (𝓝 0) := by
    have h3 : ∀ᶠ r : ℝ in atTop, r / (r - δ) ^ 2 = (1 / r) / (1 - δ / r) ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp [hr.ne']
    rw [tendsto_congr' h3]
    have hinv : Tendsto (fun r : ℝ ↦ 1 / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hden : Tendsto (fun r : ℝ ↦ (1 - δ / r) ^ 2) atTop (𝓝 1) := by
      have : Tendsto (fun r : ℝ ↦ 1 - δ / r) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using this.pow 2
    have hdiv : Tendsto (fun r ↦ (1 / r) / (1 - δ / r) ^ 2) atTop (𝓝 (0 / 1)) :=
      hinv.div hden one_ne_zero
    simpa using hdiv
  simpa using tendsto_const_nhds.mul h2

/-- The annulus `D(z, r + δ) \ D(z, r - δ)` carries at most `4 M π δ r` extra mass. -/
private lemma measure_ball_add_le_add {φ : ℂ → ℝ} {μ : Measure ℂ} {m M δ : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hδ : 0 < δ) {r : ℝ} (hr : δ < r) (z : ℂ) :
    μ (ball z (r + δ)) ≤ μ (ball z (r - δ)) + ENNReal.ofReal (4 * M * Real.pi * δ * r) := by
  have hsub : ball z (r + δ) ⊆ ball z (r - δ) ∪ (ball z (r + δ) \ ball z (r - δ)) :=
    fun x hx ↦ by
      by_cases hx' : x ∈ ball z (r - δ) <;> [exact Or.inl hx'; exact Or.inr ⟨hx, hx'⟩]
  calc μ (ball z (r + δ))
      ≤ μ (ball z (r - δ)) + μ (ball z (r + δ) \ ball z (r - δ)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ μ (ball z (r - δ)) +
          ENNReal.ofReal M * volume (ball z (r + δ) \ ball z (r - δ)) := by
        gcongr; exact hφ.measure_le _ (measurableSet_ball.diff measurableSet_ball)
    _ = μ (ball z (r - δ)) + ENNReal.ofReal (4 * M * Real.pi * δ * r) := by
        congr 1
        have hball_sub : ball z (r - δ) ⊆ ball z (r + δ) := ball_subset_ball (by linarith)
        have hfin : volume (ball z (r - δ)) ≠ ⊤ := measure_ball_lt_top.ne
        rw [measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet hfin,
          BOC.volume_ball_complex z (by linarith), BOC.volume_ball_complex z (by linarith),
          ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (sq_nonneg _)),
          ← ENNReal.ofReal_mul (hφ.hm.le.trans hφ.hmM)]
        congr 1; ring

/-- Ratio estimate for balls: if `4 M δ r / (m (r - δ)²) < c - 1` then
`μ(D(z, r + δ)) ≤ c · μ(D(z, r - δ))`. -/
private lemma measure_ball_add_le_mul {φ : ℂ → ℝ} {μ : Measure ℂ} {m M δ : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hδ : 0 < δ) {r c : ℝ} (hr : δ < r) (hc : 1 < c)
    (hrat : 4 * M * δ * r / (m * (r - δ) ^ 2) < c - 1) (z : ℂ) :
    μ (ball z (r + δ)) ≤ ENNReal.ofReal c * μ (ball z (r - δ)) := by
  have hdiff_le := measure_ball_add_le_add hφ hδ hr z
  have hlow : ENNReal.ofReal (m * Real.pi * (r - δ) ^ 2) ≤ μ (ball z (r - δ)) := by
    have hge := hφ.measure_ge (ball z (r - δ)) measurableSet_ball
    rw [BOC.volume_ball_complex z (by linarith), ← ENNReal.ofReal_mul hφ.hm.le] at hge
    simpa only [mul_assoc] using hge
  have hann_le : ENNReal.ofReal (4 * M * Real.pi * δ * r) ≤
      ENNReal.ofReal (c - 1) * μ (ball z (r - δ)) := by
    have hm_den_pos : 0 < m * Real.pi * (r - δ) ^ 2 :=
      mul_pos (mul_pos hφ.hm Real.pi_pos) (sq_pos_of_pos (sub_pos.2 hr))
    have hrat' : 4 * M * Real.pi * δ * r ≤ (c - 1) * (m * Real.pi * (r - δ) ^ 2) := by
      have h1 : 4 * M * δ * r / (m * (r - δ) ^ 2) * (m * Real.pi * (r - δ) ^ 2) =
          4 * M * Real.pi * δ * r := by
        have : r - δ ≠ 0 := sub_ne_zero.2 hr.ne'; field_simp [hφ.hm.ne']
      have h2 := mul_le_mul_of_nonneg_right hrat.le hm_den_pos.le
      linarith
    calc ENNReal.ofReal (4 * M * Real.pi * δ * r)
        ≤ ENNReal.ofReal ((c - 1) * (m * Real.pi * (r - δ) ^ 2)) :=
          ENNReal.ofReal_le_ofReal hrat'
      _ = ENNReal.ofReal (c - 1) * ENNReal.ofReal (m * Real.pi * (r - δ) ^ 2) :=
          ENNReal.ofReal_mul (sub_nonneg.2 hc.le)
      _ ≤ ENNReal.ofReal (c - 1) * μ (ball z (r - δ)) := by gcongr
  exact le_mul_of_le_add_of_le hc hdiff_le hann_le

/-- Smooth radial mollification of a bounded-Laplacian weight: for every `δ > 0`, there is a
smooth weight `ψ ∈ C^∞(ℂ)` with `0 ≤ ψ - φ ≤ M δ²`, `m ≤ Δψ ≤ M`, uniformly Lipschitz `Δψ`,
`BOC.GoodWeight (2ψ)`, and unchanged uniform densities `D^±`. -/
theorem exists_smooth_mollification {φ : ℂ → ℝ} {μ : Measure ℂ} {m M δ : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hδ : 0 < δ) :
    ∃ ψ : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ z, m ≤ paperLap ψ z ∧ paperLap ψ z ≤ M) ∧
      (∃ L : ℝ, ∀ z w, |paperLap ψ z - paperLap ψ w| ≤ L * dist z w) ∧
      (∀ z, 0 ≤ ψ z - φ z ∧ ψ z - φ z ≤ M * δ ^ 2) ∧
      BOC.GoodWeight (fun z ↦ 2 * ψ z) ∧
      (∀ Γ : Set ℂ,
        lowerDensity (volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)) Γ =
          lowerDensity μ Γ ∧
        upperDensity (volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)) Γ =
          upperDensity μ Γ) := by
  have : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  have : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  set a : ℝ := (δ / 2) ^ 2
  set b : ℝ := δ ^ 2
  have ha : 0 < a := by positivity
  have hab : a < b := by simp only [a, b]; nlinarith
  set η : ℂ → ℝ := BOC.kernel a b
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := BOC.contDiff_kernel a b
  have hη_cs : HasCompactSupport η := hasCompactSupport_kernel hab
  have hη_nonneg : ∀ u, 0 ≤ η u := BOC.kernel_nonneg ha hab
  have hη_supp : ∀ u, δ ≤ ‖u‖ → η u = 0 := fun u hu ↦
    BOC.kernel_eq_zero hab (by simp only [b]; gcongr)
  have hη_rad : ∀ u, η (-u) = η u := fun u ↦ by simp [η, BOC.kernel]
  have hη_int : ∫ u, η u = 1 := BOC.integral_kernel ha hab
  set ψ : ℂ → ℝ := MeasureTheory.convolution φ η (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hη_cs.contDiff_convolution_right (n := (⊤ : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
      hφ.subharmonic.continuous.locallyIntegrable hη_cd
  have hψ_lap : ∀ z, paperLap ψ z = ∫ w, η (z - w) ∂μ := fun z ↦
    lap_conv_kernel hφ.subharmonic hη_cd hη_cs hη_rad z
  have hη_int_μ : ∀ z, Integrable (fun w ↦ η (z - w)) μ :=
    integrable_kernel_sub hη_cd.continuous hη_cs μ
  have hbounds : ∀ z, m ≤ paperLap ψ z ∧ paperLap ψ z ≤ M := fun z ↦ by
    rw [hψ_lap z]
    exact integral_kernel_sub_mem_Icc hφ hη_cd.continuous hη_cs hη_nonneg hη_rad hη_int z
  refine ⟨ψ, hψ_cd, hbounds, ?_, ?_, ?_, ?_⟩
  · simpa only [hψ_lap] using lipschitz_conv_kernel hφ.measure_le hφ.hm hφ.hmM hδ hη_cd
      hη_supp hη_int_μ (fun z ↦ by simpa only [← hψ_lap z] using hbounds z)
  · intro z
    obtain ⟨hlog_int, hlog_le⟩ := integrableOn_measure_ball_div_and_le hφ hδ z
    exact conv_planeProfile_bounds hφ.subharmonic ha hab hδ rfl z hlog_int hlog_le
  · refine ⟨(contDiff_const.mul hψ_cd).of_le (by simp), fun z ↦ ?_, 2 * M, fun z ↦ ?_⟩
    · rw [BOC.lap_const_mul 2 (hψ_cd.contDiffAt.of_le (by simp)), ← paperLap_eq_boc_lap]
      linarith [hφ.hm, (hbounds z).1]
    · rw [BOC.lap_const_mul 2 (hψ_cd.contDiffAt.of_le (by simp)), ← paperLap_eq_boc_lap]
      linarith [(hbounds z).2]
  · intro Γ
    have hν_eq : (volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)) =
        volume.withDensity fun x ↦ ENNReal.ofReal (∫ w, η (x - w) ∂μ) := by
      simp only [hψ_lap]
    rw [hν_eq]
    refine density_eq_of_ball_sandwiched hδ (fun z r _ ↦
      ball_sandwiched_of_kernel this hη_cd.continuous hη_nonneg hη_supp hη_cs hη_int z)
      (fun c hc ↦ ?_) Γ
    filter_upwards [eventually_gt_atTop δ,
      (tendsto_ratio_sub_sq M δ hφ.hm.ne').eventually (Iio_mem_nhds (sub_pos.2 hc))]
      with r hr hrat z
    exact measure_ball_add_le_mul hφ hδ hr hc hrat z


/-- The difference of mass functions of the plane profile of width `ε` and the annular profile
`[R - ε, R]`; it is the integrand of the Riesz–Jensen approximation. -/
private noncomputable def rieszMassDiff (R ε t : ℝ) : ℝ :=
  BOC.massFn (BOC.planeProfile ((ε / 2) ^ 2) (ε ^ 2)) (t ^ 2) -
    BOC.massFn (annularProfile ((R - ε) ^ 2) (R ^ 2)) (t ^ 2)

/-- The annular profile `[R - ε, R]` has zero mass inside radius `R - ε`. -/
private lemma massFn_annularProfile_eq_zero {R ε t : ℝ} (hε : 0 < ε) (hεR : ε < R / 4)
    (ht0 : 0 ≤ t) (ht : t ≤ R - ε) :
    BOC.massFn (annularProfile ((R - ε) ^ 2) (R ^ 2)) (t ^ 2) = 0 := by
  have ha₂ : 0 < (R - ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hab₂ : (R - ε) ^ 2 < R ^ 2 := by nlinarith
  obtain ⟨_, hβ0⟩ := isProfile_annularProfile ha₂ hab₂
  unfold BOC.massFn
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
  · simp
  · intro τ hτ
    rw [uIcc_of_le (sq_nonneg t)] at hτ
    exact hβ0 τ (hτ.2.trans (pow_le_pow_left₀ ht0 ht 2))

/-- The plane profile of width `ε` has total mass `1` outside radius `ε`. -/
private lemma massFn_planeProfile_eq_one {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) :
    BOC.massFn (BOC.planeProfile ((ε / 2) ^ 2) (ε ^ 2)) (t ^ 2) = 1 :=
  (BOC.isProfile_planeProfile (by positivity) (by nlinarith)).massFn_of_ge
    (pow_le_pow_left₀ hε.le ht 2)

/-- `rieszMassDiff` is nonnegative for `t > 0`. -/
private lemma rieszMassDiff_nonneg {R ε t : ℝ} (hε : 0 < ε) (hεR : ε < R / 4) (ht : 0 < t) :
    0 ≤ rieszMassDiff R ε t := by
  have ha₁ : 0 < (ε / 2) ^ 2 := by positivity
  have hab₁ : (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
  have ha₂ : 0 < (R - ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hab₂ : (R - ε) ^ 2 < R ^ 2 := by nlinarith
  have hp₁ := BOC.isProfile_planeProfile ha₁ hab₁
  obtain ⟨hp₂, _⟩ := isProfile_annularProfile ha₂ hab₂
  unfold rieszMassDiff
  rcases le_or_gt t (R - ε) with hle | hgt
  · rw [massFn_annularProfile_eq_zero hε hεR ht.le hle, sub_zero]
    exact hp₁.massFn_nonneg (sq_nonneg t)
  · rw [massFn_planeProfile_eq_one hε (by linarith)]
    exact sub_nonneg.2 (hp₂.massFn_le_one (sq_nonneg t))

/-- `rieszMassDiff` is at most `1`. -/
private lemma rieszMassDiff_le_one {R ε t : ℝ} (hε : 0 < ε) (hεR : ε < R / 4) :
    rieszMassDiff R ε t ≤ 1 := by
  have ha₁ : 0 < (ε / 2) ^ 2 := by positivity
  have hab₁ : (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
  have ha₂ : 0 < (R - ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hab₂ : (R - ε) ^ 2 < R ^ 2 := by nlinarith
  have hp₁ := BOC.isProfile_planeProfile ha₁ hab₁
  obtain ⟨hp₂, _⟩ := isProfile_annularProfile ha₂ hab₂
  unfold rieszMassDiff
  linarith [hp₁.massFn_le_one (sq_nonneg t), hp₂.massFn_nonneg (sq_nonneg t)]

/-- `rieszMassDiff R ε t = 1` for `ε ≤ t ≤ R - ε`. -/
private lemma rieszMassDiff_eq_one {R ε t : ℝ} (hε : 0 < ε) (hεR : ε < R / 4) (h1 : ε ≤ t)
    (h2 : t ≤ R - ε) : rieszMassDiff R ε t = 1 := by
  unfold rieszMassDiff
  rw [massFn_planeProfile_eq_one hε h1, massFn_annularProfile_eq_zero hε hεR (hε.le.trans h1) h2,
    sub_zero]

/-- There is a sequence `ε n ∈ (0, R/4)` tending to `0`. -/
private lemma exists_pos_seq_lt_tendsto {R : ℝ} (hR : 0 < R) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n, ε n < R / 4) ∧ Tendsto ε atTop (𝓝 0) := by
  refine ⟨fun n ↦ R / (5 * (n + 1 : ℝ)), fun n ↦ by positivity, fun n ↦ ?_, ?_⟩
  · exact div_lt_div_of_pos_left hR (by positivity)
      (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  · have : (fun n : ℕ ↦ R / (5 * (n + 1 : ℝ))) = fun n : ℕ ↦ (R / 5) * (1 / ((n : ℝ) + 1)) := by
      ext n; rw [div_eq_mul_inv, mul_inv]; ring
    rw [this]
    simpa [one_div] using (tendsto_const_nhds (x := R / 5)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- The Riesz–Jensen identity for the approximating profiles of width `ε`. -/
private lemma riesz_jensen_approx_eq {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεR : ε < R / 4) :
    (∫ w, φ w * (annularProfile ((R - ε) ^ 2) (R ^ 2) (‖z - w‖ ^ 2) / Real.pi)) -
        (∫ w, φ w * BOC.kernel ((ε / 2) ^ 2) (ε ^ 2) (z - w)) =
      (2 / Real.pi) * ∫ t in Ioo 0 R,
        (rieszMassDiff R ε t / t) * (μ (ball z t)).toReal := by
  have ha₁ : 0 < (ε / 2) ^ 2 := by positivity
  have hab₁ : (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
  have hb₁_le : ε ^ 2 ≤ R ^ 2 := by nlinarith
  have hp₁ := isProfile_of_le (BOC.isProfile_planeProfile ha₁ hab₁) hb₁_le
  have ha₂ : 0 < (R - ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hab₂ : (R - ε) ^ 2 < R ^ 2 := by nlinarith
  obtain ⟨hp₂, _⟩ := isProfile_annularProfile ha₂ hab₂
  have hM : ∀ t ∈ Ioo 0 R,
      BOC.massFn (annularProfile ((R - ε) ^ 2) (R ^ 2)) (t ^ 2) ≤
        BOC.massFn (BOC.planeProfile ((ε / 2) ^ 2) (ε ^ 2)) (t ^ 2) := fun t ht ↦ by
    have := rieszMassDiff_nonneg hε hεR ht.1
    unfold rieszMassDiff at this
    linarith
  simpa [BOC.kernel, rieszMassDiff] using master_radial_potential hR hp₁ hp₂ hM hφ.subharmonic z

/-- Measurability of the Riesz–Jensen integrand. -/
private lemma aestronglyMeasurable_rieszMassDiff_mul {μ : Measure ℂ} [IsLocallyFiniteMeasure μ]
    (z : ℂ) {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R / 4) :
    AEStronglyMeasurable (fun t ↦ (rieszMassDiff R ε t / t) * (μ (ball z t)).toReal)
      (volume.restrict (Ioo 0 R)) := by
  have ha₁ : 0 < (ε / 2) ^ 2 := by positivity
  have hab₁ : (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
  have ha₂ : 0 < (R - ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hab₂ : (R - ε) ^ 2 < R ^ 2 := by nlinarith
  have hp₁ := BOC.isProfile_planeProfile ha₁ hab₁
  obtain ⟨hp₂, _⟩ := isProfile_annularProfile ha₂ hab₂
  have hm1 := (hp₁.contDiff_massFn.continuous.comp (continuous_pow 2)).measurable
  have hm2 := (hp₂.contDiff_massFn.continuous.comp (continuous_pow 2)).measurable
  exact (((hm1.sub hm2).div measurable_id).mul
    (monotone_toReal_measure_ball (μ := μ) z).measurable).aestronglyMeasurable

/-- Domination of the Riesz–Jensen integrand by `M π t`. -/
private lemma norm_rieszMassDiff_mul_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R ε t : ℝ} (hε : 0 < ε) (hεR : ε < R / 4)
    (ht : 0 < t) :
    ‖(rieszMassDiff R ε t / t) * (μ (ball z t)).toReal‖ ≤ M * Real.pi * t := by
  have hF_nn : 0 ≤ (rieszMassDiff R ε t / t) * (μ (ball z t)).toReal :=
    mul_nonneg (div_nonneg (rieszMassDiff_nonneg hε hεR ht) ht.le) ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg hF_nn]
  calc (rieszMassDiff R ε t / t) * (μ (ball z t)).toReal
      ≤ (1 / t) * (M * Real.pi * t ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right (rieszMassDiff_le_one hε hεR) ht.le)
          (toReal_measure_ball_le hφ z ht.le) ENNReal.toReal_nonneg
          (div_nonneg zero_le_one ht.le)
    _ = M * Real.pi * t := by field_simp [ht.ne']

/-- The Riesz–Jensen formula for a bounded-Laplacian weight:
`circleAverage φ z R - φ z = (2 / π) ∫₀ᴿ (μ(D(z, s)) / s) ds`. -/
theorem riesz_jensen {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    Real.circleAverage φ z R - φ z =
      (2 / Real.pi) * ∫ s in Ioo 0 R, (μ (ball z s)).toReal / s := by
  have : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  obtain ⟨ε, hε_pos, hε_lt, hε_lim⟩ := exists_pos_seq_lt_tendsto hR
  have hLHS : Tendsto (fun n : ℕ ↦
      (∫ w, φ w * (annularProfile ((R - ε n) ^ 2) (R ^ 2) (‖z - w‖ ^ 2) / Real.pi)) -
        (∫ w, φ w * BOC.kernel ((ε n / 2) ^ 2) (ε n ^ 2) (z - w)))
      atTop (𝓝 (Real.circleAverage φ z R - φ z)) :=
    (tendsto_conv_annularProfile hφ.subharmonic.continuous z hR hε_pos hε_lt hε_lim).sub
      (tendsto_conv_kernel hφ.subharmonic.continuous z hε_pos hε_lim)
  set F : ℕ → ℝ → ℝ := fun n t ↦ (rieszMassDiff R (ε n) t / t) * (μ (ball z t)).toReal
  have hbound_int : IntegrableOn (fun t : ℝ ↦ M * Real.pi * t) (Ioo 0 R) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc (a := 0) (b := R)).mono_set
      Ioo_subset_Icc_self
  have hlim_pt : ∀ᵐ t ∂(volume.restrict (Ioo 0 R)),
      Tendsto (fun n ↦ F n t) atTop (𝓝 ((μ (ball z t)).toReal / t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hmin : 0 < min t (R - t) := lt_min ht.1 (sub_pos.2 ht.2)
    rw [Metric.tendsto_atTop] at hε_lim
    obtain ⟨N, hN⟩ := hε_lim (min t (R - t)) hmin
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hεn : ε n < min t (R - t) := by
      simpa [Real.dist_eq, abs_of_pos (hε_pos n)] using hN n hn
    have h1 : ε n < t := hεn.trans_le (min_le_left _ _)
    have h2 : t ≤ R - ε n := by linarith [hεn.trans_le (min_le_right _ _)]
    simp only [F, rieszMassDiff_eq_one (hε_pos n) (hε_lt n) h1.le h2, one_div]
    ring
  have hRHS_int : Tendsto (fun n ↦ ∫ t in Ioo 0 R, F n t) atTop
      (𝓝 (∫ t in Ioo 0 R, (μ (ball z t)).toReal / t)) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ M * Real.pi * t)
      (fun n ↦ aestronglyMeasurable_rieszMassDiff_mul z (hε_pos n) (hε_lt n)) hbound_int
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact norm_rieszMassDiff_mul_le hφ z (hε_pos n) (hε_lt n) ht.1) hlim_pt
  have hRHS := tendsto_const_nhds (x := 2 / Real.pi) |>.mul hRHS_int
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦
    (riesz_jensen_approx_eq hφ z hR (hε_pos n) (hε_lt n)).symm)

/-! ### Transfer under bounded weight perturbations -/

private theorem exp_neg_le_exp_mul_exp_neg {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C) (z : ℂ) :
    Real.exp (-φ₁ z) ≤ Real.exp C * Real.exp (-φ₂ z) := by
  have h1 : -φ₁ z ≤ C + -φ₂ z := by
    have := (abs_le.1 (hC z)).1
    linarith
  calc Real.exp (-φ₁ z) ≤ Real.exp (C + -φ₂ z) := Real.exp_le_exp.2 h1
    _ = Real.exp C * Real.exp (-φ₂ z) := Real.exp_add C (-φ₂ z)

private theorem exp_nonneg_of_abs_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C) : 0 ≤ C ∧ 1 ≤ Real.exp C := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  exact ⟨h0, Real.one_le_exp h0⟩

/-- If `|φ₁ - φ₂| ≤ C` with `φ₁, φ₂` measurable, then `‖f‖_{φ₁,p} ≤ e^C ‖f‖_{φ₂,p}`. -/
theorem fockNorm_le_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockNorm φ₁ p f ≤ ENNReal.ofReal (Real.exp C) * fockNorm φ₂ p f := by
  unfold fockNorm
  by_cases hp : p = ∞
  · simp only [hp, ↓reduceIte, ENNReal.mul_iSup]
    refine iSup_le fun z ↦ le_iSup_of_le z ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos C).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖f z‖ * Real.exp (-φ₁ z)
        ≤ ‖f z‖ * (Real.exp C * Real.exp (-φ₂ z)) :=
          mul_le_mul_of_nonneg_left (exp_neg_le_exp_mul_exp_neg hC z) (norm_nonneg _)
      _ = Real.exp C * (‖f z‖ * Real.exp (-φ₂ z)) := by ring
  · simp only [hp, ↓reduceIte]
    set g₁ : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ₁ z) : ℂ)
    set g₂ : ℂ → ℂ := fun z ↦ f z * (Real.exp (-φ₂ z) : ℂ)
    by_cases h2 : AEStronglyMeasurable g₂ volume
    · have hexp_meas : Measurable (fun z ↦ ((Real.exp (φ₂ z - φ₁ z) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (hφ₂.sub hφ₁))
      have hg1_eq : g₁ = fun z ↦ g₂ z * ((Real.exp (φ₂ z - φ₁ z) : ℝ) : ℂ) := by
        ext z
        simp only [g₁, g₂, mul_assoc]
        congr 1
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      have h1 : AEStronglyMeasurable g₁ volume := by
        rw [hg1_eq]; exact h2.mul hexp_meas.aestronglyMeasurable
      have hmono : ∀ z, ‖g₁ z‖ₑ ≤ ‖(Real.exp C : ℝ) • g₂ z‖ₑ := fun z ↦ by
        rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
          coe_nnNorm, coe_nnNorm, norm_smul, Real.norm_of_nonneg (Real.exp_pos C).le]
        simp only [g₁, g₂, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        calc ‖f z‖ * Real.exp (-φ₁ z)
            ≤ ‖f z‖ * (Real.exp C * Real.exp (-φ₂ z)) :=
              mul_le_mul_of_nonneg_left (exp_neg_le_exp_mul_exp_neg hC z) (norm_nonneg _)
          _ = Real.exp C * (‖f z‖ * Real.exp (-φ₂ z)) := by ring
      calc eLpNorm g₁ p volume
          ≤ eLpNorm ((Real.exp C : ℝ) • g₂) p volume := eLpNorm_mono_eNorm h1 hmono
        _ = ‖Real.exp C‖ₑ * eLpNorm g₂ p volume := eLpNorm_const_smul _ _ _ _
        _ = ENNReal.ofReal (Real.exp C) * eLpNorm g₂ p volume := by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos C)]
    · have htop : eLpNorm g₂ p volume = ⊤ := by simp [eLpNorm, h2]
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos C)).ne']
      exact le_top

/-- If `|φ₁ - φ₂| ≤ C` with `φ₁, φ₂` measurable, then `𝓕^p_{φ₁} = 𝓕^p_{φ₂}`. -/
theorem memFock_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFock φ₁ p f ↔ MemFock φ₂ p f := by
  have hC' : ∀ z, |φ₂ z - φ₁ z| ≤ C := fun z ↦ by rw [abs_sub_comm]; exact hC z
  constructor <;> rintro ⟨hd, hf⟩ <;> refine ⟨hd, ?_⟩
  · exact (fockNorm_le_of_abs_sub_le hφ₂ hφ₁ hC' p f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  · exact (fockNorm_le_of_abs_sub_le hφ₁ hφ₂ hC p f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

private theorem fockNorm_infty_le_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C) (f : ℂ → ℂ) :
    fockNorm φ₁ ∞ f ≤ ENNReal.ofReal (Real.exp C) * fockNorm φ₂ ∞ f := by
  unfold fockNorm
  simp only [↓reduceIte, ENNReal.mul_iSup]
  refine iSup_le fun z ↦ le_iSup_of_le z ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos C).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖f z‖ * Real.exp (-φ₁ z)
      ≤ ‖f z‖ * (Real.exp C * Real.exp (-φ₂ z)) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_exp_mul_exp_neg hC z) (norm_nonneg _)
    _ = Real.exp C * (‖f z‖ * Real.exp (-φ₂ z)) := by ring

/-- If `|φ₁ - φ₂| ≤ C`, then `𝓕^{∞,0}_{φ₁} = 𝓕^{∞,0}_{φ₂}`. -/
theorem memFockZero_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ} (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (f : ℂ → ℂ) :
    MemFockZero φ₁ f ↔ MemFockZero φ₂ f := by
  have hC' : ∀ z, |φ₂ z - φ₁ z| ≤ C := fun z ↦ by rw [abs_sub_comm]; exact hC z
  suffices h : ∀ ψ₁ ψ₂ : ℂ → ℝ, (∀ z, |ψ₁ z - ψ₂ z| ≤ C) →
      MemFockZero ψ₂ f → MemFockZero ψ₁ f from
    ⟨fun hf ↦ h φ₂ φ₁ hC' hf, fun hf ↦ h φ₁ φ₂ hC hf⟩
  rintro ψ₁ ψ₂ hψ ⟨⟨hd, hnorm⟩, htend⟩
  refine ⟨⟨hd, ?_⟩, ?_⟩
  · exact (fockNorm_infty_le_of_abs_sub_le hψ f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnorm)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend.const_mul (Real.exp C))
      (fun z ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (fun z ↦ ?_)
    calc ‖f z‖ * Real.exp (-ψ₁ z)
        ≤ ‖f z‖ * (Real.exp C * Real.exp (-ψ₂ z)) :=
          mul_le_mul_of_nonneg_left (exp_neg_le_exp_mul_exp_neg hψ z) (norm_nonneg _)
      _ = Real.exp C * (‖f z‖ * Real.exp (-ψ₂ z)) := by ring

/-- If `|φ₁ - φ₂| ≤ C`, then `‖a|Γ‖_{φ₁,p} ≤ e^C ‖a|Γ‖_{φ₂,p}`. -/
theorem seqNorm_le_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ} (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) (a : ℂ → ℂ) :
    seqNorm φ₁ p Γ a ≤ ENNReal.ofReal (Real.exp C) * seqNorm φ₂ p Γ a := by
  unfold seqNorm
  by_cases hp : p = ∞
  · simp only [hp, ↓reduceIte, ENNReal.mul_iSup]
    refine iSup₂_le fun γ hγ ↦ le_iSup₂_of_le γ hγ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos C).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖a γ‖ * Real.exp (-φ₁ γ)
        ≤ ‖a γ‖ * (Real.exp C * Real.exp (-φ₂ γ)) :=
          mul_le_mul_of_nonneg_left (exp_neg_le_exp_mul_exp_neg hC γ) (norm_nonneg _)
      _ = Real.exp C * (‖a γ‖ * Real.exp (-φ₂ γ)) := by ring
  · simp only [hp, ↓reduceIte]
    by_cases hp0 : p = 0
    · simp only [hp0, ENNReal.toReal_zero, div_zero, ENNReal.rpow_zero, mul_one]
      exact ENNReal.one_le_ofReal.2 (exp_nonneg_of_abs_le hC).2
    · have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
      have hterm : ∀ γ : Γ,
          ENNReal.ofReal (‖a γ‖ * Real.exp (-φ₁ γ)) ^ p.toReal ≤
            ENNReal.ofReal (Real.exp C) ^ p.toReal *
              ENNReal.ofReal (‖a γ‖ * Real.exp (-φ₂ γ)) ^ p.toReal := fun γ ↦ by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        refine ENNReal.rpow_le_rpow ?_ hq.le
        rw [← ENNReal.ofReal_mul (Real.exp_pos C).le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖a γ‖ * Real.exp (-φ₁ γ)
            ≤ ‖a γ‖ * (Real.exp C * Real.exp (-φ₂ γ)) :=
              mul_le_mul_of_nonneg_left (exp_neg_le_exp_mul_exp_neg hC γ) (norm_nonneg _)
          _ = Real.exp C * (‖a γ‖ * Real.exp (-φ₂ γ)) := by ring
      have hsum : (∑' γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ₁ γ)) ^ p.toReal) ≤
          ENNReal.ofReal (Real.exp C) ^ p.toReal *
            (∑' γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ₂ γ)) ^ p.toReal) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_le_tsum hterm
      calc (∑' γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ₁ γ)) ^ p.toReal) ^ (1 / p.toReal)
          ≤ (ENNReal.ofReal (Real.exp C) ^ p.toReal *
              ∑' γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ₂ γ)) ^ p.toReal) ^
                (1 / p.toReal) := ENNReal.rpow_le_rpow hsum (by positivity)
        _ = (ENNReal.ofReal (Real.exp C) ^ p.toReal) ^ (1 / p.toReal) *
              (∑' γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ₂ γ)) ^ p.toReal) ^
                (1 / p.toReal) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = ENNReal.ofReal (Real.exp C) *
              (∑' γ : Γ, ENNReal.ofReal (‖a γ‖ * Real.exp (-φ₂ γ)) ^ p.toReal) ^
                (1 / p.toReal) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Sampling is invariant under bounded measurable perturbations of the weight. -/
theorem isSampling_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) :
    IsSampling φ₁ p Γ ↔ IsSampling φ₂ p Γ := by
  have hC' : ∀ z, |φ₂ z - φ₁ z| ≤ C := fun z ↦ by rw [abs_sub_comm]; exact hC z
  suffices h : ∀ ψ₁ ψ₂ : ℂ → ℝ, Measurable ψ₁ → Measurable ψ₂ →
      (∀ z, |ψ₁ z - ψ₂ z| ≤ C) → IsSampling ψ₁ p Γ → IsSampling ψ₂ p Γ from
    ⟨h φ₁ φ₂ hφ₁ hφ₂ hC, h φ₂ φ₁ hφ₂ hφ₁ hC'⟩
  rintro ψ₁ ψ₂ hψ₁ hψ₂ hψ ⟨C₁, hC₁_pos, hsamp⟩
  have hψ' : ∀ z, |ψ₂ z - ψ₁ z| ≤ C := fun z ↦ by rw [abs_sub_comm]; exact hψ z
  set K : ℝ≥0 := Real.toNNReal (Real.exp (2 * C))
  have hK_coe : (K : ℝ≥0∞) = ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (Real.exp C) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, two_mul]
  have hK_pos : 0 < K := by
    rw [Real.lt_toNNReal_iff_coe_lt]; exact Real.exp_pos _
  refine ⟨K * C₁, mul_pos hK_pos hC₁_pos, fun f hf ↦ ?_⟩
  have hf1 : MemFock ψ₁ p f := (memFock_iff_of_abs_sub_le hψ₂ hψ₁ hψ' p f).1 hf
  obtain ⟨hlow, hup⟩ := hsamp f hf1
  constructor
  · intro hp_ne
    have hlow' := hlow hp_ne
    have hE_ne0 : ENNReal.ofReal (Real.exp C) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.exp_pos C)).ne'
    have hE_netop : ENNReal.ofReal (Real.exp C) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ((K * C₁ : ℝ≥0) : ℝ≥0∞)⁻¹ * seqNorm ψ₂ p Γ f
        = ((K : ℝ≥0∞)⁻¹ * (C₁ : ℝ≥0∞)⁻¹) * seqNorm ψ₂ p Γ f := by
          rw [ENNReal.coe_mul, ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.2 hK_pos.ne'))
            (Or.inl ENNReal.coe_ne_top)]
      _ ≤ (K : ℝ≥0∞)⁻¹ * (C₁ : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp C) * seqNorm ψ₁ p Γ f) := by
          gcongr; exact seqNorm_le_of_abs_sub_le hψ' p Γ f
      _ = ((K : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp C)) *
            ((C₁ : ℝ≥0∞)⁻¹ * seqNorm ψ₁ p Γ f) := by ring
      _ ≤ (ENNReal.ofReal (Real.exp C))⁻¹ * fockNorm ψ₁ p f := by
          rw [hK_coe, ENNReal.mul_inv (Or.inl hE_ne0) (Or.inl hE_netop)]
          have hcancel : (ENNReal.ofReal (Real.exp C))⁻¹ * (ENNReal.ofReal (Real.exp C))⁻¹ *
              ENNReal.ofReal (Real.exp C) = (ENNReal.ofReal (Real.exp C))⁻¹ := by
            rw [mul_assoc, ENNReal.inv_mul_cancel hE_ne0 hE_netop, mul_one]
          rw [hcancel]
          gcongr
      _ ≤ (ENNReal.ofReal (Real.exp C))⁻¹ * (ENNReal.ofReal (Real.exp C) * fockNorm ψ₂ p f) := by
          gcongr; exact fockNorm_le_of_abs_sub_le hψ₁ hψ₂ hψ p f
      _ = fockNorm ψ₂ p f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hE_ne0 hE_netop, one_mul]
  · calc fockNorm ψ₂ p f
        ≤ ENNReal.ofReal (Real.exp C) * fockNorm ψ₁ p f :=
          fockNorm_le_of_abs_sub_le hψ₂ hψ₁ hψ' p f
      _ ≤ ENNReal.ofReal (Real.exp C) * ((C₁ : ℝ≥0∞) * seqNorm ψ₁ p Γ f) := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp C) *
            ((C₁ : ℝ≥0∞) * (ENNReal.ofReal (Real.exp C) * seqNorm ψ₂ p Γ f)) := by
          gcongr; exact seqNorm_le_of_abs_sub_le hψ p Γ f
      _ = ((K * C₁ : ℝ≥0) : ℝ≥0∞) * seqNorm ψ₂ p Γ f := by
          rw [ENNReal.coe_mul, hK_coe]; ring

/-- Sampling for `𝓕^{∞,0}` is invariant under bounded perturbations of the weight. -/
theorem isSamplingZero_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ} (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (Γ : Set ℂ) :
    IsSamplingZero φ₁ Γ ↔ IsSamplingZero φ₂ Γ := by
  have hC' : ∀ z, |φ₂ z - φ₁ z| ≤ C := fun z ↦ by rw [abs_sub_comm]; exact hC z
  suffices h : ∀ ψ₁ ψ₂ : ℂ → ℝ, (∀ z, |ψ₁ z - ψ₂ z| ≤ C) →
      IsSamplingZero ψ₁ Γ → IsSamplingZero ψ₂ Γ from
    ⟨h φ₁ φ₂ hC, h φ₂ φ₁ hC'⟩
  rintro ψ₁ ψ₂ hψ ⟨C₁, hC₁_pos, hsamp⟩
  have hψ' : ∀ z, |ψ₂ z - ψ₁ z| ≤ C := fun z ↦ by rw [abs_sub_comm]; exact hψ z
  set K : ℝ≥0 := Real.toNNReal (Real.exp (2 * C))
  have hK_coe : (K : ℝ≥0∞) = ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (Real.exp C) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, two_mul]
  have hK_pos : 0 < K := by
    rw [Real.lt_toNNReal_iff_coe_lt]; exact Real.exp_pos _
  refine ⟨K * C₁, mul_pos hK_pos hC₁_pos, fun f hf ↦ ?_⟩
  have hf1 : MemFockZero ψ₁ f := (memFockZero_iff_of_abs_sub_le hψ' f).1 hf
  calc fockNorm ψ₂ ∞ f
      ≤ ENNReal.ofReal (Real.exp C) * fockNorm ψ₁ ∞ f :=
        fockNorm_infty_le_of_abs_sub_le hψ' f
    _ ≤ ENNReal.ofReal (Real.exp C) * ((C₁ : ℝ≥0∞) * seqNorm ψ₁ ∞ Γ f) := by
        gcongr; exact hsamp f hf1
    _ ≤ ENNReal.ofReal (Real.exp C) *
          ((C₁ : ℝ≥0∞) * (ENNReal.ofReal (Real.exp C) * seqNorm ψ₂ ∞ Γ f)) := by
        gcongr; exact seqNorm_le_of_abs_sub_le hψ ∞ Γ f
    _ = ((K * C₁ : ℝ≥0) : ℝ≥0∞) * seqNorm ψ₂ ∞ Γ f := by
        rw [ENNReal.coe_mul, hK_coe]; ring

/-- Interpolation is invariant under bounded measurable perturbations of the weight. -/
theorem isInterpolating_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) :
    IsInterpolating φ₁ p Γ ↔ IsInterpolating φ₂ p Γ := by
  have hC' : ∀ z, |φ₂ z - φ₁ z| ≤ C := fun z ↦ by rw [abs_sub_comm]; exact hC z
  suffices h : ∀ ψ₁ ψ₂ : ℂ → ℝ, Measurable ψ₁ → Measurable ψ₂ →
      (∀ z, |ψ₁ z - ψ₂ z| ≤ C) → IsInterpolating ψ₁ p Γ → IsInterpolating ψ₂ p Γ from
    ⟨h φ₁ φ₂ hφ₁ hφ₂ hC, h φ₂ φ₁ hφ₂ hφ₁ hC'⟩
  intro ψ₁ ψ₂ hψ₁ hψ₂ hψ hint a ha
  have ha1 : seqNorm ψ₁ p Γ a < ∞ :=
    (seqNorm_le_of_abs_sub_le hψ p Γ a).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha)
  obtain ⟨f, hf1, hfa⟩ := hint a ha1
  exact ⟨f, (memFock_iff_of_abs_sub_le hψ₁ hψ₂ hψ p f).1 hf1, hfa⟩

/-- Uniqueness sets are invariant under bounded measurable perturbations of the weight. -/
theorem isUniquenessSet_iff_of_abs_sub_le {φ₁ φ₂ : ℂ → ℝ} {C : ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hC : ∀ z, |φ₁ z - φ₂ z| ≤ C)
    (p : ℝ≥0∞) (Γ : Set ℂ) :
    IsUniquenessSet φ₁ p Γ ↔ IsUniquenessSet φ₂ p Γ := by
  constructor <;> intro h f hf hfz <;> apply h f _ hfz
  · exact (memFock_iff_of_abs_sub_le hφ₂ hφ₁ (fun z ↦ by
      rw [abs_sub_comm]; exact hC z) p f).1 hf
  · exact (memFock_iff_of_abs_sub_le hφ₁ hφ₂ hC p f).1 hf

/-! ### Density comparison under quadratic perturbations -/

/-- Lower density is always at most upper density. -/
theorem lowerDensity_le_upperDensity (μ : Measure ℂ) (Γ : Set ℂ) :
    lowerDensity μ Γ ≤ upperDensity μ Γ := by
  have h1 : lowerDensity μ Γ ≤ liminf (fun r ↦ densityQuot μ Γ r 0) atTop :=
    Filter.liminf_le_liminf (Eventually.of_forall fun r ↦ iInf_le _ 0)
  have h2 : liminf (fun r ↦ densityQuot μ Γ r 0) atTop ≤
      limsup (fun r ↦ densityQuot μ Γ r 0) atTop :=
    Filter.liminf_le_limsup
  have h3 : limsup (fun r ↦ densityQuot μ Γ r 0) atTop ≤ upperDensity μ Γ :=
    Filter.limsup_le_limsup (Eventually.of_forall fun r ↦
      le_iSup (fun z ↦ densityQuot μ Γ r z) 0)
  exact h1.trans (h2.trans h3)

/-- Adding `ε |z|²` scales `D⁻` down by at most `(1 + ε/M)⁻¹`:
`ENNReal.ofReal (1 + ε / M) * lowerDensity (μ + ε·vol) Γ ≤ lowerDensity μ Γ`. -/
theorem mul_lowerDensity_add_quadratic_le {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 ≤ ε) (Γ : Set ℂ) :
    ENNReal.ofReal (1 + ε / M) * lowerDensity (μ + ENNReal.ofReal ε • volume) Γ ≤
      lowerDensity μ Γ := by
  have hM_pos : 0 < M := hφ.hm.trans_le hφ.hmM
  set c : ℝ := 1 + ε / M
  have hc_pos : 0 < c := by positivity
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc_pos).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : ∀ᶠ r in atTop, ∀ z : ℂ,
      ENNReal.ofReal c * densityQuot (μ + ENNReal.ofReal ε • volume) Γ r z ≤
        densityQuot μ Γ r z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _ z
    have hmeas : ENNReal.ofReal c * μ (ball z r) ≤
        (μ + ENNReal.ofReal ε • (volume : Measure ℂ)) (ball z r) := by
      rw [add_apply, smul_apply, smul_eq_mul,
        ENNReal.ofReal_add zero_le_one (div_nonneg hε hM_pos.le), ENNReal.ofReal_one,
        add_mul, one_mul]
      refine add_le_add le_rfl ?_
      calc ENNReal.ofReal (ε / M) * μ (ball z r)
          ≤ ENNReal.ofReal (ε / M) * (ENNReal.ofReal M * volume (ball z r)) := by
            gcongr; exact hφ.measure_le _ measurableSet_ball
        _ = ENNReal.ofReal ε * volume (ball z r) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hε hM_pos.le),
              div_mul_cancel₀ _ hM_pos.ne']
    unfold densityQuot
    calc ENNReal.ofReal c * (((Γ ∩ ball z r).encard : ℝ≥0∞) /
            (μ + ENNReal.ofReal ε • (volume : Measure ℂ)) (ball z r))
        = (ENNReal.ofReal c * ((Γ ∩ ball z r).encard : ℝ≥0∞)) /
            (μ + ENNReal.ofReal ε • (volume : Measure ℂ)) (ball z r) := by
          rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
      _ ≤ (ENNReal.ofReal c * ((Γ ∩ ball z r).encard : ℝ≥0∞)) /
            (ENNReal.ofReal c * μ (ball z r)) :=
          ENNReal.div_le_div_left hmeas _
      _ = ((Γ ∩ ball z r).encard : ℝ≥0∞) / μ (ball z r) :=
          ENNReal.mul_div_mul_left _ _ hc0 hc_top
  unfold lowerDensity
  rw [ennreal_mul_liminf hc0 hc_top]
  refine Filter.liminf_le_liminf (hle.mono fun r hr ↦ ?_)
  rw [ENNReal.mul_iInf_of_ne hc0 hc_top]
  exact iInf_mono fun z ↦ hr z

/-- Lower density for `μ + ε·vol` compared to `μ`:
`lowerDensity μ Γ ≤ ENNReal.ofReal (1 + ε / m) * lowerDensity (μ + ε·vol) Γ`. -/
theorem lowerDensity_le_mul_add_quadratic {φ : ℂ → ℝ} {μ : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε : 0 ≤ ε) (Γ : Set ℂ) :
    lowerDensity μ Γ ≤
      ENNReal.ofReal (1 + ε / m) * lowerDensity (μ + ENNReal.ofReal ε • volume) Γ := by
  set c : ℝ := 1 + ε / m
  have hc_pos : 0 < c := add_pos_of_pos_of_nonneg one_pos (div_nonneg hε hφ.hm.le)
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc_pos).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine lowerDensity_le_of_eventually_quot_le hc0 hc_top Γ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _ z
  refine densityQuot_le_mul_of_measure_le hc0 hc_top Γ r z ?_
  rw [add_apply, smul_apply, smul_eq_mul,
    ENNReal.ofReal_add zero_le_one (div_nonneg hε hφ.hm.le), ENNReal.ofReal_one,
    add_mul, one_mul]
  refine add_le_add le_rfl ?_
  calc ENNReal.ofReal ε * volume (ball z r)
      = ENNReal.ofReal (ε / m) * (ENNReal.ofReal m * volume (ball z r)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hε hφ.hm.le),
          div_mul_cancel₀ _ hφ.hm.ne']
    _ ≤ ENNReal.ofReal (ε / m) * μ (ball z r) := by
        gcongr; exact hφ.measure_ge _ measurableSet_ball

/-- Subtracting `ε |z|²` (`0 ≤ ε < m`) increases `D⁺` by at most `m / (m - ε)`. -/
theorem upperDensity_sub_quadratic_le {φ : ℂ → ℝ} {μ ν : Measure ℂ} {m M ε : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) (hε0 : 0 ≤ ε) (hεm : ε < m)
    (hμν : μ = ν + ENNReal.ofReal ε • volume) (Γ : Set ℂ) :
    upperDensity ν Γ ≤ ENNReal.ofReal (m / (m - ε)) * upperDensity μ Γ := by
  set c : ℝ := m / (m - ε)
  have hmε : 0 < m - ε := sub_pos.2 hεm
  have hc_pos : 0 < c := div_pos hφ.hm hmε
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc_pos).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine upperDensity_le_of_eventually_quot_le hc0 hc_top Γ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _ z
  refine densityQuot_le_mul_of_measure_le hc0 hc_top Γ r z ?_
  have hvol_le : ENNReal.ofReal ε * volume (ball z r) ≤ ENNReal.ofReal (ε / m) * μ (ball z r) := by
    calc ENNReal.ofReal ε * volume (ball z r)
        = ENNReal.ofReal (ε / m) * (ENNReal.ofReal m * volume (ball z r)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hε0 hφ.hm.le),
            div_mul_cancel₀ _ hφ.hm.ne']
      _ ≤ ENNReal.ofReal (ε / m) * μ (ball z r) := by
          gcongr; exact hφ.measure_ge _ measurableSet_ball
  have hν_ge : ENNReal.ofReal ((m - ε) / m) * μ (ball z r) ≤ ν (ball z r) := by
    have hsplit : μ (ball z r) = ν (ball z r) + ENNReal.ofReal ε * volume (ball z r) := by
      rw [hμν, add_apply, smul_apply, smul_eq_mul]
    have hsum : ENNReal.ofReal ((m - ε) / m) * μ (ball z r) +
        ENNReal.ofReal (ε / m) * μ (ball z r) = μ (ball z r) := by
      rw [← add_mul, ← ENNReal.ofReal_add (div_nonneg hmε.le hφ.hm.le) (div_nonneg hε0 hφ.hm.le)]
      have : (m - ε) / m + ε / m = 1 := by field_simp [hφ.hm.ne']; ring
      rw [this, ENNReal.ofReal_one, one_mul]
    have hfin : ENNReal.ofReal ε * volume (ball z r) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    have hle' : ENNReal.ofReal ((m - ε) / m) * μ (ball z r) +
        ENNReal.ofReal ε * volume (ball z r) ≤ ν (ball z r) +
          ENNReal.ofReal ε * volume (ball z r) := by
      calc ENNReal.ofReal ((m - ε) / m) * μ (ball z r) + ENNReal.ofReal ε * volume (ball z r)
          ≤ ENNReal.ofReal ((m - ε) / m) * μ (ball z r) + ENNReal.ofReal (ε / m) * μ (ball z r) :=
            add_le_add le_rfl hvol_le
        _ = ν (ball z r) + ENNReal.ofReal ε * volume (ball z r) := hsum.trans hsplit
    exact (ENNReal.add_le_add_iff_right hfin).1 hle'
  have hinv : ENNReal.ofReal c * ENNReal.ofReal ((m - ε) / m) = 1 := by
    rw [← ENNReal.ofReal_mul hc_pos.le]
    have : c * ((m - ε) / m) = 1 := by simp only [c]; field_simp [hφ.hm.ne', hmε.ne']
    rw [this, ENNReal.ofReal_one]
  calc μ (ball z r) = ENNReal.ofReal c * (ENNReal.ofReal ((m - ε) / m) * μ (ball z r)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal c * ν (ball z r) := by gcongr


/-- Lower bound for the integral of the kernel `η_{R,R₀}` against a measure with
`μ(D(z,R)) ≥ c`. -/
private lemma kernel_integral_lower {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] {R R₀ c : ℝ}
    (hR : 0 < R) (hRR₀ : R < R₀) (z : ℂ) (hc : ENNReal.ofReal c ≤ μ (ball z R))
    (hfin : μ (ball z R) ≠ ∞) :
    c / (Real.pi * R₀ ^ 2) ≤ ∫ w, BOC.kernel (R ^ 2) (R₀ ^ 2) (z - w) ∂μ := by
  have ha : 0 < R ^ 2 := sq_pos_of_pos hR
  have hab : R ^ 2 < R₀ ^ 2 := by nlinarith
  have hint := integrable_kernel_sub (BOC.contDiff_kernel (R ^ 2) (R₀ ^ 2)).continuous
    (hasCompactSupport_kernel hab) μ z
  have h_low_fun : ∀ w, (Real.pi * R₀ ^ 2)⁻¹ * (ball z R).indicator (fun _ ↦ (1 : ℝ)) w ≤
      BOC.kernel (R ^ 2) (R₀ ^ 2) (z - w) := fun w ↦ by
    have h1 := BOC.indicator_le_kernel ha hab (z - w)
    have hsqrt : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR.le
    have hmem : z - w ∈ ball (0 : ℂ) R ↔ w ∈ ball z R := by
      simp [mem_ball, dist_eq_norm, norm_sub_rev]
    rw [hsqrt] at h1
    by_cases hw : w ∈ ball z R
    · simpa [hw, hmem.2 hw] using h1
    · have hnot : z - w ∉ ball (0 : ℂ) R := fun h ↦ hw (hmem.1 h)
      simpa [hw, hnot] using h1
  have hint_R : Integrable
      (fun w ↦ (Real.pi * R₀ ^ 2)⁻¹ * (ball z R).indicator (fun _ ↦ (1 : ℝ)) w) μ :=
    ((integrableOn_const (hs := hfin)).integrable_indicator measurableSet_ball).const_mul _
  have h1 := integral_mono hint_R hint h_low_fun
  rw [integral_const_mul, integral_indicator measurableSet_ball, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real] at h1
  have hge_c : c ≤ (μ (ball z R)).toReal := by
    rw [← ENNReal.ofReal_toReal hfin] at hc
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hc
  calc c / (Real.pi * R₀ ^ 2) = (Real.pi * R₀ ^ 2)⁻¹ * c := by ring
    _ ≤ (Real.pi * R₀ ^ 2)⁻¹ * (μ (ball z R)).toReal :=
        mul_le_mul_of_nonneg_left hge_c (by positivity)
    _ ≤ _ := h1

/-- Upper bound for the integral of the kernel `η_{R,R₀}` against a measure with
`μ(D(z,R₀)) ≤ K`. -/
private lemma kernel_integral_upper {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] {R R₀ K : ℝ}
    (hR : 0 < R) (hRR₀ : R < R₀) (hK : 0 ≤ K) (z : ℂ) (hμ : μ (ball z R₀) ≤ ENNReal.ofReal K) :
    ∫ w, BOC.kernel (R ^ 2) (R₀ ^ 2) (z - w) ∂μ ≤ (K + 1) / (Real.pi * R ^ 2) := by
  have ha : 0 < R ^ 2 := sq_pos_of_pos hR
  have hR₀ : 0 < R₀ := hR.trans hRR₀
  have hab : R ^ 2 < R₀ ^ 2 := by nlinarith
  have hint := integrable_kernel_sub (BOC.contDiff_kernel (R ^ 2) (R₀ ^ 2)).continuous
    (hasCompactSupport_kernel hab) μ z
  have hfin : μ (ball z R₀) ≠ ∞ := (hμ.trans_lt ENNReal.ofReal_lt_top).ne
  have h_up_fun : ∀ w, BOC.kernel (R ^ 2) (R₀ ^ 2) (z - w) ≤
      (Real.pi * R ^ 2)⁻¹ * (ball z R₀).indicator (fun _ ↦ (1 : ℝ)) w := fun w ↦ by
    have h1 := BOC.kernel_le_indicator ha hab (z - w)
    have hsqrt : Real.sqrt (R₀ ^ 2) = R₀ := Real.sqrt_sq hR₀.le
    have hmem : z - w ∈ ball (0 : ℂ) R₀ ↔ w ∈ ball z R₀ := by
      simp [mem_ball, dist_eq_norm, norm_sub_rev]
    rw [hsqrt] at h1
    by_cases hw : w ∈ ball z R₀
    · simpa [hw, hmem.2 hw] using h1
    · have hnot : z - w ∉ ball (0 : ℂ) R₀ := fun h ↦ hw (hmem.1 h)
      simpa [hw, hnot] using h1
  have hint_R0 : Integrable
      (fun w ↦ (Real.pi * R ^ 2)⁻¹ * (ball z R₀).indicator (fun _ ↦ (1 : ℝ)) w) μ :=
    ((integrableOn_const (hs := hfin)).integrable_indicator measurableSet_ball).const_mul _
  have h2 := integral_mono hint hint_R0 h_up_fun
  rw [integral_const_mul, integral_indicator measurableSet_ball, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real] at h2
  have hle_K : (μ (ball z R₀)).toReal ≤ K + 1 := by
    rw [← ENNReal.ofReal_toReal hfin] at hμ
    have := (ENNReal.ofReal_le_ofReal_iff hK).1 hμ
    linarith
  calc _ ≤ (Real.pi * R ^ 2)⁻¹ * (μ (ball z R₀)).toReal := h2
    _ ≤ (Real.pi * R ^ 2)⁻¹ * (K + 1) := mul_le_mul_of_nonneg_left hle_K (by positivity)
    _ = (K + 1) / (Real.pi * R ^ 2) := by ring

/-- Ratio estimate for general weights: if the annulus carries at most `C₂ r` mass and the inner
ball at least `c₁ r²`, with `C₂ / (c₁ r) < c₀ - 1`, then `μ(D(z, r + R₀)) ≤ c₀ μ(D(z, r - R₀))`. -/
private lemma measure_ball_add_le_mul_of_quad {μ : Measure ℂ} {R₀ c₀ c₁ C₂ r : ℝ} (z : ℂ)
    (hc₀ : 1 < c₀) (hc₁ : 0 < c₁) (hr0 : 0 < r)
    (hq : ENNReal.ofReal (c₁ * r ^ 2) ≤ μ (ball z (r - R₀)))
    (ha_up : μ (ball z (r + R₀) \ ball z (r - R₀)) ≤ ENNReal.ofReal (C₂ * r))
    (hrat : C₂ / (c₁ * r) < c₀ - 1) :
    μ (ball z (r + R₀)) ≤ ENNReal.ofReal c₀ * μ (ball z (r - R₀)) := by
  have hsub : ball z (r + R₀) ⊆ ball z (r - R₀) ∪ (ball z (r + R₀) \ ball z (r - R₀)) :=
    fun x hx ↦ by
      by_cases hx' : x ∈ ball z (r - R₀) <;> [exact Or.inl hx'; exact Or.inr ⟨hx, hx'⟩]
  have hdiff_le := (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl ha_up))
  refine le_mul_of_le_add_of_le hc₀ hdiff_le ?_
  have h1 : C₂ * r ≤ (c₀ - 1) * (c₁ * r ^ 2) := by
    have hden_pos : 0 < c₁ * r ^ 2 := by positivity
    calc C₂ * r = (C₂ / (c₁ * r)) * (c₁ * r ^ 2) := by field_simp [hc₁.ne', hr0.ne']
      _ ≤ (c₀ - 1) * (c₁ * r ^ 2) := mul_le_mul_of_nonneg_right hrat.le hden_pos.le
  calc ENNReal.ofReal (C₂ * r)
      ≤ ENNReal.ofReal ((c₀ - 1) * (c₁ * r ^ 2)) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (c₀ - 1) * ENNReal.ofReal (c₁ * r ^ 2) :=
        ENNReal.ofReal_mul (sub_nonneg.2 hc₀.le)
    _ ≤ ENNReal.ofReal (c₀ - 1) * μ (ball z (r - R₀)) := mul_le_mul_of_nonneg_left hq bot_le

/-- **§2 remark (pp. 249–250):** If `φ` satisfies positive disc mass and bounded local logarithmic
potential (`IsGenSubharmonicWeight`), then a disc average `ψ` satisfies `|φ - ψ| ≤ C` and
`IsBoundedLapWeight ψ ν m M` with unchanged uniform densities `D^±`. -/
theorem general_weight_reduction {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsGenSubharmonicWeight φ μ) :
    ∃ (ψ : ℂ → ℝ) (ν : Measure ℂ) (m M C : ℝ),
      IsBoundedLapWeight ψ ν m M ∧
      (∀ z, |φ z - ψ z| ≤ C) ∧
      ∀ Γ : Set ℂ, lowerDensity ν Γ = lowerDensity μ Γ ∧ upperDensity ν Γ = upperDensity μ Γ := by
  have hloc : IsLocallyFiniteMeasure μ := hφ.subharmonic.locallyFinite
  obtain ⟨R, c, hR, hc, hpos_ball⟩ := hφ.pos_ball
  obtain ⟨A₀, hA₀_nn, hhalf⟩ := genWeight_halfBall_le hφ
  set R₀ : ℝ := 2 * R
  have hR₀ : 0 < R₀ := by positivity
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := genWeight_ball_le (ρ := R₀) hA₀_nn hhalf
  obtain ⟨B, hB_nn, hlog⟩ := genWeight_logIntegral_bound hφ hR₀ hK₀_nn hK₀
  set a : ℝ := R ^ 2
  set b : ℝ := R₀ ^ 2
  have ha : 0 < a := sq_pos_of_pos hR
  have hab : a < b := by simp only [a, b, R₀]; nlinarith
  set η : ℂ → ℝ := BOC.kernel a b
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := BOC.contDiff_kernel a b
  have hη_cs : HasCompactSupport η := hasCompactSupport_kernel hab
  have hη_nonneg : ∀ u, 0 ≤ η u := BOC.kernel_nonneg ha hab
  have hη_supp : ∀ u, R₀ ≤ ‖u‖ → η u = 0 := fun u hu ↦
    BOC.kernel_eq_zero hab (by simp only [b]; gcongr)
  have hη_rad : ∀ u, η (-u) = η u := fun u ↦ by simp [η, BOC.kernel]
  have hη_int : ∫ u, η u = 1 := BOC.integral_kernel ha hab
  set ψ : ℂ → ℝ := fun z ↦ ∫ w, φ w * η (z - w)
  have hψ_cd : ContDiff ℝ 2 ψ := by
    have heq : ψ = MeasureTheory.convolution φ η (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      ext x; simp [ψ, MeasureTheory.convolution]
    rw [heq]
    exact hη_cs.contDiff_convolution_right (n := 2) (ContinuousLinearMap.lsmul ℝ ℝ)
      hφ.subharmonic.continuous.locallyIntegrable (hη_cd.of_le (by simp))
  have hψ_lap : ∀ z, paperLap ψ z = ∫ w, η (z - w) ∂μ := fun z ↦
    lap_conv_kernel hφ.subharmonic hη_cd hη_cs hη_rad z
  set m : ℝ := c / (Real.pi * b)
  set M : ℝ := (K₀ + 1) / (Real.pi * a)
  have hm : 0 < m := by positivity
  have hRR₀ : R < R₀ := by simp only [R₀]; linarith
  have hbounds : ∀ z, m ≤ paperLap ψ z ∧ paperLap ψ z ≤ M := fun z ↦ by
    rw [hψ_lap z]
    have hfin_R0 : μ (ball z R₀) ≠ ∞ := ((hK₀ z).trans_lt ENNReal.ofReal_lt_top).ne
    have hfin_R : μ (ball z R) ≠ ∞ :=
      ((measure_mono (ball_subset_ball hRR₀.le)).trans_lt hfin_R0.lt_top).ne
    exact ⟨kernel_integral_lower hR hRR₀ z (hpos_ball z) hfin_R,
      kernel_integral_upper hR hRR₀ hK₀_nn z (hK₀ z)⟩
  have hmM : m ≤ M := (hbounds 0).1.trans (hbounds 0).2
  set ν : Measure ℂ := volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)
  refine ⟨ψ, ν, m, M, B, isBoundedLapWeight_of_contDiff hψ_cd hm hmM hbounds, ?_, ?_⟩
  · intro z
    obtain ⟨hlog_int, hlog_le⟩ := hlog z
    have hcb := conv_planeProfile_bounds hφ.subharmonic ha hab hR₀ rfl z hlog_int hlog_le
    rw [abs_sub_comm, abs_le]
    exact ⟨by linarith [hcb.1], hcb.2⟩
  · intro Γ
    have hν_eq : ν = volume.withDensity fun x ↦ ENNReal.ofReal (∫ w, η (x - w) ∂μ) := by
      simp only [ν, hψ_lap]
    rw [hν_eq]
    refine density_eq_of_ball_sandwiched hR₀ (fun z r _ ↦
      ball_sandwiched_of_kernel hloc hη_cd.continuous hη_nonneg hη_supp hη_cs hη_int z)
      (fun c₀ hc₀ ↦ ?_) Γ
    obtain ⟨c₁, hc₁, hlow_quad⟩ := genWeight_lower_quad hR hc hR₀ hpos_ball
    obtain ⟨C₂, -, hann_up⟩ := genWeight_annulus_upper hA₀_nn hR₀ hhalf
    have htend : Tendsto (fun r : ℝ ↦ C₂ / (c₁ * r)) atTop (𝓝 0) := by
      have : (fun r : ℝ ↦ C₂ / (c₁ * r)) = fun r ↦ (C₂ / c₁) * (1 / r) := by
        ext r; ring
      rw [this]
      simpa using (tendsto_const_nhds (x := C₂ / c₁)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlow_quad, hann_up,
      htend.eventually (Iio_mem_nhds (sub_pos.2 hc₀))] with r hr0 hq ha_up hrat z
    exact measure_ball_add_le_mul_of_quad z hc₀ hc₁ hr0 (hq z) (ha_up z) hrat

end BD
