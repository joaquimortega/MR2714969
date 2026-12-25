/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Operators
import ZeroSetsBidisk.Kernels
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Potentials of measures in the disc

For a measure `μ` on the disc and `1 ≤ p < ∞` the potentials `∫ ρ(ζ)³ |1 - ζ̄z|⁻³ dμ(ζ)` and
`∫ |m(ζ, z)| dμ(ζ)` are bounded in `Lᵖ(D)` by the function `z ↦ μ(D_z(ε))`.

* `lintegral_cubePotential_rpow_le`, `lintegral_potential_rpow_le`: the two estimates (p. 115-116).
* `lintegral_measure_pdisc_rpow_le`, `proposition22`: Proposition 2.2; the first one is an immediate
  consequence of `lintegral_cubePotential_rpow_le`.
* `lintegral_kernel_rpow_le_fst`: passage from measures on the disc
  to families of measures (the slices of a current).
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

/-! ## Averages over pseudohyperbolic discs -/

/-- Integration over the fibre of `pdiscRel ε`. -/
theorem lintegral_indicator_pdiscRel {ε : ℝ} {ζ : ℂ} (hζ : ζ ∈ disc) (k : ℂ → ℝ≥0∞) :
    ∫⁻ η in disc, (pdiscRel ε).indicator (fun x ↦ k x.2) (ζ, η) = ∫⁻ η in pdisc ε ζ, k η := by
  have h : ∀ η, (pdiscRel ε).indicator (fun x ↦ k x.2) (ζ, η) = (pdisc ε ζ).indicator k η := by
    intro η
    have : (ζ, η) ∈ pdiscRel ε ↔ η ∈ pdisc ε ζ := by
      rw [mem_pdiscRel]
      exact ⟨fun h ↦ (mem_pdisc_comm hζ h.1).1 h.2, fun h ↦ ⟨h.1, (mem_pdisc_comm hζ h.1).2 h⟩⟩
    by_cases h' : η ∈ pdisc ε ζ
    · rw [indicator_of_mem h', indicator_of_mem (this.2 h')]
    · rw [indicator_of_notMem h', indicator_of_notMem (mt this.1 h')]
  simp only [h]
  rw [lintegral_indicator (measurableSet_pdisc ε ζ),
    Measure.restrict_restrict (measurableSet_pdisc ε ζ),
    inter_eq_self_of_subset_left (pdisc_subset_disc ε ζ)]

/-- The fibre of `pdiscRel ε` over `η ∈ D` is `D_η(ε)`. -/
theorem setOf_mem_pdiscRel {ε : ℝ} {η : ℂ} (hη : η ∈ disc) :
    {ζ | (ζ, η) ∈ pdiscRel ε} = pdisc ε η := by
  ext ζ; simp [mem_pdiscRel, hη]

/-- A lower bound on `D_ζ(ε)` is dominated by the average. -/
theorem exists_mul_le_lintegral_pdisc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ (a : ℝ≥0∞) (k : ℂ → ℝ≥0∞), (∀ η ∈ pdisc ε ζ, a ≤ k η) →
      ENNReal.ofReal (rho ζ ^ 2) * a ≤ C * ∫⁻ η in pdisc ε ζ, k η := by
  obtain ⟨c, hc, h⟩ := volume_pdisc_ge hε0 hε1
  refine ⟨(c⁻¹).toNNReal, fun ζ hζ a k hk ↦ ?_⟩
  have h1 : a * ENNReal.ofReal (c * rho ζ ^ 2) ≤ ∫⁻ η in pdisc ε ζ, k η := by
    calc _ ≤ a * volume (pdisc ε ζ) := by gcongr; exact h ζ hζ
      _ = ∫⁻ _ in pdisc ε ζ, a := by rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' (measurableSet_pdisc ε ζ) hk
  calc _ = ENNReal.ofReal c⁻¹ * (a * ENNReal.ofReal (c * rho ζ ^ 2)) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
          inv_mul_cancel₀ hc.ne', one_mul, mul_comm]
    _ ≤ _ := by gcongr; exact le_rfl

/-- `b(ζ, z) ≤ C b(η, z)` for `η ∈ D_ζ(ε)`. -/
theorem exists_bKer_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc, ∀ η ∈ pdisc ε ζ, bKer ζ z ≤ C * bKer η z := by
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  refine ⟨(4 / (1 - ε ^ 2) * (1 + 4 * ε / (1 - ε ^ 2)) ^ 3).toNNReal, fun ζ hζ z hz η hη ↦ ?_⟩
  have h1 := rho_le_of_mem_pdisc hε0.le hε1 hζ hη
  have h2 := norm_one_sub_le_of_mem_pdisc hε0.le hε1 hζ hz hη
  have h3 := norm_one_sub_pos hζ hz
  have h4 := norm_one_sub_pos hη.1 hz
  have hρ := rho_pos hη.1
  rw [bKer, bKer]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_mul (by positivity)).le
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc rho ζ * ‖1 - conj η * z‖ ^ 3
      ≤ (4 / (1 - ε ^ 2) * rho η) * ((1 + 4 * ε / (1 - ε ^ 2)) * ‖1 - conj ζ * z‖) ^ 3 := by
        gcongr
    _ = _ := by ring

/-- `|1 - ζ̄z|⁻² ≤ C |1 - η̄z|⁻²` for `η ∈ D_ζ(ε)`. -/
theorem exists_pKer_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc, ∀ η ∈ pdisc ε ζ, pKer ζ z ≤ C * pKer η z := by
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  refine ⟨((1 + 4 * ε / (1 - ε ^ 2)) ^ 2).toNNReal, fun ζ hζ z hz η hη ↦ ?_⟩
  have h2 := norm_one_sub_le_of_mem_pdisc hε0.le hε1 hζ hz hη
  have h3 := norm_one_sub_pos hζ hz
  have h4 := norm_one_sub_pos hη.1 hz
  rw [pKer, pKer]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_mul (by positivity)).le
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_one,
    ← mul_pow]
  gcongr

/-! ## The potential with kernel `ρ(ζ)³ / |1 - ζ̄z|³` -/

theorem measurable_cube :
    Measurable fun x : ℂ × ℂ ↦ ENNReal.ofReal (rho x.1 ^ 3 / ‖1 - conj x.1 * x.2‖ ^ 3) :=
  (((measurable_rho.comp measurable_fst).pow_const 3).div
    (measurable_norm_one_sub.pow_const 3)).ennreal_ofReal

theorem measurable_cube_left (z : ℂ) :
    Measurable fun ζ : ℂ ↦ ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) := by
  have h : Measurable fun ζ : ℂ ↦ ‖1 - conj ζ * z‖ :=
    (continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm.measurable
  exact ((measurable_rho.pow_const 3).div (h.pow_const 3)).ennreal_ofReal

/-- `∫ ρ(ζ)³ |1 - ζ̄z|⁻³ dμ(ζ) ≤ C ∫_D b(η, z) μ(D_η(ε)) dm(η)` (p. 116, top). -/
theorem exists_lintegral_cube_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 → ∀ z ∈ disc,
      ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) ∂μ ≤
        C * ∫⁻ η in disc, bKer η z * μ (pdisc ε η) := by
  obtain ⟨A, hA⟩ := exists_bKer_le hε0 hε1
  obtain ⟨B, hB⟩ := exists_mul_le_lintegral_pdisc hε0 hε1
  refine ⟨B * A, fun μ _ hμ z hz ↦ ?_⟩
  have hb : Measurable fun η ↦ bKer η z := measurable_bKer.comp measurable_prodMk_right
  refine (lintegral_le_of_le_average (m := volume.restrict disc) (measurableSet_pdiscRel ε) hb
    (C := (B * A : ℝ≥0)) ?_).trans_eq ?_
  · have hae : ∀ᵐ ζ ∂μ, ζ ∈ disc := hμ
    filter_upwards [hae] with ζ hζ
    rw [lintegral_indicator_pdiscRel hζ fun η ↦ bKer η z]
    have hρ := rho_pos hζ
    calc _ = ENNReal.ofReal (rho ζ ^ 2) * bKer ζ z := by
          rw [bKer, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ B * ∫⁻ η in pdisc ε ζ, A * bKer η z := hB ζ hζ _ _ (hA ζ hζ z hz)
      _ = _ := by rw [lintegral_const_mul _ hb, ENNReal.coe_mul, mul_assoc]
  · congr 1
    exact setLIntegral_congr_fun measurableSet_disc fun η hη ↦ by
      simp only [setOf_mem_pdiscRel hη]

/-- The potential with kernel `ρ(ζ)³ / |1 - ζ̄z|³`, `1 ≤ p < ∞`. -/
theorem lintegral_cubePotential_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, (∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) ∂μ) ^ p ≤
        C * ∫⁻ z in disc, μ (pdisc ε z) ^ p := by
  obtain ⟨A, hA⟩ := exists_lintegral_cube_le hε0 hε1
  obtain ⟨B, hB⟩ := lintegral_bKer_rpow_le hp
  have hp0 : 0 ≤ p := by linarith
  refine ⟨A ^ p * B, fun μ hμs hμ ↦ ?_⟩
  set g : ℂ → ℝ≥0∞ := fun z ↦ disc.indicator (fun z ↦ μ (pdisc ε z)) z
  have hg : ∀ z ∈ disc, g z = μ (pdisc ε z) := fun z hz ↦ indicator_of_mem hz _
  calc _ ≤ ∫⁻ z in disc, (A * ∫⁻ η in disc, bKer η z * g η) ^ p := by
        refine setLIntegral_mono' measurableSet_disc fun z hz ↦ ENNReal.rpow_le_rpow ?_ hp0
        refine (hA μ hμs hμ z hz).trans_eq ?_
        congr 1
        exact setLIntegral_congr_fun measurableSet_disc fun η hη ↦ by simp only [hg η hη]
    _ = A ^ p * ∫⁻ z in disc, (∫⁻ η in disc, bKer η z * g η) ^ p := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.coe_ne_top)]
    _ ≤ A ^ p * (B * ∫⁻ z in disc, g z ^ p) := by
        gcongr; exact hB g (measurable_measure_pdisc μ ε)
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0, mul_assoc]
        congr 2
        exact setLIntegral_congr_fun measurableSet_disc fun η hη ↦ by simp only [hg η hη]

/-! ## Proposition 2.2 -/

/-- **Proposition 2.2** (Luecking) for a measure on the disc, with the norm estimate: the larger
disc is controlled by the smaller one. -/
theorem lintegral_measure_pdisc_rpow_le {p : ℝ} (hp : 1 ≤ p) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, μ (pdisc ε z) ^ p ≤ C * ∫⁻ z in disc, μ (pdisc δ z) ^ p := by
  obtain ⟨A, hA⟩ := lintegral_cubePotential_rpow_le hp hδ0 hδ1
  have hp0 : 0 ≤ p := by linarith
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (2 / (1 - ε ^ 2)) ^ 3 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨B.toNNReal ^ p * A, fun μ hμs hμ ↦ ?_⟩
  have key : ∀ z ∈ disc, μ (pdisc ε z) ≤
      ENNReal.ofReal B * ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) ∂μ := by
    intro z hz
    have hm := measurable_cube_left z
    rw [← lintegral_const_mul _ hm]
    refine le_trans ?_ (setLIntegral_le_lintegral (pdisc ε z) _)
    refine (setLIntegral_one (μ := μ) (pdisc ε z)).symm.trans_le ?_
    refine setLIntegral_mono' (measurableSet_pdisc ε z) fun ζ hζ ↦ ?_
    rw [← ENNReal.ofReal_mul hB0.le, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := norm_one_sub_le_rho hε0.le hε1 hz hζ
    have h2 := norm_one_sub_pos hζ.1 hz
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, hB, ← mul_pow]
    gcongr
  calc _ ≤ ∫⁻ z in disc, (ENNReal.ofReal B *
          ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) ∂μ) ^ p :=
        setLIntegral_mono' measurableSet_disc fun z hz ↦ ENNReal.rpow_le_rpow (key z hz) hp0
    _ = ENNReal.ofReal B ^ p * ∫⁻ z in disc,
          (∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) ∂μ) ^ p := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal B ^ p * (A * ∫⁻ z in disc, μ (pdisc δ z) ^ p) := by
        gcongr; exact hA μ hμs hμ
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0, mul_assoc]
        rfl

/-! ## Families of measures -/

/-- An estimate for all measures on the disc gives an estimate for families of measures, the
parameter being the second variable. -/
theorem lintegral_kernel_rpow_le_fst {Φ : Measure ℂ → ℂ → ℝ≥0∞} {p ε : ℝ} {C : ℝ≥0}
    (h : ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, Φ μ z ^ p ≤ C * ∫⁻ z in disc, μ (pdisc ε z) ^ p)
    {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), Φ (κ z.2) z.1 ^ p ≤
      C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc ε z.1) ^ p := by
  have := hκ.isSFiniteKernel
  set G : ℂ × ℂ → ℝ≥0∞ := fun z ↦ (disc ×ˢ disc).indicator (fun z ↦ κ z.2 (pdisc ε z.1)) z
  have hG : Measurable G := measurable_kernel_pdisc κ ε
  have hGe : ∀ z ∈ disc ×ˢ disc, G z = κ z.2 (pdisc ε z.1) := fun z hz ↦ indicator_of_mem hz _
  have hS : MeasurableSet (bidisc : Set (ℂ × ℂ)) := measurableSet_disc.prod measurableSet_disc
  calc _ = ∫⁻ z, Φ (κ z.1) z.2 ^ p ∂(volume.restrict disc).prod (volume.restrict disc) := by
        rw [restrict_bidisc]
        exact (lintegral_prod_swap fun z : ℂ × ℂ ↦ Φ (κ z.2) z.1 ^ p).symm
    _ ≤ ∫⁻ w in disc, ∫⁻ z in disc, Φ (κ w) z ^ p := lintegral_prod_le _
    _ ≤ ∫⁻ w in disc, C * ∫⁻ z in disc, G (z, w) ^ p := by
        refine setLIntegral_mono' measurableSet_disc fun w hw ↦ ?_
        refine (h (κ w) inferInstance (hκ.measure_compl w)).trans_eq ?_
        congr 1
        exact setLIntegral_congr_fun measurableSet_disc fun z hz ↦ by
          simp only [hGe (z, w) ⟨hz, hw⟩]
    _ = C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), G z ^ p := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, restrict_bidisc,
          lintegral_prod_symm _ (hG.pow_const p).aemeasurable]
    _ = _ := by
        congr 1
        exact setLIntegral_congr_fun hS fun z hz ↦ by simp only [hGe z hz]

/-- **Proposition 2.2** (Luecking), for the function `ϰ_ε(z) = θ₁₁(D_{z₁}(ε), z₂)`. The statement
for `θ₂₂` is the same after exchanging the two variables. -/
theorem proposition22 {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) {p : ℝ} (hp : 1 ≤ p) {δ ε : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc δ z.1) ^ p < ∞ ↔
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc ε z.1) ^ p < ∞ := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := lintegral_measure_pdisc_rpow_le hp hδ (hδε.trans hε) (hδ.trans hδε) hε
    exact (lintegral_kernel_rpow_le_fst (Φ := fun μ z ↦ μ (pdisc ε z)) hC hκ).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h)
  · refine fun h ↦ (lintegral_mono fun z ↦ ?_).trans_lt h
    exact ENNReal.rpow_le_rpow (measure_mono (pdisc_mono hδε.le _)) (by linarith)

/-! ## The logarithm -/

theorem measurable_log : Measurable fun x : ℂ × ℂ ↦
    ENNReal.ofReal (Real.log (‖1 - conj x.1 * x.2‖ ^ 2 / ‖x.1 - x.2‖ ^ 2)) := by
  have h1 : Measurable fun x : ℂ × ℂ ↦ ‖x.1 - x.2‖ :=
    (continuous_fst.sub continuous_snd).norm.measurable
  exact ((measurable_norm_one_sub.pow_const 2).div (h1.pow_const 2)).log.ennreal_ofReal

/-- Pointwise bound of the logarithm by a weak singularity: on `D_ζ(ε)`,
`(log |φ|⁻²)^p ≤ C ρ(ζ) / |ζ - z|`. -/
theorem log_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ζ z : ℂ}
    (hζ : ζ ∈ disc) (hz : z ∈ pdisc ε ζ) :
    ENNReal.ofReal (Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) ^ p ≤
      ENNReal.ofReal ((2 * p) ^ p * (2 / (1 - ε ^ 2)) * rho ζ * ‖ζ - z‖ ^ (-1 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have _ : 0 < 1 - ε ^ 2 := by nlinarith
  have := rho_pos hζ
  have hN : 0 < ‖1 - conj ζ * z‖ := norm_one_sub_pos hζ hz.1
  have hNρ : ‖1 - conj ζ * z‖ ≤ 2 / (1 - ε ^ 2) * rho ζ :=
    norm_one_sub_le_rho hε0.le hε1 hz.1 ((mem_pdisc_comm hz.1 hζ).1 hz)
  have hdN := norm_sub_lt_norm_one_sub hζ hz.1
  generalize ‖1 - conj ζ * z‖ = N at *
  rcases (norm_nonneg (ζ - z)).eq_or_lt with hd | hd
  · simp [← hd, hp0]
  generalize ‖ζ - z‖ = d at *
  have hx : 1 ≤ N / d := by rw [one_le_div hd]; exact hdN.le
  have hx0 : 0 ≤ N / d := by positivity
  have hlog : 0 ≤ Real.log (N ^ 2 / d ^ 2) := by
    rw [← div_pow]; exact Real.log_nonneg (one_le_pow₀ hx)
  rw [ENNReal.ofReal_rpow_of_nonneg hlog hp0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.log (N ^ 2 / d ^ 2) ≤ 2 * p * (N / d) ^ (1 / p) := by
    have h := Real.log_le_rpow_div hx0 (show 0 < 1 / p by positivity)
    rw [← div_pow, Real.log_pow]
    calc _ ≤ 2 * ((N / d) ^ (1 / p) / (1 / p)) := by push_cast; gcongr
      _ = _ := by field_simp
  calc _ ≤ (2 * p * (N / d) ^ (1 / p)) ^ p := Real.rpow_le_rpow hlog h1 hp0.le
    _ = (2 * p) ^ p * (N / d) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0, one_div,
          inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    _ ≤ (2 * p) ^ p * (2 / (1 - ε ^ 2) * rho ζ / d) := by gcongr
    _ = _ := by rw [Real.rpow_neg_one]; ring

/-- `∫_{D_ζ(ε)} (log |φ|⁻²)^p dm(z) ≤ C ρ(ζ)²` (p. 114, bottom, and p. 116). -/
theorem exists_lintegral_log_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∫⁻ z in pdisc ε ζ,
      ENNReal.ofReal (Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) ^ p ≤
        C * ENNReal.ofReal (rho ζ ^ 2) := by
  have _ : 0 < p := by linarith
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * p) ^ p * (2 / (1 - ε ^ 2)) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * ε / (1 - ε ^ 2) + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hs : -(Module.finrank ℝ ℂ : ℝ) < -1 := by rw [Complex.finrank_real_complex]; norm_num
  refine ⟨(A * (2 * Real.pi * R)).toNNReal, fun ζ hζ ↦ ?_⟩
  have hρ := rho_pos hζ
  have hsub : pdisc ε ζ ⊆ ball ζ (R * rho ζ) :=
    (pdisc_subset_closedBall hε0.le hε1 hζ).trans
      (closedBall_subset_ball (by rw [hR]; nlinarith))
  have hint : IntegrableOn (fun z ↦ A * rho ζ * ‖ζ - z‖ ^ (-1 : ℝ)) (ball ζ (R * rho ζ)) :=
    (TauCeti.integrableOn_norm_sub_rpow_ball hs ζ).const_mul _
  calc _ ≤ ∫⁻ z in pdisc ε ζ, ENNReal.ofReal (A * rho ζ * ‖ζ - z‖ ^ (-1 : ℝ)) :=
        setLIntegral_mono' (measurableSet_pdisc ε ζ) fun z hz ↦ by
          rw [hA]; exact log_rpow_le hp hε0 hε1 hζ hz
    _ ≤ ∫⁻ z in ball ζ (R * rho ζ), ENNReal.ofReal (A * rho ζ * ‖ζ - z‖ ^ (-1 : ℝ)) :=
        lintegral_mono_set hsub
    _ = ENNReal.ofReal (∫ z in ball ζ (R * rho ζ), A * rho ζ * ‖ζ - z‖ ^ (-1 : ℝ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        exact Filter.Eventually.of_forall fun z ↦ by
          change 0 ≤ A * rho ζ * ‖ζ - z‖ ^ (-1 : ℝ)
          positivity
    _ = ENNReal.ofReal (A * (2 * Real.pi * R) * rho ζ ^ 2) := by
        rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball hs (by positivity)]
        congr 1
        have hv : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
          simp [measureReal_def, Complex.volume_ball]
        rw [hv, Complex.finrank_real_complex]
        norm_num
        ring
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; rfl

/-- Radii for `lintegral_near_rpow_le`: for small `δ` the discs `D_z(δ)` and `D_η(δ)` that
contain a common point satisfy `D_z(δ) ⊆ D_η(ε)`. -/
theorem exists_pdisc_subset_of_common {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ δ < 1 ∧ ∀ z ∈ disc, ∀ η ∈ disc, ∀ ζ, ζ ∈ pdisc δ z → ζ ∈ pdisc δ η →
      pdisc δ z ⊆ pdisc ε η := by
  obtain ⟨e, he0, heε, -, he⟩ := exists_pdisc_subset hε0
  obtain ⟨δ, hδ0, hδe, hδ1, hδ⟩ := exists_pdisc_subset he0
  refine ⟨δ, hδ0, hδe.trans heε, hδ1, fun z hz η hη ζ hζz hζη ↦ ?_⟩
  have h1 : pdisc δ z ⊆ pdisc e ζ := hδ ζ hζz.1 z ((mem_pdisc_comm hζz.1 hz).1 hζz)
  exact h1.trans (he η hη ζ (pdisc_mono hδe _ hζη))

/-- The contribution of `D_z(δ)` to the logarithmic potential (p. 116). -/
theorem exists_lintegral_log_potential_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ →
      ∫⁻ z in disc, (∫⁻ ζ in pdisc δ z,
        ENNReal.ofReal (Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) ∂μ) ^ p ≤
        C * ∫⁻ z in disc, μ (pdisc ε z) ^ p := by
  obtain ⟨δ, hδ0, -, hδ1, hδ⟩ := exists_pdisc_subset_of_common hε0
  obtain ⟨A, hA⟩ := exists_lintegral_log_rpow_le hp hδ0 hδ1
  obtain ⟨B, hB⟩ := exists_mul_le_lintegral_pdisc hδ0 hδ1
  refine ⟨δ, hδ0, hδ1, A * B, fun μ hμ ↦ ?_⟩
  have h := lintegral_near_rpow_le (μ := μ) (m := volume.restrict disc) (v := fun _ ↦ 1)
    (C := (A * B : ℝ≥0)) (measurableSet_pdiscRel δ) (measurableSet_pdiscRel ε) measurable_log
    measurable_const hp ?_ ?_
  · simp only [one_mul] at h
    refine le_of_eq_of_le ?_ (h.trans_eq ?_)
    · exact setLIntegral_congr_fun measurableSet_disc fun z hz ↦ by
        simp only [setOf_mem_pdiscRel hz]
    · congr 1
      exact setLIntegral_congr_fun measurableSet_disc fun z hz ↦ by
        simp only [setOf_mem_pdiscRel hz]
  · intro ζ z η hz hη
    rw [mem_pdiscRel] at hz hη
    rw [setOf_mem_pdiscRel hz.1, setOf_mem_pdiscRel hη.1]
    exact hδ z hz.1 η hη.1 ζ hz.2 hη.2
  · intro ζ
    by_cases hζ : ζ ∈ disc
    · have e : {z | (ζ, z) ∈ pdiscRel δ} = pdisc δ ζ := by
        ext z
        simp only [mem_ofPred_eq, mem_pdiscRel]
        exact ⟨fun h ↦ (mem_pdisc_comm hζ h.1).1 h.2, fun h ↦ ⟨h.1, (mem_pdisc_comm hζ h.1).2 h⟩⟩
      rw [e, Measure.restrict_restrict (measurableSet_pdisc δ ζ),
        inter_eq_self_of_subset_left (pdisc_subset_disc δ ζ)]
      simp only [one_mul]
      calc _ ≤ A * ENNReal.ofReal (rho ζ ^ 2) := hA ζ hζ
        _ ≤ A * (B * ∫⁻ _ in pdisc δ ζ, 1 ^ p) := by
            gcongr
            simpa using hB ζ hζ 1 (fun _ ↦ 1 ^ p) fun _ _ ↦ by simp
        _ = _ := by rw [ENNReal.coe_mul, mul_assoc]
    · have e : {z | (ζ, z) ∈ pdiscRel δ} = ∅ := by
        ext z
        simp only [mem_ofPred_eq, mem_pdiscRel, mem_empty_iff_false, iff_false]
        exact fun h ↦ hζ h.2.1
      rw [e]; simp

/-! ## The potential with kernel `m` -/

/-- Pointwise domination of `|m|`: outside `D_z(δ)` the logarithm is bounded, and on `D_z(δ)` the
factor `ρ(ζ)³ / |1 - ζ̄z|³` is at most `8`. -/
theorem enorm_mKer_le {δ : ℝ} (hδ0 : 0 < δ) {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ‖mKer ζ z‖ₑ ≤ ENNReal.ofReal (5 * (1 + δ⁻¹ ^ 2)) *
        ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) +
      40 * (pdisc δ z).indicator (fun ζ ↦
        ENNReal.ofReal (Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2))) ζ := by
  have h := abs_mKer_le hζ hz
  have hρ := rho_pos hζ
  have hN := norm_one_sub_pos hζ hz
  set Q := rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQ8 : Q ≤ 8 := by
    rw [hQ, div_le_iff₀ (by positivity)]
    calc rho ζ ^ 3 ≤ (2 * ‖1 - conj ζ * z‖) ^ 3 := by gcongr; exact rho_le_two_mul hζ hz
      _ = _ := by ring
  rw [Real.eNorm_eq_ofReal_abs]
  by_cases hm : ζ ∈ pdisc δ z
  · rw [indicator_of_mem hm]
    set l := Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)
    rw [show (40 : ℝ≥0∞) = ENNReal.ofReal 40 by simp, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have hl : 0 ≤ l := by
      rcases (norm_nonneg (ζ - z)).eq_or_lt with hd | hd
      · simp [l, ← hd]
      · refine Real.log_nonneg ?_
        rw [one_le_div (by positivity)]
        have := (norm_sub_lt_norm_one_sub hζ hz).le
        gcongr
    have h1 : 0 ≤ δ⁻¹ ^ 2 := by positivity
    nlinarith [mul_nonneg hQ0 h1, mul_le_mul_of_nonneg_right hQ8 hl]
  · rw [indicator_of_notMem hm, mul_zero, add_zero, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := div_le_inv_of_notMem_pdisc hδ0 hζ hm
    have h2 : Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2) ≤ δ⁻¹ ^ 2 := by
      rw [← div_pow]
      calc _ ≤ (‖1 - conj ζ * z‖ / ‖ζ - z‖) ^ 2 := Real.log_le_self (by positivity)
        _ ≤ _ := by gcongr
    calc _ ≤ _ := h
      _ ≤ 5 * Q * (1 + δ⁻¹ ^ 2) := by gcongr
      _ = _ := by ring

/-- **The one-variable potential estimate** (p. 115-116, for the weighted kernel `m` and all
`1 ≤ p < ∞`): `∫_D (∫ |m(ζ, z)| dμ(ζ))^p dm(z) ≤ C ∫_D μ(D_z(ε))^p dm(z)`. -/
theorem lintegral_potential_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, (∫⁻ ζ, ‖mKer ζ z‖ₑ ∂μ) ^ p ≤ C * ∫⁻ z in disc, μ (pdisc ε z) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨δ, hδ0, -, B, hB⟩ := exists_lintegral_log_potential_le hp hε0
  obtain ⟨A, hA⟩ := lintegral_cubePotential_rpow_le hp hε0 hε1
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ≥0∞) = ENNReal.ofReal (5 * (1 + δ⁻¹ ^ 2)) := ⟨_, rfl⟩
  refine ⟨2 ^ (p - 1) * (a ^ p * A + 40 ^ p * B), fun μ hμs hμ ↦ ?_⟩
  have hae : ∀ᵐ ζ ∂μ, ζ ∈ disc := hμ
  set P : ℂ → ℝ≥0∞ := fun z ↦ ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) ∂μ
  set L : ℂ → ℝ≥0∞ := fun z ↦ ∫⁻ ζ in pdisc δ z,
    ENNReal.ofReal (Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) ∂μ
  have hP : Measurable P := measurable_cube.lintegral_prod_left'
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have h40 : (40 : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 (by simp)
  have hap : (a : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.coe_ne_top
  have key : ∀ z ∈ disc, (∫⁻ ζ, ‖mKer ζ z‖ₑ ∂μ) ^ p ≤
      2 ^ (p - 1) * (a ^ p * P z ^ p + 40 ^ p * L z ^ p) := by
    intro z hz
    have hm := measurable_cube_left z
    have h1 : ∫⁻ ζ, ‖mKer ζ z‖ₑ ∂μ ≤ a * P z + 40 * L z := by
      calc _ ≤ _ := lintegral_mono_ae (hae.mono fun ζ hζ ↦ enorm_mKer_le hδ0 hζ hz)
        _ = _ := by
          rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm,
            lintegral_const_mul' _ _ (by simp), lintegral_indicator (measurableSet_pdisc δ z), ha]
    calc _ ≤ (a * P z + 40 * L z) ^ p := ENNReal.rpow_le_rpow h1 hp0
      _ ≤ 2 ^ (p - 1) * ((a * P z) ^ p + (40 * L z) ^ p) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0]
  calc _ ≤ ∫⁻ z in disc, 2 ^ (p - 1) * (a ^ p * P z ^ p + 40 ^ p * L z ^ p) :=
        setLIntegral_mono' measurableSet_disc key
    _ = 2 ^ (p - 1) * (a ^ p * (∫⁻ z in disc, P z ^ p) + 40 ^ p * ∫⁻ z in disc, L z ^ p) := by
        rw [lintegral_const_mul' _ _ h2, lintegral_add_left ((hP.pow_const p).const_mul _),
          lintegral_const_mul' _ _ hap, lintegral_const_mul' _ _ h40]
    _ ≤ 2 ^ (p - 1) * (a ^ p * (A * ∫⁻ z in disc, μ (pdisc ε z) ^ p) +
          40 ^ p * (B * ∫⁻ z in disc, μ (pdisc ε z) ^ p)) := by
        gcongr
        · exact hA μ hμs hμ
        · exact hB μ hμs
    _ = _ := by
        push_cast [ENNReal.coe_rpow_of_nonneg _ hp0,
          ENNReal.coe_rpow_of_nonneg _ (show 0 ≤ p - 1 by linarith)]
        ring

end ZB
