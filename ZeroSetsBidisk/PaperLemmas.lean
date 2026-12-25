/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.PaperLemmas.Lemma28
public import ZeroSetsBidisk.Slices

/-!
# Auxiliary lemmas of the paper

* `log_add_one_sub_le`, `p109_inequality`: the inequality at the bottom of p. 109.
* `lemma27`: Lemma 2.7 of the paper, for a density representation `θ_jk = H_jk σ` of the current;
  `|θ₁₂|` is the total variation `|H₀₁| σ`. The estimate behind it is
  `exists_lintegral_sliceBox_le_fst`.
* Lemma 2.8 is `lemma28`, in `ZeroSetsBidisk.PaperLemmas.Lemma28`.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

/-! ## The inequality of p. 109 -/

/-- `log x + (1 - x) ≤ -(1 - x)² / 2` for `0 < x ≤ 1`. -/
theorem log_add_one_sub_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.log x + (1 - x) ≤ -(1 / 2) * (1 - x) ^ 2 := by
  have hy : |1 - x| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hy
  have h1 := sum_le_hasSum (Finset.range 2) (fun n _ ↦ by
    have : 0 ≤ 1 - x := by linarith
    positivity) h
  rw [sub_sub_cancel] at h1
  norm_num [Finset.sum_range_succ] at h1
  linarith

/-- **The inequality at the bottom of p. 109**: for `ζ ≠ z` in the disc,
`log |φ|² + ρ(ζ)ρ(z)/|1 - ζ̄z|² ≤ -½ (ρ(ζ)ρ(z)/|1 - ζ̄z|²)²`. -/
theorem p109_inequality {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) (hne : ζ ≠ z) :
    Real.log (‖(z - ζ) / (1 - conj ζ * z)‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2 ≤
      -(1 / 2) * ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 4) := by
  have hN := norm_one_sub_pos hζ hz
  have hd : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 := one_sub_sq_div hζ hz
  have h2 : (‖ζ - z‖ / ‖1 - conj ζ * z‖) ^ 2 ≤ 1 := by
    have h3 : 0 ≤ rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2 := by
      have := rho_pos hζ
      have := rho_pos hz
      positivity
    linarith
  have h := log_add_one_sub_le (x := (‖ζ - z‖ / ‖1 - conj ζ * z‖) ^ 2) (by positivity) h2
  rw [h1] at h
  rw [norm_div, norm_sub_rev z ζ]
  refine h.trans_eq ?_
  simp only [rho]
  ring

/-! ## Lemma 2.7 -/

/-- The estimate behind the first part of Lemma 2.7, for a family of measures `κ w`, `w ∈ D`, in
the first variable. -/
theorem exists_lintegral_sliceBox_le_fst {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ : Kernel ℂ ℂ, IsSliceKernel κ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ((∫⁻ w in pdisc ε z.2, ∫⁻ ζ in pdisc ε z.1,
        ENNReal.ofReal (rho ζ ^ 2) ∂κ w) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc ε z.1) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  have hS : MeasurableSet (bidisc : Set (ℂ × ℂ)) := measurableSet_disc.prod measurableSet_disc
  obtain ⟨c, hc, hvol⟩ := volume_pdisc_ge hε0 hε1
  obtain ⟨C, hC⟩ := lintegral_average_rpow_le_snd hp hε0 hε1
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 < A ∧ ∀ z ∈ disc, ∀ ζ ∈ pdisc ε z,
      rho ζ ^ 2 ≤ A * rho z ^ 2 := by
    refine ⟨(4 / (1 - ε ^ 2)) ^ 2, by positivity, fun z hz ζ hζ ↦ ?_⟩
    rw [← mul_pow]
    have := rho_pos hζ.1
    gcongr
    exact rho_le_of_mem_pdisc' hε0.le hε1 hz hζ
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, (B : ℝ≥0∞) = ENNReal.ofReal (A / (c * c)) := ⟨_, rfl⟩
  refine ⟨B ^ p * C, fun κ hκ ↦ ?_⟩
  have := hκ.isSFiniteKernel
  set G : ℂ × ℂ → ℝ≥0∞ := fun z ↦ (disc ×ˢ disc).indicator (fun z ↦ κ z.2 (pdisc ε z.1)) z
  have hG : Measurable G := measurable_kernel_pdisc κ ε
  have hGe : ∀ z ∈ disc ×ˢ disc, G z = κ z.2 (pdisc ε z.1) := fun z hz ↦ indicator_of_mem hz _
  have key : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), (∫⁻ w in pdisc ε z.2, ∫⁻ ζ in pdisc ε z.1,
        ENNReal.ofReal (rho ζ ^ 2) ∂κ w) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2) ≤
      B * (ENNReal.ofReal ((rho z.2 ^ 2)⁻¹) * ∫⁻ w in pdisc ε z.2, G (z.1, w)) := by
    intro z hz
    have hz1 : z.1 ∈ disc := hz.1
    have hz2 : z.2 ∈ disc := hz.2
    have h1 := rho_pos hz1
    have h2 := rho_pos hz2
    have hv : ENNReal.ofReal (c * rho z.1 ^ 2 * (c * rho z.2 ^ 2)) ≤
        volume (pdisc ε z.1 ×ˢ pdisc ε z.2) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (hvol _ hz1) (hvol _ hz2)
    have hi : ∫⁻ w in pdisc ε z.2, ∫⁻ ζ in pdisc ε z.1, ENNReal.ofReal (rho ζ ^ 2) ∂κ w ≤
        ENNReal.ofReal (A * rho z.1 ^ 2) * ∫⁻ w in pdisc ε z.2, G (z.1, w) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_pdisc ε z.2) fun w hw ↦ ?_
      rw [hGe (z.1, w) ⟨hz1, hw.1⟩, ← setLIntegral_const]
      exact setLIntegral_mono' (measurableSet_pdisc ε z.1) fun ζ hζ ↦
        ENNReal.ofReal_le_ofReal (hA z.1 hz1 ζ hζ)
    calc _ ≤ ENNReal.ofReal (A * rho z.1 ^ 2) * (∫⁻ w in pdisc ε z.2, G (z.1, w)) /
          ENNReal.ofReal (c * rho z.1 ^ 2 * (c * rho z.2 ^ 2)) := ENNReal.div_le_div hi hv
      _ = ENNReal.ofReal (A * rho z.1 ^ 2) *
          ENNReal.ofReal ((c * rho z.1 ^ 2 * (c * rho z.2 ^ 2))⁻¹) *
            ∫⁻ w in pdisc ε z.2, G (z.1, w) := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity), div_eq_mul_inv]; ring
      _ = _ := by
          rw [hB, ← mul_assoc (ENNReal.ofReal (A / (c * c))), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
  have hBp : (B : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.coe_ne_top
  calc _ ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), B ^ p *
        (ENNReal.ofReal ((rho z.2 ^ 2)⁻¹) * ∫⁻ w in pdisc ε z.2, G (z.1, w)) ^ p := by
        refine setLIntegral_mono' hS fun z hz ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
        exact ENNReal.rpow_le_rpow (key z hz) hp0
    _ ≤ B ^ p * (C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), G z ^ p) := by
        rw [lintegral_const_mul' _ _ hBp]
        exact mul_le_mul' le_rfl (hC G hG.aemeasurable)
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0, mul_assoc]
        congr 2
        exact setLIntegral_congr_fun hS fun z hz ↦ by simp only [hGe z hz]

/-- The same in the second variable. -/
theorem exists_lintegral_sliceBox_le_snd {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ : Kernel ℂ ℂ, IsSliceKernel κ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ((∫⁻ w in pdisc ε z.1, ∫⁻ ζ in pdisc ε z.2,
        ENNReal.ofReal (rho ζ ^ 2) ∂κ w) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.1 (pdisc ε z.2) ^ p := by
  obtain ⟨C, hC⟩ := exists_lintegral_sliceBox_le_fst hp hε0 hε1
  refine ⟨C, fun κ hκ ↦ ?_⟩
  have h := hC κ hκ
  rw [restrict_bidisc] at h ⊢
  rw [← lintegral_prod_swap, ← lintegral_prod_swap fun z : ℂ × ℂ ↦ κ z.1 (pdisc ε z.2) ^ p]
  refine le_of_eq_of_le (lintegral_congr fun z ↦ ?_) h
  simp only [Prod.fst_swap, Prod.snd_swap, Measure.volume_eq_prod, Measure.prod_prod]
  rw [mul_comm (volume (pdisc ε z.2))]

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}
  {κ₁ κ₂ : Kernel ℂ ℂ}

/-- `ρ₀² θ₁₁` of a box, in terms of the slices. -/
theorem lintegral_box_left (hκ : IsSlicing Θ κ₁ κ₂) (hH : IsDensity Θ σ H) (ε : ℝ) (z : ℂ × ℂ) :
    ∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2, ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ ∂σ =
      ∫⁻ w in pdisc ε z.2, ∫⁻ ζ in pdisc ε z.1, ENNReal.ofReal (rho ζ ^ 2) ∂κ₁ w := by
  have hS := measurableSet_box ε z
  set F : ℂ × ℂ → ℝ≥0∞ := (pdisc ε z.1 ×ˢ pdisc ε z.2).indicator
    fun ζ ↦ ENNReal.ofReal (rho ζ.1 ^ 2)
  have hF : Measurable F :=
    ((measurable_rho.comp measurable_fst).pow_const 2).ennreal_ofReal.indicator hS
  have e : ∀ w, ∫⁻ ζ, F (ζ, w) ∂κ₁ w = (pdisc ε z.2).indicator
      (fun w ↦ ∫⁻ ζ in pdisc ε z.1, ENNReal.ofReal (rho ζ ^ 2) ∂κ₁ w) w := by
    intro w
    by_cases hw : w ∈ pdisc ε z.2
    · rw [indicator_of_mem hw, ← lintegral_indicator (measurableSet_pdisc ε z.1)]
      refine lintegral_congr fun ζ ↦ ?_
      by_cases hζ : ζ ∈ pdisc ε z.1 <;> simp [F, hζ, hw]
    · rw [indicator_of_notMem hw]
      simp [F, hw]
  calc _ = ∫⁻ ζ, F ζ * ‖H 0 0 ζ‖ₑ ∂σ := by
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun ζ ↦ ?_
        by_cases hζ : ζ ∈ pdisc ε z.1 ×ˢ pdisc ε z.2
        · simp only [F, indicator_of_mem hζ]
        · simp only [F, indicator_of_notMem hζ, zero_mul]
    _ = _ := by
        rw [hκ.lintegral_left hH hF]
        simp only [e]
        rw [lintegral_indicator (measurableSet_pdisc ε z.2),
          Measure.restrict_restrict (measurableSet_pdisc ε z.2),
          inter_eq_self_of_subset_left (pdisc_subset_disc ε z.2)]

/-- `ρ₁² θ₂₂` of a box, in terms of the slices. -/
theorem lintegral_box_right (hκ : IsSlicing Θ κ₁ κ₂) (hH : IsDensity Θ σ H) (ε : ℝ) (z : ℂ × ℂ) :
    ∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2, ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ ∂σ =
      ∫⁻ w in pdisc ε z.1, ∫⁻ ζ in pdisc ε z.2, ENNReal.ofReal (rho ζ ^ 2) ∂κ₂ w := by
  have hS := measurableSet_box ε z
  set F : ℂ × ℂ → ℝ≥0∞ := (pdisc ε z.1 ×ˢ pdisc ε z.2).indicator
    fun ζ ↦ ENNReal.ofReal (rho ζ.2 ^ 2)
  have hF : Measurable F :=
    ((measurable_rho.comp measurable_snd).pow_const 2).ennreal_ofReal.indicator hS
  have e : ∀ w, ∫⁻ ζ, F (w, ζ) ∂κ₂ w = (pdisc ε z.1).indicator
      (fun w ↦ ∫⁻ ζ in pdisc ε z.2, ENNReal.ofReal (rho ζ ^ 2) ∂κ₂ w) w := by
    intro w
    by_cases hw : w ∈ pdisc ε z.1
    · rw [indicator_of_mem hw, ← lintegral_indicator (measurableSet_pdisc ε z.2)]
      refine lintegral_congr fun ζ ↦ ?_
      by_cases hζ : ζ ∈ pdisc ε z.2 <;> simp [F, hζ, hw]
    · rw [indicator_of_notMem hw]
      simp [F, hw]
  calc _ = ∫⁻ ζ, F ζ * ‖H 1 1 ζ‖ₑ ∂σ := by
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun ζ ↦ ?_
        by_cases hζ : ζ ∈ pdisc ε z.1 ×ˢ pdisc ε z.2
        · simp only [F, indicator_of_mem hζ]
        · simp only [F, indicator_of_notMem hζ, zero_mul]
    _ = _ := by
        rw [hκ.lintegral_right hH hF]
        simp only [e]
        rw [lintegral_indicator (measurableSet_pdisc ε z.1),
          Measure.restrict_restrict (measurableSet_pdisc ε z.1),
          inter_eq_self_of_subset_left (pdisc_subset_disc ε z.1)]

/-- Integrals over boxes depend measurably on the centre. -/
theorem measurable_lintegral_boxRel (μ : Measure (ℂ × ℂ)) [SFinite μ] (ε : ℝ) {F : ℂ × ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun z ↦ ∫⁻ ζ in {ζ | (ζ, z) ∈ boxRel ε}, F ζ ∂μ := by
  have h := ((hF.comp measurable_fst).indicator (measurableSet_boxRel ε)).lintegral_prod_left'
    (μ := μ)
  convert h using 2 with z
  have hS : MeasurableSet {ζ | (ζ, z) ∈ boxRel ε} :=
    measurable_prodMk_right (measurableSet_boxRel ε)
  rw [← lintegral_indicator hS]
  rfl

/-- The positivity of the current: `ρ₀ρ₁ |θ₁₂| ≤ ρ₀² θ₁₁ + ρ₁² θ₂₂` (p. 113, top). -/
theorem IsDensity.mixed_le (hH : IsDensity Θ σ H) {ζ : ℂ × ℂ} (h1 : ζ.1 ∈ disc) (h2 : ζ.2 ∈ disc) :
    ENNReal.ofReal (rho ζ.1 * rho ζ.2) * ‖H 0 1 ζ‖ₑ ≤
      ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ + ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ := by
  have ha := rho_pos h1
  have hb := rho_pos h2
  have h := hH.norm_sq_le ζ
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (rho ζ.1 * rho ζ.2 * ‖H 0 1 ζ‖) ^ 2 = (rho ζ.1 * rho ζ.2) ^ 2 * ‖H 0 1 ζ‖ ^ 2 := by ring
    _ ≤ (rho ζ.1 * rho ζ.2) ^ 2 * (‖H 0 0 ζ‖ * ‖H 1 1 ζ‖) := by gcongr
    _ = (rho ζ.1 ^ 2 * ‖H 0 0 ζ‖) * (rho ζ.2 ^ 2 * ‖H 1 1 ζ‖) := by ring
    _ ≤ _ := by
        have e1 : 0 ≤ rho ζ.1 ^ 2 * ‖H 0 0 ζ‖ := by positivity
        have e2 : 0 ≤ rho ζ.2 ^ 2 * ‖H 1 1 ζ‖ := by positivity
        nlinarith [mul_nonneg e1 e2]

/-- **Lemma 2.7.** Let `θ_jk = H_jk σ` be a density representation of the current. If the function
`f` of condition (1) is in `Lᵖ(D²)`, then so are the averages over `D_z = D_{z₁} × D_{z₂}` of
`(1 - |ζ₁|²)² θ₁₁ + (1 - |ζ₂|²)² θ₂₂` and of `(1 - |ζ₁|²)(1 - |ζ₂|²) |θ₁₂|`. -/
theorem lemma27 {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)}
    {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : IsSlicing Θ κ₁ κ₂)
    (hH : IsDensity Θ σ H) {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p < ∞) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ((∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2,
        (ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ + ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ)
          ∂σ) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞ ∧
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ((∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2,
        ENNReal.ofReal (rho ζ.1 * rho ζ.2) * ‖H 0 1 ζ‖ₑ ∂σ) /
          volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞ := by
  have hp0 : 0 ≤ p := by linarith
  have hS : MeasurableSet (bidisc : Set (ℂ × ℂ)) := measurableSet_disc.prod measurableSet_disc
  have hfst : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ((∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2,
        (ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ + ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ)
          ∂σ) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞ := by
    have := hH.sigmaFinite
    obtain ⟨C₁, h₁⟩ := exists_lintegral_sliceBox_le_fst hp hε0 hε1
    obtain ⟨C₂, h₂⟩ := exists_lintegral_sliceBox_le_snd hp hε0 hε1
    have hF₁ : Measurable fun ζ : ℂ × ℂ ↦ ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ :=
      ((measurable_rho.comp measurable_fst).pow_const 2).ennreal_ofReal.mul
        (hH.measurable 0 0).eNorm
    set l : ℂ × ℂ → ℝ≥0∞ := fun z ↦ (∫⁻ ζ in {ζ | (ζ, z) ∈ boxRel ε},
      ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ ∂σ) / volume {ζ | (ζ, z) ∈ boxRel ε}
    have hl : Measurable l := (measurable_lintegral_boxRel σ ε hF₁).div
      (measurable_measure_prodMk_right (measurableSet_boxRel ε))
    set r : ℂ × ℂ → ℝ≥0∞ := fun z ↦ (∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2,
      ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ ∂σ) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2)
    have hle : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), l z = (∫⁻ w in pdisc ε z.2, ∫⁻ ζ in pdisc ε z.1,
        ENNReal.ofReal (rho ζ ^ 2) ∂κ₁ w) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2) := fun z hz ↦ by
      simp only [l]
      rw [setOf_mem_boxRel_left hz, lintegral_box_left hκ hH]
    have hl1 : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), l z ^ p < ∞ := by
      have e := setLIntegral_congr_fun (μ := volume) hS fun z hz ↦ congrArg (· ^ p) (hle z hz)
      refine e.trans_lt ((h₁ κ₁ hκ.left).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
      exact (lintegral_mono fun z ↦ ENNReal.rpow_le_rpow le_self_add hp0).trans_lt hf
    have hr1 : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), r z ^ p < ∞ := by
      simp only [r, lintegral_box_right hκ hH]
      refine (h₂ κ₂ hκ.right).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
      exact (lintegral_mono fun z ↦ ENNReal.rpow_le_rpow le_add_self hp0).trans_lt hf
    have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
    calc _ ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), 2 ^ (p - 1) * (l z ^ p + r z ^ p) := by
          refine setLIntegral_mono' hS fun z hz ↦ ?_
          rw [lintegral_add_left hF₁, ENNReal.add_div]
          refine le_trans (le_of_eq ?_) (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
          simp only [l, r]
          rw [setOf_mem_boxRel_left hz]
      _ < ∞ := by
          rw [lintegral_const_mul' _ _ h2, lintegral_add_left (hl.pow_const p)]
          exact ENNReal.mul_lt_top h2.lt_top (ENNReal.add_lt_top.2 ⟨hl1, hr1⟩)
  refine ⟨hfst, (setLIntegral_mono' hS fun z _ ↦ ?_).trans_lt hfst⟩
  refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right ?_ _) hp0
  refine setLIntegral_mono' (measurableSet_box ε z) fun ζ hζ ↦ ?_
  exact hH.mixed_le hζ.1.1 hζ.2.1

end ZB
