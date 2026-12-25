/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Theorem44
import TesiOrtegaCerda.Chapter1.Results

/-!
# Theorem 4.1 of chapter 1: item (1) with pseudo-hyperbolic discs

The thesis writes item (1) as `ν(D_z)/|D_z| ∈ L^p(𝔻)`, where `D_z = D_z(ε)` is the
pseudo-hyperbolic disc and `|D_z|` its area.  The theorems of `Theorem41.lean` use
`ν(D(z, (1 - |z|)/2)) (1 - |z|)⁻²`, with Euclidean discs.  Both conditions are equivalent.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Tesi.Toeplitz

open BrOC Tesi.Chapter1

private theorem inv_le_mul_inv {x y c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ∞) (h : x ≤ c * y) :
    y⁻¹ ≤ c * x⁻¹ := by
  have h1 := ENNReal.inv_le_inv.2 h
  rw [ENNReal.mul_inv (.inl h0) (.inl ht)] at h1
  calc y⁻¹ = c * (c⁻¹ * y⁻¹) := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ c * x⁻¹ := mul_le_mul' le_rfl h1

private theorem weightedMeasure_lt_top {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ disc) : Disc.weightedMeasure ν K < ∞ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : ‖z₀‖ < 1 := mem_ball_zero_iff.1 (hKd hz₀)
  have h2 : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  rw [Disc.weightedMeasure_apply hK.measurableSet hKd]
  calc ∫⁻ w in K, (ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ 2))⁻¹ ∂ν
      ≤ ∫⁻ _ in K, (ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ 2))⁻¹ ∂ν := by
        refine setLIntegral_mono' hK.measurableSet fun w hw ↦ ENNReal.inv_le_inv.2 ?_
        have h3 : ‖w‖ ≤ ‖z₀‖ := hmax hw
        have h4 : ‖w‖ ^ 2 ≤ ‖z₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h3 2
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h2.le (by linarith) 2)
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (pow_pos h2 2)))
          (hν K hK hKd)

/-- `|D_z(ε)| ≤ C (1 - |z|)²`. -/
private theorem volume_pseudoDisc_le {z : ℂ} (hz : z ∈ disc) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    volume (pseudoDisc z ε) ≤
      ENNReal.ofReal ((2 * ε / (1 - ε)) ^ 2 * Real.pi) * ENNReal.ofReal ((1 - ‖z‖) ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hR : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith [hε.1]) (by linarith [hε.2])
  refine (measure_mono (pseudoDisc_subset_ball hz hε.2)).trans_eq ?_
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow (mul_nonneg hR (by linarith)),
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `(1 - |ζ|²)² ≤ C |D_z(ε)|` for `ζ ∈ D_z(ε)`. -/
private theorem le_volume_pseudoDisc {z ζ : ℂ} (hz : z ∈ disc) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hζ : ζ ∈ pseudoDisc z ε) :
    ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ≤
      ENNReal.ofReal (64 / ((1 - ε ^ 2) ^ 2 * ε ^ 2 * Real.pi)) * volume (pseudoDisc z ε) := by
  obtain ⟨hε0, hε1⟩ := hε
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ.1
  have he : 0 < 1 - ε ^ 2 := by nlinarith
  have h1 := le_one_sub_norm_of_mem hζ.1 hε1 (pseudoDisc_symm hz hζ)
  have h2 : 1 - ‖ζ‖ ^ 2 ≤ 8 / (1 - ε ^ 2) * (1 - ‖z‖) := by
    have h3 : 1 - ‖ζ‖ ^ 2 ≤ 2 * (1 - ‖ζ‖) := by nlinarith [sq_nonneg (1 - ‖ζ‖)]
    rw [div_mul_eq_mul_div, le_div_iff₀ he]
    nlinarith
  have h4 : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hvol : ENNReal.ofReal ((ε * (1 - ‖z‖)) ^ 2 * Real.pi) ≤ volume (pseudoDisc z ε) := by
    refine le_trans (le_of_eq ?_) (measure_mono (ball_subset_pseudoDisc hz hε1.le))
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (mul_nonneg hε0.le (by linarith)),
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul' le_rfl hvol)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ h4 h2 2).trans_eq ?_)
  field_simp
  ring

/-- **Theorem 4.1 of chapter 1**, item (1): for `1 ≤ p < ∞` and `0 < ε < 1`, the condition of the
thesis, `ν(D_z(ε))/|D_z(ε)| ∈ L^p(𝔻)` with pseudo-hyperbolic discs, is equivalent to the one used in
`theorem4_1`. -/
theorem theorem4_1_pseudoDisc {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {ν : Measure ℂ} (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    ∫⁻ z in disc, (ν (pseudoDisc z ε) / volume (pseudoDisc z ε)) ^ p < ∞ ↔
      ∫⁻ z in disc, Disc.bergmanRatio ν (1 / 2) z ^ p < ∞ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have h44 := Disc.theorem4_4_ab hp hν
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- a pointwise bound with a constant gives the implication between the integrals
  have key {F G : ℂ → ℝ≥0∞} {C : ℝ} (hFG : ∀ z ∈ disc, F z ≤ ENNReal.ofReal C * G z)
      (hG : ∫⁻ z in disc, G z ^ p < ∞) : ∫⁻ z in disc, F z ^ p < ∞ := by
    have hC : ENNReal.ofReal C ^ p ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top
    calc ∫⁻ z in disc, F z ^ p ≤ ∫⁻ z in disc, ENNReal.ofReal C ^ p * G z ^ p := by
          refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
          exact ENNReal.rpow_le_rpow (hFG z hz) hp0
      _ < ∞ := by
          rw [lintegral_const_mul' _ _ hC]
          exact ENNReal.mul_lt_top hC.lt_top hG
  constructor
  · intro h
    have h01 := h44.out 1 2
    refine h01.1 ⟨ε, hε, key (C := (2 * ε / (1 - ε)) ^ 2 * Real.pi) (fun z hz ↦ ?_) h⟩ _ h2
    have hC : 0 < (2 * ε / (1 - ε)) ^ 2 * Real.pi := by
      have := div_pos (mul_pos two_pos hε.1) (sub_pos.2 hε.2)
      positivity
    rw [Disc.bergmanRatio, div_eq_mul_inv (ν (ball _ _)), div_eq_mul_inv (ν (pseudoDisc _ _)),
      mul_left_comm]
    exact mul_le_mul' (measure_mono (ball_subset_pseudoDisc hz hε.2.le))
      (inv_le_mul_inv (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top
        (volume_pseudoDisc_le hz hε))
  · intro h
    have h02 := h44.out 1 3
    have hμ := (theorem1_1 hp hε fun K hK hKd ↦ weightedMeasure_lt_top hν hK hKd).1
      (h02.1 ⟨_, h2, h⟩)
    refine key (C := 64 / ((1 - ε ^ 2) ^ 2 * ε ^ 2 * Real.pi)) (fun z hz ↦ ?_) hμ
    have hC : 0 < 64 / ((1 - ε ^ 2) ^ 2 * ε ^ 2 * Real.pi) := by
      have h1 := hε.1
      have h3 : 0 < 1 - ε ^ 2 := by nlinarith [hε.2]
      positivity
    rw [Disc.weightedMeasure_apply (measurableSet_pseudoDisc z ε) fun _ h ↦ h.1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv (ν _), mul_comm (ν _),
      ← setLIntegral_const]
    exact setLIntegral_mono' (measurableSet_pseudoDisc z ε) fun ζ hζ ↦
      inv_le_mul_inv (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top
        (le_volume_pseudoDisc hz hε hζ)

end Tesi.Toeplitz
