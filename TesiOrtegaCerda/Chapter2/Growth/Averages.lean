/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Verification
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Averages of the kernels over the discs `D_z`

For `z, ζ ∈ D` the averages over `D_z = B(z, (1 - |z|) / 2)` of the kernels in the second variable
are bounded by `ρ(ζ)^a / |1 - ζ̄ z|^b`. Everything reduces to
`∫_{D_z} |ζ - w|⁻¹ dm(w) ≤ 36 |D_z| / |1 - ζ̄ z|`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate

namespace Tesi.Growth.Sym

open ZB

variable {n : ℕ} {ζ z w : ℂ}

/-! ## The discs `D_z` -/

theorem halfDisc_radius_pos (hz : z ∈ disc) : 0 < (1 - ‖z‖) / 2 := by
  linarith [mem_disc.1 hz]

theorem halfDisc_subset_disc (hz : z ∈ disc) : halfDisc z ⊆ disc := fun w hw ↦ by
  rw [halfDisc, mem_ball, dist_eq_norm] at hw
  rw [mem_disc]
  linarith [norm_le_norm_add_norm_sub' w z, mem_disc.1 hz]

theorem volume_halfDisc (hz : z ∈ disc) :
    volume (halfDisc z) = ENNReal.ofReal (Real.pi * ((1 - ‖z‖) / 2) ^ 2) := by
  rw [halfDisc, Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow (halfDisc_radius_pos hz).le, ← ENNReal.ofReal_mul (by positivity),
    mul_comm]

theorem one_sub_norm_le_norm_one_sub (hζ : ζ ∈ disc) : 1 - ‖z‖ ≤ ‖1 - conj ζ * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (conj ζ * z)
  rw [norm_one, norm_mul, RCLike.norm_conj] at h
  nlinarith [mem_disc.1 hζ, norm_nonneg z, norm_nonneg ζ]

/-- `|1 - ζ̄ w|` is comparable to `|1 - ζ̄ z|` for `w ∈ D_z`. -/
theorem norm_one_sub_halfDisc (hζ : ζ ∈ disc) (hw : w ∈ halfDisc z) :
    ‖1 - conj ζ * z‖ / 2 ≤ ‖1 - conj ζ * w‖ ∧
      ‖1 - conj ζ * w‖ ≤ 3 / 2 * ‖1 - conj ζ * z‖ := by
  rw [halfDisc, mem_ball, dist_eq_norm] at hw
  have h1 := one_sub_norm_le_norm_one_sub (z := z) hζ
  have h2 : ‖(1 - conj ζ * z) - (1 - conj ζ * w)‖ ≤ ‖1 - conj ζ * z‖ / 2 := by
    have e : (1 - conj ζ * z) - (1 - conj ζ * w) = conj ζ * (w - z) := by ring
    rw [e, norm_mul, RCLike.norm_conj]
    calc ‖ζ‖ * ‖w - z‖ ≤ 1 * ((1 - ‖z‖) / 2) := by
          gcongr
          exact (mem_disc.1 hζ).le
      _ ≤ _ := by linarith
  have h3 := norm_sub_norm_le (1 - conj ζ * z) (1 - conj ζ * w)
  have h4 := norm_sub_norm_le (1 - conj ζ * w) (1 - conj ζ * z)
  rw [norm_sub_rev (1 - conj ζ * w)] at h4
  constructor <;> linarith

theorem norm_uKer_halfDisc (hζ : ζ ∈ disc) (hz : z ∈ disc) (hw : w ∈ halfDisc z) :
    ‖uKer ζ w‖ ≤ 2 / ‖1 - conj ζ * z‖ := by
  have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hz)
  rw [norm_uKer, ← inv_div]
  exact inv_anti₀ (by positivity) (norm_one_sub_halfDisc hζ hw).1

/-! ## The mean of `|ζ - w|⁻¹` -/

theorem lintegral_inv_norm_halfDisc (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ∫⁻ w in halfDisc z, ENNReal.ofReal ‖ζ - w‖⁻¹ ≤
      ENNReal.ofReal (36 / ‖1 - conj ζ * z‖) * volume (halfDisc z) := by
  have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hz)
  have hr := halfDisc_radius_pos hz
  rw [volume_halfDisc hz]
  set r := (1 - ‖z‖) / 2 with hr'
  set d := ‖1 - conj ζ * z‖ with hdd
  rw [← ENNReal.ofReal_mul (by positivity)]
  by_cases hfar : 2 * r ≤ ‖ζ - z‖
  · have h3 : d ≤ 3 * ‖ζ - z‖ := by
      have e : 1 - conj ζ * z = (1 - conj z * z) + conj (z - ζ) * z := by
        rw [map_sub]; ring
      have h4 : ‖1 - conj z * z‖ ≤ 4 * r := by
        rw [conj_mul', ← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg]
        · nlinarith [norm_nonneg z, mem_disc.1 hz]
        · nlinarith [norm_nonneg z, mem_disc.1 hz]
      have h5 : ‖conj (z - ζ) * z‖ ≤ ‖ζ - z‖ := by
        rw [norm_mul, RCLike.norm_conj, norm_sub_rev]
        exact mul_le_of_le_one_right (norm_nonneg _) (mem_disc.1 hz).le
      rw [hdd, e]
      linarith [norm_add_le (1 - conj z * z) (conj (z - ζ) * z)]
    have h6 : ∀ w ∈ halfDisc z, ‖ζ - w‖⁻¹ ≤ 6 / d := fun w hw ↦ by
      rw [halfDisc, mem_ball, dist_eq_norm, ← hr'] at hw
      have h7 : d / 6 ≤ ‖ζ - w‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub ζ w z]
      rw [← inv_div]
      exact inv_anti₀ (by positivity) h7
    calc ∫⁻ w in halfDisc z, ENNReal.ofReal ‖ζ - w‖⁻¹
        ≤ ∫⁻ _ in halfDisc z, ENNReal.ofReal (6 / d) :=
          setLIntegral_mono' measurableSet_ball fun w hw ↦ ENNReal.ofReal_le_ofReal (h6 w hw)
      _ = ENNReal.ofReal (6 / d * (Real.pi * r ^ 2)) := by
          rw [setLIntegral_const, volume_halfDisc hz, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          norm_num
  · rw [not_le] at hfar
    have h3 : d ≤ 6 * r := by
      have e : 1 - conj ζ * z = (1 - conj z * z) + conj (z - ζ) * z := by
        rw [map_sub]; ring
      have h4 : ‖1 - conj z * z‖ ≤ 4 * r := by
        rw [conj_mul', ← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg]
        · nlinarith [norm_nonneg z, mem_disc.1 hz]
        · nlinarith [norm_nonneg z, mem_disc.1 hz]
      have h5 : ‖conj (z - ζ) * z‖ ≤ ‖ζ - z‖ := by
        rw [norm_mul, RCLike.norm_conj, norm_sub_rev]
        exact mul_le_of_le_one_right (norm_nonneg _) (mem_disc.1 hz).le
      rw [hdd, e]
      linarith [norm_add_le (1 - conj z * z) (conj (z - ζ) * z)]
    have hsub : halfDisc z ⊆ ball ζ (3 * r) := fun w hw ↦ by
      rw [halfDisc, mem_ball, dist_eq_norm, ← hr'] at hw
      rw [mem_ball, dist_eq_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub w z ζ, norm_sub_rev z ζ]
    have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    have hI : ∫ w in ball ζ (3 * r), ‖ζ - w‖⁻¹ = 2 * Real.pi * (3 * r) := by
      rw [TauCeti.integral_norm_sub_inv_ball (mu := volume) (by omega) (by positivity) ζ, hfin]
      have h8 : volume.real (ball (0 : ℂ) 1) = Real.pi := by
        rw [measureReal_def, Complex.volume_ball]; simp
      rw [h8]; norm_num
    have hint : IntegrableOn (fun w ↦ ‖ζ - w‖⁻¹) (ball ζ (3 * r)) :=
      Integrable.of_integral_ne_zero (by rw [hI]; positivity)
    calc ∫⁻ w in halfDisc z, ENNReal.ofReal ‖ζ - w‖⁻¹
        ≤ ∫⁻ w in ball ζ (3 * r), ENNReal.ofReal ‖ζ - w‖⁻¹ := lintegral_mono_set hsub
      _ = ENNReal.ofReal (2 * Real.pi * (3 * r)) := by
          rw [← hI, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hd]
          have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * Real.pi * (3 * r) by positivity)
          linarith

/-! ## The averages of the kernels -/

/-- `∫_{D_z} |k(ζ, w)| dm(w) ≤ C |D_z| ρ(ζ)^a / |1 - ζ̄ z|^b`. -/
def AvgBound (k : ℂ → ℂ → ℂ) (a b : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc, ∫⁻ w in halfDisc z, ‖k ζ w‖ₑ ≤
    C * ENNReal.ofReal (rho ζ ^ a / ‖1 - conj ζ * z‖ ^ b) * volume (halfDisc z)

/-- A bound `P + Q |ζ - w|⁻¹` with `P + 36 Q / |1 - ζ̄ z|` of the right size is enough. -/
theorem avgBound_of_le {k : ℂ → ℂ → ℂ} {a b : ℕ} (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ ζ ∈ disc, ∀ z ∈ disc, ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧
      P + Q * (36 / ‖1 - conj ζ * z‖) ≤ C * (rho ζ ^ a / ‖1 - conj ζ * z‖ ^ b) ∧
        ∀ w ∈ halfDisc z, ‖k ζ w‖ ≤ P + Q * ‖ζ - w‖⁻¹) : AvgBound k a b := by
  refine ⟨C.toNNReal, fun ζ hζ z hz ↦ ?_⟩
  obtain ⟨P, Q, hP, hQ, hPQ, hk⟩ := h ζ hζ z hz
  have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hz)
  have hm : Measurable fun w : ℂ ↦ ENNReal.ofReal ‖ζ - w‖⁻¹ :=
    ((measurable_const.sub measurable_id).norm.inv).ennreal_ofReal
  calc ∫⁻ w in halfDisc z, ‖k ζ w‖ₑ
      ≤ ∫⁻ w in halfDisc z, (ENNReal.ofReal P + ENNReal.ofReal Q * ENNReal.ofReal ‖ζ - w‖⁻¹) := by
        refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hQ, ← ENNReal.ofReal_add hP (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hk w hw)
    _ = ENNReal.ofReal P * volume (halfDisc z) +
          ENNReal.ofReal Q * ∫⁻ w in halfDisc z, ENNReal.ofReal ‖ζ - w‖⁻¹ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul _ hm]
    _ ≤ ENNReal.ofReal P * volume (halfDisc z) + ENNReal.ofReal Q *
          (ENNReal.ofReal (36 / ‖1 - conj ζ * z‖) * volume (halfDisc z)) := by
        gcongr
        exact lintegral_inv_norm_halfDisc hζ hz
    _ = ENNReal.ofReal (P + Q * (36 / ‖1 - conj ζ * z‖)) * volume (halfDisc z) := by
        rw [ENNReal.ofReal_add hP (by positivity), ENNReal.ofReal_mul hQ]
        ring
    _ ≤ _ := by
        rw [show (C.toNNReal : ℝ≥0∞) = ENNReal.ofReal C from rfl, ← ENNReal.ofReal_mul hC]
        gcongr

theorem avgBound_kerE (n : ℕ) : AvgBound (kerE n) n 0 := by
  refine avgBound_of_le ((n + 1) / Real.pi) (by positivity) fun ζ hζ z _ ↦ ?_
  have hr := rho_pos hζ
  refine ⟨(n + 1) / Real.pi * rho ζ ^ n, 0, by positivity, le_rfl, by simp, fun w _ ↦ ?_⟩
  rw [norm_kerE hζ, zero_mul, add_zero]

theorem avgBound_kerT (n : ℕ) : AvgBound (kerT n) (n + 1) (n + 2) := by
  refine avgBound_of_le ((n + 2) * 2 ^ (n + 2) * 2 ^ (n + 2)) (by positivity)
    fun ζ hζ z hz ↦ ?_
  have hr := rho_pos hζ
  have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hz)
  refine ⟨(n + 2) * 2 ^ (n + 2) * rho ζ ^ (n + 1) * (2 / ‖1 - conj ζ * z‖) ^ (n + 2), 0,
    by positivity, le_rfl, le_of_eq ?_, fun w hw ↦ ?_⟩
  · rw [zero_mul, add_zero, div_pow]; ring
  · rw [zero_mul, add_zero]
    refine (norm_kerT_le hζ (halfDisc_subset_disc hz hw)).trans ?_
    gcongr
    exact norm_uKer_halfDisc hζ hz hw

theorem avgBound_kerSing (n : ℕ) : AvgBound (kerSing n) (n + 1) (n + 2) := by
  refine avgBound_of_le (2 ^ (n + 1) * 36) (by positivity) fun ζ hζ z hz ↦ ?_
  have hr := rho_pos hζ
  have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hz)
  refine ⟨0, (rho ζ * (2 / ‖1 - conj ζ * z‖)) ^ (n + 1), le_rfl, by positivity, le_of_eq ?_,
    fun w hw ↦ ?_⟩
  · rw [zero_add, mul_pow, div_pow, pow_succ' ‖1 - conj ζ * z‖ (n + 1)]
    field_simp
  · rw [zero_add, norm_kerSing_eq hζ]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans ?_
    gcongr
    exact norm_uKer_halfDisc hζ hz hw

theorem avgBound_kerM (n : ℕ) : AvgBound (kerM n) (n + 2) (n + 2) := by
  have hm := mConst_pos n
  refine avgBound_of_le (mConst n * 2 ^ (n + 2) * 109) (by positivity) fun ζ hζ z hz ↦ ?_
  have hr := rho_pos hζ
  have hd := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hz)
  set d := ‖1 - conj ζ * z‖
  set A := mConst n * (rho ζ * (2 / d)) ^ (n + 2) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, A * (3 * d), hA0, by positivity, le_of_eq ?_, fun w hw ↦ ?_⟩
  · have e : A * (3 * d) * (36 / d) = 108 * A := by field_simp; ring
    rw [e, hA, mul_pow, div_pow]; ring
  have hwd := halfDisc_subset_disc hz hw
  have hl := log_div_nonneg hζ hwd
  have hl2 : Real.log (‖1 - conj ζ * w‖ ^ 2 / ‖ζ - w‖ ^ 2) ≤ 3 * d * ‖ζ - w‖⁻¹ := by
    rcases eq_or_ne ζ w with rfl | hne
    · simp
    have h0 : 0 < ‖ζ - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hd' := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ hwd)
    rw [← div_pow, Real.log_pow]
    have h1 := Real.log_le_self (div_nonneg hd'.le h0.le)
    have h2 : ‖1 - conj ζ * w‖ / ‖ζ - w‖ ≤ 3 / 2 * d * ‖ζ - w‖⁻¹ := by
      rw [div_eq_mul_inv]
      gcongr
      exact (norm_one_sub_halfDisc hζ hw).2
    push_cast; linarith
  rw [kerM, norm_real, Real.norm_eq_abs]
  refine (abs_mR_le hζ hwd).trans ?_
  have e : A + A * (3 * d) * ‖ζ - w‖⁻¹ = A * (1 + 3 * d * ‖ζ - w‖⁻¹) := by ring
  rw [e, hA]
  gcongr
  exact norm_uKer_halfDisc hζ hz hw

theorem AvgBound.star {k : ℂ → ℂ → ℂ} {a b : ℕ} (h : AvgBound k a b) :
    AvgBound (fun ζ w ↦ conj (k ζ w)) a b := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun ζ hζ z hz ↦ le_of_eq_of_le (lintegral_congr fun w ↦ ?_) (hC ζ hζ z hz)⟩
  rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]

/-! ## The averages of the two-variable kernels -/

/-- The weight `ρ₁^a ρ₂^a' / (|1 - ζ̄₁z₁|^b |1 - ζ̄₂z₂|^b')`. -/
def wgt (a b a' b' : ℕ) (ζ z : ℂ × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (rho ζ.1 ^ a / ‖1 - conj ζ.1 * z.1‖ ^ b) *
    ENNReal.ofReal (rho ζ.2 ^ a' / ‖1 - conj ζ.2 * z.2‖ ^ b')

/-- The bound of the average of `K` over `D_{z₁} × D_{z₂}`. -/
def PolyAvg (K : ℂ × ℂ → ℂ × ℂ → ℂ) (W : ℂ × ℂ → ℂ × ℂ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ ζ ∈ bidisc, ∀ z ∈ bidisc, ∫⁻ w in halfDisc z.1 ×ˢ halfDisc z.2, ‖K ζ w‖ₑ ≤
    C * W ζ z * volume (halfDisc z.1 ×ˢ halfDisc z.2)

theorem polyAvg_tensor {k₁ k₂ : ℂ → ℂ → ℂ} {a b a' b' : ℕ} (h₁ : AvgBound k₁ a b)
    (h₂ : AvgBound k₂ a' b') (m₁ : Measurable (Function.uncurry k₁))
    (m₂ : Measurable (Function.uncurry k₂)) : PolyAvg (tensor k₁ k₂) (wgt a b a' b') := by
  obtain ⟨C, hC⟩ := h₁
  obtain ⟨C', hC'⟩ := h₂
  refine ⟨C * C', fun ζ hζ z hz ↦ ?_⟩
  have e1 : Measurable fun w ↦ ‖k₁ ζ.1 w‖ₑ := (m₁.comp measurable_prodMk_left).eNorm
  have e2 : Measurable fun w ↦ ‖k₂ ζ.2 w‖ₑ := (m₂.comp measurable_prodMk_left).eNorm
  simp only [tensor, eNorm_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul e1.aemeasurable e2.aemeasurable, Measure.prod_prod]
  refine (mul_le_mul' (hC ζ.1 hζ.1 z.1 hz.1) (hC' ζ.2 hζ.2 z.2 hz.2)).trans_eq ?_
  rw [wgt, ENNReal.coe_mul]; ring

theorem PolyAvg.add {K K' : ℂ × ℂ → ℂ × ℂ → ℂ} {W} (h : PolyAvg K W) (h' : PolyAvg K' W)
    (m : Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ K q.2 q.1) :
    PolyAvg (fun ζ z ↦ K ζ z + K' ζ z) W := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun ζ hζ z hz ↦ ?_⟩
  have hm : Measurable fun w ↦ ‖K ζ w‖ₑ := (m.comp (measurable_id.prodMk measurable_const)).eNorm
  calc ∫⁻ w in halfDisc z.1 ×ˢ halfDisc z.2, ‖K ζ w + K' ζ w‖ₑ
      ≤ ∫⁻ w in halfDisc z.1 ×ˢ halfDisc z.2, (‖K ζ w‖ₑ + ‖K' ζ w‖ₑ) :=
        lintegral_mono fun w ↦ eNorm_add_le _ _
    _ = _ := lintegral_add_left hm _
    _ ≤ _ := add_le_add (hC ζ hζ z hz) (hC' ζ hζ z hz)
    _ = _ := by rw [ENNReal.coe_add]; ring

theorem PolyAvg.neg {K : ℂ × ℂ → ℂ × ℂ → ℂ} {W} (h : PolyAvg K W) :
    PolyAvg (fun ζ z ↦ -K ζ z) W := by
  simpa only [PolyAvg, eNorm_neg] using h

/-- The weights of the four kernels: those of `left`, `mixed`, `mixed` and `right` integrals. -/
def wgtK (n : ℕ) (j k : Fin 2) : ℂ × ℂ → ℂ × ℂ → ℝ≥0∞ :=
  if j = k then
    if j = 0 then wgt (n + 2) (n + 2) n 0 else wgt n 0 (n + 2) (n + 2)
  else wgt (n + 1) (n + 2) (n + 1) (n + 2)

theorem polyAvg_kerK (n : ℕ) (j k : Fin 2) : PolyAvg (kerK n j k) (wgtK n j k) := by
  have hsc : AvgBound (kerSingc n) (n + 1) (n + 2) := (avgBound_kerSing n).star
  have htc : AvgBound (kerTc n) (n + 1) (n + 2) := (avgBound_kerT n).star
  have msc := (kernelDecay_kerSingc n).measurable
  have mtc := (kernelDecay_kerTc n).measurable
  fin_cases j <;> fin_cases k
  · exact polyAvg_tensor (avgBound_kerM n) (avgBound_kerE n) (measurable_kerM n)
      (measurable_kerE n)
  · have r1 := represents_tensor (kernelDecay_kerSingc n) (kernelDecay_kerTc n)
    have r2 := represents_tensor (kernelDecay_kerT n) (kernelDecay_kerSing n)
    exact (((polyAvg_tensor hsc htc msc mtc).add (polyAvg_tensor (avgBound_kerT n)
      (avgBound_kerSing n) (measurable_kerT n) (measurable_kerSing n)) r1.measurable).add
      (polyAvg_tensor (avgBound_kerT n) htc (measurable_kerT n) mtc) (r1.add r2).measurable).neg
  · exact polyAvg_tensor (avgBound_kerSing n) hsc (measurable_kerSing n) msc
  · exact polyAvg_tensor (avgBound_kerE n) (avgBound_kerM n) (measurable_kerE n)
      (measurable_kerM n)

/-! ## The averages of the solution -/

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

theorem measurable_wgt (a b a' b' : ℕ) (z : ℂ × ℂ) : Measurable fun ζ ↦ wgt a b a' b' ζ z := by
  have hr : Measurable rho := continuous_rho.measurable
  have h : ∀ x : ℂ, Measurable fun ζ : ℂ ↦ ‖1 - conj ζ * x‖ := fun x ↦
    (continuous_const.sub (continuous_conj.mul continuous_const)).norm.measurable
  exact ((((hr.pow_const a).div ((h z.1).pow_const b)).comp measurable_fst).ennreal_ofReal).mul
    (((hr.pow_const a').div ((h z.2).pow_const b')).comp measurable_snd).ennreal_ofReal

theorem measurable_wgtK (n : ℕ) (j k : Fin 2) (z : ℂ × ℂ) : Measurable fun ζ ↦ wgtK n j k ζ z := by
  unfold wgtK
  split_ifs <;> exact measurable_wgt _ _ _ _ z

/-- The average of `v` is bounded by the four integrals. -/
theorem lintegral_vsol_le (n : ℕ) : ∃ C : ℝ≥0, ∀ (Θ : ClosedPositiveCurrent)
    (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ), IsDensity Θ σ H → ∀ z ∈ bidisc,
    ∫⁻ w in halfDisc z.1 ×ˢ halfDisc z.2, ‖vsol n σ H w‖ₑ ≤
      C * volume (halfDisc z.1 ×ˢ halfDisc z.2) *
        ∑ j, ∑ k, ∫⁻ ζ, wgtK n j k ζ z * ‖H j k ζ‖ₑ ∂σ := by
  choose C hC using fun j k : Fin 2 ↦ polyAvg_kerK n j k
  refine ⟨∑ j, ∑ k, C j k, fun Θ σ H h z hz ↦ ?_⟩
  have := h.sigmaFinite
  set D := halfDisc z.1 ×ˢ halfDisc z.2 with hD
  have hm : ∀ j k, Measurable fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ ‖kerK n j k q.2 q.1‖ₑ * ‖H j k q.2‖ₑ :=
    fun j k ↦ (represents_kerK n j k).measurable.eNorm.mul
      ((h.measurable j k).comp measurable_snd).eNorm
  have hm' : ∀ j k, Measurable fun w ↦ ∫⁻ ζ, ‖kerK n j k ζ w‖ₑ * ‖H j k ζ‖ₑ ∂σ := fun j k ↦
    (hm j k).lintegral_prod_right'
  have hterm : ∀ j k, ∫⁻ w in D, ∫⁻ ζ, ‖kerK n j k ζ w‖ₑ * ‖H j k ζ‖ₑ ∂σ ≤
      C j k * volume D * ∫⁻ ζ, wgtK n j k ζ z * ‖H j k ζ‖ₑ ∂σ := by
    intro j k
    rw [lintegral_lintegral_swap (hm j k).aemeasurable,
      ← lintegral_const_mul _ ((measurable_wgtK n j k z).fun_mul (h.measurable j k).eNorm)]
    refine lintegral_mono_ae ?_
    filter_upwards [h.ae_mem] with ζ hζ
    rw [lintegral_mul_const' _ _ eNorm_ne_top]
    refine (mul_le_mul' (hC j k ζ hζ z hz) le_rfl).trans_eq ?_
    rw [← hD]; ring
  calc ∫⁻ w in D, ‖vsol n σ H w‖ₑ
      ≤ ∫⁻ w in D, ∑ j, ∑ k, ∫⁻ ζ, ‖kerK n j k ζ w‖ₑ * ‖H j k ζ‖ₑ ∂σ := by
        refine lintegral_mono fun w ↦ (eNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ (eNorm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (eNorm_integral_le_lintegral_eNorm _).trans_eq
              (lintegral_congr fun ζ ↦ eNorm_mul _ _)))
    _ = ∑ j, ∑ k, ∫⁻ w in D, ∫⁻ ζ, ‖kerK n j k ζ w‖ₑ * ‖H j k ζ‖ₑ ∂σ := by
        rw [lintegral_finsetSum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ hm' j k]
        exact Finset.sum_congr rfl fun j _ ↦ lintegral_finsetSum _ fun k _ ↦ hm' j k
    _ ≤ ∑ j, ∑ k, ((∑ j, ∑ k, C j k : ℝ≥0) : ℝ≥0∞) * volume D *
          ∫⁻ ζ, wgtK n j k ζ z * ‖H j k ζ‖ₑ ∂σ := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ (hterm j k).trans ?_
        gcongr
        exact (Finset.single_le_sum (f := fun k ↦ C j k) (fun _ _ ↦ zero_le)
          (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun j ↦ ∑ k, C j k)
            (fun _ _ ↦ zero_le) (Finset.mem_univ j))
    _ = _ := by simp only [Finset.mul_sum]

/-- Under the weighted mass condition the four integrals are finite at every point. -/
theorem lintegral_wgtK_lt_top (hm : HasMassN n σ H) (h : IsDensity Θ σ H) {z : ℂ × ℂ}
    (hz : z ∈ bidisc) (j k : Fin 2) : ∫⁻ ζ, wgtK n j k ζ z * ‖H j k ζ‖ₑ ∂σ < ⊤ := by
  have h1 : 0 < 1 - ‖z.1‖ := by linarith [mem_disc.1 hz.1]
  have h2 : 0 < 1 - ‖z.2‖ := by linarith [mem_disc.1 hz.2]
  have key : ∀ a b a' b' : ℕ, ∃ C : ℝ≥0, ∀ ζ ∈ bidisc, wgt a b a' b' ζ z ≤
      C * ENNReal.ofReal (rho ζ.1 ^ a * rho ζ.2 ^ a') := by
    intro a b a' b'
    refine ⟨(((1 - ‖z.1‖) ^ b)⁻¹ * ((1 - ‖z.2‖) ^ b')⁻¹).toNNReal, fun ζ hζ ↦ ?_⟩
    have r1 := rho_pos hζ.1
    have r2 := rho_pos hζ.2
    have d1 := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ.1 hz.1)
    have d2 := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hζ.2 hz.2)
    have e1 := one_sub_norm_le_norm_one_sub (z := z.1) hζ.1
    have e2 := one_sub_norm_le_norm_one_sub (z := z.2) hζ.2
    rw [wgt, ← ENNReal.ofReal_mul (by positivity)]
    change _ ≤ ENNReal.ofReal _ * _
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc rho ζ.1 ^ a / ‖1 - conj ζ.1 * z.1‖ ^ b * (rho ζ.2 ^ a' / ‖1 - conj ζ.2 * z.2‖ ^ b')
        ≤ rho ζ.1 ^ a / (1 - ‖z.1‖) ^ b * (rho ζ.2 ^ a' / (1 - ‖z.2‖) ^ b') := by gcongr
      _ = _ := by ring
  have fin : ∀ (a b a' b' : ℕ), a = n + wexp 0 j k → a' = n + wexp 1 j k →
      ∫⁻ ζ, wgt a b a' b' ζ z * ‖H j k ζ‖ₑ ∂σ < ⊤ := by
    intro a b a' b' ea ea'
    obtain ⟨C, hC⟩ := key a b a' b'
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ζ ↦ C *
      (ENNReal.ofReal (rho ζ.1 ^ (n + wexp 0 j k) * rho ζ.2 ^ (n + wexp 1 j k)) *
        ‖H j k ζ‖ₑ)) ?_) ?_
    · filter_upwards [h.ae_mem] with ζ hζ
      rw [← mul_assoc, ← ea, ← ea']
      exact mul_le_mul' (hC ζ hζ) le_rfl
    · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hm j k)
  unfold wgtK
  fin_cases j <;> fin_cases k <;> exact fin _ _ _ _ (by simp [wexp]) (by simp [wexp])

theorem locallyIntegrableOn_vsol (h : IsDensity Θ σ H) (hm : HasMassN n σ H) :
    LocallyIntegrableOn (vsol n σ H) bidisc := by
  obtain ⟨C, hC⟩ := lintegral_vsol_le n
  intro x hx
  have hD : halfDisc x.1 ×ˢ halfDisc x.2 ∈ nhds x := by
    refine prod_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self ?_))
      (isOpen_ball.mem_nhds (mem_ball_self ?_))
    · exact halfDisc_radius_pos hx.1
    · exact halfDisc_radius_pos hx.2
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hD, (measurable_vsol h).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (hC Θ σ H h x hx) (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    ENNReal.coe_lt_top ?_) (ENNReal.sum_lt_top.2 fun j _ ↦ ENNReal.sum_lt_top.2 fun k _ ↦
      lintegral_wgtK_lt_top hm h hx j k))
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_halfDisc hx.1, volume_halfDisc hx.2]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end Tesi.Growth.Sym
