/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Calculus
public import TauCeti.Analysis.Complex.Basic
public import ZeroSetsBidisk.KernelDefs

/-!
# Pseudohyperbolic discs

Elementary geometry of the discs `D_z(ε) = pdisc ε z`: symmetry, comparability of `1 - |ζ|²` and of
`|1 - ζ̄w|` on them, area `≃ (1 - |z|²)²`, inclusions between discs, and measurability.

All constants depend only on the radius `ε < 1`.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

/-! ## The weight and the denominator -/

theorem mem_disc {z : ℂ} : z ∈ disc ↔ ‖z‖ < 1 := by simp [disc]

theorem measurableSet_disc : MeasurableSet disc := isOpen_disc.measurableSet

theorem coe_bidisc : (bidisc : Set (ℂ × ℂ)) = disc ×ˢ disc := rfl

@[fun_prop]
theorem continuous_rho : Continuous rho := by unfold rho; fun_prop

theorem rho_pos {z : ℂ} (hz : z ∈ disc) : 0 < rho z := by
  rw [mem_disc] at hz
  unfold rho
  nlinarith [norm_nonneg z]

theorem rho_le_one (z : ℂ) : rho z ≤ 1 := by unfold rho; nlinarith [norm_nonneg z]

/-- `1 - |ζ|² ≤ 2 |1 - ζ̄z|`. -/
theorem rho_le_two_mul {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    rho ζ ≤ 2 * ‖1 - conj ζ * z‖ := by
  rw [mem_disc] at hζ hz
  have h : 1 - ‖ζ‖ * ‖z‖ ≤ ‖1 - conj ζ * z‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (conj ζ * z)
  unfold rho
  nlinarith [norm_nonneg ζ, norm_nonneg z]

theorem norm_one_sub_pos {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) : 0 < ‖1 - conj ζ * z‖ := by
  linarith [rho_pos hζ, rho_le_two_mul hζ hz]

theorem one_sub_conj_mul_ne_zero {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    1 - conj ζ * z ≠ 0 := norm_pos_iff.1 (norm_one_sub_pos hζ hz)

/-- `|1 - ζ̄z|² - |ζ - z|² = (1 - |ζ|²)(1 - |z|²)`. -/
theorem sq_norm_sub_sq_norm (ζ z : ℂ) :
    ‖1 - conj ζ * z‖ ^ 2 - ‖ζ - z‖ ^ 2 = rho ζ * rho z := by
  unfold rho
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

/-- `1 - |φ|² = ρ(ζ) ρ(z) / |1 - ζ̄z|²`. -/
theorem one_sub_sq_div {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    1 - (‖ζ - z‖ / ‖1 - conj ζ * z‖) ^ 2 = rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2 := by
  have h := norm_one_sub_pos hζ hz
  rw [← sq_norm_sub_sq_norm, div_pow, sub_div, div_self (by positivity)]

theorem norm_sub_lt_norm_one_sub {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ‖ζ - z‖ < ‖1 - conj ζ * z‖ := by
  have := sq_norm_sub_sq_norm ζ z
  have := mul_pos (rho_pos hζ) (rho_pos hz)
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-! ## First properties of the discs -/

theorem mem_pdisc {ε : ℝ} {ζ z : ℂ} (hz : z ∈ disc) :
    ζ ∈ pdisc ε z ↔ ζ ∈ disc ∧ ‖ζ - z‖ < ε * ‖1 - conj ζ * z‖ := by
  refine and_congr_right fun hζ ↦ ?_
  rw [div_lt_iff₀ (norm_one_sub_pos hζ hz)]

theorem pdisc_subset_disc (ε : ℝ) (z : ℂ) : pdisc ε z ⊆ disc := fun _ h ↦ h.1

theorem pdisc_mono {δ ε : ℝ} (h : δ ≤ ε) (z : ℂ) : pdisc δ z ⊆ pdisc ε z :=
  fun _ hζ ↦ ⟨hζ.1, hζ.2.trans_le h⟩

/-- Symmetry: `ζ ∈ D_z ↔ z ∈ D_ζ`. -/
theorem mem_pdisc_comm {ε : ℝ} {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ζ ∈ pdisc ε z ↔ z ∈ pdisc ε ζ := by
  rw [mem_pdisc hz, mem_pdisc hζ, norm_sub_rev, Complex.norm_one_sub_conj_mul_comm]
  simp [hζ, hz]

/-- The set `{(ζ, z) : z ∈ D, ζ ∈ D_z(ε)}`. -/
def pdiscRel (ε : ℝ) : Set (ℂ × ℂ) := {x | x.2 ∈ disc ∧ x.1 ∈ pdisc ε x.2}

theorem mem_pdiscRel {ε : ℝ} {x : ℂ × ℂ} : x ∈ pdiscRel ε ↔ x.2 ∈ disc ∧ x.1 ∈ pdisc ε x.2 :=
  Iff.rfl

theorem measurableSet_pdiscRel (ε : ℝ) : MeasurableSet (pdiscRel ε) := by
  have h : pdiscRel ε = (Prod.snd ⁻¹' disc ∩ Prod.fst ⁻¹' disc) ∩
      {x : ℂ × ℂ | ‖x.1 - x.2‖ / ‖1 - conj x.1 * x.2‖ < ε} := by
    ext x; simp [pdiscRel, pdisc, and_assoc]
  rw [h]
  refine ((measurable_snd measurableSet_disc).inter (measurable_fst measurableSet_disc)).inter
    (measurableSet_lt ?_ measurable_const)
  have h1 : Measurable fun x : ℂ × ℂ ↦ ‖x.1 - x.2‖ :=
    (continuous_fst.sub continuous_snd).norm.measurable
  have h2 : Measurable fun x : ℂ × ℂ ↦ ‖1 - conj x.1 * x.2‖ :=
    (continuous_const.sub ((Complex.continuous_conj.comp continuous_fst).mul
      continuous_snd)).norm.measurable
  exact h1.div h2

theorem isOpen_pdisc {ε : ℝ} {z : ℂ} (hz : z ∈ disc) : IsOpen (pdisc ε z) := by
  have h : pdisc ε z = disc ∩ {ζ | ‖ζ - z‖ < ε * ‖1 - conj ζ * z‖} := by
    ext ζ; exact mem_pdisc hz
  rw [h]
  refine isOpen_disc.inter (isOpen_lt (by fun_prop) ?_)
  exact continuous_const.mul
    (continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm

theorem measurableSet_pdisc (ε : ℝ) (z : ℂ) : MeasurableSet (pdisc ε z) := by
  have h2 : Measurable fun ζ : ℂ ↦ ‖1 - conj ζ * z‖ :=
    (continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm.measurable
  have h1 : Measurable fun ζ : ℂ ↦ ‖ζ - z‖ := (continuous_id.sub continuous_const).norm.measurable
  exact measurableSet_disc.inter (measurableSet_lt (h1.div h2) measurable_const)

/-! ## Comparabilities -/

/-- For `ζ ∈ D_z(ε)`: `|1 - ζ̄z| ≤ 2 (1 - ε²)⁻¹ ρ(ζ)`. -/
theorem norm_one_sub_le_rho {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ z : ℂ} (hz : z ∈ disc)
    (h : ζ ∈ pdisc ε z) : ‖1 - conj ζ * z‖ ≤ 2 / (1 - ε ^ 2) * rho ζ := by
  obtain ⟨hζ, h⟩ := (mem_pdisc hz).1 h
  have h1 := sq_norm_sub_sq_norm ζ z
  have h2 := norm_one_sub_pos hζ hz
  have h3 : rho z ≤ 2 * ‖1 - conj ζ * z‖ := by
    rw [Complex.norm_one_sub_conj_mul_comm]; exact rho_le_two_mul hz hζ
  have h4 : ‖ζ - z‖ ^ 2 ≤ ε ^ 2 * ‖1 - conj ζ * z‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h.le 2
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h5]
  have h6 := mul_le_mul_of_nonneg_left h3 (rho_pos hζ).le
  refine le_of_mul_le_mul_right ?_ h2
  nlinarith

/-- `ρ(ζ) ≤ 4 (1 - ε²)⁻¹ ρ(η)` for `η ∈ D_ζ(ε)`; with `mem_pdisc_comm` also the reverse. -/
theorem rho_le_of_mem_pdisc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η : ℂ} (hζ : ζ ∈ disc)
    (h : η ∈ pdisc ε ζ) : rho ζ ≤ 4 / (1 - ε ^ 2) * rho η := by
  have h1 := norm_one_sub_le_rho hε0 hε1 hζ h
  have h2 := rho_le_two_mul hζ h.1
  rw [Complex.norm_one_sub_conj_mul_comm] at h2
  calc rho ζ ≤ 2 * (2 / (1 - ε ^ 2) * rho η) := by linarith
    _ = _ := by ring

theorem rho_le_of_mem_pdisc' {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η : ℂ} (hζ : ζ ∈ disc)
    (h : η ∈ pdisc ε ζ) : rho η ≤ 4 / (1 - ε ^ 2) * rho ζ :=
  rho_le_of_mem_pdisc hε0 hε1 h.1 ((mem_pdisc_comm h.1 hζ).1 h)

/-- `|η - ζ| ≤ 2 ε (1 - ε²)⁻¹ ρ(ζ)` for `η ∈ D_ζ(ε)`. -/
theorem norm_sub_le_of_mem_pdisc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η : ℂ} (hζ : ζ ∈ disc)
    (h : η ∈ pdisc ε ζ) : ‖η - ζ‖ ≤ 2 * ε / (1 - ε ^ 2) * rho ζ := by
  have h' := (mem_pdisc_comm h.1 hζ).1 h
  have h1 := norm_one_sub_le_rho hε0 hε1 h.1 h'
  have h2 := ((mem_pdisc h.1).1 h').2.le
  rw [norm_sub_rev]
  calc ‖ζ - η‖ ≤ ε * (2 / (1 - ε ^ 2) * rho ζ) := h2.trans (by gcongr)
    _ = _ := by ring

/-- `|1 - η̄w| ≤ (1 + 4 ε (1 - ε²)⁻¹) |1 - ζ̄w|` for `η ∈ D_ζ(ε)`, `w ∈ D`. -/
theorem norm_one_sub_le_of_mem_pdisc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η w : ℂ}
    (hζ : ζ ∈ disc) (hw : w ∈ disc) (h : η ∈ pdisc ε ζ) :
    ‖1 - conj η * w‖ ≤ (1 + 4 * ε / (1 - ε ^ 2)) * ‖1 - conj ζ * w‖ := by
  have h1 := norm_sub_le_of_mem_pdisc hε0 hε1 hζ h
  have h2 := rho_le_two_mul hζ hw
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  have h3 : ‖1 - conj η * w‖ ≤ ‖1 - conj ζ * w‖ + ‖η - ζ‖ := by
    have e : 1 - conj η * w = (1 - conj ζ * w) - conj (η - ζ) * w := by rw [map_sub]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg (η - ζ), mem_disc.1 hw]
  have h4 : 2 * ε / (1 - ε ^ 2) * rho ζ ≤ 2 * ε / (1 - ε ^ 2) * (2 * ‖1 - conj ζ * w‖) := by
    gcongr
  calc _ ≤ ‖1 - conj ζ * w‖ + 2 * ε / (1 - ε ^ 2) * (2 * ‖1 - conj ζ * w‖) := by linarith
    _ = _ := by ring

theorem norm_one_sub_le_of_mem_pdisc' {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η w : ℂ}
    (hζ : ζ ∈ disc) (hw : w ∈ disc) (h : η ∈ pdisc ε ζ) :
    ‖1 - conj ζ * w‖ ≤ (1 + 4 * ε / (1 - ε ^ 2)) * ‖1 - conj η * w‖ :=
  norm_one_sub_le_of_mem_pdisc hε0 hε1 h.1 hw ((mem_pdisc_comm h.1 hζ).1 h)

/-- Outside `D_z(ε)` the quotient `|1 - ζ̄z| / |ζ - z|` is at most `ε⁻¹`. -/
theorem div_le_inv_of_notMem_pdisc {ε : ℝ} (hε : 0 < ε) {ζ z : ℂ} (hζ : ζ ∈ disc)
    (h : ζ ∉ pdisc ε z) : ‖1 - conj ζ * z‖ / ‖ζ - z‖ ≤ ε⁻¹ := by
  have h : ε ≤ ‖ζ - z‖ / ‖1 - conj ζ * z‖ := not_lt.1 fun h' ↦ h ⟨hζ, h'⟩
  rw [← inv_div]
  exact inv_anti₀ hε h

/-! ## Inclusions between discs -/

/-- For small `δ` two steps of size `δ` stay within `D_ζ(ε)`. -/
theorem exists_pdisc_subset {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ δ < 1 ∧ ∀ ζ ∈ disc, ∀ z ∈ pdisc δ ζ, pdisc δ z ⊆ pdisc ε ζ := by
  -- for `δ ≤ 1/2`: `|1 - w̄z| ≤ 16 |1 - w̄ζ|`, `|1 - z̄ζ| ≤ 4 |1 - w̄ζ|`
  refine ⟨min (1 / 2) (ε / 20), by positivity, (min_le_right _ _).trans (by linarith),
    (min_le_left _ _).trans_lt (by norm_num), fun ζ hζ z hz w hw ↦ ?_⟩
  set δ := min (1 / 2) (ε / 20)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / 20 := min_le_right _ _
  have hδ3 : δ < 1 := by linarith
  have hA : 1 + 4 * δ / (1 - δ ^ 2) ≤ 4 := by
    have h5 : 0 < 1 - δ ^ 2 := by nlinarith
    have : 4 * δ / (1 - δ ^ 2) ≤ 3 := by rw [div_le_iff₀ h5]; nlinarith
    linarith
  have hzD := hz.1
  have hwD := hw.1
  rw [mem_pdisc hζ]
  refine ⟨hwD, ?_⟩
  have k1 : ‖1 - conj z * ζ‖ ≤ 4 * ‖1 - conj w * ζ‖ :=
    (norm_one_sub_le_of_mem_pdisc' hδ0.le hδ3 hzD hζ hw).trans (by gcongr)
  have k2 : ‖1 - conj w * z‖ ≤ 4 * ‖1 - conj w * ζ‖ := by
    rw [Complex.norm_one_sub_conj_mul_comm z w, Complex.norm_one_sub_conj_mul_comm ζ w]
    exact (norm_one_sub_le_of_mem_pdisc hδ0.le hδ3 hζ hwD hz).trans (by gcongr)
  have k3 := ((mem_pdisc hzD).1 hw).2
  have k4 := ((mem_pdisc hζ).1 hz).2
  have hN := norm_one_sub_pos hwD hζ
  have k5 : ‖w - ζ‖ ≤ ‖w - z‖ + ‖z - ζ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  nlinarith

/-! ## Areas -/

theorem pdisc_subset_closedBall {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ disc) :
    pdisc ε z ⊆ closedBall z (2 * ε / (1 - ε ^ 2) * rho z) := fun ζ hζ ↦ by
  rw [mem_closedBall_iff_norm]
  exact norm_sub_le_of_mem_pdisc hε0 hε1 hz hζ

theorem ball_subset_pdisc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ disc) :
    ball z (ε / 2 * rho z) ⊆ pdisc ε z := fun ζ hζ ↦ by
  rw [mem_ball_iff_norm] at hζ
  have hρ := rho_pos hz
  have hz' := mem_disc.1 hz
  have h1 : ‖ζ‖ ≤ ‖z‖ + ‖ζ - z‖ := by
    simpa using norm_add_le z (ζ - z)
  have h2 : rho z = (1 - ‖z‖) * (1 + ‖z‖) := by unfold rho; ring
  have h3 : ‖ζ - z‖ < rho z / 2 := by nlinarith
  have hζD : ζ ∈ disc := by
    rw [mem_disc]; nlinarith [norm_nonneg z]
  rw [mem_pdisc hz]
  refine ⟨hζD, ?_⟩
  have h4 : rho z - ‖ζ - z‖ ≤ ‖1 - conj ζ * z‖ := by
    have e : 1 - conj ζ * z = (rho z : ℂ) - conj (ζ - z) * z := by
      have : (rho z : ℂ) = 1 - conj z * z := by
        rw [Complex.conj_mul']; simp [rho]
      rw [this, map_sub]; ring
    have := norm_sub_norm_le (rho z : ℂ) (conj (ζ - z) * z)
    rw [← e, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hρ.le] at this
    nlinarith [norm_nonneg (ζ - z)]
  nlinarith

/-- `|D_z(ε)| ≤ C ρ(z)²`. -/
theorem volume_pdisc_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ disc, volume (pdisc ε z) ≤ ENNReal.ofReal (C * rho z ^ 2) := by
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  refine ⟨(2 * ε / (1 - ε ^ 2)) ^ 2 * Real.pi + 1, by positivity, fun z hz ↦ ?_⟩
  have hρ := rho_pos hz
  refine (measure_mono (pdisc_subset_closedBall hε0 hε1 hz)).trans ?_
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity),
    ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (rho z)]

/-- `c ρ(z)² ≤ |D_z(ε)|`. -/
theorem volume_pdisc_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ disc, ENNReal.ofReal (c * rho z ^ 2) ≤ volume (pdisc ε z) := by
  refine ⟨(ε / 2) ^ 2 * Real.pi, by positivity, fun z hz ↦ ?_⟩
  have hρ := rho_pos hz
  refine le_trans ?_ (measure_mono (ball_subset_pdisc hε0 hε1 hz))
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity),
    ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem volume_pdisc_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ disc) :
    0 < volume (pdisc ε z) := by
  obtain ⟨c, hc, h⟩ := volume_pdisc_ge hε0 hε1
  have := rho_pos hz
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) (h z hz)

theorem volume_pdisc_lt_top (ε : ℝ) (z : ℂ) : volume (pdisc ε z) < ∞ :=
  (measure_mono (pdisc_subset_disc ε z)).trans_lt measure_ball_lt_top

/-- Discs of radius `< 1` are relatively compact in the disc. -/
theorem pdisc_subset_isCompact {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ disc) :
    ∃ K ⊆ disc, IsCompact K ∧ pdisc ε z ⊆ K := by
  have h5 : 0 < 1 - ε ^ 2 := by nlinarith
  set c := (1 - ε ^ 2) / 4 * rho z with hc
  have hc0 : 0 < c := by have := rho_pos hz; positivity
  refine ⟨{ζ | c ≤ rho ζ}, fun ζ hζ ↦ ?_, ?_, fun ζ hζ ↦ ?_⟩
  · have : 0 < rho ζ := hc0.trans_le hζ
    rw [mem_disc]
    unfold rho at this
    nlinarith [norm_nonneg ζ]
  · refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_le continuous_const continuous_rho) fun ζ hζ ↦ ?_
    have : 0 < rho ζ := hc0.trans_le hζ
    rw [mem_closedBall_zero_iff]
    unfold rho at this
    nlinarith [norm_nonneg ζ]
  · have := rho_le_of_mem_pdisc hε0 hε1 hz hζ
    change c ≤ rho ζ
    calc c ≤ (1 - ε ^ 2) / 4 * (4 / (1 - ε ^ 2) * rho ζ) := by rw [hc]; gcongr
      _ = _ := by field_simp

/-! ## Measurability in the centre -/

/-- `z ↦ μ(D_z(ε))` is measurable on the disc. -/
theorem measurable_measure_pdisc (μ : Measure ℂ) [SFinite μ] (ε : ℝ) :
    Measurable fun z ↦ disc.indicator (fun z ↦ μ (pdisc ε z)) z := by
  have h := measurable_measure_prodMk_right (μ := μ) (measurableSet_pdiscRel ε)
  convert h using 2 with z
  by_cases hz : z ∈ disc
  · rw [indicator_of_mem hz]; congr 1; ext ζ; simp [mem_pdiscRel, hz]
  · rw [indicator_of_notMem hz, eq_comm, ← nonpos_iff_eq_zero]
    refine (measure_mono fun ζ hζ ↦ ?_).trans_eq measure_empty
    exact hz hζ.1

/-- A kernel of finite measures is s-finite: split according to the integer part of the mass. -/
theorem isSFiniteKernel_of_lt_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (h : ∀ a, κ a univ < ∞) : IsSFiniteKernel κ := by
  classical
  have hs : ∀ k : ℕ, MeasurableSet {a | ⌊(κ a univ).toReal⌋₊ = k} := fun k ↦
    (Nat.measurable_floor.comp (κ.measurable_coe MeasurableSet.univ).ennreal_toReal)
      (measurableSet_singleton k)
  have hfin : ∀ k : ℕ, IsFiniteKernel (Kernel.piecewise (hs k) κ 0) := fun k ↦ by
    refine ⟨⟨ENNReal.ofReal (k + 1), ENNReal.ofReal_lt_top, fun a ↦ ?_⟩⟩
    rw [Kernel.piecewise_apply]
    split_ifs with ha
    · rw [← ENNReal.ofReal_toReal (h a).ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (Nat.lt_floor_add_one (κ a univ).toReal).le
      rwa [show ⌊(κ a univ).toReal⌋₊ = k from ha] at this
    · simp
  have hsum : κ = Kernel.sum fun k : ℕ ↦ Kernel.piecewise (hs k) κ 0 := by
    ext a s hs'
    rw [Kernel.sum_apply' _ _ hs', tsum_eq_single ⌊(κ a univ).toReal⌋₊]
    · simp [Kernel.piecewise_apply]
    · intro k hk
      simp [Kernel.piecewise_apply, Ne.symm hk]
  exact ⟨⟨_, hfin, hsum⟩⟩

/-- Slice kernels are s-finite. -/
theorem IsSliceKernel.isSFiniteKernel {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) :
    IsSFiniteKernel κ := by
  let K : ℕ → Set ℂ := fun n ↦ closedBall 0 (1 - 1 / ((n : ℝ) + 1))
  have hK : ∀ n, K n ⊆ disc := fun n ↦ closedBall_subset_ball (by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith)
  have hU : ⋃ n, K n = disc := by
    refine (iUnion_subset hK).antisymm fun z hz ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_disc.1 hz))
    exact mem_iUnion.2 ⟨n, by rw [mem_closedBall_zero_iff]; linarith⟩
  have hA : ∀ n, MeasurableSet (disjointed K n) :=
    MeasurableSet.disjointed fun n ↦ isClosed_closedBall.measurableSet
  have hf : ∀ n, IsSFiniteKernel (κ.restrict (hA n)) := fun n ↦
    isSFiniteKernel_of_lt_top _ fun a ↦ by
      rw [Kernel.restrict_apply, Measure.restrict_apply_univ]
      exact (measure_mono (disjointed_subset K n)).trans_lt
        (hκ.lt_top a _ (hK n) (isCompact_closedBall _ _))
  have hsum : κ = Kernel.sum fun n ↦ κ.restrict (hA n) := by
    ext a s hs
    rw [Kernel.sum_apply' _ _ hs]
    simp_rw [Kernel.restrict_apply, Measure.restrict_apply hs]
    rw [← measure_iUnion (fun i j hij ↦ ((disjoint_disjointed K) hij).mono
      inter_subset_right inter_subset_right) fun n ↦ hs.inter (hA n), ← inter_iUnion,
      iUnion_disjointed, hU, measure_inter_conull (hκ.measure_compl a)]
  rw [hsum]
  infer_instance

/-- `z ↦ κ z₂ (D_{z₁}(ε))` is measurable on the bidisc. -/
theorem measurable_kernel_pdisc (κ : Kernel ℂ ℂ) [IsSFiniteKernel κ] (ε : ℝ) :
    Measurable fun z : ℂ × ℂ ↦ (disc ×ˢ disc).indicator (fun z ↦ κ z.2 (pdisc ε z.1)) z := by
  have hs : MeasurableSet {x : (ℂ × ℂ) × ℂ | (x.2, x.1.1) ∈ pdiscRel ε} :=
    (by fun_prop : Measurable fun x : (ℂ × ℂ) × ℂ ↦ (x.2, x.1.1)) (measurableSet_pdiscRel ε)
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.snd measurable_snd) hs
  have h' := h.indicator (measurable_snd measurableSet_disc)
  convert h' using 1
  ext z
  by_cases h1 : z.1 ∈ disc <;> by_cases h2 : z.2 ∈ disc
  · simp [indicator, h1, h2, Kernel.comap_apply, mem_pdiscRel]
  · simp [indicator, h2]
  · simp [indicator, h1, h2, mem_pdiscRel]
  · simp [indicator, h2]

end ZB
