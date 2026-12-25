/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BrunaOrtegaCerda.Disc.Theorem42
import BrunaOrtegaCerda.Basic
import BrunaOrtegaCerda.Theorem31
import OrtegaCerdaMultipliers.Foundations.Polar

/-!
# Theorem 4.4: Toeplitz operators, Berezin symbols and Carleson measures (M14, §4.3, p. 585)

See `blueprint/M14_Theorem44.md`, §§6–11.  For `ν` a positive measure on `𝔻`, finite on compact
subsets of `𝔻` (the paper assumes `ν` finite; each condition below forces `ν(𝔻) < ∞`), with
`ν_λ(z) = (1 − |z|)^{−2} ν(D(z, λ(1 − |z|)))` (`bergmanRatio`) and
`μ_ν = (1 − |z|²)^{−2} ν` (`weightedMeasure`):

* (a)∃λ ⟺ (a)∀λ ⟺ (b) for `1 ≤ p < ∞` (Theorem 3.1 for `Ω = 𝔻`, `μ = μ_ν`, and
  `μ_ν(D(z, λ(1 − |z|))) ≍_λ ν_λ(z)`);
* (e) ⇒ (a) for every `p ≥ 1` (`ν_λ ≤ 81 ν̃` pointwise) and (a) ⇒ (e) for `1 < p < ∞`
  (`ν̃ ≤ 4 u₂[μ_ν]` and M13's `lintegral_u2_le`, i.e. Lemma 4.1);
* (a) ⇒ (c) for `1 ≤ p < ∞` (sub-mean value property of `|f|`, Tonelli, Hölder);
* (a) ⇏ (e) for `p = 1`: an explicit finite measure (`berezinCounterexample`).

(c) ⇒ (a) ([Lue1]) and (d) ([Lue2], [Zhu]) are not formalized; (d) is false as printed
(`ν = dA`: `T_ν = π · Id` on `L²_a`), see `fixed/SOURCE_DIFFERENCES.md`, E-02.

The implementation needs `BrOC.theorem3_1` (M09, `BrunaOrtegaCerda/Theorem31.lean`), which is
cited by its pinned statement in the blueprint and is not imported by the scaffold.

## Implementation notes

* `measure_disc_lt_top_of_bergmanRatio`: Hölder is replaced by the pointwise bound `x ≤ 1 + x^p`
  (`1 ≤ p`), so `∫ ν_λ ≤ |𝔻| + ∫ ν_λ^p`.
* `theorem4_4_e_one_counterexample` uses `Disc.theorem4_4_ab` / `Disc.theorem4_4_ac` directly
  (it precedes `theorem4_4` in the file).
* In current Mathlib `eLpNorm` is `0` for non a.e.-strongly-measurable functions; (c) uses
  `eLpNorm_exponent_top` / `eLpNorm_eq_lintegral_rpow_eNorm_toReal` with continuity of `f`.
-/

open MeasureTheory Metric Set Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace BrOC

namespace Disc

/-! ## §1 The two measures -/

theorem inv_sq_le_div_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ c * a) :
    (a ^ 2)⁻¹ ≤ (c / b) ^ 2 := by
  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos ha 2) (pow_pos hb 2), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ hb.le h 2

theorem one_sub_norm_bounds {lam : ℝ} {z w : ℂ} (hw : w ∈ ball z (lam * (1 - ‖z‖))) :
    (1 - lam) * (1 - ‖z‖) < 1 - ‖w‖ ∧ 1 - ‖w‖ < (1 + lam) * (1 - ‖z‖) := by
  have h := mem_ball_iff_norm.1 hw
  have h1 := norm_sub_norm_le w z
  have h2 := norm_sub_norm_le z w
  rw [norm_sub_rev] at h2
  constructor <;> nlinarith

/-- `ν_λ(z) = (1 − |z|)^{−2} ν(D(z, λ(1 − |z|)))`, the function of Theorem 4.4 (a). -/
def bergmanRatio (ν : Measure ℂ) (lam : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)

/-- `μ_ν = (1 − |z|²)^{−2} ν` on `𝔻`, so that `(1 − |z|²)² Δu = ν` reads `Δu = μ_ν`. -/
def weightedMeasure (ν : Measure ℂ) : Measure ℂ :=
  (ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹

theorem weightedMeasure_apply {ν : Measure ℂ} {S : Set ℂ} (hS : MeasurableSet S) (hSd : S ⊆ disc) :
    weightedMeasure ν S = ∫⁻ w in S, (ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ 2))⁻¹ ∂ν := by
  rw [weightedMeasure, withDensity_apply _ hS, Measure.restrict_restrict hS,
    inter_eq_left.2 hSd]

/-- `ν_λ` is a.e.-measurable on `𝔻` (it equals `μ*_λ/(1 − |z|)²` there). -/
theorem aemeasurable_bergmanRatio {lam : ℝ} (hlam : 0 < lam) (ν : Measure ℂ) :
    AEMeasurable (bergmanRatio ν lam) (volume.restrict disc) := by
  have hm : Measurable fun z : ℂ ↦
      localMaximal disc lam ν z / ENNReal.ofReal ((1 - ‖z‖) ^ 2) :=
    (measurable_localMaximal disc lam ν).div (by fun_prop : Measurable fun z : ℂ ↦
      (1 - ‖z‖) ^ 2).ennreal_ofReal
  refine hm.aemeasurable.congr ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz ↦ ?_)
  simp only [localMaximal_disc_eq hlam ν hz, bergmanRatio]

/-- (a) for one `λ` forces `ν` to be finite on compact subsets of `𝔻` (`ν_λ < ∞` a.e. and M13's
`measure_lt_top_of_ae_localMaximal_lt_top`, since `ν_λ(z) = μ*_λ(z)/(1 − |z|)²` for `μ = ν`). -/
theorem measure_lt_top_of_bergmanRatio {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 0 < p) {ν : Measure ℂ} (h : ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞ := by
  have hae : ∀ᵐ z ∂(volume.restrict disc), bergmanRatio ν lam z ^ p < ∞ :=
    ae_lt_top' ((aemeasurable_bergmanRatio hlam.1 ν).pow_const p) h.ne
  refine measure_lt_top_of_ae_localMaximal_lt_top hlam.1 ?_
  filter_upwards [hae, (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz ↦ hz)]
    with z hz hzd
  have hlt : bergmanRatio ν lam z < ∞ := by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos hp] at hz
    exact lt_irrefl _ hz
  have hδ : 0 < 1 - ‖z‖ := by linarith [OC.norm_lt_one_of_mem_disc hzd]
  rw [localMaximal_disc_eq hlam.1 ν hzd]
  have h2 : ν (ball z (lam * (1 - ‖z‖))) =
      bergmanRatio ν lam z * ENNReal.ofReal ((1 - ‖z‖) ^ 2) := by
    rw [bergmanRatio, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hδ 2)).ne'
      ENNReal.ofReal_ne_top]
  rw [h2]
  exact ENNReal.mul_lt_top hlt ENNReal.ofReal_lt_top

/-- `μ_ν` is finite on compact subsets of `𝔻` when `ν` is. -/
theorem weightedMeasure_lt_top {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ disc → weightedMeasure ν K < ∞ := by
  intro K hK hKd
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hr : ‖x0‖ < 1 := OC.norm_lt_one_of_mem_disc (hKd hx0)
  have hc : 0 < 1 - ‖x0‖ ^ 2 := by nlinarith [norm_nonneg x0]
  rw [weightedMeasure_apply hK.measurableSet hKd]
  calc ∫⁻ w in K, (ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ 2))⁻¹ ∂ν
      ≤ ∫⁻ w in K, (ENNReal.ofReal ((1 - ‖x0‖ ^ 2) ^ 2))⁻¹ ∂ν := by
        refine setLIntegral_mono' hK.measurableSet fun w hw ↦ ?_
        refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
        have h1 : ‖w‖ ≤ ‖x0‖ := isMaxOn_iff.1 hmax w hw
        have h2 : 1 - ‖x0‖ ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        exact pow_le_pow_left₀ hc.le h2 2
    _ = (ENNReal.ofReal ((1 - ‖x0‖ ^ 2) ^ 2))⁻¹ * ν K := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (by positivity))) (hν K hK hKd)

/-- `μ_ν(D(z, λ(1 − |z|))) ≤ (1 − λ)^{−2} ν_λ(z)`. -/
theorem weightedMeasure_ball_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) :
    weightedMeasure ν (ball z (lam * (1 - ‖z‖))) ≤
      ENNReal.ofReal ((1 - lam)⁻¹ ^ 2) * bergmanRatio ν lam z := by
  have hz' := OC.norm_lt_one_of_mem_disc hz
  have hδ : 0 < 1 - ‖z‖ := by linarith
  have h1l : 0 < 1 - lam := by linarith [hlam.2]
  rw [weightedMeasure_apply measurableSet_ball (ball_subset_disc hlam.2.le hz)]
  calc ∫⁻ w in ball z (lam * (1 - ‖z‖)), (ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ 2))⁻¹ ∂ν
      ≤ ∫⁻ _ in ball z (lam * (1 - ‖z‖)),
          ENNReal.ofReal ((1 - lam)⁻¹ ^ 2) * (ENNReal.ofReal ((1 - ‖z‖) ^ 2))⁻¹ ∂ν := by
        refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
        obtain ⟨hb1, -⟩ := one_sub_norm_bounds hw
        have hwd : ‖w‖ < 1 := OC.norm_lt_one_of_mem_disc
          (ball_subset_disc hlam.2.le hz hw)
        have hpos : 0 < (1 - lam) * (1 - ‖z‖) := mul_pos h1l hδ
        have hX : ((1 - lam) * (1 - ‖z‖)) ^ 2 ≤ (1 - ‖w‖ ^ 2) ^ 2 := by
          have : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
          exact pow_le_pow_left₀ hpos.le (by linarith) 2
        have hXpos : 0 < (1 - ‖w‖ ^ 2) ^ 2 := lt_of_lt_of_le (by positivity) hX
        rw [← ENNReal.ofReal_inv_of_pos hXpos, ← ENNReal.ofReal_inv_of_pos (pow_pos hδ 2),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((1 - ‖w‖ ^ 2) ^ 2)⁻¹ ≤ (((1 - lam) * (1 - ‖z‖)) ^ 2)⁻¹ :=
              inv_anti₀ (pow_pos hpos 2) hX
          _ = (1 - lam)⁻¹ ^ 2 * ((1 - ‖z‖) ^ 2)⁻¹ := by
              rw [mul_pow, mul_inv, inv_pow]
    _ = ENNReal.ofReal ((1 - lam)⁻¹ ^ 2) * (ENNReal.ofReal ((1 - ‖z‖) ^ 2))⁻¹ *
          ν (ball z (lam * (1 - ‖z‖))) := setLIntegral_const _ _
    _ = ENNReal.ofReal ((1 - lam)⁻¹ ^ 2) * bergmanRatio ν lam z := by
        rw [bergmanRatio, div_eq_mul_inv]; ring

/-- `(2(1 + λ))^{−2} ν_λ(z) ≤ μ_ν(D(z, λ(1 − |z|)))`. -/
theorem le_weightedMeasure_ball {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) :
    ENNReal.ofReal ((2 * (1 + lam))⁻¹ ^ 2) * bergmanRatio ν lam z ≤
      weightedMeasure ν (ball z (lam * (1 - ‖z‖))) := by
  have hz' := OC.norm_lt_one_of_mem_disc hz
  have hδ : 0 < 1 - ‖z‖ := by linarith
  have hl : 0 < 2 * (1 + lam) := by linarith [hlam.1]
  rw [weightedMeasure_apply measurableSet_ball (ball_subset_disc hlam.2.le hz)]
  calc ENNReal.ofReal ((2 * (1 + lam))⁻¹ ^ 2) * bergmanRatio ν lam z
      = ∫⁻ _ in ball z (lam * (1 - ‖z‖)),
          ENNReal.ofReal ((2 * (1 + lam))⁻¹ ^ 2) * (ENNReal.ofReal ((1 - ‖z‖) ^ 2))⁻¹ ∂ν := by
        rw [setLIntegral_const, bergmanRatio, div_eq_mul_inv]; ring
    _ ≤ ∫⁻ w in ball z (lam * (1 - ‖z‖)), (ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ 2))⁻¹ ∂ν := by
        refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
        obtain ⟨-, hb2⟩ := one_sub_norm_bounds hw
        have hwd : ‖w‖ < 1 := OC.norm_lt_one_of_mem_disc
          (ball_subset_disc hlam.2.le hz hw)
        have hX0 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        have hX : (1 - ‖w‖ ^ 2) ^ 2 ≤ (2 * (1 + lam) * (1 - ‖z‖)) ^ 2 := by
          have : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [norm_nonneg w]
          refine pow_le_pow_left₀ hX0.le ?_ 2
          nlinarith
        rw [← ENNReal.ofReal_inv_of_pos (pow_pos hX0 2), ← ENNReal.ofReal_inv_of_pos
          (pow_pos hδ 2), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (2 * (1 + lam))⁻¹ ^ 2 * ((1 - ‖z‖) ^ 2)⁻¹
            = ((2 * (1 + lam) * (1 - ‖z‖)) ^ 2)⁻¹ := by
              rw [mul_pow (2 * (1 + lam)), mul_inv ((2 * (1 + lam)) ^ 2), inv_pow]
          _ ≤ ((1 - ‖w‖ ^ 2) ^ 2)⁻¹ := inv_anti₀ (pow_pos hX0 2) hX

/-- `(μ_ν)*_λ ∈ L^p(𝔻)` iff `ν_λ ∈ L^p(𝔻)`, for each `λ ∈ (0, 1)`. -/
theorem lintegral_localMaximal_weightedMeasure_lt_top_iff {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {p : ℝ} (hp : 0 ≤ p) (ν : Measure ℂ) :
    ∫⁻ z in disc, localMaximal disc lam (weightedMeasure ν) z ^ p < ∞ ↔
      ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞ := by
  have hc1 : 0 < ENNReal.ofReal ((2 * (1 + lam))⁻¹ ^ 2) := by
    have : 0 < 2 * (1 + lam) := by linarith [hlam.1]
    exact ENNReal.ofReal_pos.2 (by positivity)
  have hc2 : ENNReal.ofReal ((1 - lam)⁻¹ ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hlow : ∀ z ∈ disc, ENNReal.ofReal ((2 * (1 + lam))⁻¹ ^ 2) ^ p * bergmanRatio ν lam z ^ p ≤
      localMaximal disc lam (weightedMeasure ν) z ^ p := by
    intro z hz
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp, localMaximal_disc_eq hlam.1 _ hz]
    exact ENNReal.rpow_le_rpow (le_weightedMeasure_ball hlam ν hz) hp
  have hup : ∀ z ∈ disc, localMaximal disc lam (weightedMeasure ν) z ^ p ≤
      ENNReal.ofReal ((1 - lam)⁻¹ ^ 2) ^ p * bergmanRatio ν lam z ^ p := by
    intro z hz
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp, localMaximal_disc_eq hlam.1 _ hz]
    exact ENNReal.rpow_le_rpow (weightedMeasure_ball_le hlam ν hz) hp
  constructor
  · intro h
    have h1 : ENNReal.ofReal ((2 * (1 + lam))⁻¹ ^ 2) ^ p * ∫⁻ z in disc, bergmanRatio ν lam z ^ p
        ≤ ∫⁻ z in disc, localMaximal disc lam (weightedMeasure ν) z ^ p := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)]
      exact setLIntegral_mono' measurableSet_ball hlow
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.mul_top (ENNReal.rpow_pos hc1 ENNReal.ofReal_ne_top).ne', top_le_iff] at h1
    exact h.ne h1
  · intro h
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp hc2) h)
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp hc2)]
    exact setLIntegral_mono' measurableSet_ball hup

/-! ## §2 (a) ⟺ (b) -/

/-- **Theorem 4.4, (a)∃λ ⟺ (a)∀λ ⟺ (b)**, `1 ≤ p < ∞` (Theorem 3.1 for the disc). -/
theorem theorem4_4_ab {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    List.TFAE
      [∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞,
       ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞,
       ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
         IsWeakLaplacian disc u (weightedMeasure ν)] := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have T := theorem3_1 (E := ℂ) (by rw [Complex.finrank_real_complex]) isC2Domain_disc
    (weightedMeasure_lt_top hν) hp
  have h31 := T.out 3 1
  have h15 := T.out 1 5
  tfae_have 1 → 3 := by
    rintro ⟨lam, hlam, h⟩
    exact h31.1 ⟨lam, hlam,
      (lintegral_localMaximal_weightedMeasure_lt_top_iff hlam hp0 ν).2 h⟩
  tfae_have 3 → 2 := fun h lam hlam ↦
    (lintegral_localMaximal_weightedMeasure_lt_top_iff hlam hp0 ν).1 (h15.1 h lam hlam)
  tfae_have 2 → 1 := fun h ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, h _ ⟨by norm_num, by norm_num⟩⟩
  tfae_finish

/-! ## §3 (a) ⟺ (e) -/

/-- `‖1 − z w̄‖ ≤ 3 (1 − |z|)` for `w ∈ D(z, 1 − |z|)`, `z ∈ 𝔻`. -/
theorem norm_one_sub_mul_conj_le {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖z - w‖ ≤ 1 - ‖z‖) :
    ‖1 - z * conj w‖ ≤ 3 * (1 - ‖z‖) := by
  have h : z * conj z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have heq : 1 - z * conj w = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + z * conj (z - w) := by
    rw [map_sub]; push_cast; rw [← h]; ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith [norm_nonneg z])]
  nlinarith [norm_nonneg z, norm_nonneg (z - w)]

/-- **(e) ⇒ (a), pointwise**: `ν_λ(z) ≤ 81 ν̃(z)` for `λ ≤ 1`. -/
theorem bergmanRatio_le_berezin {lam : ℝ} (hlam : lam ≤ 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) : bergmanRatio ν lam z ≤ 81 * berezin ν z := by
  have hz' := OC.norm_lt_one_of_mem_disc hz
  have hδ : 0 < 1 - ‖z‖ := by linarith
  rcases le_or_gt lam 0 with hl | -
  · have : ball z (lam * (1 - ‖z‖)) = ∅ :=
      ball_eq_empty.2 (mul_nonpos_of_nonpos_of_nonneg hl hδ.le)
    simp [bergmanRatio, this]
  have hB := ball_subset_disc hlam hz
  have hker : ∀ w ∈ ball z (lam * (1 - ‖z‖)), ENNReal.ofReal (1 / (81 * (1 - ‖z‖) ^ 2)) ≤
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2 / ‖1 - z * conj w‖ ^ 4) := by
    intro w hw
    refine ENNReal.ofReal_le_ofReal ?_
    have hw1 : ‖w‖ < 1 := OC.norm_lt_one_of_mem_disc (hB hw)
    have hzw : ‖z - w‖ ≤ 1 - ‖z‖ := by
      rw [norm_sub_rev]
      have := mem_ball_iff_norm.1 hw
      nlinarith
    have hN := norm_one_sub_mul_conj_le hz' hzw
    have hN0 : 0 < ‖1 - z * conj w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (z * conj w)
      rw [norm_one, norm_mul, Complex.norm_conj] at this
      nlinarith [norm_nonneg z, norm_nonneg w]
    have hX : (1 - ‖z‖) ^ 2 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ hδ.le ?_ 2
      nlinarith [norm_nonneg z]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : ‖1 - z * conj w‖ ^ 4 ≤ (3 * (1 - ‖z‖)) ^ 4 :=
      pow_le_pow_left₀ hN0.le hN 4
    nlinarith [pow_pos hδ 2, pow_pos hδ 4]
  have h1 : ∫⁻ w in ball z (lam * (1 - ‖z‖)), ENNReal.ofReal (1 / (81 * (1 - ‖z‖) ^ 2)) ∂ν ≤
      berezin ν z := by
    refine (setLIntegral_mono' measurableSet_ball hker).trans ?_
    exact lintegral_mono_set hB
  have hc : (81 : ℝ≥0∞) * ENNReal.ofReal (1 / (81 * (1 - ‖z‖) ^ 2)) =
      (ENNReal.ofReal ((1 - ‖z‖) ^ 2))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (pow_pos hδ 2),
      show (81 : ℝ≥0∞) = ENNReal.ofReal 81 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
  calc bergmanRatio ν lam z
      = 81 * (ENNReal.ofReal (1 / (81 * (1 - ‖z‖) ^ 2)) * ν (ball z (lam * (1 - ‖z‖)))) := by
        rw [bergmanRatio, div_eq_mul_inv, ← mul_assoc, hc, mul_comm]
    _ ≤ 81 * berezin ν z := by
        rw [← setLIntegral_const]
        gcongr

/-- **(e) ⇒ (a)** for every `p ≥ 0` (in particular `p = 1`, where (a) ⇏ (e)): integrate
`bergmanRatio_le_berezin`. -/
theorem theorem4_4_ea {p : ℝ} (hp : 0 ≤ p) {ν : Measure ℂ}
    (he : ∫⁻ z in disc, berezin ν z ^ p < ∞) :
    ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞ := by
  intro lam hlam
  have h81 : (81 : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp (by simp)
  calc ∫⁻ z in disc, bergmanRatio ν lam z ^ p ≤ ∫⁻ z in disc, 81 ^ p * berezin ν z ^ p := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp]
        exact ENNReal.rpow_le_rpow (bergmanRatio_le_berezin hlam.2.le ν hz) hp
    _ = 81 ^ p * ∫⁻ z in disc, berezin ν z ^ p := lintegral_const_mul' _ _ h81
    _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h81) he

/-- **(a) ⇒ (e), pointwise**: `ν̃(z) ≤ 4 ∫_𝔻 (1 − |ζ|²)²/|1 − ζ̄ z|² dμ_ν(ζ)` (the `u₂` of
Theorem 4.2 for `μ_ν`). -/
theorem berezin_le_u2 (ν : Measure ℂ) {z : ℂ} (hz : z ∈ disc) :
    berezin ν z ≤ 4 * ∫⁻ ζ in disc,
      ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂(weightedMeasure ν) := by
  have hz' := OC.norm_lt_one_of_mem_disc hz
  have hρ : Measurable fun w : ℂ ↦ (ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ 2))⁻¹ :=
    (by fun_prop : Measurable fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ 2).ennreal_ofReal.inv
  have hg : Measurable fun ζ : ℂ ↦
      ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) := by
    fun_prop
  have hint : ∫⁻ ζ in disc, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2)
        ∂(weightedMeasure ν) =
      ∫⁻ ζ in disc, (ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2))⁻¹ *
        ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂ν := by
    rw [weightedMeasure, restrict_withDensity measurableSet_ball,
      lintegral_withDensity_eq_lintegral_mul _ hρ hg, Measure.restrict_restrict measurableSet_ball,
      inter_self]
    rfl
  rw [hint, ← lintegral_const_mul' _ _ (by simp : (4 : ℝ≥0∞) ≠ ∞), berezin]
  refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
  have hw1 := OC.norm_lt_one_of_mem_disc hw
  have hN : ‖1 - z * conj w‖ = ‖1 - conj w * z‖ := by rw [mul_comm]
  have hN0 : 1 - ‖z‖ ≤ ‖1 - conj w * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj w * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg z, norm_nonneg w]
  have hNpos : 0 < ‖1 - conj w * z‖ := by linarith
  have hb : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have ha : 0 < (1 - ‖w‖ ^ 2) ^ 2 := pow_pos hb 2
  have hne : 1 - ‖w‖ ^ 2 ≠ 0 := hb.ne'
  have hNne : ‖1 - conj w * z‖ ≠ 0 := hNpos.ne'
  have hprod : (ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ 2))⁻¹ *
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ 2 / ‖1 - conj w * z‖ ^ 2) =
      ENNReal.ofReal ((‖1 - conj w * z‖ ^ 2)⁻¹) := by
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hN, hprod, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hX : (1 - ‖z‖ ^ 2) ^ 2 ≤ (2 * ‖1 - conj w * z‖) ^ 2 := by
    refine pow_le_pow_left₀ (by nlinarith [norm_nonneg z]) ?_ 2
    nlinarith [norm_nonneg z]
  rw [div_le_iff₀ (pow_pos hNpos 4)]
  have : 4 * (‖1 - conj w * z‖ ^ 2)⁻¹ * ‖1 - conj w * z‖ ^ 4 = 4 * ‖1 - conj w * z‖ ^ 2 := by
    field_simp
  rw [this]
  nlinarith

/-- **Theorem 4.4, (a) ⟺ (e)**, `1 < p < ∞`. -/
theorem theorem4_4_ae {p : ℝ} (hp : 1 < p) {ν : Measure ℂ} :
    (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) ↔
      ∫⁻ z in disc, berezin ν z ^ p < ∞ := by
  have hp0 : 0 ≤ p := by linarith
  refine ⟨fun ha ↦ ?_, fun he ↦ theorem4_4_ea hp0 he⟩
  have hlam : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := ha _ hlam
  have hν := measure_lt_top_of_bergmanRatio hlam (by linarith) h
  have hμ := weightedMeasure_lt_top hν
  have hmax := (lintegral_localMaximal_weightedMeasure_lt_top_iff hlam hp0 ν).2 h
  obtain ⟨C, -, hC⟩ := lintegral_u2_le hp (lam := 1 / 2) (by norm_num) (by norm_num)
  have h4 : (4 : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 (by simp)
  calc ∫⁻ z in disc, berezin ν z ^ p
      ≤ ∫⁻ z in disc, 4 ^ p * (∫⁻ ζ in disc,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂(weightedMeasure ν)) ^ p := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
        exact ENNReal.rpow_le_rpow (berezin_le_u2 ν hz) hp0
    _ = 4 ^ p * ∫⁻ z in disc, (∫⁻ ζ in disc,
          ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 2) ∂(weightedMeasure ν)) ^ p :=
        lintegral_const_mul' _ _ h4
    _ ≤ 4 ^ p * (ENNReal.ofReal C *
          ∫⁻ z in disc, localMaximal disc (1 / 2) (weightedMeasure ν) z ^ p) := by
        gcongr
        exact hC _ hμ
    _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h4)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmax)

/-! ## §4 (a) ⇒ (c) -/

/-- Circle step of the sub-mean value property of `|f|`. -/
theorem enorm_le_lintegral_circle {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) {w : ℂ}
    {R s : ℝ} (hs : 0 < s) (hsR : s < R) (hball : ball w R ⊆ disc) :
    ENNReal.ofReal (2 * Real.pi) * ‖f w‖ₑ ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f (circleMap w s θ)‖ₑ := by
  have hcl : closedBall w s ⊆ ball w R := closedBall_subset_ball hsR
  have hDC : DiffContOnCl ℂ f (ball w |s|) := by
    rw [abs_of_pos hs]
    exact ⟨hf.mono (ball_subset_closedBall.trans (hcl.trans hball)),
      hf.continuousOn.mono (by rw [closure_ball w hs.ne']; exact hcl.trans hball)⟩
  have h1 : Real.circleAverage f w s = f w := hDC.circleAverage
  have hmem : ∀ θ, circleMap w s θ ∈ disc := fun θ ↦ hball (by
    have := circleMap_mem_sphere w hs.le θ
    rw [mem_sphere] at this
    rw [mem_ball, this]; exact hsR)
  have hcont : Continuous fun θ ↦ ‖f (circleMap w s θ)‖ :=
    (hf.continuousOn.comp_continuous (continuous_circleMap w s) hmem).norm
  have h2 : ‖f w‖ ≤ Real.circleAverage (fun z ↦ ‖f z‖) w s := by
    calc ‖f w‖ = ‖Real.circleAverage f w s‖ := by rw [h1]
      _ ≤ _ := Real.norm_circleAverage_le_circleAverage_norm
  rw [Real.circleAverage_def, smul_eq_mul] at h2
  have h3 : 2 * Real.pi * ‖f w‖ ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap w s θ)‖ := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  rw [intervalIntegral.integral_of_le (by positivity)] at h3
  have h4 := ENNReal.ofReal_le_ofReal h3
  rw [ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc (ae_of_all _ fun _ ↦
    norm_nonneg _), ENNReal.ofReal_mul (by positivity), ofReal_norm] at h4
  simpa only [ofReal_norm] using h4

/-- **Sub-mean value property** of `|f|` for `f` holomorphic on `𝔻`:
`π R² |f(w)| ≤ ∫_{D(w, R)} |f|` when `D(w, R) ⊆ 𝔻`. -/
theorem enorm_le_setLIntegral_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) {w : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : ball w R ⊆ disc) :
    ENNReal.ofReal (Real.pi * R ^ 2) * ‖f w‖ₑ ≤ ∫⁻ z in ball w R, ‖f z‖ₑ := by
  classical
  have hgm : Measurable (disc.indicator fun z ↦ ‖f z‖ₑ) := by
    rw [← piecewise_eq_indicator]
    exact hf.continuousOn.eNorm.measurable_piecewise continuousOn_const measurableSet_ball
  have hcongr : ∫⁻ z in ball w R, ‖f z‖ₑ = ∫⁻ z in ball w R, disc.indicator (fun z ↦ ‖f z‖ₑ) z :=
    setLIntegral_congr_fun measurableSet_ball fun z hz ↦
      (indicator_of_mem (hball hz) fun z ↦ ‖f z‖ₑ).symm
  rw [hcongr, OC.lintegral_ball_eq_lintegral_circle w R hgm]
  have key : ∀ s ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (2 * Real.pi) * ‖f w‖ₑ ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), disc.indicator (fun z ↦ ‖f z‖ₑ) (circleMap w s θ) := by
    intro s hs
    refine (enorm_le_lintegral_circle hf hs.1 hs.2 hball).trans (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦
      (indicator_of_mem ?_ fun z ↦ ‖f z‖ₑ).symm
    refine hball ?_
    have := circleMap_mem_sphere w hs.1.le θ
    rw [mem_sphere] at this
    rw [mem_ball, this]; exact hs.2
  calc ENNReal.ofReal (Real.pi * R ^ 2) * ‖f w‖ₑ
      = (∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal s) * (ENNReal.ofReal (2 * Real.pi) * ‖f w‖ₑ) := by
        rw [OC.lintegral_Ioo_ofReal_id hR.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
    _ = ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal s * (ENNReal.ofReal (2 * Real.pi) * ‖f w‖ₑ) :=
        (lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (by simp))).symm
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun s hs ↦ by gcongr; exact key s hs

/-- The kernel of the Tonelli swap in the Carleson step. -/
def carlesonKernel (s : ℝ) (g : ℂ → ℝ≥0∞) (w z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi * s ^ 2 * (1 - ‖w‖) ^ 2)⁻¹) *
    if ‖z - w‖ < s * (1 - ‖w‖) then g z else 0

theorem measurable_carlesonKernel (s : ℝ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (Function.uncurry (carlesonKernel s g)) := by
  unfold carlesonKernel Function.uncurry
  refine Measurable.mul (by fun_prop) ?_
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    (hg.comp measurable_snd) measurable_const

theorem enorm_le_lintegral_carlesonKernel {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f disc) {w : ℂ} (hw : w ∈ disc) :
    ‖f w‖ₑ ≤ ∫⁻ z in disc, carlesonKernel s (disc.indicator fun z ↦ ‖f z‖ₑ) w z := by
  classical
  have hw1 := OC.norm_lt_one_of_mem_disc hw
  have hδ : 0 < 1 - ‖w‖ := by linarith
  have hr : 0 < s * (1 - ‖w‖) := mul_pos hs0 hδ
  have hB := ball_subset_disc hs1 hw
  have h91 := enorm_le_setLIntegral_ball hf hr hB
  have hind : ∀ z, (if ‖z - w‖ < s * (1 - ‖w‖) then (disc.indicator fun z ↦ ‖f z‖ₑ) z else 0)
      = (ball w (s * (1 - ‖w‖))).indicator (fun z ↦ ‖f z‖ₑ) z := by
    intro z
    by_cases hz : ‖z - w‖ < s * (1 - ‖w‖)
    · have hzb : z ∈ ball w (s * (1 - ‖w‖)) := mem_ball_iff_norm.2 hz
      simp only [hz, ↓reduceIte, indicator_of_mem hzb, indicator_of_mem (hB hzb)]
    · have hzb : z ∉ ball w (s * (1 - ‖w‖)) := fun h ↦ hz (mem_ball_iff_norm.1 h)
      simp only [hz, ↓reduceIte, indicator_of_notMem hzb]
  have hint : ∫⁻ z in disc, carlesonKernel s (disc.indicator fun z ↦ ‖f z‖ₑ) w z =
      ENNReal.ofReal ((Real.pi * s ^ 2 * (1 - ‖w‖) ^ 2)⁻¹) *
        ∫⁻ z in ball w (s * (1 - ‖w‖)), ‖f z‖ₑ := by
    simp only [carlesonKernel, hind]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 hB]
  rw [hint]
  calc ‖f w‖ₑ = ENNReal.ofReal ((Real.pi * s ^ 2 * (1 - ‖w‖) ^ 2)⁻¹) *
        (ENNReal.ofReal (Real.pi * (s * (1 - ‖w‖)) ^ 2) * ‖f w‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : (Real.pi * s ^ 2 * (1 - ‖w‖) ^ 2)⁻¹ * (Real.pi * (s * (1 - ‖w‖)) ^ 2) = 1 := by
          field_simp
        rw [this, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

theorem lintegral_carlesonKernel_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ)
    (g : ℂ → ℝ≥0∞) {z : ℂ} (hz : z ∈ disc) :
    ∫⁻ w in disc, carlesonKernel (lam / (1 + lam)) g w z ∂ν ≤
      g z * (ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) * bergmanRatio ν lam z) := by
  have hl := hlam.1
  have hs0 : 0 < lam / (1 + lam) := by positivity
  have hs1 : lam / (1 + lam) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hsl : lam / (1 + lam) / (1 - lam / (1 + lam)) = lam := by
    field_simp; ring
  have hz1 := OC.norm_lt_one_of_mem_disc hz
  have hδz : 0 < 1 - ‖z‖ := by linarith
  have hB := ball_subset_disc hlam.2.le hz
  have hpt : ∀ w ∈ disc, carlesonKernel (lam / (1 + lam)) g w z ≤
      (ball z (lam * (1 - ‖z‖))).indicator (fun _ ↦ g z *
        (ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
          (ENNReal.ofReal ((1 - ‖z‖) ^ 2))⁻¹)) w := by
    intro w hw
    have hw1 := OC.norm_lt_one_of_mem_disc hw
    have hδw : 0 < 1 - ‖w‖ := by linarith
    by_cases hc : ‖z - w‖ < lam / (1 + lam) * (1 - ‖w‖)
    · have hzb : z ∈ ball w (lam / (1 + lam) * (1 - ‖w‖)) := mem_ball_iff_norm.2 hc
      obtain ⟨-, hb2⟩ := one_sub_norm_bounds hzb
      have hwb : w ∈ ball z (lam * (1 - ‖z‖)) := by
        have := norm_sub_lt_of_norm_sub_lt hs0.le hs1 hc
        rw [hsl] at this
        rw [mem_ball_iff_norm, norm_sub_rev]; exact this
      simp only [carlesonKernel, hc, ↓reduceIte, indicator_of_mem hwb]
      rw [← ENNReal.ofReal_inv_of_pos (pow_pos hδz 2), ← ENNReal.ofReal_mul (by positivity),
        mul_comm]
      gcongr
      have h1 := inv_sq_le_div_sq hδw hδz (c := 1 + lam / (1 + lam)) (by linarith)
      calc (Real.pi * (lam / (1 + lam)) ^ 2 * (1 - ‖w‖) ^ 2)⁻¹
          = (Real.pi * (lam / (1 + lam)) ^ 2)⁻¹ * ((1 - ‖w‖) ^ 2)⁻¹ := by rw [mul_inv]
        _ ≤ (Real.pi * (lam / (1 + lam)) ^ 2)⁻¹ * ((1 + lam / (1 + lam)) / (1 - ‖z‖)) ^ 2 := by
            gcongr
        _ = (1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2) * ((1 - ‖z‖) ^ 2)⁻¹ := by
            field_simp
            ring
    · simp [carlesonKernel, hc]
  calc ∫⁻ w in disc, carlesonKernel (lam / (1 + lam)) g w z ∂ν
      ≤ ∫⁻ w in disc, (ball z (lam * (1 - ‖z‖))).indicator (fun _ ↦ g z *
        (ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
          (ENNReal.ofReal ((1 - ‖z‖) ^ 2))⁻¹)) w ∂ν := setLIntegral_mono' measurableSet_ball hpt
    _ = g z * (ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
          (ENNReal.ofReal ((1 - ‖z‖) ^ 2))⁻¹) * ν (ball z (lam * (1 - ‖z‖))) := by
        rw [lintegral_indicator_const measurableSet_ball, Measure.restrict_apply measurableSet_ball,
          inter_eq_left.2 hB]
    _ = _ := by rw [bergmanRatio, div_eq_mul_inv (ν (ball z (lam * (1 - ‖z‖))))]; ring

/-- **The Carleson step**: `∫_𝔻 |f| dν ≤ (1 + 2λ)²/(πλ²) ∫_𝔻 |f| ν_λ dA` for `f` holomorphic on
`𝔻`, `λ ∈ (0, 1)`. -/
theorem lintegral_enorm_le_bergmanRatio {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f disc) :
    ∫⁻ w in disc, ‖f w‖ₑ ∂ν ≤ ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
      ∫⁻ z in disc, ‖f z‖ₑ * bergmanRatio ν lam z := by
  have hl := hlam.1
  have hs0 : 0 < lam / (1 + lam) := by positivity
  have hs1 : lam / (1 + lam) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have : SigmaFinite (ν.restrict disc) := sigmaFinite_restrict_disc hν
  classical
  have hgm : Measurable (disc.indicator fun z ↦ ‖f z‖ₑ) := by
    rw [← piecewise_eq_indicator]
    exact hf.continuousOn.eNorm.measurable_piecewise continuousOn_const measurableSet_ball
  calc ∫⁻ w in disc, ‖f w‖ₑ ∂ν
      ≤ ∫⁻ w in disc, (∫⁻ z in disc,
          carlesonKernel (lam / (1 + lam)) (disc.indicator fun z ↦ ‖f z‖ₑ) w z) ∂ν :=
        setLIntegral_mono' measurableSet_ball fun w hw ↦
          enorm_le_lintegral_carlesonKernel hs0 hs1 hf hw
    _ = ∫⁻ z in disc, ∫⁻ w in disc,
          carlesonKernel (lam / (1 + lam)) (disc.indicator fun z ↦ ‖f z‖ₑ) w z ∂ν :=
        lintegral_lintegral_swap (measurable_carlesonKernel _ hgm).aemeasurable
    _ ≤ ∫⁻ z in disc, (disc.indicator fun z ↦ ‖f z‖ₑ) z *
          (ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) * bergmanRatio ν lam z) :=
        setLIntegral_mono' measurableSet_ball fun z hz ↦
          lintegral_carlesonKernel_le hlam ν _ hz
    _ = ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
          ∫⁻ z in disc, ‖f z‖ₑ * bergmanRatio ν lam z := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
        rw [indicator_of_mem hz]
        ring

/-- The kernel of the Tonelli swap in `∫_𝔻 ν_λ dA`. -/
def bergmanKernel (lam : ℝ) (w z : ℂ) : ℝ≥0∞ :=
  if ‖w - z‖ < lam * (1 - ‖z‖) then (ENNReal.ofReal ((1 - ‖z‖) ^ 2))⁻¹ else 0

theorem measurable_bergmanKernel (lam : ℝ) :
    Measurable (Function.uncurry (bergmanKernel lam)) := by
  unfold bergmanKernel Function.uncurry
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const
  exact (by fun_prop : Measurable fun p : ℂ × ℂ ↦ (1 - ‖p.2‖) ^ 2).ennreal_ofReal.inv

theorem bergmanRatio_eq_lintegral_kernel {lam : ℝ} (hlam : lam ≤ 1) (ν : Measure ℂ) {z : ℂ}
    (hz : z ∈ disc) : bergmanRatio ν lam z = ∫⁻ w in disc, bergmanKernel lam w z ∂ν := by
  have hB := ball_subset_disc hlam hz
  have : ∀ w, bergmanKernel lam w z = (ball z (lam * (1 - ‖z‖))).indicator
      (fun _ ↦ (ENNReal.ofReal ((1 - ‖z‖) ^ 2))⁻¹) w := by
    intro w
    simp only [bergmanKernel, indicator, mem_ball_iff_norm]
  simp_rw [this]
  rw [lintegral_indicator_const measurableSet_ball, Measure.restrict_apply measurableSet_ball,
    inter_eq_left.2 hB, bergmanRatio, div_eq_mul_inv, mul_comm]

/-- Tonelli: `∫_𝔻 ν_λ dA = ∫_𝔻 ∫_𝔻 K_λ(w, z) dA(z) dν(w)`. -/
theorem lintegral_bergmanRatio_eq {lam : ℝ} (hlam : lam ≤ 1) (ν : Measure ℂ)
    [SFinite (ν.restrict disc)] :
    ∫⁻ z in disc, bergmanRatio ν lam z = ∫⁻ w in disc, (∫⁻ z in disc, bergmanKernel lam w z) ∂ν :=
  calc ∫⁻ z in disc, bergmanRatio ν lam z
      = ∫⁻ z in disc, ∫⁻ w in disc, bergmanKernel lam w z ∂ν :=
        setLIntegral_congr_fun measurableSet_ball fun _ hz ↦
          bergmanRatio_eq_lintegral_kernel hlam ν hz
    _ = ∫⁻ w in disc, (∫⁻ z in disc, bergmanKernel lam w z) ∂ν :=
        (lintegral_lintegral_swap (measurable_bergmanKernel lam).aemeasurable).symm

theorem lintegral_bergmanKernel_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {w : ℂ}
    (hw : w ∈ disc) : ∫⁻ z in disc, bergmanKernel lam w z ≤
      ENNReal.ofReal (Real.pi * (1 + lam) ^ 2 * lam ^ 2 / (1 - lam) ^ 2) := by
  have hw1 := OC.norm_lt_one_of_mem_disc hw
  have hδ : 0 < 1 - ‖w‖ := by linarith
  have h1l : 0 < 1 - lam := by linarith [hlam.2]
  have hρ0 : 0 ≤ lam / (1 - lam) * (1 - ‖w‖) :=
    mul_nonneg (div_nonneg hlam.1.le h1l.le) hδ.le
  calc ∫⁻ z in disc, bergmanKernel lam w z
      ≤ ∫⁻ z in disc, (ball w (lam / (1 - lam) * (1 - ‖w‖))).indicator
          (fun _ ↦ ENNReal.ofReal (((1 + lam) / (1 - ‖w‖)) ^ 2)) z := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : ‖w - z‖ < lam * (1 - ‖z‖)
        · rw [bergmanKernel, ite_eq_left_iff.2 fun h ↦ absurd hz h]
          have hzδ : 0 < 1 - ‖z‖ := by
            by_contra hc
            have := not_lt.1 hc
            nlinarith [norm_nonneg (w - z), hlam.1]
          have hzmem : w ∈ ball z (lam * (1 - ‖z‖)) := by rw [mem_ball_iff_norm]; exact hz
          obtain ⟨-, hb2⟩ := one_sub_norm_bounds hzmem
          have hzw : z ∈ ball w (lam / (1 - lam) * (1 - ‖w‖)) := by
            rw [mem_ball_iff_norm, norm_sub_rev, div_mul_eq_mul_div, lt_div_iff₀ h1l]
            have := norm_sub_norm_le w z
            nlinarith
          rw [indicator_of_mem hzw, ← ENNReal.ofReal_inv_of_pos (pow_pos hzδ 2)]
          exact ENNReal.ofReal_le_ofReal (inv_sq_le_div_sq hzδ hδ (by linarith))
        · simp [bergmanKernel, hz]
    _ ≤ ∫⁻ z, (ball w (lam / (1 - lam) * (1 - ‖w‖))).indicator
          (fun _ ↦ ENNReal.ofReal (((1 + lam) / (1 - ‖w‖)) ^ 2)) z :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (((1 + lam) / (1 - ‖w‖)) ^ 2) *
          volume (ball w (lam / (1 - lam) * (1 - ‖w‖))) :=
        lintegral_indicator_const measurableSet_ball _
    _ = ENNReal.ofReal (Real.pi * (1 + lam) ^ 2 * lam ^ 2 / (1 - lam) ^ 2) := by
        rw [OC.volume_ball_complex w hρ0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- `∫_𝔻 ν_λ dA ≤ π(1 + λ)²λ²/(1 − λ)² · ν(𝔻)`, `λ ∈ (0, 1)`: (a) holds for `p = 1` whenever
`ν(𝔻) < ∞`. -/
theorem lintegral_bergmanRatio_le {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ν : Measure ℂ) :
    ∫⁻ z in disc, bergmanRatio ν lam z ≤
      ENNReal.ofReal (Real.pi * (1 + lam) ^ 2 * lam ^ 2 / (1 - lam) ^ 2) * ν disc := by
  have hc : 0 < Real.pi * (1 + lam) ^ 2 * lam ^ 2 / (1 - lam) ^ 2 := by
    have := hlam.1
    have : 0 < 1 - lam := by linarith [hlam.2]
    positivity
  by_cases hfin : ν disc = ∞
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    exact le_top
  · have : IsFiniteMeasure (ν.restrict disc) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hfin⟩
    calc ∫⁻ z in disc, bergmanRatio ν lam z
        = ∫⁻ w in disc, (∫⁻ z in disc, bergmanKernel lam w z) ∂ν :=
          lintegral_bergmanRatio_eq hlam.2.le ν
      _ ≤ ∫⁻ _ in disc, ENNReal.ofReal
            (Real.pi * (1 + lam) ^ 2 * lam ^ 2 / (1 - lam) ^ 2) ∂ν :=
          setLIntegral_mono' measurableSet_ball fun w hw ↦ lintegral_bergmanKernel_le hlam hw
      _ = ENNReal.ofReal (Real.pi * (1 + lam) ^ 2 * lam ^ 2 / (1 - lam) ^ 2) * ν disc := by
          rw [setLIntegral_const]

/-- Lower bound of the inner integral. -/
theorem le_lintegral_bergmanKernel {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {w : ℂ}
    (hw : w ∈ disc) : ENNReal.ofReal (Real.pi * lam ^ 2 / (1 + 2 * lam) ^ 2) ≤
      ∫⁻ z in disc, bergmanKernel lam w z := by
  have hw1 := OC.norm_lt_one_of_mem_disc hw
  have hδ : 0 < 1 - ‖w‖ := by linarith
  have hl := hlam.1
  have hκ0 : 0 < lam / (1 + lam) := by positivity
  have hκ1 : lam / (1 + lam) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hB := ball_subset_disc hκ1 hw
  have hker : ∀ z ∈ ball w (lam / (1 + lam) * (1 - ‖w‖)),
      (ENNReal.ofReal (((1 + lam / (1 + lam)) * (1 - ‖w‖)) ^ 2))⁻¹ ≤ bergmanKernel lam w z := by
    intro z hz
    obtain ⟨hb1, hb2⟩ := one_sub_norm_bounds hz
    have hz1 := OC.norm_lt_one_of_mem_disc (hB hz)
    have hzδ : 0 < 1 - ‖z‖ := by linarith
    have hcond : ‖w - z‖ < lam * (1 - ‖z‖) := by
      have h1 := mem_ball_iff_norm.1 hz
      rw [norm_sub_rev]
      have hk : lam / (1 + lam) * (1 - ‖w‖) = lam * ((1 - lam / (1 + lam)) * (1 - ‖w‖)) := by
        field_simp; ring
      nlinarith
    rw [bergmanKernel, ite_eq_left_iff.2 fun h ↦ absurd hcond h]
    refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_left₀ hzδ.le (by linarith) 2
  calc ENNReal.ofReal (Real.pi * lam ^ 2 / (1 + 2 * lam) ^ 2)
      = (ENNReal.ofReal (((1 + lam / (1 + lam)) * (1 - ‖w‖)) ^ 2))⁻¹ *
          volume (ball w (lam / (1 + lam) * (1 - ‖w‖))) := by
        rw [OC.volume_ball_complex w (mul_nonneg hκ0.le hδ.le),
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ = ∫⁻ z in ball w (lam / (1 + lam) * (1 - ‖w‖)),
          (ENNReal.ofReal (((1 + lam / (1 + lam)) * (1 - ‖w‖)) ^ 2))⁻¹ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ z in ball w (lam / (1 + lam) * (1 - ‖w‖)), bergmanKernel lam w z :=
        setLIntegral_mono' measurableSet_ball hker
    _ ≤ _ := lintegral_mono_set hB

/-- (a) forces `ν(𝔻) < ∞`: `πλ²/(1 + 2λ)² ν(𝔻) ≤ ∫_𝔻 ν_λ dA` and Hölder. -/
theorem measure_disc_lt_top_of_bergmanRatio {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {p : ℝ}
    (hp : 1 ≤ p) {ν : Measure ℂ} (h : ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) :
    ν disc < ∞ := by
  have hp0 : 0 < p := by linarith
  have hν := measure_lt_top_of_bergmanRatio hlam hp0 h
  have : SigmaFinite (ν.restrict disc) := sigmaFinite_restrict_disc hν
  have hc : 0 < Real.pi * lam ^ 2 / (1 + 2 * lam) ^ 2 := by
    have := hlam.1
    positivity
  have hlow : ENNReal.ofReal (Real.pi * lam ^ 2 / (1 + 2 * lam) ^ 2) * ν disc ≤
      ∫⁻ z in disc, bergmanRatio ν lam z := by
    rw [lintegral_bergmanRatio_eq hlam.2.le ν, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball fun w hw ↦ le_lintegral_bergmanKernel hlam hw
  have hup : ∫⁻ z in disc, bergmanRatio ν lam z ≤
      volume disc + ∫⁻ z in disc, bergmanRatio ν lam z ^ p := by
    calc ∫⁻ z in disc, bergmanRatio ν lam z ≤ ∫⁻ z in disc, (1 + bergmanRatio ν lam z ^ p) := by
          refine lintegral_mono fun z ↦ ?_
          rcases le_or_gt (bergmanRatio ν lam z) 1 with h1 | h1
          · exact h1.trans le_self_add
          · exact (ENNReal.le_rpow_self_of_one_le h1.le hp).trans le_add_self
      _ = volume disc + ∫⁻ z in disc, bergmanRatio ν lam z ^ p := by
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
            one_mul]
  have hfin : ENNReal.ofReal (Real.pi * lam ^ 2 / (1 + 2 * lam) ^ 2) * ν disc < ∞ :=
    lt_of_le_of_lt (hlow.trans hup) (ENNReal.add_lt_top.2 ⟨measure_ball_lt_top, h⟩)
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hfin
  exact lt_irrefl _ hfin

/-- **Theorem 4.4, (a) ⇒ (c)**, `1 ≤ p < ∞`, `q` the conjugate exponent (`q = ∞` for `p = 1`):
`ν` is a Carleson measure for the Bergman space `L^q_a(𝔻)`. -/
theorem theorem4_4_ac {p : ℝ} {ν : Measure ℂ} {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (ha : ∫⁻ z in disc, bergmanRatio ν lam z ^ p < ∞) :
    ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
      ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f q (volume.restrict disc) := by
  have hp1 : 1 ≤ p := by
    have := ENNReal.HolderConjugate.one_le (ENNReal.ofReal p) q
    exact (ENNReal.one_le_ofReal).1 this
  have hν := measure_lt_top_of_bergmanRatio hlam (by linarith) ha
  have hmeas := aemeasurable_bergmanRatio hlam.1 ν
  have hstep : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc → ∫⁻ w in disc, ‖f w‖ₑ ∂ν ≤
      ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
        ∫⁻ z in disc, ‖f z‖ₑ * bergmanRatio ν lam z :=
    fun f hf ↦ lintegral_enorm_le_bergmanRatio hlam hν hf
  rcases hp1.eq_or_lt with rfl | hp1'
  · have hq : q = ⊤ := by
      have h := hpq.inv_add_inv_eq_one
      rw [ENNReal.ofReal_one, inv_one] at h
      have h0 : q⁻¹ = 0 :=
        (ENNReal.add_right_inj ENNReal.one_ne_top).1 (h.trans (add_zero 1).symm)
      exact ENNReal.inv_eq_zero.1 h0
    subst hq
    have hfin : ∫⁻ z in disc, bergmanRatio ν lam z < ∞ := by
      simpa only [ENNReal.rpow_one] using ha
    refine ⟨(1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2) *
      (∫⁻ z in disc, bergmanRatio ν lam z).toReal, fun f hf ↦ ?_⟩
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin.ne]
    calc ∫⁻ w in disc, ‖f w‖ₑ ∂ν
        ≤ ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
          ∫⁻ z in disc, ‖f z‖ₑ * bergmanRatio ν lam z := hstep f hf
      _ ≤ ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
          ∫⁻ z in disc, eLpNormEssSup f (volume.restrict disc) * bergmanRatio ν lam z := by
          refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
          filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict disc)] with z hz
          exact mul_le_mul' hz le_rfl
      _ = _ := by
          rw [lintegral_const_mul'' _ hmeas, eLpNorm_exponent_top
            (hf.continuousOn.aestronglyMeasurable measurableSet_ball)]
          ring
  · have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q (ENNReal.ofReal p)
    have hq_top : q ≠ ∞ := by
      intro h
      have := (ENNReal.HolderConjugate.eq_top_iff_eq_one q (ENNReal.ofReal p)).1 h
      have h1 := (ENNReal.ofReal_eq_one).1 this
      linarith
    have hp0' : ENNReal.ofReal p ≠ 0 := ENNReal.HolderConjugate.ne_zero _ q
    have hrc : Real.HolderConjugate p q.toReal := by
      refine Real.holderConjugate_iff.2 ⟨hp1', ?_⟩
      have h := congrArg ENNReal.toReal hpq.inv_add_inv_eq_one
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0') (ENNReal.inv_ne_top.2 hq0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_one] at h
    have hXfin : (∫⁻ z in disc, bergmanRatio ν lam z ^ p) ^ (1 / p) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (by positivity) ha.ne
    refine ⟨(1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2) *
      ((∫⁻ z in disc, bergmanRatio ν lam z ^ p) ^ (1 / p)).toReal, fun f hf ↦ ?_⟩
    have hfm : AEMeasurable (fun z ↦ ‖f z‖ₑ) (volume.restrict disc) :=
      (hf.continuousOn.aestronglyMeasurable measurableSet_ball).eNorm
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hXfin.ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
        (hf.continuousOn.aestronglyMeasurable measurableSet_ball)]
    calc ∫⁻ w in disc, ‖f w‖ₑ ∂ν
        ≤ ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
          ∫⁻ z in disc, ‖f z‖ₑ * bergmanRatio ν lam z := hstep f hf
      _ ≤ ENNReal.ofReal ((1 + 2 * lam) ^ 2 / (Real.pi * lam ^ 2)) *
          ((∫⁻ z in disc, ‖f z‖ₑ ^ q.toReal) ^ (1 / q.toReal) *
            (∫⁻ z in disc, bergmanRatio ν lam z ^ p) ^ (1 / p)) := by
          refine mul_le_mul' le_rfl ?_
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hrc.symm hfm hmeas
      _ = _ := by ring

/-! ## §5 (a) ⇏ (e) for `p = 1` -/

/-- The counterexample `ν = ∑_k 2^{−k} δ_{ρ_k}`, `ρ_k = 1 − e^{−2^k}/2`. -/
def berezinCounterexample : Measure ℂ :=
  Measure.sum fun k : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹ ^ k) • Measure.dirac (((1 - Real.exp (-(2 : ℝ) ^ k) / 2 : ℝ)) : ℂ)

/-- On the region `{1/2 < x < ρ, |y| < 1 − x}`, the Berezin kernel is `≥ 1/(81 (1 − x)²)`. -/
theorem berezinKernel_ge_of_mem {ρ : ℝ} {z : ℂ} (h1 : 1 / 2 < z.re) (h2 : z.re < ρ)
    (hρ : ρ < 1) (h3 : |z.im| < 1 - z.re) :
    ‖z‖ < 1 ∧ 1 / (81 * (1 - z.re) ^ 2) ≤ (1 - ‖z‖ ^ 2) ^ 2 / ‖1 - z * (ρ : ℂ)‖ ^ 4 := by
  have hx1 : z.re < 1 := by linarith
  have hy := abs_lt.1 h3
  have hy2 : z.im ^ 2 < (1 - z.re) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn1 : ‖z‖ ^ 2 < 1 - 2 * z.re * (1 - z.re) := by nlinarith
  have hlt : ‖z‖ < 1 := by nlinarith [hn1, norm_nonneg z]
  refine ⟨hlt, ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hXge : (1 - z.re) ^ 2 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
    have : 1 - z.re ≤ 1 - ‖z‖ ^ 2 := by nlinarith
    exact pow_le_pow_left₀ (by linarith) this 2
  have hN : ‖1 - z * (ρ : ℂ)‖ ≤ 3 * (1 - z.re) := by
    have h := Complex.norm_le_abs_re_add_abs_im (1 - z * (ρ : ℂ))
    have hre : (1 - z * (ρ : ℂ)).re = 1 - z.re * ρ := by simp
    have him : (1 - z * (ρ : ℂ)).im = -(z.im * ρ) := by simp
    rw [hre, him, abs_neg, abs_mul, abs_of_pos hρ0,
      abs_of_pos (by nlinarith : 0 < 1 - z.re * ρ)] at h
    have : |z.im| * ρ ≤ |z.im| := mul_le_of_le_one_right (abs_nonneg _) hρ.le
    nlinarith
  have hNpos : 0 < ‖1 - z * (ρ : ℂ)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z * (ρ : ℂ))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0] at this
    nlinarith [norm_nonneg z]
  have hδ : 0 < 1 - z.re := by linarith
  rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hδ 2)) (pow_pos hNpos 4), one_mul]
  calc ‖1 - z * (ρ : ℂ)‖ ^ 4 ≤ (3 * (1 - z.re)) ^ 4 := pow_le_pow_left₀ hNpos.le hN 4
    _ = 81 * (1 - z.re) ^ 4 := by ring
    _ ≤ 81 * (1 - z.re) ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hXge (by positivity : (0 : ℝ) ≤ 81 * (1 - z.re) ^ 2)
        nlinarith
    _ = (1 - ‖z‖ ^ 2) ^ 2 * (81 * (1 - z.re) ^ 2) := by ring

/-- The triangle `{1/2 < x < ρ, |y| < 1 − x}`. -/
def berezinRegion (ρ : ℝ) : Set ℂ := {z : ℂ | 1 / 2 < z.re ∧ z.re < ρ ∧ |z.im| < 1 - z.re}

theorem measurableSet_berezinRegion (ρ : ℝ) : MeasurableSet (berezinRegion ρ) := by
  have h1 : MeasurableSet {z : ℂ | 1 / 2 < z.re} :=
    measurableSet_lt measurable_const Complex.measurable_re
  have h2 : MeasurableSet {z : ℂ | z.re < ρ} :=
    measurableSet_lt Complex.measurable_re measurable_const
  have h3 : MeasurableSet {z : ℂ | |z.im| < 1 - z.re} :=
    measurableSet_lt (continuous_abs.measurable.comp Complex.measurable_im)
      (measurable_const.sub Complex.measurable_re)
  exact h1.inter (h2.inter h3)

/-- The test function `1_R(z) / (81 (1 − Re z)²)`. -/
def berezinTest (ρ : ℝ) (z : ℂ) : ℝ≥0∞ :=
  (berezinRegion ρ).indicator (fun z : ℂ ↦ ENNReal.ofReal (1 / (81 * (1 - z.re) ^ 2))) z

theorem measurable_berezinTest (ρ : ℝ) : Measurable (berezinTest ρ) :=
  (by fun_prop : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (81 * (1 - z.re) ^ 2))).indicator
    (measurableSet_berezinRegion ρ)

theorem lintegral_berezinTest_inner {ρ : ℝ} (hρ1 : ρ < 1) (x : ℝ) :
    ∫⁻ y : ℝ, berezinTest ρ (Complex.measurableEquivRealProd.symm (x, y)) =
      (Ioo (1 / 2 : ℝ) ρ).indicator (fun x ↦ ENNReal.ofReal (2 / (81 * (1 - x)))) x := by
  have hre : ∀ y : ℝ, (Complex.measurableEquivRealProd.symm (x, y)).re = x := fun y ↦ rfl
  have him : ∀ y : ℝ, (Complex.measurableEquivRealProd.symm (x, y)).im = y := fun y ↦ rfl
  by_cases hx : x ∈ Ioo (1 / 2 : ℝ) ρ
  · rw [indicator_of_mem hx]
    have : ∀ y : ℝ, berezinTest ρ (Complex.measurableEquivRealProd.symm (x, y)) =
        (Ioo (x - 1) (1 - x)).indicator
          (fun _ ↦ ENNReal.ofReal (1 / (81 * (1 - x) ^ 2))) y := by
      intro y
      simp only [berezinTest, indicator, berezinRegion, Set.mem_ofPred_eq, hre, him, mem_Ioo,
        abs_lt]
      simp only [hx.1, hx.2, true_and, neg_sub]
    simp_rw [this]
    rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : 1 - x ≠ 0 := by linarith [hx.2, hρ1]
    field_simp
    ring
  · rw [indicator_of_notMem hx]
    have : ∀ y : ℝ, berezinTest ρ (Complex.measurableEquivRealProd.symm (x, y)) = 0 := by
      intro y
      refine indicator_of_notMem ?_ _
      simp only [berezinRegion, Set.mem_ofPred_eq, hre, him]
      exact fun h ↦ hx ⟨h.1, h.2.1⟩
    simp_rw [this]
    simp

theorem lintegral_berezinTest_outer {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ < 1) :
    ∫⁻ x : ℝ, (Ioo (1 / 2 : ℝ) ρ).indicator (fun x ↦ ENNReal.ofReal (2 / (81 * (1 - x)))) x =
      ENNReal.ofReal (2 / 81 * Real.log (1 / (2 * (1 - ρ)))) := by
  have hρ2 : 0 < 1 - ρ := by linarith
  have hfun : ∀ x : ℝ, 2 / (81 * (1 - x)) = 2 / 81 * (1 - x)⁻¹ := fun x ↦ by
    rw [div_eq_mul_inv, mul_inv]; ring
  simp_rw [hfun]
  rw [lintegral_indicator measurableSet_Ioo]
  have hcont : ContinuousOn (fun x : ℝ ↦ 2 / 81 * (1 - x)⁻¹) (Icc (1 / 2) ρ) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (f := fun x : ℝ ↦ 1 - x)
      (by fun_prop) fun x hx ↦ ?_)
    have h : 0 < 1 - x := by linarith [hx.2]
    exact h.ne'
  have hint : IntegrableOn (fun x : ℝ ↦ 2 / 81 * (1 - x)⁻¹) (Ioo (1 / 2) ρ) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) ρ)] fun x : ℝ ↦ 2 / 81 * (1 - x)⁻¹ := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx ↦ ?_)
    have : 0 < 1 - x := by linarith [hx.2]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x⁻¹) 1,
    integral_inv_of_pos hρ2 (by norm_num)]
  congr 2
  field_simp
  ring

theorem lintegral_berezinRegion {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ < 1) :
    ∫⁻ z, berezinTest ρ z = ENNReal.ofReal (2 / 81 * Real.log (1 / (2 * (1 - ρ)))) := by
  have h1 : ∫⁻ z, berezinTest ρ z =
      ∫⁻ p : ℝ × ℝ, berezinTest ρ (Complex.measurableEquivRealProd.symm p) :=
    ((Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding (berezinTest ρ)).symm
  have hm : Measurable fun p : ℝ × ℝ ↦ berezinTest ρ (Complex.measurableEquivRealProd.symm p) :=
    (measurable_berezinTest ρ).comp Complex.measurableEquivRealProd.symm.measurable
  rw [h1, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_berezinTest_inner hρ1]
  exact lintegral_berezinTest_outer hρ hρ1

/-- `∫_𝔻 (1 − |z|²)²/|1 − zρ|⁴ dA(z) ≥ (2/81) log(1/(2(1 − ρ)))` for `ρ < 1`
(trivial for `ρ < 1/2`; otherwise integrate over `{x + iy : 1/2 < x < ρ, |y| < 1 − x}`). -/
theorem lintegral_berezinKernel_ge {ρ : ℝ} (hρ : ρ < 1) :
    ENNReal.ofReal (2 / 81 * Real.log (1 / (2 * (1 - ρ)))) ≤
      ∫⁻ z in disc, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2 / ‖1 - z * (ρ : ℂ)‖ ^ 4) := by
  rcases lt_or_ge ρ (1 / 2) with h | h
  · have h1 : 1 / (2 * (1 - ρ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h2 : 2 / 81 * Real.log (1 / (2 * (1 - ρ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (Real.log_nonpos (by have : 0 < 1 - ρ := by linarith
                             positivity) h1)
    rw [ENNReal.ofReal_of_nonpos h2]
    exact zero_le
  · rw [← lintegral_berezinRegion h hρ]
    have hsub : berezinRegion ρ ⊆ disc := fun z hz ↦
      mem_ball_zero_iff.2 (berezinKernel_ge_of_mem hz.1 hz.2.1 hρ hz.2.2).1
    calc ∫⁻ z, berezinTest ρ z
        = ∫⁻ z in berezinRegion ρ, ENNReal.ofReal (1 / (81 * (1 - z.re) ^ 2)) :=
          lintegral_indicator (measurableSet_berezinRegion ρ) _
      _ ≤ ∫⁻ z in berezinRegion ρ,
          ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2 / ‖1 - z * (ρ : ℂ)‖ ^ 4) :=
          setLIntegral_mono' (measurableSet_berezinRegion ρ) fun z hz ↦
            ENNReal.ofReal_le_ofReal (berezinKernel_ge_of_mem hz.1 hz.2.1 hρ hz.2.2).2
      _ ≤ _ := lintegral_mono_set hsub

/-- The atoms `ρ_k = 1 − e^{−2^k}/2` of the counterexample lie in `[1/2, 1)`. -/
theorem counterexample_atom_mem (k : ℕ) :
    (1 - Real.exp (-(2 : ℝ) ^ k) / 2 : ℝ) ∈ Ico (1 / 2 : ℝ) 1 := by
  have h1 : Real.exp (-(2 : ℝ) ^ k) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ 2 ^ k := by positivity
    linarith
  have h2 := Real.exp_pos (-(2 : ℝ) ^ k)
  exact ⟨by linarith, by linarith⟩

theorem counterexample_atom_mem_disc (k : ℕ) :
    (((1 - Real.exp (-(2 : ℝ) ^ k) / 2 : ℝ)) : ℂ) ∈ disc := by
  have := counterexample_atom_mem k
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [this.1], this.2⟩

/-- The counterexample is a finite measure carried by `𝔻`. -/
theorem isFiniteMeasure_berezinCounterexample : IsFiniteMeasure berezinCounterexample := by
  refine ⟨?_⟩
  rw [berezinCounterexample, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.ofNat_lt_top

theorem berezinCounterexample_compl_disc : berezinCounterexample discᶜ = 0 := by
  rw [berezinCounterexample, Measure.sum_apply _ measurableSet_ball.compl]
  refine tsum_eq_zero_iff.2 fun k ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ measurableSet_ball.compl,
    indicator_of_notMem (notMem_compl_iff.2 (counterexample_atom_mem_disc k))]
  exact smul_zero _

/-- The Berezin symbol of the counterexample is a series. -/
theorem berezin_berezinCounterexample (z : ℂ) :
    berezin berezinCounterexample z = ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k * ENNReal.ofReal
      ((1 - ‖z‖ ^ 2) ^ 2 /
        ‖1 - z * (((1 - Real.exp (-(2 : ℝ) ^ k) / 2 : ℝ)) : ℂ)‖ ^ 4) := by
  rw [berezin, berezinCounterexample, Measure.restrict_sum _ measurableSet_ball,
    lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  classical
  rw [Measure.restrict_smul, restrict_dirac' measurableSet_ball]
  simp only [counterexample_atom_mem_disc k, ↓reduceIte]
  rw [lintegral_smul_measure, lintegral_dirac, Complex.conj_ofReal, smul_eq_mul]

/-- Its Berezin symbol is not integrable. -/
theorem lintegral_berezin_berezinCounterexample :
    ∫⁻ z in disc, berezin berezinCounterexample z = ∞ := by
  have hmeas : ∀ k : ℕ, Measurable fun z : ℂ ↦ (2 : ℝ≥0∞)⁻¹ ^ k * ENNReal.ofReal
      ((1 - ‖z‖ ^ 2) ^ 2 /
        ‖1 - z * (((1 - Real.exp (-(2 : ℝ) ^ k) / 2 : ℝ)) : ℂ)‖ ^ 4) := fun k ↦ by fun_prop
  simp_rw [berezin_berezinCounterexample]
  rw [lintegral_tsum fun k ↦ (hmeas k).aemeasurable]
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (2 / 81) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
    _ ≤ _ := tsum_le_tsum fun k ↦ ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by simp))]
  have hlog : Real.log (1 / (2 * (1 - (1 - Real.exp (-(2 : ℝ) ^ k) / 2)))) = 2 ^ k := by
    have : 1 / (2 * (1 - (1 - Real.exp (-(2 : ℝ) ^ k) / 2))) = Real.exp ((2 : ℝ) ^ k) := by
      rw [show 2 * (1 - (1 - Real.exp (-(2 : ℝ) ^ k) / 2)) = Real.exp (-(2 : ℝ) ^ k) by ring,
        Real.exp_neg, one_div, inv_inv]
    rw [this, Real.log_exp]
  have hge := lintegral_berezinKernel_ge (ρ := 1 - Real.exp (-(2 : ℝ) ^ k) / 2)
    (by have := Real.exp_pos (-(2 : ℝ) ^ k); linarith)
  rw [hlog] at hge
  calc ENNReal.ofReal (2 / 81)
      = (2 : ℝ≥0∞)⁻¹ ^ k * ENNReal.ofReal (2 / 81 * 2 ^ k) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [inv_pow]
        field_simp
    _ ≤ _ := by gcongr

end Disc

/-- **(a) ⇏ (e) for `p = 1`** (README §1, `fixed/SOURCE_DIFFERENCES.md` E-02): there is a finite
measure `ν` on `𝔻` satisfying (a) for every `λ`, (b) and (c) with `p = 1` (`q = ∞`), whose
Berezin symbol `ν̃` is not in `L¹(𝔻)`. -/
theorem theorem4_4_e_one_counterexample :
    ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧ ν discᶜ = 0 ∧
      (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
          ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2) < ∞) ∧
      (∃ u : ℂ → ℝ, MemLp u 1 (volume.restrict disc) ∧
        IsWeakLaplacian disc u
          ((ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹)) ∧
      (∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
        ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f ⊤ (volume.restrict disc)) ∧
      ∫⁻ z in disc, berezin ν z = ∞ := by
  have hfin := Disc.isFiniteMeasure_berezinCounterexample
  set ν := Disc.berezinCounterexample
  have hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞ := fun K _ _ ↦ measure_lt_top ν K
  have ha : ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
      ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2) < ∞ := fun lam hlam ↦
    (Disc.lintegral_bergmanRatio_le hlam ν).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν disc))
  have ha1 : ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc, Disc.bergmanRatio ν lam z ^ (1 : ℝ) < ∞ := by
    intro lam hlam
    simpa only [ENNReal.rpow_one, Disc.bergmanRatio] using ha lam hlam
  have hab := Disc.theorem4_4_ab (p := 1) le_rfl hν
  have h23 := hab.out 2 3
  refine ⟨ν, hfin, Disc.berezinCounterexample_compl_disc, ha, ?_, ?_,
    Disc.lintegral_berezin_berezinCounterexample⟩
  · obtain ⟨u, hu, hu'⟩ := h23.1 ha1
    exact ⟨u, by simpa only [ENNReal.ofReal_one] using hu, hu'⟩
  · have hpq : (ENNReal.ofReal 1).HolderConjugate ⊤ := by
      rw [ENNReal.ofReal_one]; infer_instance
    exact Disc.theorem4_4_ac hpq (lam := 1 / 2) ⟨by norm_num, by norm_num⟩
      (ha1 _ ⟨by norm_num, by norm_num⟩)

/-- **Theorem 4.4** (p. 585), in the corrected form (README §1). Let `ν` be a positive measure on
`𝔻`, finite on compact subsets of `𝔻`, and `1 ≤ p < ∞`. Write
`(a_λ)`: `z ↦ (1 − |z|)^{−2} ν(D(z, λ(1 − |z|)))` belongs to `L^p(𝔻)`. Then
* `(a_λ)` for some `λ ∈ (0, 1)`, `(a_λ)` for all `λ ∈ (0, 1)`, and (b) "there is `u ∈ L^p(𝔻)`
  with `(1 − |z|²)² Δu = ν`" are equivalent;
* (e) `ν̃ ∈ L^p(𝔻)` implies them, and for `1 < p` they are equivalent to (e) (for `p = 1`,
  (a) ⇏ (e): `theorem4_4_e_one_counterexample`);
* they imply (c): `ν` is a Carleson measure for the Bergman space `L^q_a(𝔻)`,
  `1/p + 1/q = 1`. -/
theorem theorem4_4 {p : ℝ} (hp : 1 ≤ p) {ν : Measure ℂ}
    (hν : ∀ K : Set ℂ, IsCompact K → K ⊆ disc → ν K < ∞) :
    List.TFAE
        [∃ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞,
         ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞,
         ∃ u : ℂ → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict disc) ∧
           IsWeakLaplacian disc u
             ((ν.restrict disc).withDensity fun z ↦ (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2))⁻¹)] ∧
      ((∫⁻ z in disc, berezin ν z ^ p < ∞) →
        ∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
          (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) ∧
      (1 < p →
        ((∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) ↔
          ∫⁻ z in disc, berezin ν z ^ p < ∞)) ∧
      ∀ q : ℝ≥0∞, (ENNReal.ofReal p).HolderConjugate q →
        (∀ lam ∈ Ioo (0 : ℝ) 1, ∫⁻ z in disc,
            (ν (ball z (lam * (1 - ‖z‖))) / ENNReal.ofReal ((1 - ‖z‖) ^ 2)) ^ p < ∞) →
          ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f disc →
            ∫⁻ z in disc, ‖f z‖ₑ ∂ν ≤ ENNReal.ofReal C * eLpNorm f q (volume.restrict disc) := by
  refine ⟨Disc.theorem4_4_ab hp hν, fun he ↦ Disc.theorem4_4_ea (zero_le_one.trans hp) he,
    fun hp1 ↦ Disc.theorem4_4_ae hp1, fun q hpq ha ↦ ?_⟩
  exact Disc.theorem4_4_ac hpq (lam := 1 / 2) ⟨by norm_num, by norm_num⟩
    (ha _ ⟨by norm_num, by norm_num⟩)

end BrOC
