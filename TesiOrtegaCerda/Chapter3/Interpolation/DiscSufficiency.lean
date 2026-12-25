/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TesiOrtegaCerda.Chapter3.Interpolation.DiscDensity
import TesiOrtegaCerda.Chapter3.Bergman.Theorem61
import TesiOrtegaCerda.Chapter3.Bergman.Stability
import FiniteRiemannSurfaces.Disc.Sufficiency
import FiniteRiemannSurfaces.Disc.NecessityAux
import BerndtssonOrtegaCerda.Disc.Potential
import BerndtssonOrtegaCerda.Disc.Theorem3Sampling

/-!
# Interpolation and sampling in the disc (chapter 3, sections 3 and 4)

* `bergman_isInterpolating_iff`: the interpolating sequences of the Bergman spaces `B^p_α`.
* `theorem3_1`: Seip's theorem for interpolation.
* `theorem3_2_sufficiency`: the sufficiency half of Seip's theorem for sampling.

## Implementation notes

* SIMPLIFICATION: the sufficiency for `B^p_α` uses `FRS.Disc.interp_of_discSum_le` directly, and
  only an upper bound for the numerator of the density. The points with `ρ ≤ 1 / 2` are counted
  with `FRS.Disc.ncard_le_pack`.
* SIMPLIFICATION: the full mass of the truncated Green function is `FRS.Disc.integral_gR`, so no
  integral has to be computed.
* `theorem3_2_sufficiency` does not ask that `Γ ⊆ 𝔻`: it follows from
  `IsFiniteUnionDiskSeparated Γ`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Tesi.Interpolation

variable {Γ : Set ℂ} {α p : ℝ}

/-! ### The pseudohyperbolic distance -/

private theorem one_sub_sq_pos_of_mem {z : ℂ} (hz : z ∈ Bergman.disc) : 0 < 1 - ‖z‖ ^ 2 := by
  have := mem_ball_zero_iff.1 hz
  nlinarith [norm_nonneg z]

private theorem pseudoHyp_eq_rho (z w : ℂ) : BOC.pseudoHyp z w = Bergman.rho z w :=
  norm_div _ _

private theorem rho_mem_Ico {z w : ℂ} (hz : z ∈ Bergman.disc) (hw : w ∈ Bergman.disc) :
    Bergman.rho z w ∈ Ico (0 : ℝ) 1 := by
  rw [← pseudoHyp_eq_rho]
  exact ⟨BOC.pseudoHyp_nonneg z w, BOC.pseudoHyp_lt_one hz hw⟩

private theorem dd_eq_artanh_rho (z w : ℂ) :
    FRS.Disc.dd z w = 2 * Real.artanh (Bergman.rho z w) := by
  rw [FRS.Disc.dd, TauCeti.hyperbolicDist_def, Bergman.rho_eq_pseudoHyperbolicExpr]

private theorem tanh_dd_div_two {z w : ℂ} (hz : z ∈ Bergman.disc) (hw : w ∈ Bergman.disc) :
    Real.tanh (FRS.Disc.dd z w / 2) = Bergman.rho z w := by
  have h := rho_mem_Ico hz hw
  rw [dd_eq_artanh_rho, mul_div_cancel_left₀ _ two_ne_zero,
    Real.tanh_artanh ⟨by linarith [h.1], h.2⟩]

private theorem rho_le_dd {z w : ℂ} (hz : z ∈ Bergman.disc) (hw : w ∈ Bergman.disc) :
    Bergman.rho z w ≤ FRS.Disc.dd z w := by
  obtain ⟨h0, h1⟩ := rho_mem_Ico hz hw
  set x := Bergman.rho z w with hx
  rw [dd_eq_artanh_rho, ← hx, Real.artanh_eq_half_log ⟨by linarith, h1.le⟩]
  have h2 : 0 < 1 - x := by linarith
  have h3 := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : 0 < 1 + x) h2)
  have h4 : x ≤ 1 - ((1 + x) / (1 - x))⁻¹ := by
    rw [inv_div, one_sub_div (by linarith : 1 + x ≠ 0), le_div_iff₀ (by linarith)]
    nlinarith
  linarith

private theorem sep_of_separatedBy {δ : ℝ} (hΓ : Γ ⊆ Bergman.disc)
    (h : Bergman.SeparatedBy δ Γ) : FRS.Disc.Sep δ Γ :=
  ⟨hΓ, fun a ha b hb hab ↦ (h a ha b hb hab).trans (rho_le_dd (hΓ ha) (hΓ hb))⟩

private theorem dd_lt_two_of_rho_le {z w : ℂ} (hz : z ∈ Bergman.disc) (hw : w ∈ Bergman.disc)
    (h : Bergman.rho z w ≤ 1 / 2) : FRS.Disc.dd z w < 2 := by
  have h0 := (rho_mem_Ico hz hw).1
  have h1 := Real.artanh_le_artanh (x := Bergman.rho z w) (y := 1 / 2) (by linarith)
    (by norm_num) h
  rw [Real.artanh_eq_half_log (x := 1 / 2) ⟨by norm_num, by norm_num⟩,
    show ((1 : ℝ) + 1 / 2) / (1 - 1 / 2) = 3 by norm_num] at h1
  have h3 : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp three_pos]
    linarith [Real.add_one_lt_exp (two_ne_zero' ℝ)]
  rw [dd_eq_artanh_rho]
  linarith

/-! ### The numerator of the density -/

/-- One term of `FRS.Disc.discSum`, compared with the term of `Bergman.logSum`. -/
private theorem kap_le {z w : ℂ} (hz : z ∈ Bergman.disc) (hw : w ∈ Bergman.disc) {R : ℝ}
    (hR : 0 < R) :
    ENNReal.ofReal (FRS.Disc.kap R z w) ≤
      {a | 1 / 2 < Bergman.rho z a ∧ Bergman.rho z a < Real.tanh (R / 2)}.indicator
          (fun a ↦ ENNReal.ofReal (Real.log (1 / Bergman.rho z a))) w +
        {a | FRS.Disc.dd z a < 2}.indicator
          (fun _ ↦ ENNReal.ofReal (-Real.log (Real.tanh (1 / 4)))) w := by
  unfold FRS.Disc.kap
  split_ifs with hd
  swap
  · simp
  have ht0 : 0 < Real.tanh (R / 2) := FRS.Disc.tanh_pos_of_pos (by positivity)
  have ht1 : Real.tanh (R / 2) < 1 := Real.tanh_lt_one _
  have hτ0 : 0 < Real.tanh (1 / 4) := FRS.Disc.tanh_pos_of_pos (by norm_num)
  have hτρ : Real.tanh (1 / 4) < Bergman.rho z w := by
    rw [← tanh_dd_div_two hz hw]
    exact Real.tanh_strictMono (by linarith)
  have hρ0 : 0 < Bergman.rho z w := hτ0.trans hτρ
  rw [FRS.Disc.gR, tanh_dd_div_two hz hw]
  have hlt := Real.log_neg ht0 ht1
  rcases le_or_gt (Real.tanh (R / 2)) (Bergman.rho z w) with h | h
  · rw [max_eq_left (sub_nonpos.2 (Real.log_le_log ht0 h)), ENNReal.ofReal_zero]
    exact zero_le
  rw [max_eq_right (sub_nonneg.2 (Real.log_le_log hρ0 h.le))]
  rcases lt_or_ge (1 / 2) (Bergman.rho z w) with h2 | h2
  · rw [indicator_of_mem (show w ∈ {a | 1 / 2 < Bergman.rho z a ∧
      Bergman.rho z a < Real.tanh (R / 2)} from ⟨h2, h⟩)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
    rw [one_div, Real.log_inv]
    linarith
  · rw [indicator_of_mem (show w ∈ {a | FRS.Disc.dd z a < 2} from dd_lt_two_of_rho_le hz hw h2)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
    have := Real.log_le_log hτ0 hτρ.le
    linarith

/-- The numerator of the density of `FRS.Disc` is at most `Bergman.logSum` plus a constant. -/
private theorem exists_discSum_le {δ : ℝ} (hδ : 0 < δ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ Γ, FRS.Disc.Sep δ Γ → ∀ z ∈ Bergman.disc, ∀ R > 0,
      FRS.Disc.discSum R Γ z ≤
        Bergman.logSum Γ (Real.tanh (R / 2)) z + ENNReal.ofReal B := by
  set c : ℝ := -Real.log (Real.tanh (1 / 4))
  have hc0 : 0 ≤ c := neg_nonneg.2 (Real.log_nonpos
    (FRS.Disc.tanh_pos_of_pos (by norm_num)).le (Real.tanh_lt_one _).le)
  set N : ℕ := ⌊FRS.Disc.pack δ 2⌋₊
  refine ⟨N * c, mul_nonneg N.cast_nonneg hc0, fun Γ hΓ z hz R hR ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := FRS.Disc.ncard_le_pack hδ two_pos hΓ hz
  set S := {a | 1 / 2 < Bergman.rho z a ∧ Bergman.rho z a < Real.tanh (R / 2)}
  set T := {a | FRS.Disc.dd z a < 2}
  set F : ℂ → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (Real.log (1 / Bergman.rho z a))
  have hlog : Bergman.logSum Γ (Real.tanh (R / 2)) z = ∑' a, Γ.indicator (S.indicator F) a := by
    rw [indicator_indicator]
    exact tsum_subtype (Γ ∩ S) F
  have hcount : ∑' a, (Γ ∩ T).indicator (fun _ ↦ ENNReal.ofReal c) a ≤
      ENNReal.ofReal (N * c) := by
    rw [← tsum_subtype (Γ ∩ T) (fun _ ↦ ENNReal.ofReal c), ENNReal.tsum_set_const,
      ← hfin.cast_ncard_eq, ENNReal.ofReal_mul N.cast_nonneg, ENNReal.ofReal_natCast]
    gcongr
    exact_mod_cast Nat.le_floor hcard
  rw [FRS.Disc.discSum, tsum_subtype Γ (fun a ↦ ENNReal.ofReal (FRS.Disc.kap R z a)), hlog]
  refine le_trans (tsum_le_tsum fun a ↦ ?_)
    (tsum_add.trans_le (add_le_add le_rfl hcount))
  by_cases ha : a ∈ Γ
  · rw [indicator_of_mem ha, indicator_of_mem ha, ← indicator_indicator, indicator_of_mem ha]
    exact kap_le hz (hΓ.1 ha) hR
  · rw [indicator_of_notMem ha]
    exact zero_le

/-! ### The density condition -/

/-- The upper density gives a bound for `Bergman.logSum` for `r` close to `1`. -/
private theorem eventually_logSum_le {κ : ℝ}
    (h : Bergman.upperDensity Γ < ENNReal.ofReal κ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ z ∈ Bergman.disc,
      Bergman.logSum Γ r z ≤ ENNReal.ofReal (κ * Real.log (1 / (1 - r))) := by
  have h1 : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  filter_upwards [eventually_lt_of_limsup_lt h, h1] with r hr hr1 z hz
  have hL : 0 < Real.log (1 / (1 - r)) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by linarith [hr1.2])]
    linarith [hr1.1]
  rw [ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.2 hL).ne') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul' hL.le] at hr
  exact (le_iSup₂ (f := fun z (_ : z ∈ Bergman.disc) ↦ Bergman.logSum Γ r z) z hz).trans hr.le

private theorem eventually_le_log_one_div (M : ℝ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), M ≤ Real.log (1 / (1 - r)) := by
  have h : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (1 - Real.exp (-M)) 1 :=
    Ioo_mem_nhdsLT (by linarith [Real.exp_pos (-M)])
  filter_upwards [h] with r hr
  have h1 : 0 < 1 - r := by linarith [hr.2]
  have h2 := Real.log_le_log h1 (show 1 - r ≤ Real.exp (-M) by linarith [hr.1])
  rw [Real.log_exp] at h2
  rw [one_div, Real.log_inv]
  linarith

/-- **Steps C4 to C6.** If the upper density of a separated sequence is less than `κ`, then the
density condition of `FRS.Disc` holds for the weight `discWeight κ` at arbitrarily large radii. -/
private theorem exists_discSum_le_discMass {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hΓ : FRS.Disc.Sep δ Γ) (h : Bergman.upperDensity Γ < ENNReal.ofReal κ) :
    ∃ ε > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, ∀ z ∈ Bergman.disc, FRS.Disc.discSum R Γ z ≤
      ENNReal.ofReal (1 - ε) * FRS.Disc.discMass R (κ.toNNReal • FRS.areaDisc) z := by
  obtain ⟨κ', hκ'0, hκ'1, hκ'2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hκ' : κ' < κ := (ENNReal.ofReal_lt_ofReal_iff hκ).1 hκ'2
  have := Real.pi_pos
  refine ⟨(κ - κ') / (2 * κ), div_pos (by linarith) (by positivity), fun R₀ ↦ ?_⟩
  obtain ⟨B, hB0, hB⟩ := exists_discSum_le hδ
  set m := (κ + κ') / 2 with hm
  set M := (B + m * (Real.log 2 + 1 / Real.pi)) / (m - κ')
  set R₁ := max R₀ 1
  have h1 : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (max 0 (Real.tanh (R₁ / 2))) 1 :=
    Ioo_mem_nhdsLT (max_lt one_pos (Real.tanh_lt_one _))
  obtain ⟨r, hr1, hrS, hrM⟩ :=
    (h1.and ((eventually_logSum_le hκ'1).and (eventually_le_log_one_div M))).exists
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr1.1
  have hrI : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1.2⟩
  set R := 2 * Real.artanh r with hR
  have ht : Real.tanh (R / 2) = r := by
    rw [hR, mul_div_cancel_left₀ _ two_ne_zero, Real.tanh_artanh hrI]
  have hRR : R₁ ≤ R := by
    have := Real.artanh_le_artanh (Real.neg_one_lt_tanh (R₁ / 2)) hr1.2
      ((le_max_right _ _).trans hr1.1.le)
    rw [Real.artanh_tanh] at this
    linarith
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hRR
  refine ⟨R, (le_max_left _ _).trans hRR, fun z hz ↦ ?_⟩
  have hlow := le_discMass_discWeight hκ.le hR1 hz
  rw [ht] at hlow
  have hS := hB Γ hΓ z hz R (by linarith)
  rw [ht] at hS
  have hε : 0 ≤ 1 - (κ - κ') / (2 * κ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  refine le_trans (hS.trans (add_le_add (hrS z hz) le_rfl)) (le_trans ?_
    (mul_le_mul_right hlow _))
  set L₁ := Real.log (1 / (1 - r)) with hL₁
  have : 0 ≤ M := div_nonneg (add_nonneg hB0 (mul_nonneg (by linarith)
    (add_nonneg (Real.log_nonneg one_le_two) (by positivity)))) (by linarith)
  rw [← ENNReal.ofReal_add (mul_nonneg hκ'0 (this.trans hrM)) hB0, ← ENNReal.ofReal_mul hε]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL : L₁ - Real.log 2 ≤ Real.log (1 / (1 - r ^ 2)) := by
    have h3 : 0 < 1 - r := by linarith [hr1.2]
    have h4 : (1 : ℝ) - r ^ 2 = (1 - r) * (1 + r) := by ring
    have h5 := Real.log_le_log (by linarith : 0 < 1 + r) (by linarith [hr1.2] : 1 + r ≤ 2)
    rw [hL₁, h4, one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_mul h3.ne' (by linarith : (1 : ℝ) + r ≠ 0)]
    linarith
  have hml : (1 - (κ - κ') / (2 * κ)) * κ = m := by
    rw [hm]
    field_simp
    ring
  have e : (1 - (κ - κ') / (2 * κ)) *
      (κ * Real.log (1 / (1 - r ^ 2)) - κ / Real.pi) =
        m * (Real.log (1 / (1 - r ^ 2)) - 1 / Real.pi) := by
    rw [← hml]
    ring
  rw [e]
  have h6 : B + m * (Real.log 2 + 1 / Real.pi) ≤ L₁ * (m - κ') :=
    (div_le_iff₀ (by linarith)).1 hrM
  have h7 := mul_le_mul_of_nonneg_left hL (show 0 ≤ m by linarith)
  linarith

/-! ### The norms -/

private theorem enorm_wt_rpow (κ : ℝ) (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ Bergman.disc) {q : ℝ}
    (hq : 0 ≤ q) :
    ‖FRS.Disc.wt (discWeight κ) f z‖ₑ ^ q =
      ‖f z‖ₑ ^ q * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (κ * q)) := by
  have h := one_sub_sq_pos_of_mem hz
  have e : Real.exp (-discWeight κ z) = (1 - ‖z‖ ^ 2) ^ κ := by
    rw [discWeight, one_div, Real.log_inv, Real.rpow_def_of_pos h]
    ring_nf
  rw [FRS.Disc.wt, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq, e, ← ofReal_norm (_ : ℂ),
    ← ofReal_norm (((_ : ℝ)) : ℂ), Complex.norm_of_nonneg (Real.rpow_nonneg h.le _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h.le _) hq, ← Real.rpow_mul h.le,
    ofReal_norm]

private theorem eLpNorm_wt_cnt1 (hp : 0 < p) (hΓ : Γ ⊆ Bergman.disc) (hc : Γ.Countable)
    (c : ℂ → ℂ) :
    eLpNorm (FRS.Disc.wt (discWeight ((α + 1) / p)) c) (ENNReal.ofReal p) (FRS.Disc.cnt1 Γ) =
      Bergman.seqNorm p α Γ c := by
  rw [FRS.Disc.eLpNorm_cnt1 hc _ (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, Bergman.seqNorm]
  congr 1
  refine tsum_congr fun a ↦ ?_
  have ha := hΓ a.property
  have h := one_sub_sq_pos_of_mem ha
  rw [enorm_wt_rpow _ _ ha hp.le, div_mul_cancel₀ _ hp.ne', ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_mul h.le]
  congr 1
  rw [show α + 2 = (α + 1) + 1 by ring, Real.rpow_add_one h.ne' (α + 1)]
  ring

private theorem aestronglyMeasurable_disc {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Bergman.disc) :
    AEStronglyMeasurable f (volume.restrict Bergman.disc) :=
  hf.continuousOn.aestronglyMeasurable measurableSet_ball

private theorem eLpNorm_wt_dm1 (hp : 0 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Bergman.disc) :
    eLpNorm (FRS.Disc.wt (discWeight ((α + 1) / p)) f) (ENNReal.ofReal p) FRS.Disc.dm1 =
      Bergman.bergmanNorm p α f := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hfm := aestronglyMeasurable_disc hf
  have hwm : AEStronglyMeasurable (FRS.Disc.wt (discWeight ((α + 1) / p)) f)
      (volume.restrict Bergman.disc) :=
    ((hf.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (contDiffOn_discWeight _).continuousOn.neg.rexp)).aestronglyMeasurable measurableSet_ball :)
  have h1 : AEStronglyMeasurable (FRS.Disc.wt (discWeight ((α + 1) / p)) f) FRS.Disc.dm1 :=
    hwm.mono_ac (withDensity_absolutelyContinuous _ _)
  have h2 : AEStronglyMeasurable f (Bergman.weight α) :=
    hfm.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [Bergman.bergmanNorm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top h1,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top h2,
    ENNReal.toReal_ofReal hp.le, FRS.Disc.dm1, Bergman.weight,
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (hwm.eNorm.pow_const _),
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (hfm.eNorm.pow_const _)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have h := one_sub_sq_pos_of_mem hz
  simp only [Pi.mul_apply]
  rw [enorm_wt_rpow _ _ hz hp.le, div_mul_cancel₀ _ hp.ne', mul_left_comm,
    ← ENNReal.ofReal_mul (one_div_nonneg.2 h.le), mul_comm (ENNReal.ofReal _) (‖f z‖ₑ ^ p)]
  congr 2
  rw [Real.rpow_add_one h.ne']
  field_simp

/-! ### The interpolating sequences of the Bergman spaces -/

private theorem bergman_sufficiency (hp : 1 ≤ p) (hα : -1 < α) (hΓ : Γ ⊆ Bergman.disc)
    {δ : ℝ} (hδ : 0 < δ) (hsep : Bergman.SeparatedBy δ Γ)
    (h : Bergman.upperDensity Γ < ENNReal.ofReal ((α + 1) / p)) :
    Bergman.IsInterpolating p α Γ := by
  have hp0 : 0 < p := by linarith
  have hκ : 0 < (α + 1) / p := div_pos (by linarith) hp0
  have hS := sep_of_separatedBy hΓ hsep
  have hc := (FRS.Disc.Sep.locFin hδ hS).countable
  obtain ⟨ε, hε, hdens⟩ := exists_discSum_le_discMass hκ hδ hS h
  obtain ⟨R₀, hR₀⟩ := FRS.Disc.interp_of_discSum_le _ _ (Real.toNNReal_pos.2 hκ) δ ε hδ hε
  obtain ⟨R, hR, hz⟩ := hdens R₀
  obtain ⟨K, hK⟩ := hR₀ R hR
  intro c hcn
  rw [← eLpNorm_wt_cnt1 hp0 hΓ hc] at hcn
  obtain ⟨f, ⟨hfd, hfn⟩, hfv, -⟩ := hK _ _ (isDW_discWeight hκ.le) Γ hS hz (ENNReal.ofReal p)
    (by simpa using ENNReal.ofReal_le_ofReal hp) c hcn
  exact ⟨f, ⟨hfd, by rwa [← eLpNorm_wt_dm1 hp0 hfd]⟩, hfv⟩

/-- The interpolating sequences of the Bergman space `B^p_α`: the converse of Theorem 6.1. -/
theorem bergman_isInterpolating_iff (hp : 1 ≤ p) (hα : -1 < α) (hΓ : Γ ⊆ Bergman.disc) :
    Bergman.IsInterpolating p α Γ ↔ (∃ δ : ℝ, 0 < δ ∧ Bergman.SeparatedBy δ Γ) ∧
      Bergman.upperDensity Γ < ENNReal.ofReal ((α + 1) / p) :=
  ⟨Bergman.theorem6_1 hp hα hΓ, fun ⟨⟨_, hδ, hsep⟩, h⟩ ↦
    bergman_sufficiency hp hα hΓ hδ hsep h⟩

/-! ### Theorem 3.1 -/

private theorem exp_neg_discWeight (κ : ℝ) {z : ℂ} (hz : z ∈ Bergman.disc) :
    Real.exp (-discWeight κ z) = (1 - ‖z‖ ^ 2) ^ κ := by
  rw [discWeight, one_div, Real.log_inv, Real.rpow_def_of_pos (one_sub_sq_pos_of_mem hz)]
  ring_nf

private theorem diskSeqNormSq_lt_top_iff (hΓ : Γ ⊆ Bergman.disc) (c : ℂ → ℂ) :
    BOC.diskSeqNormSq (discWeight α) Γ c < ∞ ↔ Bergman.seqNorm 2 (α - 1) Γ c < ∞ := by
  have e : BOC.diskSeqNormSq (discWeight α) Γ c =
      ∑' a : Γ, ENNReal.ofReal (‖c a‖ ^ (2 : ℝ) * (1 - ‖(a : ℂ)‖ ^ 2) ^ (α - 1 + 2)) := by
    refine tsum_congr fun a ↦ ?_
    have h := one_sub_sq_pos_of_mem (hΓ a.property)
    rw [exp_neg_discWeight _ (hΓ a.property), Real.rpow_two,
      show α - 1 + 2 = α + 1 by ring, Real.rpow_add_one h.ne', mul_assoc]
  rw [e, Bergman.seqNorm, ENNReal.rpow_lt_top_iff_of_pos (by norm_num)]

private theorem memBergman_iff (f : ℂ → ℂ) :
    BOC.MemBergman (discWeight α) f ↔ Bergman.MemBergman 2 (α - 1) f := by
  refine and_congr_right fun hf ↦ ?_
  have hfm := aestronglyMeasurable_disc hf
  have h2 : AEStronglyMeasurable f (Bergman.weight (α - 1)) :=
    hfm.mono_ac (withDensity_absolutelyContinuous _ _)
  have e : BOC.bergmanNormSq (discWeight α) f = ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂Bergman.weight (α - 1) := by
    rw [Bergman.weight,
      lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (hfm.eNorm.pow_const _)]
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have h := one_sub_sq_pos_of_mem hz
    rw [Pi.mul_apply, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h.le _), exp_neg_discWeight _ hz,
      Real.rpow_sub_one h.ne', Real.rpow_two]
    congr 1
    ring
  rw [e, Bergman.bergmanNorm, show ENNReal.ofReal 2 = 2 from ENNReal.ofReal_ofNat 2,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (by simpa using h2)]
  rfl

private theorem discQuotient_eq_two_mul (r : ℝ) (z : ℂ) :
    discQuotient Γ r z =
      2 * (Bergman.logSum Γ r z / ENNReal.ofReal (Real.log (1 / (1 - r)))) := by
  rw [discQuotient, Bergman.logSum, ← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  have h : ∀ x : ℝ, ENNReal.ofReal (Real.log (1 / x ^ 2)) =
      2 * ENNReal.ofReal (Real.log (1 / x)) := fun x ↦ by
    rw [one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two, Nat.cast_ofNat, mul_neg]
  exact tsum_congr fun a ↦ h _

private theorem upperDensityDisc_eq_two_mul :
    upperDensityDisc Γ = 2 * Bergman.upperDensity Γ := by
  rw [upperDensityDisc, Bergman.upperDensity,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofNat_ne_top]
  congr 1
  funext r
  simp only [discQuotient_eq_two_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_iSup]

/-- **Theorem 3.1** (Seip). -/
theorem theorem3_1 (hα : 0 < α) (hΓ : Γ ⊆ Bergman.disc) :
    BOC.IsDiskInterpolating (discWeight α) Γ ↔
      BOC.IsDiskSeparated Γ ∧ upperDensityDisc Γ < ENNReal.ofReal α := by
  have h1 : BOC.IsDiskInterpolating (discWeight α) Γ ↔ Bergman.IsInterpolating 2 (α - 1) Γ := by
    simp only [BOC.IsDiskInterpolating, Bergman.IsInterpolating, diskSeqNormSq_lt_top_iff hΓ,
      memBergman_iff]
  have h2 : BOC.IsDiskSeparated Γ ↔ ∃ δ : ℝ, 0 < δ ∧ Bergman.SeparatedBy δ Γ := by
    simp only [BOC.IsDiskSeparated, Bergman.SeparatedBy, pseudoHyp_eq_rho]
    exact and_iff_right hΓ
  have h3 : upperDensityDisc Γ < ENNReal.ofReal α ↔
      Bergman.upperDensity Γ < ENNReal.ofReal ((α - 1 + 1) / 2) := by
    have e : ENNReal.ofReal α = 2 * ENNReal.ofReal ((α - 1 + 1) / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      ring_nf
    rw [upperDensityDisc_eq_two_mul, e,
      ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top]
  rw [h1, h2, h3]
  exact bergman_isInterpolating_iff one_le_two (by linarith) hΓ

/-! ### Theorem 3.2, sufficiency -/

private theorem goodDiskWeight_discWeight (hα : 0 ≤ α) : BOC.GoodDiskWeight (discWeight α) where
  contDiffOn := contDiffOn_discWeight α
  lap_nonneg z hz := by
    rw [lap_discWeight α hz]
    exact mul_nonneg hα (sq_nonneg _)
  invLap_bdd := ⟨α, fun _ hz ↦ (BOC.invLap_log_bergman α hz).le⟩

/-- The normalising constant of the kernel `ξ_r`. -/
private theorem xiConst_le {r : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) :
    BOC.xiConst r ≤ Real.log (1 / (1 - r)) + Real.log 3 := by
  have hr2 : (1 / 4 : ℝ) < r ^ 2 := by nlinarith
  have hr21 : r ^ 2 < 1 := by nlinarith
  have hmem : ∀ t ∈ Icc (1 / 4 : ℝ) (r ^ 2), 0 < t ∧ 0 < 1 - t := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ + (1 - t)⁻¹) volume (1 / 4) (r ^ 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hr2.le ?_
    exact (continuousOn_id.inv₀ fun t ht ↦ (hmem t ht).1.ne').add
      ((continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ (hmem t ht).2.ne')
  have hFTC : ∫ t in (1 / 4 : ℝ)..r ^ 2, (t⁻¹ + (1 - t)⁻¹) =
      (Real.log (r ^ 2) - Real.log (1 - r ^ 2)) -
        (Real.log (1 / 4) - Real.log (1 - 1 / 4)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.log t - Real.log (1 - t)) (fun t ht ↦ ?_) hg
    rw [uIcc_of_le hr2.le] at ht
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    refine ((Real.hasDerivAt_log (hmem t ht).1.ne').sub (h1.log (hmem t ht).2.ne')).congr_deriv ?_
    ring
  have hle : BOC.xiConst r ≤ ∫ t in (1 / 4 : ℝ)..r ^ 2, (t⁻¹ + (1 - t)⁻¹) := by
    rw [BOC.xiConst_eq hr hr1]
    refine intervalIntegral.integral_mono_on hr2.le
      ((BOC.continuousOn_xiDensity (by norm_num) hr21).intervalIntegrable_of_Icc hr2.le) hg
      fun t ht ↦ ?_
    obtain ⟨h0, h1⟩ := hmem t ht
    have h2 := Real.log_le_sub_one_of_pos (one_div_pos.2 h0)
    rw [BOC.xiDensity, div_le_iff₀ (pow_pos h1 2)]
    refine h2.trans_eq ?_
    have := h0.ne'
    have := h1.ne'
    field_simp
    ring
  have h3 : 0 < 1 - r := by linarith
  have h4 : 0 < 1 - r ^ 2 := by linarith
  have h5 : Real.log (r ^ 2) - Real.log (1 - r ^ 2) ≤ Real.log (1 / (1 - r)) := by
    rw [← Real.log_div (by positivity) h4.ne']
    refine Real.log_le_log (div_pos (by positivity) h4) ?_
    rw [div_le_div_iff₀ h4 h3]
    nlinarith [mul_nonneg h3.le (show 0 ≤ 1 + r - r ^ 2 by nlinarith)]
  have h6 : Real.log (1 / 4) - Real.log (1 - 1 / 4) = -Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
    norm_num
  rw [hFTC, h6] at hle
  linarith

/-- `ν ⋆ ξ_r` is the numerator of `discQuotient`, divided by the normalising constant. -/
private theorem nuConvXi_eq {r : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) (z : ℂ) :
    BOC.nuConvXi Γ r z =
      (∑' a : {a ∈ Γ | 1 / 2 < Bergman.rho z a ∧ Bergman.rho z a < r},
        ENNReal.ofReal (Real.log (1 / Bergman.rho z a ^ 2))) /
          ENNReal.ofReal (BOC.xiConst r) := by
  have hc := BOC.xiConst_pos hr hr1
  set S := {a | 1 / 2 < Bergman.rho z a ∧ Bergman.rho z a < r}
  set F : ℂ → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (Real.log (1 / Bergman.rho z a ^ 2))
  have e : (∑' a : {a ∈ Γ | 1 / 2 < Bergman.rho z a ∧ Bergman.rho z a < r}, F a) =
      ∑' a : Γ, S.indicator F a := by
    rw [tsum_subtype Γ (S.indicator F), indicator_indicator]
    exact tsum_subtype (Γ ∩ S) F
  rw [e, BOC.nuConvXi, ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  have hn : ‖BOC.mobius z a‖ = Bergman.rho z a := pseudoHyp_eq_rho z a
  rw [BOC.xi, BOC.xiRaw, hn, ENNReal.ofReal_div_of_pos hc, ENNReal.div_eq_inv_mul]
  congr 1
  by_cases ha : (a : ℂ) ∈ S
  · rw [indicator_of_mem ha]
    exact congrArg ENNReal.ofReal (ite_eq_left ha)
  · rw [indicator_of_notMem ha]
    exact (congrArg ENNReal.ofReal (ite_eq_right ha)).trans ENNReal.ofReal_zero

/-- Seip's lower density condition implies that `Γ` is dense for `discWeight α`. -/
private theorem isDiskDense_of_lt_lowerDensityDisc (hα : 0 < α)
    (h : ENNReal.ofReal α < lowerDensityDisc Γ) : BOC.IsDiskDense (discWeight α) Γ := by
  obtain ⟨α', _, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hα' : α < α' := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
  set δ := (α' - α) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h3 : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (1 / 2 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hrq, hrL⟩ := (h3.and ((eventually_lt_of_lt_liminf h2).and
    (eventually_le_log_one_div ((α + δ) * Real.log 3 / δ + 1)))).exists
  refine ⟨r, hr.1, hr.2, δ, hδ0, fun z hz ↦ ?_⟩
  set L := Real.log (1 / (1 - r))
  have h30 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h4 : 0 ≤ (α + δ) * Real.log 3 / δ :=
    div_nonneg (mul_nonneg (by linarith) h30.le) hδ0.le
  have hL : 0 < L := by linarith
  have hc := BOC.xiConst_pos hr.1 hr.2
  have hq : ENNReal.ofReal α' < discQuotient Γ r z :=
    hrq.trans_le (iInf₂_le (f := fun z (_ : z ∈ Bergman.disc) ↦ discQuotient Γ r z) z hz)
  have hS : ENNReal.ofReal (α' * L) ≤
      ∑' a : {a ∈ Γ | 1 / 2 < Bergman.rho z a ∧ Bergman.rho z a < r},
        ENNReal.ofReal (Real.log (1 / Bergman.rho z a ^ 2)) := by
    rw [ENNReal.ofReal_mul' hL.le]
    exact ENNReal.mul_le_of_le_div hq.le
  have h5 : (α + δ) * BOC.xiConst r < α' * L := by
    have h6 : (α + δ) * Real.log 3 < δ * L := by
      have := (div_lt_iff₀ hδ0).1 (show (α + δ) * Real.log 3 / δ < L by linarith)
      linarith
    have h7 := mul_le_mul_of_nonneg_left (xiConst_le hr.1 hr.2) (show 0 ≤ α + δ by linarith)
    have e : α' * L = (α + δ) * L + δ * L := by rw [hδ]; ring
    linarith
  rw [BOC.invLap, lap_discWeight α hz,
    show (1 - ‖z‖ ^ 2) ^ 2 * (α * (1 - ‖z‖ ^ 2)⁻¹ ^ 2) = α by
      have := (one_sub_sq_pos_of_mem hz).ne'
      field_simp,
    nuConvXi_eq hr.1 hr.2]
  refine lt_of_lt_of_le ?_ (ENNReal.div_le_div_right hS _)
  rw [← ENNReal.ofReal_div_of_pos hc,
    ENNReal.ofReal_lt_ofReal_iff (div_pos (mul_pos (by linarith) hL) hc), lt_div_iff₀ hc]
  exact h5

/-- **Theorem 3.2** (Seip), sufficiency. -/
theorem theorem3_2_sufficiency (hα : 0 < α) (hfin : IsFiniteUnionDiskSeparated Γ)
    (h : ∃ Γ' ⊆ Γ, BOC.IsDiskSeparated Γ' ∧ ENNReal.ofReal α < lowerDensityDisc Γ') :
    BOC.IsDiskSampling (discWeight α) Γ := by
  obtain ⟨Γ', hsub, hsep, hdens⟩ := h
  have hφ := goodDiskWeight_discWeight hα.le
  obtain ⟨A, _, hA, hAB⟩ := BOC.theorem3b _ hφ Γ' hsep (isDiskDense_of_lt_lowerDensityDisc hα hdens)
  obtain ⟨n, Γs, hΓs, hU⟩ := hfin
  choose B hB using fun i ↦ BOC.t3b_upper hφ (hΓs i)
  refine ⟨A, ∑ i, B i, hA, fun f hf ↦ ⟨?_, ?_⟩⟩
  · exact (hAB f hf).1.trans (tsum_mono_subtype (fun z ↦ ENNReal.ofReal
      (‖f z‖ ^ 2 * Real.exp (-discWeight α z) * (1 - ‖z‖ ^ 2))) hsub)
  · rw [BOC.diskSeqNormSq, hU]
    refine (tsum_iUnion_le (fun z ↦ ENNReal.ofReal
      (‖f z‖ ^ 2 * Real.exp (-discWeight α z) * (1 - ‖z‖ ^ 2))) Γs).trans ?_
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hB i f hf

end Tesi.Interpolation
