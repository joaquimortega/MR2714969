/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.Translations
import BeurlingDensity.CompactwiseLimits
import BeurlingDensity.Comparison
import BeurlingDensity.NonstrictDensity.StripAux
import BerndtssonOrtegaCerda.Plane.Averaged
import BeurlingDensity.Gaussian

/-!
# M08 — Nonstrict density conditions (Corollary 1, Proposition 4, Corollary 2)

Strip/rectangle construction of uniformly separated test sequences with prescribed uniform density
`1 / c`, bridge to `BOC.theorem2a` and `BOC.theorem2b` via smooth regularization, **Corollary 1**
(p. 258, with the citation/density swaps corrected, NOTEBOOK N-16), **Proposition 4** (pp. 258–259,
with explicit `IsFiniteUnionSeparated Γ`, NOTEBOOK N-17), and **Corollary 2** (p. 259).

See `blueprint/M08_NonstrictDensity.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### Section 2: Bridge to `BOC` and `p = 2` sufficiency -/

private lemma fockNorm_two_sq_eq_boc {ψ : ℂ → ℝ} (hψ : Continuous ψ) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    (fockNorm ψ 2 f) ^ 2 = BOC.fockNormSq (fun z ↦ 2 * ψ z) f := by
  have hg : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) volume :=
    hf.mul (Complex.continuous_ofReal.comp hψ.neg.rexp).aestronglyMeasurable
  simp only [fockNorm, show (2 : ℝ≥0∞) ≠ ∞ by norm_num, ↓reduceIte]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  congr 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, Real.rpow_two]
  dsimp only; congr 2; ring

private lemma seqNorm_two_sq_eq_boc (ψ : ℂ → ℝ) (Γ : Set ℂ) (a : ℂ → ℂ) :
    (seqNorm ψ 2 Γ a) ^ 2 = BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ a := by
  simp only [seqNorm, show (2 : ℝ≥0∞) ≠ ∞ by norm_num, ↓reduceIte, ENNReal.toReal_ofNat,
    one_div]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  refine tsum_congr fun γ ↦ ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  dsimp only; congr 1
  rw [Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, Real.rpow_two]
  congr 2; ring

private lemma memFock_two_iff_boc {ψ : ℂ → ℝ} (hψ : Continuous ψ) (f : ℂ → ℂ) :
    MemFock ψ 2 f ↔ BOC.MemFock (fun z ↦ 2 * ψ z) f := by
  constructor <;> rintro ⟨hd, hn⟩ <;> refine ⟨hd, ?_⟩
  · rw [← fockNorm_two_sq_eq_boc hψ hd.continuous.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hn
  · rw [← fockNorm_two_sq_eq_boc hψ hd.continuous.aestronglyMeasurable] at hn
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hn
    simp at hn

private lemma isInterpolating_two_iff_boc {ψ : ℂ → ℝ} (hψ : Continuous ψ) (Γ : Set ℂ) :
    IsInterpolating ψ 2 Γ ↔ BOC.IsInterpolating (fun z ↦ 2 * ψ z) Γ := by
  constructor <;> intro h a ha
  · have ha' : seqNorm ψ 2 Γ a < ∞ := by
      have hsq : (seqNorm ψ 2 Γ a) ^ 2 < ∞ := by rw [seqNorm_two_sq_eq_boc]; exact ha
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at hsq; simp at hsq
    obtain ⟨f, hf, hfa⟩ := h a ha'
    exact ⟨f, (memFock_two_iff_boc hψ f).1 hf, hfa⟩
  · have ha' : BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ a < ∞ := by
      rw [← seqNorm_two_sq_eq_boc]; exact ENNReal.pow_lt_top ha
    obtain ⟨f, hf, hfa⟩ := h a ha'
    exact ⟨f, (memFock_two_iff_boc hψ f).2 hf, hfa⟩

private lemma isSampling_two_iff_boc {ψ : ℂ → ℝ} (hψ : Continuous ψ) (Γ : Set ℂ) :
    IsSampling ψ 2 Γ ↔ BOC.IsSampling (fun z ↦ 2 * ψ z) Γ := by
  constructor
  · rintro ⟨C, hC, hS⟩
    refine ⟨(C ^ 2)⁻¹, C ^ 2, by positivity, fun h hh ↦ ?_⟩
    have hh' := (memFock_two_iff_boc hψ h).2 hh
    obtain ⟨h1, h2⟩ := hS h hh'
    have h1' := h1 (by norm_num)
    have hsq1 : ((C : ℝ≥0∞)⁻¹ * seqNorm ψ 2 Γ h) ^ 2 ≤ (fockNorm ψ 2 h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1' 2
    have hsq2 : (fockNorm ψ 2 h) ^ 2 ≤ ((C : ℝ≥0∞) * seqNorm ψ 2 Γ h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, fockNorm_two_sq_eq_boc hψ hh.1.continuous.aestronglyMeasurable,
      seqNorm_two_sq_eq_boc] at hsq1 hsq2
    have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC.ne'
    have hC_top : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hC2_0 : (C : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 hC0
    have hC2_top : (C : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hC_top
    constructor
    · rw [ENNReal.coe_inv (pow_ne_zero 2 hC.ne'), ENNReal.coe_pow]
      calc ((C : ℝ≥0∞) ^ 2)⁻¹ * BOC.fockNormSq (fun z ↦ 2 * ψ z) h
          ≤ ((C : ℝ≥0∞) ^ 2)⁻¹ * ((C : ℝ≥0∞) ^ 2 * BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ h) := by
            gcongr
        _ = BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ h := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hC2_0 hC2_top, one_mul]
    · rw [ENNReal.coe_pow]
      calc BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ h
          = (C : ℝ≥0∞) ^ 2 * (((C : ℝ≥0∞)⁻¹) ^ 2 * BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ h) := by
            rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hC0 hC_top, one_pow, one_mul]
        _ ≤ (C : ℝ≥0∞) ^ 2 * BOC.fockNormSq (fun z ↦ 2 * ψ z) h := by gcongr
  · rintro ⟨A, B, hA, hS⟩
    let C₀ : ℝ := max (Real.sqrt (A : ℝ)⁻¹) (max (Real.sqrt (B : ℝ)) 1)
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
    let C : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
    have hC_pos : 0 < C := hC₀_pos
    have hAC : (A : ℝ≥0∞)⁻¹ ≤ (C : ℝ≥0∞) ^ 2 := by
      rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_pow C.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal (p := A)]
      rw [← ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 hA)]
      apply ENNReal.ofReal_le_ofReal
      calc (A : ℝ)⁻¹ = (Real.sqrt (A : ℝ)⁻¹) ^ 2 := (Real.sq_sqrt (inv_nonneg.2 A.coe_nonneg)).symm
        _ ≤ C₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
    have hBC : (B : ℝ≥0∞) ≤ (C : ℝ≥0∞) ^ 2 := by
      rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_pow C.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal (p := B)]
      apply ENNReal.ofReal_le_ofReal
      calc (B : ℝ) = (Real.sqrt (B : ℝ)) ^ 2 := (Real.sq_sqrt B.coe_nonneg).symm
        _ ≤ C₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
            ((le_max_left _ _).trans (le_max_right _ _)) 2
    refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hS f ((memFock_two_iff_boc hψ f).1 hf)
    rw [← fockNorm_two_sq_eq_boc hψ hf.1.continuous.aestronglyMeasurable,
      ← seqNorm_two_sq_eq_boc] at h1 h2
    have hsq_low : (seqNorm ψ 2 Γ f) ^ 2 ≤ ((C : ℝ≥0∞) * fockNorm ψ 2 f) ^ 2 := by
      calc (seqNorm ψ 2 Γ f) ^ 2 ≤ (B : ℝ≥0∞) * (fockNorm ψ 2 f) ^ 2 := h2
        _ ≤ (C : ℝ≥0∞) ^ 2 * (fockNorm ψ 2 f) ^ 2 := by gcongr
        _ = ((C : ℝ≥0∞) * fockNorm ψ 2 f) ^ 2 := (mul_pow _ _ _).symm
    have hsq_up : (fockNorm ψ 2 f) ^ 2 ≤ ((C : ℝ≥0∞) * seqNorm ψ 2 Γ f) ^ 2 := by
      calc (fockNorm ψ 2 f) ^ 2
          = (A : ℝ≥0∞)⁻¹ * ((A : ℝ≥0∞) * (fockNorm ψ 2 f) ^ 2) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hA.ne')
              ENNReal.coe_ne_top, one_mul]
        _ ≤ (A : ℝ≥0∞)⁻¹ * (seqNorm ψ 2 Γ f) ^ 2 := by gcongr
        _ ≤ (C : ℝ≥0∞) ^ 2 * (seqNorm ψ 2 Γ f) ^ 2 := by gcongr
        _ = ((C : ℝ≥0∞) * seqNorm ψ 2 Γ f) ^ 2 := (mul_pow _ _ _).symm
    have hsqrt : ∀ a b : ℝ≥0∞, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b hab ↦ by
      have h := ENNReal.rpow_le_rpow hab (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← ENNReal.rpow_two a, ← ENNReal.rpow_two b, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num), ENNReal.rpow_one, ENNReal.rpow_one] at h
    refine ⟨fun _ ↦ ?_, hsqrt _ _ hsq_up⟩
    calc (C : ℝ≥0∞)⁻¹ * seqNorm ψ 2 Γ f ≤ (C : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * fockNorm ψ 2 f) := by
          gcongr; exact hsqrt _ _ hsq_low
      _ = fockNorm ψ 2 f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hC_pos.ne')
            ENNReal.coe_ne_top, one_mul]

private lemma nu_ball_eq_avgLap {ψ : ℂ → ℝ} {m M : ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hm : 0 < m)
    (hbounds : ∀ z, m ≤ paperLap ψ z ∧ paperLap ψ z ≤ M) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    let ν := volume.withDensity fun w ↦ ENNReal.ofReal (paperLap ψ w)
    2 * m ≤ BOC.avgLap (fun w ↦ 2 * ψ w) z r ∧
      (ν (ball z r)).toReal = (Real.pi * r ^ 2 / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r ∧
      ν (ball z r) ≠ ⊤ := by
  intro ν
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hlap_cont : Continuous (paperLap ψ) :=
    continuousOn_univ.mp (BOC.continuousOn_lap isOpen_univ hψ2.contDiffOn)
  have hint : IntegrableOn (paperLap ψ) (ball z r) :=
    (hlap_cont.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hν_eq : ν (ball z r) = ENNReal.ofReal (∫ w in ball z r, paperLap ψ w) := by
    rw [withDensity_apply _ measurableSet_ball, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun w ↦ hm.le.trans (hbounds w).1)]
  have hν_ne_top : ν (ball z r) ≠ ⊤ := by rw [hν_eq]; exact ENNReal.ofReal_ne_top
  have havg_eq : BOC.avgLap (fun w ↦ 2 * ψ w) z r =
      (2 / (Real.pi * r ^ 2)) * ∫ w in ball z r, paperLap ψ w := by
    unfold BOC.avgLap
    have heq : ∀ w, BOC.lap (fun u ↦ 2 * ψ u) w = 2 * paperLap ψ w := fun w ↦ by
      rw [BOC.lap_const_mul 2 (hψ2.contDiffAt), paperLap_eq_boc_lap]
    simp_rw [heq, integral_const_mul]
    ring
  have hlow : 2 * m ≤ BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
    rw [havg_eq]
    have hmono : ∫ _ in ball z r, m ≤ ∫ w in ball z r, paperLap ψ w :=
      setIntegral_mono_on integrableOn_const hint measurableSet_ball fun w _ ↦ (hbounds w).1
    rw [setIntegral_const, smul_eq_mul, measureReal_def, BOC.volume_ball_complex z hr.le,
      ENNReal.toReal_ofReal (by positivity)] at hmono
    calc 2 * m = (2 / (Real.pi * r ^ 2)) * (Real.pi * r ^ 2 * m) := by
          field_simp [Real.pi_pos.ne', hr.ne']
      _ ≤ (2 / (Real.pi * r ^ 2)) * ∫ w in ball z r, paperLap ψ w := by gcongr
  have htoReal : (ν (ball z r)).toReal =
      (Real.pi * r ^ 2 / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
    rw [hν_eq, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball
      fun w _ ↦ hm.le.trans (hbounds w).1), havg_eq]
    field_simp [Real.pi_pos.ne', hr.ne']
  exact ⟨hlow, htoReal, hν_ne_top⟩

/-- Sufficiency of `D^+_φ(Γ) < 2/π` for interpolation in `𝓕^2_φ` (via `BOC.theorem2a` = [1,
Theorem 2a] on the smooth mollification `2ψ`). -/
theorem isInterpolating_two_of_upperDensity_lt {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hd : upperDensity μ Γ < criticalDensity) :
    IsInterpolating φ 2 Γ := by
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, hGood, hdens⟩ := exists_smooth_mollification hφ one_pos
  set ν := volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)
  have hdν : upperDensity ν Γ < criticalDensity := by rwa [(hdens Γ).2]
  obtain ⟨b, hb1, hb2⟩ := exists_between hdν
  have hb_top : b ≠ ⊤ := (hb2.trans (by simp [criticalDensity] : criticalDensity < ⊤)).ne
  set η : ℝ := 2 / Real.pi - b.toReal
  have hη : 0 < η := by
    have hlt : b.toReal < 2 / Real.pi := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hb2
      simpa [criticalDensity, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi)] using this
    linarith
  have hb_eq : b = ENNReal.ofReal (2 / Real.pi - η) := by
    simp only [η, sub_sub_cancel, ENNReal.ofReal_toReal hb_top]
  have hev := eventually_lt_of_limsup_lt (hb_eq ▸ hb1)
  obtain ⟨r, hr, hr1⟩ := (hev.and (eventually_gt_atTop (1 : ℝ))).exists
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hthin : BOC.IsThinAvg (fun z ↦ 2 * ψ z) Γ := by
    refine ⟨r, hr_pos, Real.pi * m * η, by have := hφ.hm; positivity, fun z ↦ ?_⟩
    have hfin := BOC.IsSeparated.finite_inter_ball hsep z r
    refine ⟨hfin, ?_⟩
    obtain ⟨havg_ge, hν_toReal, hν_top⟩ := nu_ball_eq_avgLap hψ_cd hφ.hm hψ_lap z hr_pos
    have havg_pos : 0 < BOC.avgLap (fun w ↦ 2 * ψ w) z r := by linarith [hφ.hm]
    have hν_pos : 0 < (ν (ball z r)).toReal := by rw [hν_toReal]; positivity
    have hq_lt : densityQuot ν Γ r z < ENNReal.ofReal (2 / Real.pi - η) :=
      (le_iSup (fun w ↦ densityQuot ν Γ r w) z).trans_lt hr
    have hq_real : ((Γ ∩ ball z r).ncard : ℝ) / (ν (ball z r)).toReal < 2 / Real.pi - η := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hq_lt
      have henc : ((Γ ∩ ball z r).encard : ℝ≥0∞) = ENNReal.ofReal ((Γ ∩ ball z r).ncard : ℝ) := by
        rw [hfin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin,
          ENNReal.ofReal_natCast]
        simp
      rw [densityQuot, henc, ← ENNReal.ofReal_toReal hν_top,
        ← ENNReal.ofReal_div_of_pos hν_pos, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1.trans_eq (ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := b)]))
    have hdiv : ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 <
        (Real.pi / 2) * (2 / Real.pi - η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
      have h1 := mul_lt_mul_of_pos_right hq_real (by positivity :
        0 < Real.pi / 2 * BOC.avgLap (fun w ↦ 2 * ψ w) z r)
      have hEq : ((Γ ∩ ball z r).ncard : ℝ) / (ν (ball z r)).toReal *
          (Real.pi / 2 * BOC.avgLap (fun w ↦ 2 * ψ w) z r) =
          ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 := by
        rw [hν_toReal]; field_simp [Real.pi_pos.ne', hr_pos.ne', havg_pos.ne']
      rw [hEq] at h1; linarith
    have hrhs : (Real.pi / 2) * (2 / Real.pi - η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r ≤
        BOC.avgLap (fun w ↦ 2 * ψ w) z r - Real.pi * m * η := by
      have hexp : (Real.pi / 2) * (2 / Real.pi - η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r =
          BOC.avgLap (fun w ↦ 2 * ψ w) z r -
            (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
        field_simp [Real.pi_pos.ne']
      rw [hexp]
      have h2m : Real.pi * m * η ≤ (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
        calc Real.pi * m * η = (Real.pi * η / 2) * (2 * m) := by ring
          _ ≤ (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by gcongr
      linarith
    exact hdiv.trans_le hrhs
  have hI_boc : BOC.IsInterpolating (fun z ↦ 2 * ψ z) Γ :=
    BOC.theorem2a (fun z ↦ 2 * ψ z) hGood Γ hsep hthin
  have hI_ψ : IsInterpolating ψ 2 Γ :=
    (isInterpolating_two_iff_boc hψ_cd.continuous Γ).2 hI_boc
  refine (isInterpolating_iff_of_abs_sub_le (C := M) hφ.subharmonic.continuous.measurable
    hψ_cd.continuous.measurable (fun z ↦ ?_) 2 Γ).2 hI_ψ
  rw [abs_sub_comm, abs_of_nonneg (hψ_sub z).1]
  simpa only [one_pow, mul_one] using (hψ_sub z).2

/-- Sufficiency of `D^-_φ(Γ) > 2/π` for sampling in `𝓕^2_φ` (via `BOC.theorem2b` = [1,
Theorem 2b] on the smooth mollification `2ψ`). -/
theorem isSampling_two_of_lowerDensity_gt {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hd : criticalDensity < lowerDensity μ Γ) :
    IsSampling φ 2 Γ := by
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, hGood, hdens⟩ := exists_smooth_mollification hφ one_pos
  set ν := volume.withDensity fun z ↦ ENNReal.ofReal (paperLap ψ z)
  have hdν : criticalDensity < lowerDensity ν Γ := by rwa [(hdens Γ).1]
  obtain ⟨b, hb1, hb2⟩ := exists_between hdν
  have hb_top : b ≠ ⊤ := (hb2.trans_le le_top).ne
  set η : ℝ := b.toReal - 2 / Real.pi
  have hη : 0 < η := by
    have hgt : 2 / Real.pi < b.toReal := by
      have := ENNReal.toReal_strict_mono hb_top hb1
      simpa [criticalDensity, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi)] using this
    linarith
  have hb_eq : b = ENNReal.ofReal (2 / Real.pi + η) := by
    simp only [η, add_sub_cancel, ENNReal.ofReal_toReal hb_top]
  have hev := eventually_lt_of_lt_liminf (hb_eq ▸ hb2)
  obtain ⟨r, hr, hr1⟩ := (hev.and (eventually_gt_atTop (1 : ℝ))).exists
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hdense : BOC.IsDenseAvg (fun z ↦ 2 * ψ z) Γ := by
    refine ⟨r, hr_pos, Real.pi * m * η, by have := hφ.hm; positivity, fun z ↦ Or.inr ?_⟩
    have hfin := BOC.IsSeparated.finite_inter_ball hsep z r
    obtain ⟨havg_ge, hν_toReal, hν_top⟩ := nu_ball_eq_avgLap hψ_cd hφ.hm hψ_lap z hr_pos
    have havg_pos : 0 < BOC.avgLap (fun w ↦ 2 * ψ w) z r := by linarith [hφ.hm]
    have hν_pos : 0 < (ν (ball z r)).toReal := by rw [hν_toReal]; positivity
    have hq_gt : ENNReal.ofReal (2 / Real.pi + η) < densityQuot ν Γ r z :=
      hr.trans_le (iInf_le (fun w ↦ densityQuot ν Γ r w) z)
    have hq_real : 2 / Real.pi + η < ((Γ ∩ ball z r).ncard : ℝ) / (ν (ball z r)).toReal := by
      have henc : ((Γ ∩ ball z r).encard : ℝ≥0∞) = ENNReal.ofReal ((Γ ∩ ball z r).ncard : ℝ) := by
        rw [hfin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin,
          ENNReal.ofReal_natCast]
        simp
      have hq_top : densityQuot ν Γ r z ≠ ⊤ := by
        rw [densityQuot, henc, ← ENNReal.ofReal_toReal hν_top, ← ENNReal.ofReal_div_of_pos hν_pos]
        exact ENNReal.ofReal_ne_top
      have h1 := ENNReal.toReal_strict_mono hq_top hq_gt
      rw [densityQuot, henc, ← ENNReal.ofReal_toReal hν_top,
        ← ENNReal.ofReal_div_of_pos hν_pos, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hdiv : (Real.pi / 2) * (2 / Real.pi + η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r <
        ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 := by
      have h1 := mul_lt_mul_of_pos_right hq_real (by positivity :
        0 < Real.pi / 2 * BOC.avgLap (fun w ↦ 2 * ψ w) z r)
      have hEq : ((Γ ∩ ball z r).ncard : ℝ) / (ν (ball z r)).toReal *
          (Real.pi / 2 * BOC.avgLap (fun w ↦ 2 * ψ w) z r) =
          ((Γ ∩ ball z r).ncard : ℝ) / r ^ 2 := by
        rw [hν_toReal]; field_simp [Real.pi_pos.ne', hr_pos.ne', havg_pos.ne']
      rw [hEq] at h1; linarith
    have hlhs : BOC.avgLap (fun w ↦ 2 * ψ w) z r + Real.pi * m * η ≤
        (Real.pi / 2) * (2 / Real.pi + η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
      have hexp : (Real.pi / 2) * (2 / Real.pi + η) * BOC.avgLap (fun w ↦ 2 * ψ w) z r =
          BOC.avgLap (fun w ↦ 2 * ψ w) z r +
            (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
        field_simp [Real.pi_pos.ne']
      rw [hexp]
      have h2m : Real.pi * m * η ≤ (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by
        calc Real.pi * m * η = (Real.pi * η / 2) * (2 * m) := by ring
          _ ≤ (Real.pi * η / 2) * BOC.avgLap (fun w ↦ 2 * ψ w) z r := by gcongr
      linarith
    exact hlhs.trans_lt hdiv
  have hS_boc : BOC.IsSampling (fun z ↦ 2 * ψ z) Γ :=
    BOC.theorem2b (fun z ↦ 2 * ψ z) hGood Γ hsep hdense
  have hS_ψ : IsSampling ψ 2 Γ :=
    (isSampling_two_iff_boc hψ_cd.continuous Γ).2 hS_boc
  refine (isSampling_iff_of_abs_sub_le (C := M) hφ.subharmonic.continuous.measurable
    hψ_cd.continuous.measurable (fun z ↦ ?_) 2 Γ).2 hS_ψ
  rw [abs_sub_comm, abs_of_nonneg (hψ_sub z).1]
  simpa only [one_pow, mul_one] using (hψ_sub z).2

/-! ### Section 3: Corollary 1 -/

/-- **Corollary 1, sampling part (p. 258):** If `Γ` is a uniformly separated sampling sequence for
`𝓕^2_φ`, then `D^-_φ(Γ) ≥ 2/π`. -/
theorem corollary1_sampling {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hsep : IsSeparated Γ)
    (hS : IsSampling φ 2 Γ) :
    criticalDensity ≤ lowerDensity μ Γ := by
  have hstep : ∀ n : ℕ, ENNReal.ofReal (Real.pi / 2 + 1 / ((n : ℝ) + 1))⁻¹ ≤
      lowerDensity μ Γ := fun n ↦ by
    set c : ℝ := Real.pi / 2 + 1 / ((n : ℝ) + 1)
    have hc : 0 < c := by positivity
    obtain ⟨Λ, hsep_Λ, hlow_Λ, hup_Λ⟩ := exists_separated_with_density hφ hc
    have hlt : upperDensity μ Λ < criticalDensity := by
      rw [hup_Λ, criticalDensity, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have hc_gt : Real.pi / 2 < c := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        dsimp [c]; linarith
      calc c⁻¹ < (Real.pi / 2)⁻¹ := inv_strictAnti₀ (by positivity) hc_gt
        _ = 2 / Real.pi := by rw [inv_div]
    have hI_Λ := isInterpolating_two_of_upperDensity_lt hφ hsep_Λ hlt
    exact hlow_Λ ▸ (lemma4 hφ hI_Λ hsep hS).2
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.pi / 2 + 1 / ((n : ℝ) + 1))⁻¹)
      atTop (𝓝 criticalDensity) := by
    have ht : Tendsto (fun n : ℕ ↦ Real.pi / 2 + 1 / ((n : ℝ) + 1))
        atTop (𝓝 (Real.pi / 2)) := by
      simpa using (tendsto_const_nhds (x := Real.pi / 2)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hinv : Tendsto (fun n : ℕ ↦ (Real.pi / 2 + 1 / ((n : ℝ) + 1))⁻¹)
        atTop (𝓝 (2 / Real.pi)) := by
      simpa [inv_div] using ht.inv₀ (by positivity)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv
  exact le_of_tendsto' hlim hstep

/-- **Corollary 1, interpolating part (p. 258):** If `Γ` is an interpolating sequence for `𝓕^2_φ`,
then `D^+_φ(Γ) ≤ 2/π`. -/
theorem corollary1_interp {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hI : IsInterpolating φ 2 Γ) :
    upperDensity μ Γ ≤ criticalDensity := by
  have hstep : ∀ n : ℕ, upperDensity μ Γ ≤
      ENNReal.ofReal (Real.pi / 2 - 1 / ((n : ℝ) + 1))⁻¹ := fun n ↦ by
    set c : ℝ := Real.pi / 2 - 1 / ((n : ℝ) + 1)
    have h1n : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    have hc : 0 < c := by dsimp [c]; linarith [Real.pi_gt_three]
    obtain ⟨Λ, hsep_Λ, hlow_Λ, hup_Λ⟩ := exists_separated_with_density hφ hc
    have hgt : criticalDensity < lowerDensity μ Λ := by
      rw [hlow_Λ, criticalDensity, ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hc)]
      have hc_lt : c < Real.pi / 2 := by
        simp only [c]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) from by positivity]
      calc 2 / Real.pi = (Real.pi / 2)⁻¹ := by rw [inv_div]
        _ < c⁻¹ := inv_strictAnti₀ hc hc_lt
    have hS_Λ := isSampling_two_of_lowerDensity_gt hφ hsep_Λ hgt
    exact hup_Λ ▸ (lemma4 hφ hI hsep_Λ hS_Λ).1
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.pi / 2 - 1 / ((n : ℝ) + 1))⁻¹)
      atTop (𝓝 criticalDensity) := by
    have ht : Tendsto (fun n : ℕ ↦ Real.pi / 2 - 1 / ((n : ℝ) + 1))
        atTop (𝓝 (Real.pi / 2)) := by
      simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hinv : Tendsto (fun n : ℕ ↦ (Real.pi / 2 - 1 / ((n : ℝ) + 1))⁻¹)
        atTop (𝓝 (2 / Real.pi)) := by
      simpa [inv_div] using ht.inv₀ (by positivity)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv
  exact ge_of_tendsto' hlim hstep

/-! ### Section 4: Proposition 4 -/

private lemma prop4_pointwise_cs {Γ : Set ℂ} {φ_ε : ℂ → ℝ} {ε C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (f : ℂ → ℂ) (g : Γ → ℂ)
    (hg_sum : (∑' γ : Γ, ENNReal.ofReal ‖g γ‖) ≤ ENNReal.ofReal C₀) (z : ℂ)
    (hfz_enn : ENNReal.ofReal (‖f z‖ * Real.exp (-φ_ε z)) ≤
      ∑' γ : Γ, ENNReal.ofReal (‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) *
        Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2)))) :
    ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ_ε z)) ≤
      ENNReal.ofReal (C₀ ^ 2) * ∑' γ : Γ,
        ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
          Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := by
  set RHS := ENNReal.ofReal (C₀ ^ 2) * ∑' γ : Γ,
    ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2))
  have hfin_cs : ∀ s : Finset Γ,
      ∑ γ ∈ s, ENNReal.ofReal (‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) *
        Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2))) ≤ RHS ^ (1 / 2 : ℝ) := fun s ↦ by
    let u : Γ → ℝ := fun γ ↦ Real.sqrt ‖g γ‖
    let v : Γ → ℝ := fun γ ↦
      Real.sqrt ‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) * Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2))
    have huv : ∀ γ, u γ * v γ =
        ‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) * Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2)) := fun γ ↦ by
      dsimp [u, v]; rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hu_sq : ∑ γ ∈ s, u γ ^ 2 ≤ C₀ := by
      have h1 : (∑ γ ∈ s, ENNReal.ofReal ‖g γ‖) ≤ ENNReal.ofReal C₀ :=
        (sum_le_tsum s).trans hg_sum
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _),
        ENNReal.ofReal_le_ofReal_iff hC₀] at h1
      refine le_trans (Finset.sum_le_sum fun γ _ ↦ ?_) h1
      dsimp [u]; rw [Real.sq_sqrt (norm_nonneg _)]
    have hg_pt : ∀ γ : Γ, ‖g γ‖ ≤ C₀ := fun γ ↦ by
      have h1 : ENNReal.ofReal ‖g γ‖ ≤ ENNReal.ofReal C₀ :=
        (le_tsum (fun x ↦ ENNReal.ofReal ‖g x‖) γ).trans hg_sum
      rwa [ENNReal.ofReal_le_ofReal_iff hC₀] at h1
    have hv_sq : ∑ γ ∈ s, v γ ^ 2 ≤ C₀ *
        ∑ γ ∈ s, (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun γ _ ↦ ?_
      dsimp [v]
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _), mul_pow, mul_pow, ← Real.exp_natCast_mul,
        ← Real.exp_natCast_mul, norm_sub_rev (γ : ℂ) z]
      have heq : ‖f γ‖ ^ 2 * Real.exp (((2 : ℕ) : ℝ) * -φ_ε γ) *
            Real.exp (((2 : ℕ) : ℝ) * (-ε * ‖z - (γ : ℂ)‖ ^ 2)) =
          ‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2) := by
        push_cast; congr 2 <;> ring_nf
      rw [heq]
      exact mul_le_mul_of_nonneg_right (hg_pt γ) (by positivity)
    have hsq_real : (∑ γ ∈ s, u γ * v γ) ^ 2 ≤ C₀ ^ 2 *
        ∑ γ ∈ s, (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := by
      calc (∑ γ ∈ s, u γ * v γ) ^ 2
          ≤ (∑ γ ∈ s, u γ ^ 2) * (∑ γ ∈ s, v γ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s u v
        _ ≤ C₀ * (C₀ * ∑ γ ∈ s, (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
              Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2))) :=
            mul_le_mul hu_sq hv_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hC₀
        _ = C₀ ^ 2 * ∑ γ ∈ s, (‖f γ‖ ^ 2 * Real.exp (-2 * φ_ε γ) *
              Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := by ring
    have hsq_enn : (∑ γ ∈ s, ENNReal.ofReal (u γ * v γ)) ^ 2 ≤ RHS := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun γ _ ↦ by rw [huv]; positivity),
        ← ENNReal.ofReal_pow (Finset.sum_nonneg fun γ _ ↦ by rw [huv]; positivity)]
      refine (ENNReal.ofReal_le_ofReal hsq_real).trans ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      dsimp only [RHS]; gcongr
      exact sum_le_tsum s
    have hpow := ENNReal.rpow_le_rpow hsq_enn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
      ENNReal.rpow_one] at hpow
    simpa only [huv] using hpow
  have htsum_le : ∑' γ : Γ, ENNReal.ofReal (‖g γ‖ * (‖f γ‖ * Real.exp (-φ_ε γ) *
        Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2))) ≤ RHS ^ (1 / 2 : ℝ) :=
    CompleteLattice.summable.tsum_le_of_sum_le hfin_cs
  have hfz_sq := pow_le_pow_left₀ zero_le (hfz_enn.trans htsum_le) 2
  rw [← ENNReal.rpow_two (RHS ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
    ← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_natCast_mul] at hfz_sq
  simpa only [show ((2 : ℕ) : ℝ) * (-φ_ε z) = -2 * φ_ε z by ring] using hfz_sq

private lemma isSampling_two_of_pp_and_lower {φ : ℂ → ℝ} {Γ : Set ℂ} {C_PP K : ℝ≥0}
    (hPP : ∀ f : ℂ → ℂ, MemFock φ 2 f → seqNorm φ 2 Γ f ≤ C_PP * fockNorm φ 2 f)
    (hlow : ∀ f : ℂ → ℂ, MemFock φ 2 f → fockNorm φ 2 f ≤ K * seqNorm φ 2 Γ f) :
    IsSampling φ 2 Γ := by
  let C : ℝ≥0 := max (max C_PP 1) K
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos ((le_max_right C_PP 1).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun f hf ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
  · calc (C : ℝ≥0∞)⁻¹ * seqNorm φ 2 Γ f
        ≤ ((max C_PP 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * seqNorm φ 2 Γ f := by gcongr; exact le_max_left _ _
      _ ≤ ((max C_PP 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * (C_PP * fockNorm φ 2 f) := by gcongr; exact hPP f hf
      _ ≤ ((max C_PP 1 : ℝ≥0) : ℝ≥0∞)⁻¹ * ((max C_PP 1 : ℝ≥0) * fockNorm φ 2 f) := by
          gcongr; exact le_max_left _ _
      _ = fockNorm φ 2 f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel
            (ENNReal.coe_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_right _ _)).ne')
            ENNReal.coe_ne_top, one_mul]
  · exact (hlow f hf).trans (mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.2 (le_max_right _ _)) zero_le)

/-- Modulus of the Gaussian twist `f w * exp (2 ε z̄ w - ε |z|²)` against the weight
`exp (-φ w)`. -/
private lemma norm_mul_cexp_twist_mul_exp (φ : ℂ → ℝ) (ε : ℝ) (f : ℂ → ℂ) (z w : ℂ) :
    ‖f w * Complex.exp (2 * (ε : ℂ) * conj z * w - (ε : ℂ) * (‖z‖ ^ 2 : ℝ))‖ *
        Real.exp (-φ w) =
      ‖f w‖ * Real.exp (-(φ w - ε * ‖w‖ ^ 2)) * Real.exp (-ε * ‖w - z‖ ^ 2) := by
  have hre : (2 * (ε : ℂ) * conj z * w - (ε : ℂ) * (‖z‖ ^ 2 : ℝ)).re =
      ε * (‖w‖ ^ 2 - ‖w - z‖ ^ 2) := by
    have hnorm_id : 2 * (conj z * w).re - ‖z‖ ^ 2 = ‖w‖ ^ 2 - ‖w - z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have hsub_re : (2 * (ε : ℂ) * conj z * w - (ε : ℂ) * (‖z‖ ^ 2 : ℝ)).re =
        ε * (2 * (conj z * w).re - ‖z‖ ^ 2) := by
      have hmul_eq : 2 * (ε : ℂ) * conj z * w = ((2 * ε : ℝ) : ℂ) * (conj z * w) := by
        push_cast; ring
      rw [hmul_eq, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.ofReal_re]
      ring
    rw [hsub_re, hnorm_id]
  rw [norm_mul, Complex.norm_exp, hre, mul_assoc, ← Real.exp_add]
  have hexp : ε * (‖w‖ ^ 2 - ‖w - z‖ ^ 2) + -φ w =
      -(φ w - ε * ‖w‖ ^ 2) + -ε * ‖w - z‖ ^ 2 := by ring
  rw [hexp, Real.exp_add, mul_assoc]

/-- The Gaussian twist of `f` (with `‖f‖ e^{-(φ - ε|·|²)}` bounded) lies in `𝓕^∞_φ`. -/
private lemma memFock_top_twist {φ : ℂ → ℝ} {ε B : ℝ} (hε0 : 0 < ε) (hB_nn : 0 ≤ B)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ)
    (hB_pt : ∀ w, ‖f w‖ * Real.exp (-(φ w - ε * ‖w‖ ^ 2)) ≤ B) :
    MemFock φ ∞
      (fun w ↦ f w * Complex.exp (2 * (ε : ℂ) * conj z * w - (ε : ℂ) * (‖z‖ ^ 2 : ℝ))) := by
  refine ⟨hf.mul (((differentiable_id.const_mul _).sub_const _).cexp), ?_⟩
  simp only [fockNorm, ↓reduceIte]
  refine (iSup_le fun w ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt (ENNReal.ofReal_lt_top (r := B))
  rw [norm_mul_cexp_twist_mul_exp φ ε f z w]
  have hexp1 : Real.exp (-ε * ‖w - z‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hε0, sq_nonneg ‖w - z‖])
  calc ‖f w‖ * Real.exp (-(φ w - ε * ‖w‖ ^ 2)) * Real.exp (-ε * ‖w - z‖ ^ 2)
      ≤ B * 1 := mul_le_mul (hB_pt w) hexp1 (Real.exp_pos _).le hB_nn
    _ = B := mul_one B

/-- Pointwise estimate from an `ℓ¹` reproducing formula: `|f z| e^{-(φ - ε|·|²)(z)}` is bounded
by a weighted sum over `Γ` of the Gaussian-damped values of `f`. -/
private lemma ofReal_norm_mul_exp_le_tsum {φ : ℂ → ℝ} {Γ : Set ℂ} {ε B : ℝ} (hε0 : 0 < ε)
    (hB_nn : 0 ≤ B) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hB_pt : ∀ w, ‖f w‖ * Real.exp (-(φ w - ε * ‖w‖ ^ 2)) ≤ B) (g : Γ → ℂ)
    (hg_sum : (∑' γ : Γ, ENNReal.ofReal ‖g γ‖) ≠ ⊤) (z : ℂ)
    (hg_rep : ∀ h : ℂ → ℂ, MemFock φ ∞ h →
      h z * (Real.exp (-φ z) : ℂ) = ∑' γ : Γ, g γ * h γ * (Real.exp (-φ γ) : ℂ)) :
    ENNReal.ofReal (‖f z‖ * Real.exp (-(φ z - ε * ‖z‖ ^ 2))) ≤ ∑' γ : Γ,
      ENNReal.ofReal (‖g γ‖ * (‖f γ‖ * Real.exp (-(φ γ - ε * ‖(γ : ℂ)‖ ^ 2)) *
        Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2))) := by
  set h : ℂ → ℂ := fun w ↦
    f w * Complex.exp (2 * (ε : ℂ) * conj z * w - (ε : ℂ) * (‖z‖ ^ 2 : ℝ)) with hh
  have h_norm := norm_mul_cexp_twist_mul_exp φ ε f z
  have hterm : ∀ γ : Γ, ‖g γ * h γ * (Real.exp (-φ γ) : ℂ)‖ =
      ‖g γ‖ * (‖f γ‖ * Real.exp (-(φ γ - ε * ‖(γ : ℂ)‖ ^ 2)) *
        Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2)) := fun γ ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_assoc, hh]
    simp only [h_norm]
  have hsumm_g : Summable (fun γ : Γ ↦ ‖g γ‖) := by
    simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hg_sum
  have hexp1 : ∀ γ : Γ, Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2) ≤ 1 := fun γ ↦
    Real.exp_le_one_iff.2 (by nlinarith [hε0, sq_nonneg ‖(γ : ℂ) - z‖])
  have hsumm_term : Summable (fun γ : Γ ↦ ‖g γ * h γ * (Real.exp (-φ γ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ ?_) (hsumm_g.mul_right B)
    rw [hterm γ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (hexp1 γ) |>.trans (hB_pt γ)) (norm_nonneg _)
  have hz_eq : ‖f z‖ * Real.exp (-(φ z - ε * ‖z‖ ^ 2)) = ‖h z * (Real.exp (-φ z) : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hh]
    simp only [h_norm]; simp
  have hfz_le : ‖f z‖ * Real.exp (-(φ z - ε * ‖z‖ ^ 2)) ≤ ∑' γ : Γ,
      ‖g γ‖ * (‖f γ‖ * Real.exp (-(φ γ - ε * ‖(γ : ℂ)‖ ^ 2)) *
        Real.exp (-ε * ‖(γ : ℂ) - z‖ ^ 2)) := by
    rw [hz_eq, hg_rep h (memFock_top_twist hε0 hB_nn hf z hB_pt)]
    exact (norm_tsum_le_tsum_norm hsumm_term).trans_eq (tsum_congr hterm)
  exact (ENNReal.ofReal_le_ofReal hfz_le).trans_eq (ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ by positivity) (hsumm_term.congr hterm))

/-- Gaussian integral of a countable sum of translated Gaussians. -/
private lemma lintegral_tsum_gauss {Γ : Set ℂ} [Countable Γ] {a : Γ → ℝ} (ha : ∀ γ, 0 ≤ a γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z : ℂ, ∑' γ : Γ, ENNReal.ofReal (a γ * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) =
      (∑' γ : Γ, ENNReal.ofReal (a γ)) * ENNReal.ofReal (Real.pi / (2 * ε)) := by
  rw [lintegral_tsum (f := fun (γ : Γ) (z : ℂ) ↦
    ENNReal.ofReal (a γ * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)))
    fun γ ↦ (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).aemeasurable,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun γ ↦ ?_
  have heq : (fun z : ℂ ↦ ENNReal.ofReal (a γ * Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2))) =
      fun z ↦ ENNReal.ofReal (a γ) *
        ENNReal.ofReal (Real.exp (-(2 * ε) * ‖z - (γ : ℂ)‖ ^ 2)) := by
    ext z
    rw [ENNReal.ofReal_mul (ha γ),
      show -2 * ε * ‖z - (γ : ℂ)‖ ^ 2 = -(2 * ε) * ‖z - (γ : ℂ)‖ ^ 2 by ring]
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exp_neg_mul_normSq (2 * ε) (by positivity) γ]

/-- Integrating a pointwise estimate `|f z|² e^{-2ψ z} ≤ C₀² Σ_γ |f γ|² e^{-2ψ γ} e^{-2ε|z-γ|²}`
gives `‖f‖ ≤ C₀ √(π / 2ε) ‖f|_Γ‖` in `𝓕^2_ψ`. -/
private lemma fockNorm_two_le_of_pointwise {ψ : ℂ → ℝ} (hψ : Continuous ψ) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) {Γ : Set ℂ} [Countable Γ] {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀)
    (hε : 0 < ε)
    (hpt : ∀ z : ℂ, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * ψ z)) ≤
      ENNReal.ofReal (C₀ ^ 2) * ∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * ψ γ) *
        Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2))) :
    fockNorm ψ 2 f ≤ ENNReal.ofReal (C₀ * Real.sqrt (Real.pi / (2 * ε))) * seqNorm ψ 2 Γ f := by
  have hK : 0 ≤ C₀ * Real.sqrt (Real.pi / (2 * ε)) := by positivity
  have hnorm_sq : (fockNorm ψ 2 f) ^ 2 ≤
      ENNReal.ofReal (C₀ * Real.sqrt (Real.pi / (2 * ε))) ^ 2 * (seqNorm ψ 2 Γ f) ^ 2 := by
    rw [fockNorm_two_sq_eq_boc hψ hf, seqNorm_two_sq_eq_boc]
    have hfock_eq : BOC.fockNormSq (fun z ↦ 2 * ψ z) f =
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * ψ z)) := by
      refine lintegral_congr fun z ↦ ?_; rw [show -(2 * ψ z) = -2 * ψ z by ring]
    have hseq_eq : (∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * ψ γ))) =
        BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ f := by
      refine tsum_congr fun γ ↦ ?_; rw [show -2 * ψ γ = -(2 * ψ γ) by ring]
    have hconst_eq : ENNReal.ofReal (C₀ ^ 2) * ENNReal.ofReal (Real.pi / (2 * ε)) =
        ENNReal.ofReal (C₀ * Real.sqrt (Real.pi / (2 * ε))) ^ 2 := by
      rw [← ENNReal.ofReal_pow hK, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc BOC.fockNormSq (fun z ↦ 2 * ψ z) f
        = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * ψ z)) := hfock_eq
      _ ≤ ∫⁻ z, ENNReal.ofReal (C₀ ^ 2) * ∑' γ : Γ,
            ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * ψ γ) *
              Real.exp (-2 * ε * ‖z - (γ : ℂ)‖ ^ 2)) := lintegral_mono hpt
      _ = ENNReal.ofReal (C₀ ^ 2) * ((∑' γ : Γ, ENNReal.ofReal (‖f γ‖ ^ 2 * Real.exp (-2 * ψ γ))) *
            ENNReal.ofReal (Real.pi / (2 * ε))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_tsum_gauss (a := fun γ : Γ ↦ ‖f γ‖ ^ 2 * Real.exp (-2 * ψ γ))
              (fun _ ↦ by positivity) hε]
      _ = ENNReal.ofReal (C₀ * Real.sqrt (Real.pi / (2 * ε))) ^ 2 *
            BOC.seqNormSq (fun z ↦ 2 * ψ z) Γ f := by
          rw [hseq_eq, ← hconst_eq]; ring
  have hpow := ENNReal.rpow_le_rpow hnorm_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  exact hpow

private lemma prop4_top {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {Γ : Set ℂ} (hfin : IsFiniteUnionSeparated Γ)
    (hS : IsSampling φ ∞ Γ) {ε : ℝ} (hε0 : 0 < ε) (hεm : ε < m) :
    IsSampling (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 Γ := by
  obtain ⟨ν_ε, hν_ε, _⟩ := exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm
  obtain ⟨C_PP, hPP⟩ := plancherel_polya hν_ε hfin (p := 2) (by norm_num) (by norm_num)
  obtain ⟨n_u, Γs, hsep_s, rfl⟩ := hfin
  have : Countable ↥(⋃ i, Γs i) :=
    (Set.countable_iUnion fun i ↦ BOC.IsSeparated.countable (hsep_s i)).to_subtype
  have hfin_ball : ∀ R : ℝ, ((⋃ i, Γs i) ∩ ball 0 R).Finite := fun R ↦ by
    rw [Set.iUnion_inter]
    exact Set.finite_iUnion fun i ↦ BOC.IsSeparated.finite_inter_ball (hsep_s i) 0 R
  obtain ⟨C₀, hC₀_pos, hS_zero⟩ := (isSampling_top_iff_zero hφ _).1 hS
  have hrep := exists_l1_reproducing_of_isSamplingZero hφ hfin_ball hS_zero
  obtain ⟨C₁, hC₁_pos, hpt1⟩ := lemma1_pointwise (M - ε) (sub_pos.2 (hεm.trans_le hφ.hmM))
  have hlow_bd : ∀ f : ℂ → ℂ, MemFock (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 f →
      fockNorm (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 f ≤
        ENNReal.ofReal ((C₀ : ℝ) * Real.sqrt (Real.pi / (2 * ε))) *
          seqNorm (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 (⋃ i, Γs i) f := fun f hf ↦ by
    obtain ⟨B, hB_nn, hB_pt⟩ : ∃ B : ℝ, 0 ≤ B ∧
        ∀ w : ℂ, ‖f w‖ * Real.exp (-(φ w - ε * ‖w‖ ^ 2)) ≤ B := by
      refine ⟨C₁ * (fockNorm (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 f).toReal, by positivity, fun w ↦ ?_⟩
      have h1 := hpt1 _ ν_ε (m - ε) hν_ε 2 (by norm_num) f hf w
      rwa [← ENNReal.ofReal_toReal hf.2.ne, ← ENNReal.ofReal_mul hC₁_pos.le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    refine fockNorm_two_le_of_pointwise hν_ε.subharmonic.continuous
      hf.1.continuous.aestronglyMeasurable C₀.coe_nonneg hε0 fun z ↦ ?_
    obtain ⟨g, hg_sum, hg_rep⟩ := hrep z
    exact prop4_pointwise_cs (φ_ε := fun z ↦ φ z - ε * ‖z‖ ^ 2) C₀.coe_nonneg f g
      (by simpa using hg_sum) z
      (ofReal_norm_mul_exp_le_tsum (φ := φ) hε0 hB_nn hf.1 hB_pt g
        (hg_sum.trans_lt ENNReal.coe_lt_top).ne z hg_rep)
  let K : ℝ≥0 := ⟨(C₀ : ℝ) * Real.sqrt (Real.pi / (2 * ε)), by positivity⟩
  refine isSampling_two_of_pp_and_lower (K := K) hPP fun f hf ↦ (hlow_bd f hf).trans_eq ?_
  exact congrArg (· * _) (ENNReal.ofReal_coe_nnreal (p := K))

/-- If `f ∈ 𝓕^∞_ψ` with `ψ` continuous, then `f ∈ 𝓕^p_{ψ + ε|·|²}` for `1 ≤ p < ∞`. -/
private lemma memFock_add_quadratic_of_top {ψ : ℂ → ℝ} (hψ : Continuous ψ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_inf : p ≠ ∞) {f : ℂ → ℂ} (hf : MemFock ψ ∞ f) :
    MemFock (fun z ↦ ψ z + ε * ‖z‖ ^ 2) p f := by
  refine ⟨hf.1, ?_⟩
  simp only [fockNorm, hp_inf, ↓reduceIte]
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_inf
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hψ_tilde_cont : Continuous (fun z ↦ ψ z + ε * ‖z‖ ^ 2) :=
    hψ.add (continuous_const.mul (continuous_norm.pow 2))
  have hg_meas : AEStronglyMeasurable
      (fun z ↦ f z * (Real.exp (-(ψ z + ε * ‖z‖ ^ 2)) : ℂ)) volume :=
    (hf.1.continuous.mul
      (Complex.continuous_ofReal.comp hψ_tilde_cont.neg.rexp)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hg_meas]
  set B : ℝ := (fockNorm ψ ∞ f).toReal
  have hB : ∀ z : ℂ, ‖f z‖ * Real.exp (-ψ z) ≤ B := fun z ↦ by
    have hle : ENNReal.ofReal (‖f z‖ * Real.exp (-ψ z)) ≤ fockNorm ψ ∞ f := by
      simp only [fockNorm, ↓reduceIte]
      exact le_iSup (fun w ↦ ENNReal.ofReal (‖f w‖ * Real.exp (-ψ w))) z
    have h1 := ENNReal.toReal_mono hf.2.ne hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hlint : ∫⁻ z, ‖f z * (Real.exp (-(ψ z + ε * ‖z‖ ^ 2)) : ℂ)‖ₑ ^ p.toReal ≤
      ENNReal.ofReal (B ^ p.toReal) * ENNReal.ofReal (Real.pi / (p.toReal * ε)) := by
    calc ∫⁻ z, ‖f z * (Real.exp (-(ψ z + ε * ‖z‖ ^ 2)) : ℂ)‖ₑ ^ p.toReal
        ≤ ∫⁻ z : ℂ, ENNReal.ofReal (B ^ p.toReal) *
            ENNReal.ofReal (Real.exp (-(p.toReal * ε) * ‖z - (0 : ℂ)‖ ^ 2)) := by
          refine lintegral_mono fun z ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, sub_zero]
          have hexp : Real.exp (-(p.toReal * ε) * ‖z‖ ^ 2) =
              Real.exp (-ε * ‖z‖ ^ 2 * p.toReal) := by congr 1; ring
          have hexp2 : Real.exp (-(ψ z + ε * ‖z‖ ^ 2) * p.toReal) =
              Real.exp (-ψ z * p.toReal) * Real.exp (-ε * ‖z‖ ^ 2 * p.toReal) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp, hexp2, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [Real.exp_mul, ← Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le]
          exact Real.rpow_le_rpow (by positivity) (hB z) hq.le
      _ = ENNReal.ofReal (B ^ p.toReal) *
            ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-(p.toReal * ε) * ‖z - (0 : ℂ)‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (B ^ p.toReal) * ENNReal.ofReal (Real.pi / (p.toReal * ε)) := by
          rw [lintegral_exp_neg_mul_normSq (p.toReal * ε) (mul_pos hq hε) 0]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hq.le)
    (hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne

/-- Local uniform convergence of `φ₂`-translates implies that of the `φ`-translates, when
`μ = ν₂ + ε₂ · vol` and `φ₂ = φ - ε₂ |·|²`. -/
private lemma tendstoLocallyUniformly_phiTrans_add_quadratic {φ : ℂ → ℝ} {μ ν₂ : Measure ℂ}
    {m M ε₂ : ℝ} (hν₂ : IsBoundedLapWeight (fun z ↦ φ z - ε₂ * ‖z‖ ^ 2) ν₂ (m - ε₂) (M - ε₂))
    (hε₂0 : 0 < ε₂) (hμ_split : μ = ν₂ + ENNReal.ofReal ε₂ • volume) {a : ℕ → ℂ} {ψ : ℂ → ℝ}
    (hφ₂_conv : TendstoLocallyUniformly (fun j ↦ phiTrans ν₂ (a j)) ψ atTop) :
    TendstoLocallyUniformly (fun j ↦ phiTrans μ (a j)) (fun z ↦ ψ z + ε₂ * ‖z‖ ^ 2) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hφ₂_conv ⊢
  intro K hK
  have hu := Metric.tendstoUniformlyOn_iff.mp (hφ₂_conv K hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hu δ hδ] with j hj z hz
  have htrans : phiTrans μ (a j) z = phiTrans ν₂ (a j) z + ε₂ * ‖z‖ ^ 2 := by
    rw [hμ_split]
    exact phiTrans_add_quadratic hν₂ hε₂0.le (a j) z
  simpa [htrans, Real.dist_eq] using hj z hz

/-- Sampling for `𝓕^p_φ` on a separated set `Γ'` gives sampling for `𝓕^∞_{φ - ε₂|·|²}`
(via the weak-limit characterisation of `p = ∞` sampling, Theorem 3). -/
private lemma isSampling_top_sub_quadratic {φ : ℂ → ℝ} {μ ν₂ : Measure ℂ} {m M ε₂ : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_inf : p ≠ ∞) {Γ' : Set ℂ}
    (hsep' : IsSeparated Γ') (hS' : IsSampling φ p Γ') (hε₂0 : 0 < ε₂)
    (hν₂ : IsBoundedLapWeight (fun z ↦ φ z - ε₂ * ‖z‖ ^ 2) ν₂ (m - ε₂) (M - ε₂))
    (hμ_split : μ = ν₂ + ENNReal.ofReal ε₂ • volume) :
    IsSampling (fun z ↦ φ z - ε₂ * ‖z‖ ^ 2) ∞ Γ' := by
  rw [theorem3 hν₂ (BOC.IsSeparated.isClosed hsep')]
  rintro ⟨Λ, ψ⟩ ⟨hΛ_closed, a, hΓ'_conv, hφ₂_conv⟩ f hf hvanish
  obtain ⟨ν_ψ, hν_ψ⟩ := exists_isBoundedLapWeight_of_tendstoLocallyUniformly hν₂ hφ₂_conv
  have hφ_conv := tendstoLocallyUniformly_phiTrans_add_quadratic hν₂ hε₂0 hμ_split hφ₂_conv
  have hS_Λ := lemma3 hφ hp hsep' hS' (⟨hΛ_closed, a, hΓ'_conv, hφ_conv⟩ :
    (Λ, fun z ↦ ψ z + ε₂ * ‖z‖ ^ 2) ∈ WeakLimitSet μ Γ')
  exact isUniquenessSet_of_isSampling hp hp_inf hS_Λ _
    (memFock_add_quadratic_of_top hν_ψ.subharmonic.continuous hε₂0 hp hp_inf hf) hvanish

/-- **Proposition 4 (pp. 258–259, NOTEBOOK N-17):** If `Γ` is a finite union of uniformly separated
sequences and is sampling for `𝓕^p_φ` (`1 ≤ p ≤ ∞`), then for every `0 < ε < m`, `Γ` is sampling
for `𝓕^2_{φ - ε|z|²}`. -/
theorem prop4 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hfin : IsFiniteUnionSeparated Γ) (hS : IsSampling φ p Γ)
    {ε : ℝ} (hε0 : 0 < ε) (hεm : ε < m) :
    IsSampling (fun z ↦ φ z - ε * ‖z‖ ^ 2) 2 Γ := by
  by_cases hp_inf : p = ∞
  · subst hp_inf
    exact prop4_top hφ hfin hS hε0 hεm
  · set φ_ε : ℂ → ℝ := fun z ↦ φ z - ε * ‖z‖ ^ 2
    obtain ⟨ν_ε, hν_ε, _⟩ := exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm
    obtain ⟨C_PP, hPP⟩ := plancherel_polya hν_ε hfin (p := 2) (by norm_num) (by norm_num)
    obtain ⟨Γ', hΓ'_sub, hsep', hS'⟩ := prop2 hφ hp hS
    set ε₂ : ℝ := ε / 2
    have hε₂0 : 0 < ε₂ := half_pos hε0
    have hε₂m : ε₂ < m := by dsimp [ε₂]; linarith
    have hε₂m' : ε₂ < m - ε₂ := by dsimp [ε₂]; linarith
    set φ₂ : ℂ → ℝ := fun z ↦ φ z - ε₂ * ‖z‖ ^ 2
    obtain ⟨ν₂, hν₂, hμ_split⟩ := exists_isBoundedLapWeight_sub_quadratic hφ hε₂0.le hε₂m
    have hS'_top : IsSampling φ₂ ∞ Γ' :=
      isSampling_top_sub_quadratic hφ hp hp_inf hsep' hS' hε₂0 hν₂ hμ_split
    have hfin' : IsFiniteUnionSeparated Γ' := ⟨1, fun _ ↦ Γ', fun _ ↦ hsep', (iUnion_const _).symm⟩
    have hS'_2 : IsSampling (fun z ↦ φ₂ z - ε₂ * ‖z‖ ^ 2) 2 Γ' :=
      prop4_top hν₂ hfin' hS'_top hε₂0 hε₂m'
    have hφ_eq : (fun z ↦ φ₂ z - ε₂ * ‖z‖ ^ 2) = φ_ε := by
      ext z; dsimp [φ₂, φ_ε, ε₂]; ring
    rw [hφ_eq] at hS'_2
    obtain ⟨K', _, hK'⟩ := hS'_2
    refine isSampling_two_of_pp_and_lower (K := K') hPP fun f hf ↦ (hK' f hf).2.trans ?_
    gcongr
    simp only [seqNorm, show (2 : ℝ≥0∞) ≠ ∞ by norm_num, ↓reduceIte]
    exact ENNReal.rpow_le_rpow (tsum_mono_subtype (fun γ ↦
      ENNReal.ofReal (‖f γ‖ * Real.exp (-φ_ε γ)) ^ (2 : ℝ≥0∞).toReal) hΓ'_sub) (by positivity)

/-! ### Section 5: Corollary 2 -/

/-- **Corollary 2 (p. 259):** If `Γ` is a uniformly separated sampling sequence for `𝓕^p_φ`
(`1 ≤ p ≤ ∞`), then `D^-_φ(Γ) ≥ 2/π`. -/
theorem corollary2 {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Γ : Set ℂ} (hsep : IsSeparated Γ) (hS : IsSampling φ p Γ) :
    criticalDensity ≤ lowerDensity μ Γ := by
  have hfin : IsFiniteUnionSeparated Γ := ⟨1, fun _ ↦ Γ, fun _ ↦ hsep, (iUnion_const _).symm⟩
  have hstep : ∀ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) * criticalDensity ≤
      lowerDensity μ Γ := fun n ↦ by
    set ε : ℝ := m / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by have := hφ.hm; positivity
    have hεm : ε < m := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hφ.hm, Nat.cast_nonneg (α := ℝ) n]
    have hS_ε := prop4 hφ hp hfin hS hε0 hεm
    obtain ⟨ν_ε, hν_ε, hμ_eq⟩ := exists_isBoundedLapWeight_sub_quadratic hφ hε0.le hεm
    have hcrit_le := corollary1_sampling hν_ε hsep hS_ε
    have hdens_le := lowerDensity_le_mul_add_quadratic hν_ε hε0.le Γ
    rw [← hμ_eq] at hdens_le
    have h1_eq : 1 + ε / (m - ε) = m / (m - ε) := by
      have hmε : m - ε ≠ 0 := (sub_pos.2 hεm).ne'
      field_simp; ring
    have hinv : ENNReal.ofReal ((m - ε) / m) * ENNReal.ofReal (m / (m - ε)) = 1 := by
      rw [← ENNReal.ofReal_mul (div_nonneg (sub_pos.2 hεm).le hφ.hm.le)]
      have hmε : m - ε ≠ 0 := (sub_pos.2 hεm).ne'
      have hm0 : m ≠ 0 := hφ.hm.ne'
      have : (m - ε) / m * (m / (m - ε)) = 1 := by field_simp
      rw [this, ENNReal.ofReal_one]
    have hfrac : (m - ε) / m = 1 - 1 / ((n : ℝ) + 2) := by
      dsimp [ε]; field_simp [hφ.hm.ne']
    rw [← hfrac]
    calc ENNReal.ofReal ((m - ε) / m) * criticalDensity
        ≤ ENNReal.ofReal ((m - ε) / m) * lowerDensity ν_ε Γ := by gcongr
      _ ≤ ENNReal.ofReal ((m - ε) / m) *
            (ENNReal.ofReal (m / (m - ε)) * lowerDensity μ Γ) := by
          gcongr; rwa [h1_eq] at hdens_le
      _ = (ENNReal.ofReal ((m - ε) / m) * ENNReal.ofReal (m / (m - ε))) * lowerDensity μ Γ := by
          ring
      _ = lowerDensity μ Γ := by rw [hinv, one_mul]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) * criticalDensity)
      atTop (𝓝 criticalDensity) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
      simpa [ENNReal.ofReal_one, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa using ENNReal.Tendsto.mul h2 (Or.inl one_ne_zero) tendsto_const_nhds
      (Or.inr ENNReal.one_ne_top)
  exact le_of_tendsto' hlim hstep

end BD
