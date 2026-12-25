/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar
import BeurlingDensity.BasicNecessary
import BeurlingDensity.InterpStability.CommonAux

/-!
# Interpolation stability: auxiliary results for Lemma 7

Building blocks of the proof of `lemma7_function_uniform`: comparison of the sequence norm over a
separated set with the Fock norm, division by `z - γ`, and the effect of multiplying by `z - γ`
on the weighted norm for the weight `φ + ε|z - γ|²`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-- Pointwise `r`-th power estimate for `p < ∞` from the local sub-mean-value bound. -/
lemma rpow_pointwise_le_local {φ : ℂ → ℝ} (hφc : Continuous φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {r₀ C_pt : ℝ}
    (hpt : ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a r₀) →
      ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤ ENNReal.ofReal C_pt *
        eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (ball a r₀)))
    {g : ℂ → ℂ} (hg : MemFock φ p g) (a : ℂ) :
    ENNReal.ofReal (‖g a‖ * Real.exp (-φ a)) ^ p.toReal ≤
      ENNReal.ofReal C_pt ^ p.toReal *
        ∫⁻ w in ball a r₀, ‖g w * (Real.exp (-φ w) : ℂ)‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hg_cont : Continuous fun w ↦ g w * (Real.exp (-φ w) : ℂ) :=
    hg.1.continuous.mul (Complex.continuous_ofReal.comp hφc.neg.rexp)
  have h2 := ENNReal.rpow_le_rpow (hpt a g hg.1.differentiableOn) hq.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le] at h2
  refine h2.trans_eq ?_
  congr 1
  have hmeas : AEStronglyMeasurable (fun w ↦ g w * (Real.exp (-φ w) : ℂ))
      (volume.restrict (ball a r₀)) :=
    (hg_cont.aestronglyMeasurable (μ := volume)).mono_measure Measure.restrict_le_self
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hmeas, one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

/-- For `p < ∞`, the sequence norm over an `η`-separated set is bounded by the Fock norm,
given the local sub-mean-value bound on balls of radius `r₀ ≤ η / 2`. -/
lemma seqNorm_le_fockNorm_of_local_bound {φ : ℂ → ℝ} (hφc : Continuous φ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {η r₀ C_pt : ℝ} (hη : 0 < η) (hr₀ : r₀ ≤ η / 2)
    (hpt : ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a r₀) →
      ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤ ENNReal.ofReal C_pt *
        eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (ball a r₀)))
    {Γ' : Set ℂ} (hsep : ∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → η ≤ dist a b) {g : ℂ → ℂ}
    (hg : MemFock φ p g) :
    seqNorm φ p Γ' g ≤ ENNReal.ofReal C_pt * fockNorm φ p g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set q : ℝ := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos hp0 hp'
  have : Countable Γ' := (BOC.IsSeparated.countable ⟨η, hη, hsep⟩).to_subtype
  have hdisj : Pairwise fun a b : Γ' ↦ Disjoint (ball (a : ℂ) r₀) (ball (b : ℂ) r₀) :=
    fun a b hab ↦ (BOC.pairwiseDisjoint_ball_of_sep hsep a.2 b.2
      (Subtype.coe_ne_coe.mpr hab)).mono (ball_subset_ball hr₀) (ball_subset_ball hr₀)
  have hg_cont : Continuous fun w ↦ g w * (Real.exp (-φ w) : ℂ) :=
    hg.1.continuous.mul (Complex.continuous_ofReal.comp hφc.neg.rexp)
  let F : ℂ → ℝ≥0∞ := fun w ↦ ‖g w * (Real.exp (-φ w) : ℂ)‖ₑ ^ q
  have hsum : ∑' γ' : Γ', ENNReal.ofReal (‖g γ'‖ * Real.exp (-φ γ')) ^ q ≤
      ENNReal.ofReal C_pt ^ q * fockNorm φ p g ^ q := by
    calc ∑' γ' : Γ', ENNReal.ofReal (‖g γ'‖ * Real.exp (-φ γ')) ^ q
        ≤ ∑' γ' : Γ', ENNReal.ofReal C_pt ^ q * ∫⁻ w in ball (γ' : ℂ) r₀, F w :=
          tsum_le_tsum fun γ' ↦ rpow_pointwise_le_local hφc hp hp' hpt hg γ'
      _ = ENNReal.ofReal C_pt ^ q * ∑' γ' : Γ', ∫⁻ w in ball (γ' : ℂ) r₀, F w :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C_pt ^ q * ∫⁻ w in (⋃ γ' : Γ', ball (γ' : ℂ) r₀), F w := by
          rw [← lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj]
      _ ≤ ENNReal.ofReal C_pt ^ q * ∫⁻ w, F w := by
          gcongr; exact Measure.restrict_le_self
      _ = ENNReal.ofReal C_pt ^ q * fockNorm φ p g ^ q := by
          congr 1
          simp only [fockNorm, hp', ↓reduceIte]
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hg_cont.aestronglyMeasurable,
            one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
  have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  simpa only [seqNorm, hp', ↓reduceIte] using hpow

/-- Uniform comparison of the sequence norm over `η`-separated sets with the Fock norm. -/
lemma exists_seqNorm_le_fockNorm {φ : ℂ → ℝ} {μ : Measure ℂ} {m M : ℝ}
    (hφ : IsBoundedLapWeight φ μ m M) {p : ℝ≥0∞} (hp : 1 ≤ p) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Γ' : Set ℂ, (∀ a ∈ Γ', ∀ b ∈ Γ', a ≠ b → η ≤ dist a b) →
      ∀ g : ℂ → ℂ, MemFock φ p g → seqNorm φ p Γ' g ≤ ENNReal.ofReal C * fockNorm φ p g := by
  have hM_pos : 0 < M := hφ.hm.trans_le hφ.hmM
  obtain ⟨C_pt, _, hpt⟩ := exists_local_pointwise_bound M (min 1 (η / 2)) hM_pos
    (lt_min one_pos (half_pos hη)) (min_le_left _ _)
  refine ⟨max 1 C_pt, le_max_left _ _, fun Γ' hsep g hg ↦ ?_⟩
  by_cases hp' : p = ∞
  · subst hp'
    calc seqNorm φ ∞ Γ' g
        ≤ fockNorm φ ∞ g := by
          simp only [seqNorm, fockNorm, ↓reduceIte]
          exact iSup₂_le fun γ' _ ↦
            le_iSup (fun z ↦ ENNReal.ofReal (‖g z‖ * Real.exp (-φ z))) γ'
      _ = ENNReal.ofReal 1 * fockNorm φ ∞ g := by simp
      _ ≤ ENNReal.ofReal (max 1 C_pt) * fockNorm φ ∞ g := by gcongr; exact le_max_left _ _
  · exact (seqNorm_le_fockNorm_of_local_bound hφ.subharmonic.continuous hp hp' hη
      (min_le_right _ _) (fun a f hf ↦ hpt φ μ m hφ p hp hp' a f hf) hsep hg).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)

/-- Dividing by `z - γ` costs at most a factor `δ⁻¹` in the sequence norm over a set at
distance `≥ δ` from `γ`. -/
lemma seqNorm_div_sub_le {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Γ' : Set ℂ} {γ : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hγ_dist : ∀ γ' ∈ Γ', δ ≤ dist γ γ') (g : ℂ → ℂ) :
    seqNorm φ p Γ' (fun z ↦ if z = γ then 0 else g z / (z - γ)) ≤
      ENNReal.ofReal δ⁻¹ * seqNorm φ p Γ' g := by
  have hpt_a : ∀ γ' ∈ Γ', ‖(if γ' = γ then 0 else g γ' / (γ' - γ))‖ * Real.exp (-φ γ') ≤
      δ⁻¹ * (‖g γ'‖ * Real.exp (-φ γ')) := by
    intro γ' hγ'
    have hd : δ ≤ ‖γ' - γ‖ := by simpa [dist_eq_norm, norm_sub_rev] using hγ_dist γ' hγ'
    have hne : γ' ≠ γ := fun h ↦ by linarith [show ‖γ' - γ‖ = 0 by simp [h]]
    simp only [hne, ↓reduceIte, norm_div]
    rw [div_eq_mul_inv, mul_comm ‖g γ'‖, mul_assoc]
    gcongr
  by_cases hp' : p = ∞
  · subst hp'
    simp only [seqNorm, ↓reduceIte, ENNReal.mul_iSup]
    refine iSup₂_le fun γ' hγ' ↦ le_iSup₂_of_le γ' hγ' ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hpt_a γ' hγ')
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
    simp only [seqNorm, hp', ↓reduceIte]
    have hsum : ∑' γ' : Γ', ENNReal.ofReal (‖(if (γ' : ℂ) = γ then 0 else g γ' / (γ' - γ))‖ *
          Real.exp (-φ γ')) ^ p.toReal ≤
        ENNReal.ofReal δ⁻¹ ^ p.toReal *
          ∑' γ' : Γ', ENNReal.ofReal (‖g γ'‖ * Real.exp (-φ γ')) ^ p.toReal := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun γ' ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      refine ENNReal.rpow_le_rpow ?_ hq.le
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpt_a γ'.1 γ'.2)
    have hpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow

/-- Elementary estimate `t e^{-ε t²} ≤ ε^{-1/2}` for `t ≥ 0`. -/
lemma mul_exp_neg_mul_sq_le {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    t * Real.exp (-ε * t ^ 2) ≤ ε ^ (-(1 / 2 : ℝ)) := by
  have h1 : 2 * ε * t ^ 2 ≤ Real.exp (2 * ε * t ^ 2) := by
    linarith [Real.add_one_le_exp (2 * ε * t ^ 2)]
  have hsq : (Real.sqrt (2 * ε) * t) ^ 2 ≤ (Real.exp (ε * t ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
    simpa [mul_assoc] using h1
  have hle1 : Real.sqrt (2 * ε) * t ≤ Real.exp (ε * t ^ 2) := by
    nlinarith [Real.sqrt_nonneg (2 * ε), Real.exp_pos (ε * t ^ 2)]
  have hle2 : Real.sqrt ε * t ≤ Real.exp (ε * t ^ 2) :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) ht).trans hle1
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hle3 : t * Real.exp (-ε * t ^ 2) ≤ (Real.sqrt ε)⁻¹ := by
    rw [show -ε * t ^ 2 = -(ε * t ^ 2) by ring, Real.exp_neg]
    calc t * (Real.exp (ε * t ^ 2))⁻¹
        = (Real.sqrt ε)⁻¹ * (Real.sqrt ε * t) * (Real.exp (ε * t ^ 2))⁻¹ := by
          field_simp [hsqrt_pos.ne']
      _ ≤ (Real.sqrt ε)⁻¹ * Real.exp (ε * t ^ 2) * (Real.exp (ε * t ^ 2))⁻¹ := by gcongr
      _ = (Real.sqrt ε)⁻¹ := by field_simp [(Real.exp_pos _).ne']
  refine hle3.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε.le]

/-- Adding the weight `ε|z - γ|²` only decreases the norm of a continuous function. -/
lemma fockNorm_add_quad_le {φ : ℂ → ℝ} (hφc : Continuous φ) {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ≥0∞)
    (γ : ℂ) {g : ℂ → ℂ} (hg : Continuous g) :
    fockNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p g ≤ fockNorm φ p g := by
  by_cases hp' : p = ∞
  · simp only [fockNorm, hp', ↓reduceIte]
    refine iSup_le fun z ↦ le_iSup_of_le z (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [mul_nonneg hε (sq_nonneg ‖z - γ‖)])) (norm_nonneg _)
  · simp only [fockNorm, hp', ↓reduceIte]
    refine eLpNorm_mono_eNorm_ae ?_ (ae_of_all _ fun z ↦ ?_)
    · have hψ_cont : Continuous fun z ↦ φ z + ε * ‖z - γ‖ ^ 2 := hφc.add
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
      exact (hg.mul (Complex.continuous_ofReal.comp hψ_cont.neg.rexp)).aestronglyMeasurable
    · rw [eNorm_le_iff_norm_le, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [mul_nonneg hε (sq_nonneg ‖z - γ‖)])) (norm_nonneg _)

/-- Multiplying by `z - γ` costs at most `ε^{-1/2}` in the norm for the weight `φ + ε|z - γ|²`. -/
lemma fockNorm_mul_sub_le {φ : ℂ → ℝ} (hφc : Continuous φ) {ε : ℝ} (hε : 0 < ε) (p : ℝ≥0∞)
    (γ : ℂ) {h : ℂ → ℂ} (hh : Continuous h) :
    fockNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (fun z ↦ (z - γ) * h z) ≤
      ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) * fockNorm φ p h := by
  set ψ : ℂ → ℝ := fun z ↦ φ z + ε * ‖z - γ‖ ^ 2
  have hpt_z : ∀ z : ℂ, ‖(z - γ) * h z‖ * Real.exp (-ψ z) ≤
      ε ^ (-(1 / 2 : ℝ)) * (‖h z‖ * Real.exp (-φ z)) := fun z ↦ by
    rw [norm_mul]
    have hhexp : Real.exp (-ψ z) = Real.exp (-ε * ‖z - γ‖ ^ 2) * Real.exp (-φ z) := by
      rw [← Real.exp_add]; congr 1; dsimp [ψ]; ring
    rw [hhexp]
    calc ‖z - γ‖ * ‖h z‖ * (Real.exp (-ε * ‖z - γ‖ ^ 2) * Real.exp (-φ z))
        = (‖z - γ‖ * Real.exp (-ε * ‖z - γ‖ ^ 2)) * (‖h z‖ * Real.exp (-φ z)) := by ring
      _ ≤ ε ^ (-(1 / 2 : ℝ)) * (‖h z‖ * Real.exp (-φ z)) := by
          gcongr; exact mul_exp_neg_mul_sq_le hε (norm_nonneg _)
  by_cases hp' : p = ∞
  · simp only [fockNorm, hp', ↓reduceIte, ENNReal.mul_iSup]
    refine iSup_le fun z ↦ le_iSup_of_le z ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hpt_z z)
  · simp only [fockNorm, hp', ↓reduceIte]
    have hψ_cont : Continuous ψ := hφc.add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    have hm1 : AEStronglyMeasurable
        (fun z ↦ (z - γ) * h z * (Real.exp (-ψ z) : ℂ)) volume :=
      (((continuous_id.sub continuous_const).mul hh).mul
        (Complex.continuous_ofReal.comp hψ_cont.neg.rexp)).aestronglyMeasurable
    calc eLpNorm (fun z ↦ (z - γ) * h z * (Real.exp (-ψ z) : ℂ)) p volume
        ≤ eLpNorm ((ε ^ (-(1 / 2 : ℝ)) : ℝ) • fun z ↦ h z * (Real.exp (-φ z) : ℂ)) p volume := by
          refine eLpNorm_mono_eNorm_ae hm1 (ae_of_all _ fun z ↦ ?_)
          rw [eNorm_le_iff_norm_le]
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos hε _), norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          simpa [norm_mul] using hpt_z z
      _ = ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) *
            eLpNorm (fun z ↦ h z * (Real.exp (-φ z) : ℂ)) p volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
            abs_of_pos (Real.rpow_pos_of_pos hε _)]

/-- Norm of `g - (z - γ) h` for the weight `φ + ε|z - γ|²`, in terms of the norms of `g` and `h`
for the weight `φ`. -/
lemma fockNorm_sub_mul_le {φ : ℂ → ℝ} (hφc : Continuous φ) {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (γ : ℂ) {g h : ℂ → ℂ} (hg : MemFock φ p g)
    (hh : Differentiable ℂ h) {C_g C_h : ℝ} (hC_g : 0 ≤ C_g)
    (hg_norm : fockNorm φ p g ≤ ENNReal.ofReal C_g)
    (hh_norm : fockNorm φ p h ≤ ENNReal.ofReal C_h) :
    fockNorm (fun z ↦ φ z + ε * ‖z - γ‖ ^ 2) p (fun z ↦ g z - (z - γ) * h z) ≤
      ENNReal.ofReal (C_g * ε ^ (-(1 / 2 : ℝ))) + ENNReal.ofReal (C_h * ε ^ (-(1 / 2 : ℝ))) := by
  set ψ : ℂ → ℝ := fun z ↦ φ z + ε * ‖z - γ‖ ^ 2
  have hε_half_ge1 : 1 ≤ ε ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hε.le, one_le_inv₀ (Real.rpow_pos_of_pos hε _)]
    exact Real.rpow_le_one hε.le hε1 (by positivity)
  have hf_g_le : fockNorm ψ p g ≤ ENNReal.ofReal (C_g * ε ^ (-(1 / 2 : ℝ))) :=
    (fockNorm_add_quad_le hφc hε.le p γ hg.1.continuous).trans
      (hg_norm.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hC_g hε_half_ge1)))
  have hf_h_le : fockNorm ψ p (fun z ↦ (z - γ) * h z) ≤
      ENNReal.ofReal (C_h * ε ^ (-(1 / 2 : ℝ))) := by
    refine (fockNorm_mul_sub_le hφc hε p γ hh.continuous).trans
      ((mul_le_mul_of_nonneg_left hh_norm zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm (ε ^ (-(1 / 2 : ℝ)))]
  have heq : (fun z ↦ g z - (z - γ) * h z) = g + (-1 : ℂ) • (fun z ↦ (z - γ) * h z) := by
    ext z; simp [sub_eq_add_neg]
  calc fockNorm ψ p (fun z ↦ g z - (z - γ) * h z)
      ≤ fockNorm ψ p g + fockNorm ψ p ((-1 : ℂ) • fun z ↦ (z - γ) * h z) := by
        rw [heq]; exact fockNorm_add_le ψ hp _ _
    _ = fockNorm ψ p g + fockNorm ψ p (fun z ↦ (z - γ) * h z) := by
        rw [fockNorm_smul]; simp
    _ ≤ _ := add_le_add hf_g_le hf_h_le

end BD
