/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BeurlingDensity.Defs
import BeurlingDensity.Regularization
import BeurlingDensity.LocalEstimates
import BeurlingDensity.BergmanAndDbar.DelinBerndtssonAux
import BeurlingDensity.BergmanAndDbar.TheoremALocalAux
import BerndtssonOrtegaCerda.Complex.Pompeiu
import BerndtssonOrtegaCerda.Complex.Weyl

/-!
# Auxiliary proof of Theorem A (`BeurlingDensity.BergmanAndDbar.TheoremAAux`)

Proves `theoremA_aux` (`‖u e^{-φ}‖_p ≤ C ‖f e^{-φ}‖_p` for `1 ≤ p ≤ ∞`) via smooth reduction
(`exists_smooth_mollification`), unit-square lattice partition with local Cauchy transforms
(`BOC.cauchyTransform`), Delin–Berndtsson decay (`delin_berndtsson_decay_aux`), pointwise bounds
(`exists_local_pointwise_bound`, `BOC.norm_cauchyTransform_le`), and Young/Schur summation.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace BD

/-! ### General `L¹`, `L^p`, Hölder, and weak `∂̄` helpers -/

private lemma isWeakDbarSol_congr_ae {u u' g : ℂ → ℂ} (hu : IsWeakDbarSol univ u g)
    (hae : u' =ᵐ[volume] u) : IsWeakDbarSol univ u' g := by
  refine ⟨fun x hx ↦ ?_, hu.2.1, fun α hα hαc hs ↦ ?_⟩
  · obtain ⟨s, hs_nhds, hs_int⟩ := hu.1 x hx
    exact ⟨s, hs_nhds, hs_int.congr (ae_restrict_of_ae hae.symm)⟩
  · rw [← hu.2.2 α hα hαc hs]
    exact integral_congr_ae (hae.mono fun _ hz ↦ by dsimp only; rw [hz])

private lemma isWeakDbarSol_cauchyTransform_of_integrable {F : ℂ → ℂ} (hF : Integrable F) :
    IsWeakDbarSol univ (BOC.cauchyTransform F) F := by
  have hloc : LocallyIntegrableOn (BOC.cauchyTransform F) univ := by
    refine LocallyIntegrable.locallyIntegrableOn (fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩)
      univ
    have hμ_fin : volume (ball x 1) < ∞ := measure_ball_lt_top
    have hK_meas : Measurable (fun p : ℂ × ℂ ↦ (ball x 1).indicator (fun _ ↦ (1 : ℂ)) p.2) :=
      (measurable_const.indicator measurableSet_ball).comp measurable_snd
    have hH_meas : AEStronglyMeasurable
        (fun p : ℂ × ℂ ↦ F p.1 * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) p.2 / (p.2 - p.1))
        (volume.prod volume) := by
      simp_rw [div_eq_mul_inv]
      exact (hF.aestronglyMeasurable.comp_fst.mul hK_meas.aestronglyMeasurable).mul
        (measurable_snd.sub measurable_fst).inv.aestronglyMeasurable
    have hH_int : Integrable
        (fun p : ℂ × ℂ ↦ F p.1 * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) p.2 / (p.2 - p.1))
        (volume.prod volume) := by
      refine ⟨hH_meas, ?_⟩
      have hinner : ∀ z : ℂ, ∫⁻ w : ℂ,
          ‖F z * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) w / (w - z)‖ₑ ≤
          ‖F z‖ₑ * (ENNReal.ofReal (2 * Real.pi) + volume (ball x 1)) := fun z ↦ by
        calc ∫⁻ w, ‖F z * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) w / (w - z)‖ₑ
            = ∫⁻ w in ball x 1, ‖F z‖ₑ * ENNReal.ofReal ‖w - z‖⁻¹ := by
              rw [← lintegral_indicator measurableSet_ball]
              refine lintegral_congr fun w ↦ ?_
              by_cases hw : w ∈ ball x 1
              · simp [hw, div_eq_mul_inv, ← ofReal_norm, norm_inv]
              · simp [hw]
          _ = ‖F z‖ₑ * ∫⁻ w in ball x 1, ENNReal.ofReal ‖w - z‖⁻¹ :=
              lintegral_const_mul' _ _ eNorm_ne_top
          _ ≤ ‖F z‖ₑ * (ENNReal.ofReal (2 * Real.pi) + volume (ball x 1)) := by
              gcongr; exact BOC.lintegral_inv_norm_sub_le_of_set (ball x 1) z
      calc ∫⁻ p : ℂ × ℂ,
            ‖F p.1 * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) p.2 / (p.2 - p.1)‖ₑ
            ∂(volume.prod volume)
          ≤ ∫⁻ z : ℂ, ∫⁻ w : ℂ,
              ‖F z * (ball x 1).indicator (fun _ ↦ (1 : ℂ)) w / (w - z)‖ₑ := lintegral_prod_le _
        _ ≤ ∫⁻ z : ℂ, ‖F z‖ₑ * (ENNReal.ofReal (2 * Real.pi) + volume (ball x 1)) :=
            lintegral_mono hinner
        _ = (∫⁻ z : ℂ, ‖F z‖ₑ) * (ENNReal.ofReal (2 * Real.pi) + volume (ball x 1)) :=
            lintegral_mul_const' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hμ_fin.ne⟩)
        _ < ∞ := ENNReal.mul_lt_top hF.2 (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hμ_fin⟩)
    exact (hH_int.integral_prod_right.integrableOn.congr_fun
      (fun w hw ↦ by simp only [indicator_of_mem hw, mul_one]) measurableSet_ball).const_mul
      (1 / Real.pi : ℂ)
  refine ⟨hloc, hF.locallyIntegrable.locallyIntegrableOn _, fun α hα hαc _ ↦ ?_⟩
  have hα1 : ContDiff ℝ 1 α := BOC.contDiff_one_of_top hα
  have hcomm := BOC.integral_mul_cauchyTransform_comm hF (BOC.continuous_dbar hα1)
    (BOC.hasCompactSupport_dbar hαc)
  simp_rw [dbar_eq_boc_dbar, mul_comm (BOC.cauchyTransform F _), hcomm, BOC.pompeiu hα1 hαc]

private lemma lintegral_eNorm_lt_top_of_eLpNorm_lt_top {μ : Measure ℂ} (hμ : μ univ < ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g μ)
    (hgp : eLpNorm g p μ < ∞) : ∫⁻ z, ‖g z‖ₑ ∂μ < ∞ := by
  by_cases hp_inf : p = ∞
  · subst hp_inf
    rw [eLpNorm_exponent_top hg, eLpNormEssSup_eq_essSup_eNorm] at hgp
    exact ((lintegral_mono_ae ae_le_essSup).trans_eq (lintegral_const _)).trans_lt
      (ENNReal.mul_lt_top hgp hμ)
  · have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg (μ := μ)
    rw [eLpNorm_one_eq_lintegral_eNorm hg, ENNReal.toReal_one, div_one] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top hgp (ENNReal.rpow_lt_top_of_nonneg
      (sub_nonneg.mpr (div_le_one_of_le₀ (ENNReal.toReal_mono hp_inf hp) (by positivity))) hμ.ne))

private lemma eLpNorm_one_le_eLpNorm_of_measure_le_one {μ : Measure ℂ} (hμ : μ univ ≤ 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ z, ‖g z‖ₑ ∂μ ≤ eLpNorm g p μ := by
  by_cases hp_inf : p = ∞
  · subst hp_inf
    rw [eLpNorm_exponent_top hg, eLpNormEssSup_eq_essSup_eNorm]
    exact ((lintegral_mono_ae ae_le_essSup).trans_eq (lintegral_const _)).trans
      ((mul_le_mul_of_nonneg_left hμ zero_le).trans_eq (mul_one _))
  · have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg (μ := μ)
    rw [eLpNorm_one_eq_lintegral_eNorm hg, ENNReal.toReal_one, div_one] at hholder
    have hpow : μ univ ^ (1 - 1 / p.toReal) ≤ 1 := (ENNReal.rpow_le_rpow hμ
      (sub_nonneg.mpr (div_le_one_of_le₀ (ENNReal.toReal_mono hp_inf hp)
        (by positivity)))).trans_eq (ENNReal.one_rpow _)
    exact hholder.trans ((mul_le_mul_of_nonneg_left hpow zero_le).trans_eq (mul_one _))

private lemma integrableOn_compact_of_eLpNorm_mul_exp_lt_top {φ : ℂ → ℝ} (hφ : Continuous φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g volume)
    (hgp : eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) p volume < ∞)
    {K : Set ℂ} (hK : IsCompact K) : IntegrableOn g K := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφ.rexp.continuousOn
  have hmeas_w : AEStronglyMeasurable (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) (volume.restrict K) :=
    (hg.mul (Complex.continuous_ofReal.comp hφ.neg.rexp).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have h1 : ∫⁻ z in K, ‖g z * (Real.exp (-φ z) : ℂ)‖ₑ < ∞ :=
    lintegral_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hK.measure_lt_top) hp hmeas_w
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hgp)
  refine ⟨hg.mono_measure Measure.restrict_le_self, ?_⟩
  have hle : ∫⁻ z in K, ‖g z‖ₑ ≤
      ENNReal.ofReal (max B 0) * ∫⁻ z in K, ‖g z * (Real.exp (-φ z) : ℂ)‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hK.measurableSet (ae_of_all _ fun z hz ↦ ?_)
    have hexp_le : Real.exp (φ z) ≤ max B 0 :=
      (by simpa [abs_of_pos (Real.exp_pos _)] using hB z hz : Real.exp (φ z) ≤ B).trans
        (le_max_left _ _)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (le_max_right B 0)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖g z‖ = ‖g z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ max B 0 * ‖g z * (Real.exp (-φ z) : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            mul_comm (max B 0)]
          gcongr
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)

private lemma locallyIntegrable_of_eLpNorm_mul_exp_lt_top {φ : ℂ → ℝ} (hφ : Continuous φ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g volume)
    (hgp : eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) p volume < ∞) :
    LocallyIntegrableOn g univ :=
  LocallyIntegrable.locallyIntegrableOn (fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    integrableOn_compact_of_eLpNorm_mul_exp_lt_top hφ hp hg hgp (isCompact_closedBall x 1)⟩) univ

/-- Weighted Hölder (Jensen) inequality: `(∫ A B)^q ≤ (∫ A)^(q-1) ∫ A B^q` for `q ≥ 1`. -/
lemma lintegral_mul_rpow_le_of_one_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A B : α → ℝ≥0∞} (hA : AEMeasurable A ν) (hB : AEMeasurable B ν) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, A x * B x ∂ν) ^ q ≤ (∫⁻ x, A x ∂ν) ^ (q - 1) * ∫⁻ x, A x * B x ^ q ∂ν := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  · have hconj0 : Real.HolderConjugate q.conjExponent q :=
      (Real.HolderConjugate.conjExponent hq1).symm
    have hq'_eq : q.conjExponent = q / (q - 1) := by simp [Real.conjExponent]
    rw [hq'_eq] at hconj0
    set q' := q / (q - 1)
    have hfac : ∀ x, A x * B x = A x ^ (1 / q') * (A x ^ (1 / q) * B x) := fun x ↦ by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      simp_rw [one_div]; rw [hconj0.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj0
      (f := fun x ↦ A x ^ (1 / q')) (g := fun x ↦ A x ^ (1 / q) * B x)
      (hA.pow_const _) ((hA.pow_const _).mul hB)
    have hL1 : (∫⁻ x, (A x ^ (1 / q')) ^ q' ∂ν) ^ (1 / q') = (∫⁻ x, A x ∂ν) ^ (1 / q') := by
      congr 1; exact lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj0.ne_zero, ENNReal.rpow_one]
    have hL2 : (∫⁻ x, (A x ^ (1 / q) * B x) ^ q ∂ν) ^ (1 / q) =
        (∫⁻ x, A x * B x ^ q ∂ν) ^ (1 / q) := by
      congr 1; exact lintegral_congr fun x ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    simp_rw [hfac]; rw [hL1, hL2] at hhold
    have hr := ENNReal.rpow_le_rpow hhold hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hr
    rwa [show 1 / q' * q = q - 1 by simp only [q']; field_simp [hq0.ne', (sub_pos.mpr hq1).ne']]
      at hr

private lemma tsum_mul_rpow_le_of_one_le {ι : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (A B : ι → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∑' k, A k * B k) ^ q ≤ (∑' k, A k) ^ (q - 1) * ∑' k, A k * B k ^ q := by
  have h := lintegral_mul_rpow_le_of_one_le (ν := Measure.count)
    (measurable_of_countable A).aemeasurable (measurable_of_countable B).aemeasurable hq
  rwa [lintegral_count, lintegral_count, lintegral_count] at h

private lemma young_eLpNorm_conv_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : ℂ → ℝ≥0∞} (hK : Measurable K) {g : ℂ → E} {f : ℂ → F}
    (hg : AEStronglyMeasurable g volume) (hf : AEStronglyMeasurable f volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c₀ : ℝ≥0∞} (hc₀ : c₀ ≠ ∞)
    (hpt : ∀ z, ‖g z‖ₑ ≤ c₀ * ∫⁻ ζ, K (z - ζ) * ‖f ζ‖ₑ) :
    eLpNorm g p volume ≤ (c₀ * ∫⁻ u, K u) * eLpNorm f p volume := by
  set G₀ : ℂ → ℝ≥0∞ := hf.eNorm.mk (fun ζ ↦ ‖f ζ‖ₑ)
  have hG₀_meas : Measurable G₀ := hf.eNorm.measurable_mk
  have hG₀_ae : (fun ζ ↦ ‖f ζ‖ₑ) =ᵐ[volume] G₀ := hf.eNorm.ae_eq_mk
  have hsub : ∀ z : ℂ, MeasurePreserving (fun u : ℂ ↦ z - u) volume volume := fun z ↦ by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume z).comp (Measure.measurePreserving_neg volume)
  have heq_conv : ∀ z : ℂ, ∫⁻ ζ, K (z - ζ) * ‖f ζ‖ₑ = ∫⁻ u, K u * G₀ (z - u) := fun z ↦ by
    calc ∫⁻ ζ, K (z - ζ) * ‖f ζ‖ₑ
        = ∫⁻ ζ, K (z - ζ) * G₀ ζ :=
          lintegral_congr_ae (hG₀_ae.mono fun ζ (hζ : ‖f ζ‖ₑ = G₀ ζ) ↦ by dsimp only; rw [hζ])
      _ = ∫⁻ u, K u * G₀ (z - u) := by
          rw [← lintegral_sub_left_eq_self (fun u ↦ K u * G₀ (z - u)) z]
          exact lintegral_congr fun ζ ↦ by rw [sub_sub_cancel]
  by_cases hp_inf : p = ∞
  · subst hp_inf
    rw [eLpNorm_exponent_top hg, eLpNorm_exponent_top hf,
      eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ (hpt z).trans ?_)
    rw [heq_conv z]
    have hGM : ∀ᵐ ζ ∂volume, G₀ ζ ≤ essSup (fun w ↦ ‖f w‖ₑ) volume := by
      filter_upwards [hG₀_ae, ae_le_essSup (f := fun w ↦ ‖f w‖ₑ)] with ζ h1 h2; rwa [← h1]
    have hconv_le : ∫⁻ u, K u * G₀ (z - u) ≤
        (∫⁻ u, K u) * essSup (fun w ↦ ‖f w‖ₑ) volume := by
      rw [← lintegral_mul_const _ hK]
      exact lintegral_mono_ae ((hsub z).quasiMeasurePreserving.ae hGM |>.mono fun _ hu ↦
        mul_le_mul_of_nonneg_left hu zero_le)
    exact (mul_le_mul_of_nonneg_left hconv_le zero_le).trans_eq (mul_assoc _ _ _).symm
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq : 1 ≤ p.toReal := ENNReal.toReal_mono hp_inf hp
    have hq0 : 0 < p.toReal := by linarith
    set q := p.toReal
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hg,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hf]
    have hG_pow : ∫⁻ ζ, ‖f ζ‖ₑ ^ q = ∫⁻ ζ, G₀ ζ ^ q :=
      lintegral_congr_ae (hG₀_ae.mono fun ζ hζ ↦ congrArg (· ^ q) hζ)
    have hm : Measurable fun p : ℂ × ℂ ↦ K p.2 * G₀ (p.1 - p.2) ^ q :=
      (hK.comp measurable_snd).mul ((hG₀_meas.comp (measurable_fst.sub measurable_snd)).pow_const q)
    have hconv_pow : ∫⁻ z, (∫⁻ u, K u * G₀ (z - u)) ^ q ≤ (∫⁻ u, K u) ^ q * ∫⁻ ζ, G₀ ζ ^ q := by
      calc ∫⁻ z, (∫⁻ u, K u * G₀ (z - u)) ^ q
          ≤ ∫⁻ z, (∫⁻ u, K u) ^ (q - 1) * ∫⁻ u, K u * G₀ (z - u) ^ q :=
            lintegral_mono fun z ↦ lintegral_mul_rpow_le_of_one_le hK.aemeasurable
              (hG₀_meas.comp (measurable_const.sub measurable_id)).aemeasurable hq
        _ = (∫⁻ u, K u) ^ (q - 1) * ∫⁻ z, ∫⁻ u, K u * G₀ (z - u) ^ q :=
            lintegral_const_mul _ hm.lintegral_prod_right'
        _ = (∫⁻ u, K u) ^ (q - 1) * ∫⁻ u, ∫⁻ z, K u * G₀ (z - u) ^ q := by
            congr 1; exact lintegral_lintegral_swap hm.aemeasurable
        _ = (∫⁻ u, K u) ^ (q - 1) * ((∫⁻ u, K u) * ∫⁻ ζ, G₀ ζ ^ q) := by
            congr 1
            have hinner : ∀ u, ∫⁻ z, K u * G₀ (z - u) ^ q = K u * ∫⁻ ζ, G₀ ζ ^ q := fun u ↦ by
              rw [lintegral_const_mul (K u) (show Measurable fun z ↦ G₀ (z - u) ^ q from
                (hG₀_meas.comp (measurable_sub_const u)).pow_const q)]
              congr 1
              simpa [Function.comp_def] using lintegral_sub_right_eq_self (fun ζ ↦ G₀ ζ ^ q) u
            simp_rw [hinner]; exact lintegral_mul_const _ hK
        _ = (∫⁻ u, K u) ^ q * ∫⁻ ζ, G₀ ζ ^ q := by
            rw [← mul_assoc]; congr 1; nth_rw 2 [← ENNReal.rpow_one (∫⁻ u, K u)]
            rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one, sub_add_cancel]
    have hpow : ∫⁻ z, ‖g z‖ₑ ^ q ≤ (c₀ * ∫⁻ u, K u) ^ q * ∫⁻ ζ, ‖f ζ‖ₑ ^ q := by
      calc ∫⁻ z, ‖g z‖ₑ ^ q
          ≤ ∫⁻ z, (c₀ * ∫⁻ u, K u * G₀ (z - u)) ^ q :=
            lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (by simpa only [heq_conv z] using hpt z)
              hq0.le
        _ = c₀ ^ q * ∫⁻ z, (∫⁻ u, K u * G₀ (z - u)) ^ q := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
            exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq0.le hc₀).ne
        _ ≤ c₀ ^ q * ((∫⁻ u, K u) ^ q * ∫⁻ ζ, G₀ ζ ^ q) := by gcongr
        _ = (c₀ * ∫⁻ u, K u) ^ q * ∫⁻ ζ, ‖f ζ‖ₑ ^ q := by
            rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, hG_pow]
    have hr := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hq0.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hr

/-! ### Unit-square lattice partition of `ℂ` -/

private def unitSquare (k : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (k.1 : ℝ) ≤ z.re ∧ z.re < k.1 + 1 ∧ (k.2 : ℝ) ≤ z.im ∧ z.im < k.2 + 1}

private def sqCenter (k : ℤ × ℤ) : ℂ := ⟨(k.1 : ℝ) + 1 / 2, (k.2 : ℝ) + 1 / 2⟩

private lemma measurableSet_unitSquare (k : ℤ × ℤ) : MeasurableSet (unitSquare k) := by
  have heq : unitSquare k =
      (Complex.re ⁻¹' Ico (k.1 : ℝ) (k.1 + 1)) ∩ (Complex.im ⁻¹' Ico (k.2 : ℝ) (k.2 + 1)) := by
    ext z; simp [unitSquare, mem_Ico, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ico.preimage Complex.continuous_im.measurable)

private lemma pairwise_disjoint_unitSquare :
    Pairwise fun k₁ k₂ ↦ Disjoint (unitSquare k₁) (unitSquare k₂) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂; apply hne
  exact Prod.ext
    ((Int.floor_eq_iff.mpr ⟨hz₁.1, hz₁.2.1⟩).symm.trans (Int.floor_eq_iff.mpr ⟨hz₂.1, hz₂.2.1⟩))
    ((Int.floor_eq_iff.mpr ⟨hz₁.2.2.1, hz₁.2.2.2⟩).symm.trans
      (Int.floor_eq_iff.mpr ⟨hz₂.2.2.1, hz₂.2.2.2⟩))

private lemma iUnion_unitSquare : (⋃ k : ℤ × ℤ, unitSquare k) = univ :=
  eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr ⟨(⌊z.re⌋, ⌊z.im⌋),
    Int.floor_le z.re, Int.lt_floor_add_one z.re, Int.floor_le z.im, Int.lt_floor_add_one z.im⟩

private lemma dist_lt_three_quarters_of_mem_unitSquare {k : ℤ × ℤ} {z : ℂ}
    (hz : z ∈ unitSquare k) : dist z (sqCenter k) < 3 / 4 := by
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.norm_def,
    Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
  have hre : |(z - sqCenter k).re| ≤ 1 / 2 := by
    simpa [sqCenter] using abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  have him : |(z - sqCenter k).im| ≤ 1 / 2 := by
    simpa [sqCenter] using abs_le.mpr ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  have h1 : (z - sqCenter k).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have h2 : (z - sqCenter k).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  nlinarith

private lemma volume_unitSquare (k : ℤ × ℤ) : volume (unitSquare k) = 1 := by
  let S : Set (ℝ × ℝ) := Ico (k.1 : ℝ) (k.1 + 1) ×ˢ Ico (k.2 : ℝ) (k.2 + 1)
  have hpre : Complex.measurableEquivRealProd ⁻¹' S = unitSquare k := by
    ext z; simp [S, unitSquare, mem_Ico, and_assoc]
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

private lemma tsum_exp_neg_mul_dist_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) ≤
      ENNReal.ofReal (Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2)) := by
  have hterm : ∀ k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) ≤
      ENNReal.ofReal (Real.exp (3 / 4 * ε)) *
        ∫⁻ ζ in unitSquare k, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) := fun k ↦ by
    have hvol : ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) =
        ∫⁻ _ζ in unitSquare k, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) := by
      rw [setLIntegral_const, volume_unitSquare k, mul_one]
    rw [hvol, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' (measurableSet_unitSquare k) (ae_of_all _ fun ζ hζ ↦ ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    calc -ε * dist z (sqCenter k) = ε * (-dist z (sqCenter k)) := by ring
      _ ≤ ε * (3 / 4 - dist z ζ) := mul_le_mul_of_nonneg_left
          (by linarith [dist_triangle_right z ζ (sqCenter k),
            dist_lt_three_quarters_of_mem_unitSquare hζ]) hε.le
      _ = 3 / 4 * ε + -ε * dist z ζ := by ring
  have hiUnion : (∑' k : ℤ × ℤ, ∫⁻ ζ in unitSquare k, ENNReal.ofReal (Real.exp (-ε * dist z ζ))) =
      ∫⁻ ζ : ℂ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) := by
    rw [← lintegral_iUnion measurableSet_unitSquare pairwise_disjoint_unitSquare,
      iUnion_unitSquare, Measure.restrict_univ]
  have hint_eq : ∫⁻ ζ : ℂ, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) =
      ENNReal.ofReal (2 * Real.pi / ε ^ 2) := by
    simpa only [dist_comm] using lintegral_exp_neg_mul_dist z hε
  calc ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k)))
      ≤ ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (3 / 4 * ε)) *
          ∫⁻ ζ in unitSquare k, ENNReal.ofReal (Real.exp (-ε * dist z ζ)) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (Real.exp (3 / 4 * ε)) * ENNReal.ofReal (2 * Real.pi / ε ^ 2) := by
        rw [ENNReal.tsum_mul_left, hiUnion, hint_eq]
    _ = ENNReal.ofReal (Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2)) :=
        (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-! ### Local cutoff, Cauchy transform piece, and Delin–Berndtsson correction -/

private def stdBump : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma stdBump_dbar_bound :
    ∃ B_χ : ℝ, 0 < B_χ ∧ ∀ z : ℂ, ‖dbar (fun w ↦ (stdBump w : ℂ)) z‖ ≤ B_χ := by
  let χ₀ : ℂ → ℂ := fun w ↦ (stdBump w : ℂ)
  have hχ₀ : ContDiff ℝ 1 χ₀ :=
    (Complex.ofRealCLM.contDiff.comp stdBump.contDiff).of_le (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := isCompact_closedBall (0 : ℂ) 2 |>.exists_bound_of_continuousOn
    (BOC.continuous_dbar hχ₀).continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : ℂ) 2
  · exact (hB z hz).trans (le_max_left _ _)
  · have hnot : z ∉ tsupport χ₀ := fun h ↦ hz <| by
      have ht : tsupport χ₀ ⊆ closedBall (0 : ℂ) 2 :=
        (tsupport_comp_subset Complex.ofReal_zero _).trans_eq stdBump.tsupport_eq
      exact ht h
    have hd : dbar χ₀ z = 0 := by
      rw [dbar_eq_boc_dbar, BOC.dbar_congr (notMem_tsupport_iff_eventuallyEq.mp hnot)]
      simp [BOC.dbar]
    simp only [χ₀] at hd; rw [hd, norm_zero]
    exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le

private def locCauchyKernel (u : ℂ) : ℝ≥0∞ :=
  (ball (0 : ℂ) 3).indicator (fun w ↦ ENNReal.ofReal ‖w‖⁻¹) u

private lemma measurable_locCauchyKernel : Measurable locCauchyKernel :=
  (ENNReal.continuous_ofReal.measurable.comp continuous_norm.measurable.inv).indicator
    measurableSet_ball

private lemma lintegral_locCauchyKernel :
    ∫⁻ u : ℂ, locCauchyKernel u = ENNReal.ofReal (6 * Real.pi) := by
  simp only [locCauchyKernel, lintegral_indicator measurableSet_ball]
  have h := BOC.lintegral_inv_norm_sub_ball (0 : ℂ) 3
  simp only [sub_zero] at h; rw [h]; ring_nf

private lemma build_local_v {M : ℝ} {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbounds : ∀ z, |paperLap φ z| ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hfp : eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞)
    {B_χ : ℝ} (hB_χ0 : 0 < B_χ) (hB_χ : ∀ z : ℂ, ‖dbar (fun w ↦ (stdBump w : ℂ)) z‖ ≤ B_χ)
    (k : ℤ × ℤ) :
    ∃ (v g h : ℂ → ℂ),
      AEStronglyMeasurable v volume ∧ Continuous g ∧
      (∀ z ∉ closedBall (sqCenter k) 2, g z = 0) ∧
      DifferentiableOn ℂ h (ball (sqCenter k) 5) ∧
      (∀ z ∈ ball (sqCenter k) 5, |φ z - φ (sqCenter k) - (h z).re| ≤ 480 * M) ∧
      IsWeakDbarSol univ v ((unitSquare k).indicator f - g) ∧
      (∀ z ∉ ball (sqCenter k) 2, v z = 0) ∧
      (∀ z, ‖g z‖ * Real.exp (-φ z) ≤ (4 / Real.pi * B_χ * Real.exp (2 * (480 * M))) *
        (eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k))).toReal) ∧
      (∀ z, ‖v z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
        ENNReal.ofReal (Real.exp (2 * (480 * M)) / Real.pi) *
          ∫⁻ ζ in unitSquare k, locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ) := by
  set c := sqCenter k
  obtain ⟨h, hh, hhb⟩ := exists_holo_approx_radius_five hφ hbounds c
  set K₀ := 480 * M
  have hsq_sub_ball : unitSquare k ⊆ ball c (3 / 4) :=
    fun _ hz ↦ dist_lt_three_quarters_of_mem_unitSquare hz
  have hsq_sub_ball5 : unitSquare k ⊆ ball c 5 :=
    hsq_sub_ball.trans (ball_subset_ball (by norm_num))
  have hhbU : ∀ z ∈ unitSquare k, |φ z - φ c - (h z).re| ≤ K₀ :=
    fun z hz ↦ hhb z (hsq_sub_ball5 hz)
  set fk : ℂ → ℂ := (unitSquare k).indicator f
  set F : ℂ → ℂ := (unitSquare k).indicator (fun ζ ↦ f ζ * Complex.exp (-h ζ))
  have hA_lt :
      eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k)) < ∞ :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hfp
  have hA1 : ∫⁻ ζ in unitSquare k, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ≤
      eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k)) :=
    eLpNorm_one_le_eLpNorm_of_measure_le_one (by simp [volume_unitSquare k]) hp
      ((hf.mul (Complex.continuous_ofReal.comp
        hφ.continuous.neg.rexp).aestronglyMeasurable).mono_measure Measure.restrict_le_self)
  have hF_meas : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_indicator_mul_cexp_neg (measurableSet_unitSquare k) hsq_sub_ball5 hh hf
  have hF_L1_le : ∫⁻ ζ, ‖F ζ‖ₑ ≤ ENNReal.ofReal (Real.exp (K₀ + φ c)) *
      eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k)) :=
    (lintegral_norm_indicator_mul_cexp_neg_le (measurableSet_unitSquare k) f hhbU).trans
      (mul_le_mul_of_nonneg_left hA1 zero_le)
  have hF_int : Integrable F :=
    ⟨hF_meas, hF_L1_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_lt)⟩
  obtain ⟨χ, hχ_cd, hχ_tsupp, hχ_one, hχ_norm, hχ_zero, hdχ_ball1, hdχ_out, hdχ_B⟩ :=
    exists_cutoff_of_bump stdBump (r := 1) (R := 2) rfl rfl c hB_χ
  obtain ⟨hη_cd, hη_tsupp, hη_dbar⟩ := cutoff_mul_cexp_props (by norm_num) hχ_cd hχ_tsupp hh
  set η : ℂ → ℂ := fun z ↦ χ z * Complex.exp (h z)
  have hdbar_η_ball1 : ∀ z ∈ ball c 1, dbar η z = 0 := fun z hz ↦ by
    rw [hη_dbar z, hdχ_ball1 z hz, zero_mul]
  have hdbar_η_out : ∀ z ∉ closedBall c 2, dbar η z = 0 := fun z hz ↦ by
    rw [hη_dbar z, hdχ_out z hz, zero_mul]
  set CF := BOC.cauchyTransform F
  set v : ℂ → ℂ := fun z ↦ η z * CF z
  set g : ℂ → ℂ := fun z ↦ -(dbar η z * CF z)
  have hF_tsupp : tsupport F ⊆ closedBall c (3 / 4) :=
    tsupport_indicator_subset_closedBall hsq_sub_ball _
  have hg_cont : Continuous g :=
    continuous_dbar_mul_cauchyTransform hF_int hF_tsupp hη_cd hdbar_η_ball1
  have hg_supp : ∀ z ∉ closedBall c 2, g z = 0 := fun z hz ↦ by simp [g, hdbar_η_out z hz]
  have hg_cs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall c 2) fun z hz ↦ by by_contra h; exact hz (hg_supp z h)
  have hfk_int : Integrable fk :=
    ((integrableOn_compact_of_eLpNorm_mul_exp_lt_top hφ.continuous hp hf hfp
      (isCompact_closedBall c 1)).mono_set (hsq_sub_ball.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))))).integrable_indicator
      (measurableSet_unitSquare k)
  have hFη : ∀ z, F z * η z = fk z :=
    indicator_mul_cexp_neg_mul_cutoff (U := unitSquare k) fun z hz ↦ hχ_one z
      (ball_subset_closedBall (hsq_sub_ball.trans (ball_subset_ball (by norm_num)) hz))
  have hv_sol : IsWeakDbarSol univ v (fk - g) :=
    isWeakDbarSol_cutoff_mul_cauchyTransform (isWeakDbarSol_cauchyTransform_of_integrable hF_int)
      hη_cd hFη hfk_int hg_cont hg_cs
  have hv_meas : AEStronglyMeasurable v volume := by
    have := hv_sol.1.aestronglyMeasurable; rwa [Measure.restrict_univ] at this
  have hv_supp : ∀ z ∉ ball c 2, v z = 0 := fun z hz ↦ by simp [v, η, hχ_zero z hz]
  refine ⟨v, g, h, hv_meas, hg_cont, hg_supp, hh, hhb, hv_sol, hv_supp, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact norm_cutoff_correction_le (c := c) (hη_dbar z) (hdbar_η_ball1 z) (hdbar_η_out z)
      hB_χ0.le (hdχ_B z) (fun hz2 ↦ hhb z (closedBall_subset_ball (by norm_num) hz2))
      ENNReal.toReal_nonneg
      fun hz1 ↦ norm_cauchyTransform_le_of_far (U := unitSquare k) hsq_sub_ball
        (fun ζ hζ ↦ by simp [F, hζ]) hF_int (Real.exp_pos _).le hF_L1_le hA_lt.ne hz1
  · by_cases hz : z ∈ ball c 2
    · have hint_F := lintegral_norm_div_le_kernel (U := unitSquare k) (measurableSet_unitSquare k)
        hsq_sub_ball (mem_ball.mp hz) f hhbU
      exact eNorm_cutoff_mul_exp_mul_le (φ := φ) (z := z) (K₀ := K₀) (E := φ c) (hχ_norm z)
        (eNorm_cexp_mul_exp_neg_le (hhb z (ball_subset_ball (by norm_num) hz)))
        ((eNorm_cauchyTransform_le F z).trans (mul_le_mul_of_nonneg_left hint_F zero_le))
    · simp [hv_supp z hz]

private lemma build_local_w {m M C_DB ε C_pt C₁ : ℝ}
    (hm : 0 < m) (hmM : m ≤ M)
    (hC_DB : 0 < C_DB) (hε : 0 < ε) (hC_pt : 0 < C_pt) (hC₁ : 0 < C₁)
    (hdb : ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ → (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (ζ₀ : ℂ) (g : ℂ → ℂ), AEStronglyMeasurable g volume →
        (∀ z ∉ ball ζ₀ 3, g z = 0) →
        (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z))) < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u g ∧
          (∀ f : ℂ → ℂ, MemFock φ 2 f →
            ∫ z, u z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) = 0) ∧
          ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z ζ₀)) ≤
            ENNReal.ofReal C_DB * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)))
    (hpt : ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) (m' : ℝ), IsBoundedLapWeight φ μ m' M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ (a : ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball a 1) →
        ENNReal.ofReal (‖f a‖ * Real.exp (-φ a)) ≤
          ENNReal.ofReal C_pt *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (ball a 1)))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_lap : ∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M)
    {c : ℂ} {g h : ℂ → ℂ} (hg_cont : Continuous g) (hg_supp : ∀ z ∉ closedBall c 2, g z = 0)
    (hh : DifferentiableOn ℂ h (ball c 5))
    (hhb : ∀ z ∈ ball c 5, |φ z - φ c - (h z).re| ≤ 480 * M)
    {A_real : ℝ} (hA_nn : 0 ≤ A_real)
    (hg_bd : ∀ z, ‖g z‖ * Real.exp (-φ z) ≤ C₁ * A_real) :
    ∃ w : ℂ → ℂ, AEStronglyMeasurable w volume ∧ IsWeakDbarSol univ w g ∧
      ∀ z, ‖w z‖ * Real.exp (-φ z) ≤
        max (C_pt * Real.exp ε * Real.sqrt (C_DB * Real.pi * 9) * C₁)
          ((C_pt * (Real.sqrt (C_DB * Real.pi * 9) * C₁ +
            Real.sqrt Real.pi * (20 * C₁ * Real.exp (2 * (480 * M)))) +
            20 * C₁ * Real.exp (2 * (480 * M))) * Real.exp (4 * ε)) *
          Real.exp (-ε * dist z c) * A_real := by
  set K₀ := 480 * M
  set R_db := C_DB * Real.pi * 9 * (C₁ * A_real) ^ 2
  have hsqrt_R : Real.sqrt R_db = Real.sqrt (C_DB * Real.pi * 9) * C₁ * A_real := by
    simp only [R_db]; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hg_supp3 : ∀ z ∉ ball c 3, g z = 0 :=
    fun z hz ↦ hg_supp z fun hm' ↦ hz (closedBall_subset_ball (by norm_num) hm')
  have hg_L2 := lintegral_sq_mul_exp_le_of_bound (c := c) hg_supp3 hg_bd
  obtain ⟨w₀, hw₀_sol, _, hw₀_decay⟩ := hdb φ hφ hφ_lap c g hg_cont.aestronglyMeasurable
    hg_supp3 (hg_L2.trans_lt ENNReal.ofReal_lt_top)
  have hw₀_decay' :
      ∫⁻ z, ENNReal.ofReal (‖w₀ z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ε * dist z c)) ≤
        ENNReal.ofReal R_db := by
    refine hw₀_decay.trans ((mul_le_mul_of_nonneg_left hg_L2 zero_le).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hC_DB.le]; congr 1; simp only [R_db]; ring
  have hw₀_meas : AEStronglyMeasurable w₀ volume := by
    have := hw₀_sol.1.aestronglyMeasurable; rwa [Measure.restrict_univ] at this
  have hexp_meas : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    Complex.continuous_ofReal.comp hφ.continuous.neg.rexp
  have hw₀_w_meas : AEStronglyMeasurable (fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) volume :=
    hw₀_meas.mul hexp_meas.aestronglyMeasurable
  have hpt2 : LocalL2PointBound φ C_pt :=
    hpt φ _ m (isBoundedLapWeight_of_contDiff hφ hm hmM hφ_lap) 2 one_le_two (by norm_num)
  have hw₀_L2_ball : ∀ z : ℂ, eLpNorm (fun w ↦ w₀ w * (Real.exp (-φ w) : ℂ)) 2
      (volume.restrict (ball z 1)) ≤ ENNReal.ofReal (Real.sqrt R_db) := fun z ↦ by
    simpa using eLpNorm_mul_exp_ball_le_of_decay (c := c) (z := z) (s := 1)
      (hw₀_w_meas.mono_measure Measure.restrict_le_self) zero_le_one (by positivity)
      (fun w _ ↦ by rw [one_mul]; exact Real.one_le_exp (by positivity)) hw₀_decay'
  obtain ⟨H_far, hH_far_ae, hH_far_bd'⟩ := exists_far_field hpt2 hC_pt.le hε.le (by positivity)
    hφ.continuous hw₀_sol hg_supp3 hw₀_decay'
  have hH_far_bd : ∀ z : ℂ, 4 ≤ dist z c → ‖H_far z‖ * Real.exp (-φ z) ≤
      C_pt * Real.exp ε * Real.sqrt (C_DB * Real.pi * 9) * C₁ *
        Real.exp (-ε * dist z c) * A_real := fun z hz ↦
    (hH_far_bd' z hz).trans_eq (by
      rw [hsqrt_R, show ε - ε * dist z c = ε + (-ε * dist z c) by ring, Real.exp_add]; ring)
  obtain ⟨N, hN_ae, hN_bd⟩ := exists_near_field hpt2 hC_pt.le (by positivity) (by positivity)
    hφ.continuous hh hhb hg_cont hg_supp hg_bd hw₀_sol hw₀_L2_ball
  have hnear_bd : ∀ z ∈ ball c 4, ‖N z‖ * Real.exp (-φ z) ≤
      (C_pt * (Real.sqrt (C_DB * Real.pi * 9) * C₁ +
        Real.sqrt Real.pi * (20 * C₁ * Real.exp (2 * K₀))) +
        20 * C₁ * Real.exp (2 * K₀)) * A_real := fun z hz ↦
    (hN_bd z hz).trans_eq (by rw [hsqrt_R]; ring)
  let w : ℂ → ℂ := fun z ↦ if dist z c < 4 then N z else H_far z
  have hw_ae : w =ᵐ[volume] w₀ :=
    ae_eq_ite_ball_of_ae_eq hN_ae (hH_far_ae.mono fun z hz ↦ hz.symm)
  refine ⟨w, hw₀_meas.congr hw_ae.symm, isWeakDbarSol_congr_ae hw₀_sol hw_ae, fun z ↦
    le_max_mul_exp_neg_mul_of_near_far hA_nn hε.le (by positivity) (fun hz ↦ ?_) (fun hz ↦ ?_)⟩
  · simpa only [w, hz, ↓reduceIte] using hnear_bd z (mem_ball.mpr hz)
  · simpa only [w, not_lt.mpr hz, ↓reduceIte] using hH_far_bd z hz

/-! ### Assembling the local solutions over the unit-square lattice -/

/-- Weighted `L^p` mass of `f` on the unit square `k`. -/
private def sqMass (φ : ℂ → ℝ) (f : ℂ → ℂ) (p : ℝ≥0∞) (k : ℤ × ℤ) : ℝ≥0∞ :=
  eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p (volume.restrict (unitSquare k))

/-- The mass on a unit square is bounded by the global weighted `L^p` norm. -/
private lemma sqMass_le (φ : ℂ → ℝ) (f : ℂ → ℂ) (p : ℝ≥0∞) (k : ℤ × ℤ) :
    sqMass φ f p k ≤ eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume :=
  eLpNorm_mono_measure _ Measure.restrict_le_self

/-- The family of local solutions `v_k` (cut-off Cauchy transforms) and `w_k`
(Delin–Berndtsson corrections) on the unit squares, with their bounds. -/
private structure LocalSolutions (φ : ℂ → ℝ) (f : ℂ → ℂ) (p : ℝ≥0∞) (K₀ C₂ ε : ℝ) where
  vs : ℤ × ℤ → ℂ → ℂ
  ws : ℤ × ℤ → ℂ → ℂ
  gs : ℤ × ℤ → ℂ → ℂ
  hε : 0 < ε
  hC₂ : 0 ≤ C₂
  hfp : eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞
  vs_meas : ∀ k, AEStronglyMeasurable (vs k) volume
  ws_meas : ∀ k, AEStronglyMeasurable (ws k) volume
  vs_supp : ∀ k z, z ∉ ball (sqCenter k) 2 → vs k z = 0
  vs_sol : ∀ k, IsWeakDbarSol univ (vs k) ((unitSquare k).indicator f - gs k)
  ws_sol : ∀ k, IsWeakDbarSol univ (ws k) (gs k)
  vs_bd : ∀ k z, ‖vs k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
    ENNReal.ofReal (Real.exp (2 * K₀) / Real.pi) *
      ∫⁻ ζ in unitSquare k, locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ
  ws_bd : ∀ k z, ‖ws k z‖ * Real.exp (-φ z) ≤
    C₂ * Real.exp (-ε * dist z (sqCenter k)) * (sqMass φ f p k).toReal

section LocalSolutions

variable {φ : ℂ → ℝ} {f : ℂ → ℂ} {p : ℝ≥0∞} {K₀ C₂ ε : ℝ}

/-- The local masses are finite. -/
private lemma LocalSolutions.sqMass_lt_top (D : LocalSolutions φ f p K₀ C₂ ε) (k : ℤ × ℤ) :
    sqMass φ f p k < ∞ := (sqMass_le φ f p k).trans_lt D.hfp

/-- Only finitely many `v_k` are nonzero at a given point. -/
private lemma LocalSolutions.summable_vs (D : LocalSolutions φ f p K₀ C₂ ε) (z : ℂ) :
    Summable fun k : ℤ × ℤ ↦ D.vs k z := by
  let F_fin : Finset (ℤ × ℤ) :=
    (Finset.Icc ⌊z.re - 3⌋ ⌈z.re + 3⌉).product (Finset.Icc ⌊z.im - 3⌋ ⌈z.im + 3⌉)
  refine summable_of_ne_finset_zero (s := F_fin) fun k hk ↦ ?_
  by_contra hnz; apply hk
  have hz : z ∈ ball (sqCenter k) 2 := by by_contra hb; exact hnz (D.vs_supp k z hb)
  rw [mem_ball, dist_eq_norm] at hz
  have hre := (Complex.abs_re_le_norm (z - sqCenter k)).trans_lt hz
  have him := (Complex.abs_im_le_norm (z - sqCenter k)).trans_lt hz
  simp only [sqCenter, Complex.sub_re, Complex.sub_im, abs_lt] at hre him
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith),
    Int.le_ceil_iff.mpr (by linarith)⟩, Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith),
    Int.le_ceil_iff.mpr (by linarith)⟩⟩

/-- The `w_k` are summable at each point thanks to the exponential decay. -/
private lemma LocalSolutions.summable_ws (D : LocalSolutions φ f p K₀ C₂ ε) (z : ℂ) :
    Summable fun k : ℤ × ℤ ↦ D.ws k z := by
  have hne : (∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k)))) ≠ ∞ :=
    ((tsum_exp_neg_mul_dist_le D.hε z).trans_lt ENNReal.ofReal_lt_top).ne
  have hE_summ : Summable fun k : ℤ × ℤ ↦ Real.exp (-ε * dist z (sqCenter k)) := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using ENNReal.summable_toReal hne
  have hB : ∀ k, (sqMass φ f p k).toReal ≤
      (eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume).toReal :=
    fun k ↦ ENNReal.toReal_mono D.hfp.ne (sqMass_le φ f p k)
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hE_summ.mul_left (Real.exp (φ z) * C₂ *
      (eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume).toReal))
  have hC₂ := D.hC₂
  calc ‖D.ws k z‖ = Real.exp (φ z) * (‖D.ws k z‖ * Real.exp (-φ z)) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (φ z) * (C₂ * Real.exp (-ε * dist z (sqCenter k)) * (sqMass φ f p k).toReal) :=
        mul_le_mul_of_nonneg_left (D.ws_bd k z) (Real.exp_pos _).le
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB k) (by positivity))
        (Real.exp_pos _).le).trans_eq (by ring)

end LocalSolutions

/-- A countable sum of a.e. strongly measurable functions, summable pointwise, is a.e. strongly
measurable. -/
private lemma aestronglyMeasurable_tsum_of_summable {E : Type} [NormedAddCommGroup E]
    [CompleteSpace E] (fs : ℤ × ℤ → ℂ → E) (hm : ∀ k, AEStronglyMeasurable (fs k) volume)
    (hs : ∀ z, Summable fun k ↦ fs k z) :
    AEStronglyMeasurable (fun z ↦ ∑' k, fs k z) volume := by
  let e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hm (e i))
    (ae_of_all _ fun z ↦ by
      rw [show (∑' k, fs k z) = ∑' i, fs (e i) z from (e.tsum_eq _).symm]
      exact ((hs z).comp_injective e.injective).hasSum.tendsto_sum_nat)

section LocalSolutions

variable {φ : ℂ → ℝ} {f : ℂ → ℂ} {p : ℝ≥0∞} {K₀ C₂ ε : ℝ}

/-- A measurable majorant `vn = ∑ ‖v_k‖` of the local `v`-pieces, with the Young-type weighted
`L^p` bound obtained from the pointwise kernel domination. -/
private lemma LocalSolutions.exists_norm_majorant (D : LocalSolutions φ f p K₀ C₂ ε)
    (hφ : Continuous φ) (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume) :
    ∃ vn : ℂ → ℂ, AEStronglyMeasurable vn volume ∧
      (∀ z, ∑' k : ℤ × ℤ, ‖D.vs k z‖ₑ = ‖vn z‖ₑ) ∧ (∀ z, ‖∑' k, D.vs k z‖ ≤ ‖vn z‖) ∧
      eLpNorm (fun z ↦ vn z * (Real.exp (-φ z) : ℂ)) p volume ≤
        ENNReal.ofReal (6 * Real.exp (2 * K₀)) *
          eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  have hexp_meas : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    Complex.continuous_ofReal.comp hφ.neg.rexp
  set vn : ℂ → ℂ := fun z ↦ ((∑' k : ℤ × ℤ, ‖D.vs k z‖ : ℝ) : ℂ)
  have hvn_meas : AEStronglyMeasurable vn volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_tsum_of_summable (fun k z ↦ ‖D.vs k z‖)
        (fun k ↦ (D.vs_meas k).norm) fun z ↦ (D.summable_vs z).norm)
  have hvn_e : ∀ z, (∑' k : ℤ × ℤ, ‖D.vs k z‖ₑ) = ‖vn z‖ₑ := fun z ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (D.summable_vs z).norm]
    exact tsum_congr fun k ↦ (ofReal_norm _).symm
  have hvn_norm : ∀ z, ‖∑' k, D.vs k z‖ ≤ ‖vn z‖ := fun z ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
    exact norm_tsum_le_tsum_norm (D.summable_vs z).norm
  have hvn_pt : ∀ z, ‖vn z * (Real.exp (-φ z) : ℂ)‖ₑ ≤
      ENNReal.ofReal (Real.exp (2 * K₀) / Real.pi) *
        ∫⁻ ζ : ℂ, locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := fun z ↦ by
    have heq : ‖vn z * (Real.exp (-φ z) : ℂ)‖ₑ =
        (∑' k : ℤ × ℤ, ‖D.vs k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) := by
      rw [eNorm_mul, hvn_e z, ← ofReal_norm (Real.exp (-φ z) : ℂ), Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hiUnion : (∑' k : ℤ × ℤ, ∫⁻ ζ in unitSquare k,
          locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ) =
        ∫⁻ ζ : ℂ, locCauchyKernel (z - ζ) * ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ := by
      rw [← lintegral_iUnion measurableSet_unitSquare pairwise_disjoint_unitSquare,
        iUnion_unitSquare, Measure.restrict_univ]
    rw [heq, ← ENNReal.tsum_mul_right]
    exact (tsum_le_tsum fun k ↦ D.vs_bd k z).trans_eq (by rw [ENNReal.tsum_mul_left, hiUnion])
  refine ⟨vn, hvn_meas, hvn_e, hvn_norm, ?_⟩
  have hC_eq : ENNReal.ofReal (Real.exp (2 * K₀) / Real.pi) * ∫⁻ u : ℂ, locCauchyKernel u =
      ENNReal.ofReal (6 * Real.exp (2 * K₀)) := by
    rw [lintegral_locCauchyKernel, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero]
  rw [← hC_eq]
  exact young_eLpNorm_conv_le measurable_locCauchyKernel
    (hvn_meas.mul hexp_meas.aestronglyMeasurable) (hf.mul hexp_meas.aestronglyMeasurable)
    hp ENNReal.ofReal_ne_top hvn_pt

/-- The weighted `L^p` norm of `∑ v_k` is at most `6 e^{2K₀} ‖f e^{-φ}‖_p`. -/
private lemma LocalSolutions.eLpNorm_tsum_vs_le (D : LocalSolutions φ f p K₀ C₂ ε)
    (hφ : Continuous φ) (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun z ↦ (∑' k, D.vs k z) * (Real.exp (-φ z) : ℂ)) p volume ≤
      ENNReal.ofReal (6 * Real.exp (2 * K₀)) *
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  obtain ⟨vn, -, -, hvn_norm, hvn_lp⟩ := D.exists_norm_majorant hφ hp hf
  have hexp_meas : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    Complex.continuous_ofReal.comp hφ.neg.rexp
  have hv_sum_meas := aestronglyMeasurable_tsum_of_summable D.vs D.vs_meas D.summable_vs
  refine (eLpNorm_mono_eNorm (hv_sum_meas.mul hexp_meas.aestronglyMeasurable) fun z ↦ ?_).trans
    hvn_lp
  rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [Pi.mul_apply]
  rw [norm_mul, norm_mul, Complex.norm_real]
  gcongr
  exact hvn_norm z

/-- Pointwise bound of a single `w_k` in `ℝ≥0∞`. -/
private lemma LocalSolutions.eNorm_ws_le (D : LocalSolutions φ f p K₀ C₂ ε) (z : ℂ)
    (k : ℤ × ℤ) :
    ‖D.ws k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
      ENNReal.ofReal C₂ * (ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) *
        sqMass φ f p k) := by
  have hC₂ := D.hC₂
  have he := ENNReal.ofReal_le_ofReal ((D.ws_bd k z).trans_eq (by ring :
    C₂ * Real.exp (-ε * dist z (sqCenter k)) * (sqMass φ f p k).toReal =
      C₂ * (Real.exp (-ε * dist z (sqCenter k)) * (sqMass φ f p k).toReal)))
  rwa [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_toReal (D.sqMass_lt_top k).ne] at he

/-- Pointwise bound of `∑ w_k` by the lattice convolution of the local masses. -/
private lemma LocalSolutions.eNorm_tsum_ws_le (D : LocalSolutions φ f p K₀ C₂ ε) (z : ℂ) :
    ‖(∑' k, D.ws k z) * (Real.exp (-φ z) : ℂ)‖ₑ ≤ ENNReal.ofReal C₂ *
      ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * sqMass φ f p k := by
  have hnorm_sum : ‖∑' k, D.ws k z‖ₑ ≤ ∑' k : ℤ × ℤ, ‖D.ws k z‖ₑ := by
    rw [← ofReal_norm, ← tsum_congr fun k ↦ ofReal_norm (D.ws k z),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (D.summable_ws z).norm]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (D.summable_ws z).norm)
  calc ‖(∑' k, D.ws k z) * (Real.exp (-φ z) : ℂ)‖ₑ
      = ‖∑' k, D.ws k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) := by
        rw [eNorm_mul, ← ofReal_norm (Real.exp (-φ z) : ℂ), Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ (∑' k : ℤ × ℤ, ‖D.ws k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) := by gcongr
    _ = ∑' k : ℤ × ℤ, ‖D.ws k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) :=
        ENNReal.tsum_mul_right.symm
    _ ≤ ∑' k : ℤ × ℤ, ENNReal.ofReal C₂ *
          (ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * sqMass φ f p k) :=
        tsum_le_tsum (D.eNorm_ws_le z)
    _ = _ := ENNReal.tsum_mul_left

end LocalSolutions

/-! ### Discrete Young inequality on the unit-square lattice -/

/-- The lattice convolution of the local masses with the kernel `e^{-ε|z - c_k|}` is dominated by
`S_ε ‖f e^{-φ}‖_p`, where `S_ε = e^{3ε/4} · 2π/ε²`. -/
private lemma lattice_sum_le_top {φ : ℂ → ℝ} {f : ℂ → ℂ} {p : ℝ≥0∞} {ε C₂ : ℝ} (hε : 0 < ε)
    (hC₂ : 0 ≤ C₂) (z : ℂ) :
    ENNReal.ofReal C₂ * ∑' k : ℤ × ℤ,
        ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * sqMass φ f p k ≤
      ENNReal.ofReal (C₂ * (Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2))) *
        eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume :=
  calc ENNReal.ofReal C₂ * ∑' k : ℤ × ℤ,
          ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * sqMass φ f p k
      ≤ ENNReal.ofReal C₂ * ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) *
          eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume := by
        gcongr; exact sqMass_le φ f p _
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2)) *
          eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume) := by
        rw [ENNReal.tsum_mul_right]; gcongr; exact tsum_exp_neg_mul_dist_le hε z
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂]

/-- `L^q` version of the lattice Young inequality (`1 ≤ q < ∞`), stated for `q`-th powers. -/
private lemma lintegral_rpow_le_of_lattice_bound {φ : ℂ → ℝ} {f W : ℂ → ℂ} {p : ℝ≥0∞}
    {ε C₂ q : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) (hC₂ : 0 ≤ C₂)
    (hpt : ∀ z, ‖W z‖ₑ ≤ ENNReal.ofReal C₂ * ∑' k : ℤ × ℤ,
      ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * sqMass φ f p k)
    (hAs_pow : ∑' k : ℤ × ℤ, sqMass φ f p k ^ q = ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q) :
    ∫⁻ z, ‖W z‖ₑ ^ q ≤
      ENNReal.ofReal (C₂ * (Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2))) ^ q *
        ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q := by
  have hq0 : 0 < q := by linarith
  set S := Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2)
  have hS_le : ENNReal.ofReal (2 * Real.pi / ε ^ 2) ≤ ENNReal.ofReal S :=
    ENNReal.ofReal_le_ofReal ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (by positivity)))
  have hsum_pow : ∀ z : ℂ,
      (∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * sqMass φ f p k) ^ q ≤
      ENNReal.ofReal S ^ (q - 1) *
        ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) *
          sqMass φ f p k ^ q :=
    fun z ↦ (tsum_mul_rpow_le_of_one_le _ _ hq).trans (mul_le_mul_of_nonneg_right
      (ENNReal.rpow_le_rpow (tsum_exp_neg_mul_dist_le hε z) (sub_nonneg.mpr hq)) zero_le)
  have hm_exp : ∀ k : ℤ × ℤ, Measurable fun z : ℂ ↦
      ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) := fun k ↦
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_id.dist continuous_const).measurable))
  have hconv : ∫⁻ z, ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) *
      sqMass φ f p k ^ q =
        ENNReal.ofReal (2 * Real.pi / ε ^ 2) * ∑' k : ℤ × ℤ, sqMass φ f p k ^ q := by
    rw [lintegral_tsum fun k ↦ ((hm_exp k).mul_const (sqMass φ f p k ^ q)).aemeasurable]
    rw [tsum_congr fun k ↦ (lintegral_mul_const _ (hm_exp k)).trans (by
      rw [show (∫⁻ z, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k)))) =
          ENNReal.ofReal (2 * Real.pi / ε ^ 2) by
        simpa only [dist_comm] using lintegral_exp_neg_mul_dist (sqCenter k) hε]),
      ENNReal.tsum_mul_left]
  calc ∫⁻ z, ‖W z‖ₑ ^ q
      ≤ ∫⁻ z, (ENNReal.ofReal C₂ * ∑' k : ℤ × ℤ,
          ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * sqMass φ f p k) ^ q :=
        lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (hpt z) hq0.le
    _ = ENNReal.ofReal C₂ ^ q * ∫⁻ z, (∑' k : ℤ × ℤ,
          ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * sqMass φ f p k) ^ q := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        exact lintegral_const_mul' _ _
          (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne
    _ ≤ ENNReal.ofReal C₂ ^ q * ∫⁻ z, ENNReal.ofReal S ^ (q - 1) *
          ∑' k : ℤ × ℤ, ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) *
            sqMass φ f p k ^ q :=
        mul_le_mul_of_nonneg_left (lintegral_mono hsum_pow) zero_le
    _ = ENNReal.ofReal C₂ ^ q * (ENNReal.ofReal S ^ (q - 1) *
          (ENNReal.ofReal (2 * Real.pi / ε ^ 2) * ∑' k : ℤ × ℤ, sqMass φ f p k ^ q)) := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hq) ENNReal.ofReal_ne_top).ne, hconv]
    _ ≤ ENNReal.ofReal C₂ ^ q * (ENNReal.ofReal S ^ (q - 1) *
          (ENNReal.ofReal S * ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q)) := by
        rw [hAs_pow]; gcongr
    _ = ENNReal.ofReal (C₂ * S) ^ q * ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q := by
        rw [← mul_assoc (ENNReal.ofReal S ^ (q - 1))]
        nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal S)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one, sub_add_cancel,
          ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ← ENNReal.ofReal_mul hC₂]

/-- Discrete Young inequality: a function pointwise dominated by the lattice convolution of the
local masses has weighted `L^p` norm at most `C₂ S_ε ‖f e^{-φ}‖_p`. -/
private lemma eLpNorm_le_of_lattice_bound {φ : ℂ → ℝ} {f W : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ε C₂ : ℝ} (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hW : AEStronglyMeasurable W volume)
    (hF : AEStronglyMeasurable (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) volume)
    (hpt : ∀ z, ‖W z‖ₑ ≤ ENNReal.ofReal C₂ * ∑' k : ℤ × ℤ,
      ENNReal.ofReal (Real.exp (-ε * dist z (sqCenter k))) * sqMass φ f p k) :
    eLpNorm W p volume ≤ ENNReal.ofReal (C₂ * (Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2))) *
      eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  by_cases hp_inf : p = ∞
  · subst hp_inf
    rw [eLpNorm_exponent_top hW, eLpNorm_exponent_top hF, eLpNormEssSup_eq_essSup_eNorm,
      eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ (hpt z).trans
      ((lattice_sum_le_top (φ := φ) (f := f) (p := ∞) hε hC₂ z).trans_eq ?_))
    rw [eLpNorm_exponent_top hF, eLpNormEssSup_eq_essSup_eNorm]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq : 1 ≤ p.toReal := ENNReal.toReal_mono hp_inf hp
    have hq0 : 0 < p.toReal := by linarith
    set q := p.toReal
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hW,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf hF]
    have hAs_pow : (∑' k : ℤ × ℤ, sqMass φ f p k ^ q) =
        ∫⁻ ζ, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q := by
      rw [tsum_congr fun k ↦ show sqMass φ f p k ^ q =
            ∫⁻ ζ in unitSquare k, ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ ^ q from by
          dsimp only [sqMass]
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_inf
            (hF.mono_measure Measure.restrict_le_self), one_div, ← ENNReal.rpow_mul,
            inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one],
        ← lintegral_iUnion measurableSet_unitSquare pairwise_disjoint_unitSquare,
        iUnion_unitSquare, Measure.restrict_univ]
    have hr := ENNReal.rpow_le_rpow (lintegral_rpow_le_of_lattice_bound hq hε hC₂ hpt hAs_pow)
      (one_div_nonneg.mpr hq0.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hr

/-! ### The weak equation for the sum of the local solutions -/

/-- A `C¹` compactly supported `α` has bounded `∂̄α`, which vanishes off `tsupport α`. -/
private lemma exists_bound_dbar_of_hasCompactSupport {α : ℂ → ℂ} (hα1 : ContDiff ℝ 1 α)
    (hαc : HasCompactSupport α) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ z, ‖dbar α z‖ ≤ B) ∧ ∀ z ∉ tsupport α, dbar α z = 0 := by
  obtain ⟨B, hB⟩ := hαc.isCompact.exists_bound_of_continuousOn
    (BOC.continuous_dbar hα1).continuousOn
  have hd0 : ∀ z ∉ tsupport α, dbar α z = 0 := fun z hz ↦ by
    rw [dbar_eq_boc_dbar]
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hz (BOC.tsupport_dbar_subset α h)
  refine ⟨max B 0, le_max_right _ _, fun z ↦ ?_, hd0⟩
  rw [dbar_eq_boc_dbar]
  by_cases hz : z ∈ tsupport α
  · exact (hB z hz).trans (le_max_left _ _)
  · rw [← dbar_eq_boc_dbar, hd0 z hz, norm_zero]; exact le_max_right _ _

/-- A weighted local `L¹` bound for `∑ ‖f 1_{Q_k} α‖` on the unit squares. -/
private lemma tsum_lintegral_indicator_mul_ne_top {φ : ℂ → ℝ} {f : ℂ → ℂ} {p : ℝ≥0∞}
    (hφ : Continuous φ) (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume)
    (hfp : eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞) {α : ℂ → ℂ}
    (hα1 : ContDiff ℝ 1 α) (hαc : HasCompactSupport α) :
    ∑' k : ℤ × ℤ, ∫⁻ z, ‖(unitSquare k).indicator f z * α z‖ₑ ≠ ∞ := by
  have hf_meas_k : ∀ k : ℤ × ℤ, AEStronglyMeasurable
      (fun z ↦ (unitSquare k).indicator f z * α z) volume := fun k ↦
    (hf.indicator (measurableSet_unitSquare k)).mul hα1.continuous.aestronglyMeasurable
  rw [← lintegral_tsum (fun k ↦ (hf_meas_k k).eNorm)]
  have hpt_f : ∀ z, ∑' k : ℤ × ℤ, ‖(unitSquare k).indicator f z * α z‖ₑ =
      (tsupport α).indicator (fun z ↦ ‖f z * α z‖ₑ) z := fun z ↦ by
    by_cases hz : z ∈ tsupport α
    · rw [indicator_of_mem hz]
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (iUnion_unitSquare ▸ mem_univ z)
      rw [tsum_eq_single k₀ fun k hk ↦ by
        simp [Set.disjoint_right.mp (pairwise_disjoint_unitSquare hk) hk₀]]
      simp [hk₀]
    · simp [hz, image_eq_zero_of_notMem_tsupport hz]
  simp_rw [hpt_f, lintegral_indicator hαc.isCompact.measurableSet]
  have hf_int_K := integrableOn_compact_of_eLpNorm_mul_exp_lt_top hφ hp hf hfp hαc.isCompact
  obtain ⟨B_α, hB_α⟩ := hαc.isCompact.exists_bound_of_continuousOn hα1.continuous.continuousOn
  have hle_K : ∫⁻ z in tsupport α, ‖f z * α z‖ₑ ≤
      ENNReal.ofReal (max B_α 0) * ∫⁻ z in tsupport α, ‖f z‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hαc.isCompact.measurableSet (ae_of_all _ fun z hz ↦ ?_)
    rw [eNorm_mul, mul_comm (‖f z‖ₑ), ← ofReal_norm]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal ((hB_α z hz).trans (le_max_left _ _))) zero_le
  exact (hle_K.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int_K.2)).ne

section LocalSolutions

variable {φ : ℂ → ℝ} {f : ℂ → ℂ} {p : ℝ≥0∞} {K₀ C₂ ε : ℝ}

/-- The `v`-majorant is locally integrable against the weight. -/
private lemma LocalSolutions.lintegral_vs_compact_lt_top (D : LocalSolutions φ f p K₀ C₂ ε)
    (hφ : Continuous φ) (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume) {K : Set ℂ}
    (hK : IsCompact K) :
    ∫⁻ z in K, (∑' k : ℤ × ℤ, ‖D.vs k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) < ∞ := by
  obtain ⟨vn, hvn_meas, hvn_e, -, hvn_lp⟩ := D.exists_norm_majorant hφ hp hf
  have hv_int_K := integrableOn_compact_of_eLpNorm_mul_exp_lt_top hφ hp hvn_meas
    (hvn_lp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top D.hfp)) hK
  simp_rw [hvn_e]
  obtain ⟨B_nφ, hB_nφ⟩ := hK.exists_bound_of_continuousOn hφ.neg.rexp.continuousOn
  have hle_K : ∫⁻ z in K, ‖vn z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) ≤
      ENNReal.ofReal (max B_nφ 0) * ∫⁻ z in K, ‖vn z‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hK.measurableSet (ae_of_all _ fun z hz ↦ ?_)
    have hexp : Real.exp (-φ z) ≤ max B_nφ 0 :=
      (by simpa [abs_of_pos (Real.exp_pos _)] using hB_nφ z hz :
        Real.exp (-φ z) ≤ B_nφ).trans (le_max_left _ _)
    rw [mul_comm (‖vn z‖ₑ)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hexp) zero_le
  exact hle_K.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_int_K.2)

/-- The `w`-sum is bounded (weighted) by a constant, hence locally integrable. -/
private lemma LocalSolutions.lintegral_ws_compact_lt_top (D : LocalSolutions φ f p K₀ C₂ ε)
    {K : Set ℂ} (hK : IsCompact K) :
    ∫⁻ z in K, (∑' k : ℤ × ℤ, ‖D.ws k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) < ∞ := by
  have hconst : ∀ z, (∑' k : ℤ × ℤ, ‖D.ws k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) ≤
      ENNReal.ofReal (C₂ * (Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2))) *
        eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p volume := fun z ↦ by
    rw [← ENNReal.tsum_mul_right]
    exact (tsum_le_tsum (D.eNorm_ws_le z)).trans
      (by rw [ENNReal.tsum_mul_left]; exact lattice_sum_le_top D.hε D.hC₂ z)
  exact ((setLIntegral_mono_ae' hK.measurableSet
    (ae_of_all _ fun z _ ↦ hconst z)).trans_eq (setLIntegral_const _ _)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top D.hfp) hK.measure_lt_top)

/-- Pointwise domination of `∑ ‖(v_k + w_k) a‖` for a bounded multiplier `a` supported in `T`. -/
private lemma LocalSolutions.tsum_eNorm_uk_le (D : LocalSolutions φ f p K₀ C₂ ε) {T : Set ℂ}
    {a : ℂ → ℂ} {Bd Bp : ℝ} (hBd : 0 ≤ Bd) (hBp : 0 ≤ Bp) (ha : ∀ z, ‖a z‖ ≤ Bd)
    (ha0 : ∀ z ∉ T, a z = 0) (hφB : ∀ z ∈ T, Real.exp (φ z) ≤ Bp) (z : ℂ) :
    ∑' k : ℤ × ℤ, ‖(D.vs k z + D.ws k z) * a z‖ₑ ≤
      T.indicator (fun z ↦ ENNReal.ofReal (Bd * Bp) *
        ((∑' k : ℤ × ℤ, ‖D.vs k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)) +
          (∑' k : ℤ × ℤ, ‖D.ws k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)))) z := by
  by_cases hz : z ∈ T
  · rw [indicator_of_mem hz]
    have hterm : ∀ k : ℤ × ℤ, ‖(D.vs k z + D.ws k z) * a z‖ₑ ≤
        ENNReal.ofReal (Bd * Bp) *
          (‖D.vs k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) +
            ‖D.ws k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z))) := fun k ↦ by
      rw [eNorm_mul, ← ofReal_norm (a z), ← ofReal_norm (D.vs k z + D.ws k z),
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      have hle1 : ‖D.vs k z + D.ws k z‖ * ‖a z‖ ≤ (Bd * Bp) *
          (‖D.vs k z‖ * Real.exp (-φ z) + ‖D.ws k z‖ * Real.exp (-φ z)) := by
        calc ‖D.vs k z + D.ws k z‖ * ‖a z‖
            ≤ (‖D.vs k z‖ + ‖D.ws k z‖) * (Real.exp (-φ z) * Real.exp (φ z)) * Bd := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
              exact mul_le_mul (norm_add_le _ _) (ha z) (norm_nonneg _) (by positivity)
          _ ≤ (‖D.vs k z‖ + ‖D.ws k z‖) * (Real.exp (-φ z) * Bp) * Bd := by
              have := hφB z hz; gcongr
          _ = _ := by ring
      refine (ENNReal.ofReal_le_ofReal hle1).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
        ofReal_norm, ofReal_norm]
    calc ∑' k : ℤ × ℤ, ‖(D.vs k z + D.ws k z) * a z‖ₑ
        ≤ ∑' k : ℤ × ℤ, ENNReal.ofReal (Bd * Bp) *
            (‖D.vs k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z)) +
              ‖D.ws k z‖ₑ * ENNReal.ofReal (Real.exp (-φ z))) := tsum_le_tsum hterm
      _ = _ := by
          rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right,
            ENNReal.tsum_mul_right]
  · simp [hz, ha0 z hz]

/-- The sum of the integrals `∫ ‖(v_k + w_k) ∂̄α‖` is finite. -/
private lemma LocalSolutions.tsum_lintegral_uk_ne_top (D : LocalSolutions φ f p K₀ C₂ ε)
    (hφ : Continuous φ) (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume) {α : ℂ → ℂ}
    (hα1 : ContDiff ℝ 1 α) (hαc : HasCompactSupport α) :
    ∑' k : ℤ × ℤ, ∫⁻ z, ‖(D.vs k z + D.ws k z) * dbar α z‖ₑ ≠ ∞ := by
  obtain ⟨B_dα, hB_dα0, hB_dα', hd0⟩ := exists_bound_dbar_of_hasCompactSupport hα1 hαc
  obtain ⟨B_φ, hB_φ⟩ := hαc.isCompact.exists_bound_of_continuousOn hφ.rexp.continuousOn
  have huk_meas : ∀ k : ℤ × ℤ,
      AEStronglyMeasurable (fun z ↦ (D.vs k z + D.ws k z) * dbar α z) volume :=
    fun k ↦ ((D.vs_meas k).add (D.ws_meas k)).mul
      (BOC.continuous_dbar hα1).aestronglyMeasurable
  have hpt := D.tsum_eNorm_uk_le hB_dα0 (le_max_right B_φ 0) hB_dα' hd0
    (fun z hz ↦ (by simpa [abs_of_pos (Real.exp_pos _)] using hB_φ z hz :
      Real.exp (φ z) ≤ B_φ).trans (le_max_left _ _))
  rw [← lintegral_tsum (fun k ↦ (huk_meas k).eNorm)]
  obtain ⟨vn, hvn_meas, hvn_e, -, -⟩ := D.exists_norm_majorant hφ hp hf
  have hm_v : AEMeasurable
      (fun z ↦ (∑' k : ℤ × ℤ, ‖D.vs k z‖ₑ) * ENNReal.ofReal (Real.exp (-φ z)))
      (volume.restrict (tsupport α)) := by
    simp_rw [hvn_e]
    exact (hvn_meas.eNorm.mul (ENNReal.continuous_ofReal.measurable.comp
      hφ.neg.rexp.measurable).aemeasurable).mono_measure Measure.restrict_le_self
  refine (lt_of_le_of_lt (lintegral_mono hpt) ?_).ne
  rw [lintegral_indicator hαc.isCompact.measurableSet,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm_v]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨D.lintegral_vs_compact_lt_top hφ hp hf hαc.isCompact,
      D.lintegral_ws_compact_lt_top hαc.isCompact⟩)

/-- The sum of the local solutions satisfies the weak `∂̄`-equation against test functions. -/
private lemma LocalSolutions.integral_mul_dbar_eq (D : LocalSolutions φ f p K₀ C₂ ε)
    (hφ : Continuous φ) (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume) {α : ℂ → ℂ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hαc : HasCompactSupport α) :
    ∫ z, ((∑' k, D.vs k z) + ∑' k, D.ws k z) * dbar α z = -∫ z, f z * α z := by
  have hα1 := BOC.contDiff_one_of_top hα
  have huk_sol : ∀ k : ℤ × ℤ, IsWeakDbarSol univ (fun z ↦ D.vs k z + D.ws k z)
      ((unitSquare k).indicator f) := fun k ↦ by
    have hsum := isWeakDbarSol_add (D.vs_sol k) (D.ws_sol k)
    rwa [show (unitSquare k).indicator f - D.gs k + D.gs k = (unitSquare k).indicator f from
      sub_add_cancel _ _] at hsum
  have hu_eq : ∀ z, ((∑' k, D.vs k z) + ∑' k, D.ws k z) * dbar α z =
      ∑' k : ℤ × ℤ, (D.vs k z + D.ws k z) * dbar α z := fun z ↦ by
    rw [← (D.summable_vs z).tsum_add (D.summable_ws z), ← tsum_mul_right]
  have hf_eq : ∀ z, f z * α z = ∑' k : ℤ × ℤ, (unitSquare k).indicator f z * α z := fun z ↦ by
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (iUnion_unitSquare ▸ mem_univ z)
    rw [tsum_eq_single k₀ fun k hk ↦ by
      simp [Set.disjoint_right.mp (pairwise_disjoint_unitSquare hk) hk₀]]
    simp [hk₀]
  have huk_meas : ∀ k : ℤ × ℤ,
      AEStronglyMeasurable (fun z ↦ (D.vs k z + D.ws k z) * dbar α z) volume :=
    fun k ↦ ((D.vs_meas k).add (D.ws_meas k)).mul
      (BOC.continuous_dbar hα1).aestronglyMeasurable
  have hf_meas_k : ∀ k : ℤ × ℤ, AEStronglyMeasurable
      (fun z ↦ (unitSquare k).indicator f z * α z) volume := fun k ↦
    (hf.indicator (measurableSet_unitSquare k)).mul hα1.continuous.aestronglyMeasurable
  calc ∫ z, ((∑' k, D.vs k z) + ∑' k, D.ws k z) * dbar α z
      = ∫ z, ∑' k : ℤ × ℤ, (D.vs k z + D.ws k z) * dbar α z := by simp_rw [hu_eq]
    _ = ∑' k : ℤ × ℤ, ∫ z, (D.vs k z + D.ws k z) * dbar α z :=
        integral_tsum huk_meas (D.tsum_lintegral_uk_ne_top hφ hp hf hα1 hαc)
    _ = ∑' k : ℤ × ℤ, -∫ z, (unitSquare k).indicator f z * α z :=
        tsum_congr fun k ↦ (huk_sol k).2.2 α hα hαc (subset_univ _)
    _ = -∑' k : ℤ × ℤ, ∫ z, (unitSquare k).indicator f z * α z := tsum_neg
    _ = -∫ z, ∑' k : ℤ × ℤ, (unitSquare k).indicator f z * α z := by
        rw [integral_tsum hf_meas_k
          (tsum_lintegral_indicator_mul_ne_top hφ hp hf D.hfp hα1 hαc)]
    _ = -∫ z, f z * α z := by simp_rw [← hf_eq]

end LocalSolutions

/-! ### Smooth Theorem A and main Theorem A -/

private lemma theoremA_smooth (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C₀ : ℝ≥0, ∀ (φ : ℂ → ℝ), ContDiff ℝ 2 φ →
      (∀ z, m ≤ paperLap φ z ∧ paperLap φ z ≤ M) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧
          eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
            C₀ * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  have hM : 0 < M := hm.trans_le hmM
  obtain ⟨B_χ, hB_χ0, hB_χ⟩ := stdBump_dbar_bound
  obtain ⟨C_DB, ε, hC_DB, hε, hdb⟩ := delin_berndtsson_decay_aux m M 3 hm hmM (by norm_num)
  obtain ⟨C_pt, hC_pt, hpt⟩ := exists_local_pointwise_bound M 1 hM one_pos le_rfl
  set K₀ := 480 * M
  set C₁ := 4 / Real.pi * B_χ * Real.exp (2 * K₀)
  have hC₁ : 0 < C₁ := by positivity
  set C₂ := max (C_pt * Real.exp ε * Real.sqrt (C_DB * Real.pi * 9) * C₁)
    ((C_pt * (Real.sqrt (C_DB * Real.pi * 9) * C₁ +
      Real.sqrt Real.pi * (20 * C₁ * Real.exp (2 * K₀))) +
      20 * C₁ * Real.exp (2 * K₀)) * Real.exp (4 * ε))
  set S_ε := Real.exp (3 / 4 * ε) * (2 * Real.pi / ε ^ 2)
  set C_v := 6 * Real.exp (2 * K₀)
  set C_w := C₂ * S_ε
  set C₀ : ℝ≥0 := Real.toNNReal (C_v + C_w)
  have hC₀_coe : (C₀ : ℝ≥0∞) = ENNReal.ofReal C_v + ENNReal.ofReal C_w := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ⟨C₀, fun φ hφ hφ_lap p hp f hf hfp ↦ ?_⟩
  have hbounds : ∀ z, |paperLap φ z| ≤ M := fun z ↦
    abs_le.mpr ⟨by linarith [(hφ_lap z).1, hm, hM], (hφ_lap z).2⟩
  choose vs gs hs hvs_meas hgs_cont hgs_supp hhs_diff hhs_bd hvs_sol hvs_supp hgs_bd hvs_bd
    using fun k : ℤ × ℤ ↦ build_local_v hφ hbounds hp hf hfp hB_χ0 hB_χ k
  choose ws hws_meas hws_sol hws_bd using fun k : ℤ × ℤ ↦
    build_local_w hm hmM hC_DB hε hC_pt hC₁ hdb hpt hφ hφ_lap (hgs_cont k) (hgs_supp k)
      (hhs_diff k) (hhs_bd k) ENNReal.toReal_nonneg (hgs_bd k)
  have hC₂ : 0 ≤ C₂ := by positivity
  let D : LocalSolutions φ f p K₀ C₂ ε := ⟨vs, ws, gs, hε, hC₂, hfp, hvs_meas, hws_meas,
    hvs_supp, hvs_sol, hws_sol, hvs_bd, hws_bd⟩
  have hexp_meas : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) :=
    Complex.continuous_ofReal.comp hφ.continuous.neg.rexp
  have hv_lp := D.eLpNorm_tsum_vs_le hφ.continuous hp hf
  have hw_lp : eLpNorm (fun z ↦ (∑' k, D.ws k z) * (Real.exp (-φ z) : ℂ)) p volume ≤
      ENNReal.ofReal C_w * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume :=
    eLpNorm_le_of_lattice_bound hp hε hC₂
      ((aestronglyMeasurable_tsum_of_summable D.ws D.ws_meas D.summable_ws).mul
        hexp_meas.aestronglyMeasurable) (hf.mul hexp_meas.aestronglyMeasurable) D.eNorm_tsum_ws_le
  have hu_lp : eLpNorm (fun z ↦ ((∑' k, D.vs k z) + ∑' k, D.ws k z) *
        (Real.exp (-φ z) : ℂ)) p volume ≤
      C₀ * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
    rw [show (fun z ↦ ((∑' k, D.vs k z) + ∑' k, D.ws k z) * (Real.exp (-φ z) : ℂ)) =
        (fun z ↦ (∑' k, D.vs k z) * (Real.exp (-φ z) : ℂ)) +
          (fun z ↦ (∑' k, D.ws k z) * (Real.exp (-φ z) : ℂ)) from by ext z; simp [add_mul]]
    exact (eLpNorm_add_le hp).trans ((add_le_add hv_lp hw_lp).trans_eq (by rw [← add_mul, hC₀_coe]))
  have hu_meas : AEStronglyMeasurable (fun z ↦ (∑' k, D.vs k z) + ∑' k, D.ws k z) volume :=
    (aestronglyMeasurable_tsum_of_summable D.vs D.vs_meas D.summable_vs).add
      (aestronglyMeasurable_tsum_of_summable D.ws D.ws_meas D.summable_ws)
  have hu_lp_lt := hu_lp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfp)
  exact ⟨fun z ↦ (∑' k, D.vs k z) + ∑' k, D.ws k z,
    ⟨locallyIntegrable_of_eLpNorm_mul_exp_lt_top hφ.continuous hp hu_meas hu_lp_lt,
      locallyIntegrable_of_eLpNorm_mul_exp_lt_top hφ.continuous hp hf hfp,
      fun α hα hαc _ ↦ D.integral_mul_dbar_eq hφ.continuous hp hf hα hαc⟩, hu_lp⟩

/-- **Theorem A (Christ [4], p. 251):** For `0 < m ≤ Δφ ≤ M` and any `1 ≤ p ≤ ∞`, the equation
`∂̄u = f` has a weak solution on `ℂ` with `‖u e^{-φ}‖_{L^p} ≤ C ‖f e^{-φ}‖_{L^p}`, where `C`
depends only on `m` and `M`. -/
theorem theoremA_aux (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ C : ℝ≥0, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsBoundedLapWeight φ μ m M →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ f : ℂ → ℂ, AEStronglyMeasurable f volume →
        eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume < ∞ →
        ∃ u : ℂ → ℂ, IsWeakDbarSol univ u f ∧
          eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
            C * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
  obtain ⟨C₀, hC₀⟩ := theoremA_smooth m M hm hmM
  refine ⟨Real.toNNReal (Real.exp M) * C₀, fun φ μ hφ p hp f hf hfp ↦ ?_⟩
  obtain ⟨ψ, hψ_cd, hψ_lap, _, hψ_sub, _, _⟩ := exists_smooth_mollification hφ one_pos
  have hfp_ψ : eLpNorm (fun z ↦ f z * (Real.exp (-ψ z) : ℂ)) p volume ≤
      eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume := by
    refine eLpNorm_mono_eNorm
      (hf.mul (Complex.continuous_ofReal.comp hψ_cd.continuous.neg.rexp).aestronglyMeasurable)
      fun z ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr; linarith [(hψ_sub z).1]
  obtain ⟨u, hu_sol, hu_lp_ψ⟩ :=
    hC₀ ψ (hψ_cd.of_le (by simp)) hψ_lap p hp f hf (hfp_ψ.trans_lt hfp)
  refine ⟨u, hu_sol, ?_⟩
  have hu_meas : AEStronglyMeasurable u volume := by
    have := hu_sol.1.aestronglyMeasurable; rwa [Measure.restrict_univ] at this
  have hu_le_φ : eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
      ENNReal.ofReal (Real.exp M) * eLpNorm (fun z ↦ u z * (Real.exp (-ψ z) : ℂ)) p volume := by
    have h1 : eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
        eLpNorm ((Real.exp M : ℝ) • (fun z ↦ u z * (Real.exp (-ψ z) : ℂ))) p volume := by
      refine eLpNorm_mono_eNorm (hu_meas.mul (Complex.continuous_ofReal.comp
        hφ.subharmonic.continuous.neg.rexp).aestronglyMeasurable) fun z ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-φ z) ≤ Real.exp M * Real.exp (-ψ z) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(hψ_sub z).2])
      exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_eq (by ring)
    refine h1.trans_eq ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
  have hexp_coe : ((Real.toNNReal (Real.exp M) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Real.exp M) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le]
  refine hu_le_φ.trans ((mul_le_mul_of_nonneg_left
    (hu_lp_ψ.trans (mul_le_mul_of_nonneg_left hfp_ψ zero_le)) zero_le).trans_eq ?_)
  rw [ENNReal.coe_mul, hexp_coe, mul_assoc]

end BD
