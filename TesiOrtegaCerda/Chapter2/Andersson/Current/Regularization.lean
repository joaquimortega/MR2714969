/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Andersson.Current.Transfer
public import TesiOrtegaCerda.Chapter2.Andersson.Theorem14
public import TesiOrtegaCerda.Chapter2.Bounded.Lemma26Slices

/-!
# Andersson's formula for currents: the regularised potential

`uReg u n` is smooth in `ℂ²`, satisfies Andersson's formula, and its current is an average of the
current of `u` (blueprint `M50_GeneralData.md`, step C2).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff

namespace Tesi.Andersson

open ZB Tesi.Bounded

/-- Lebesgue measure of `ℂ²` is a Haar measure. -/
local instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The `n`-th regularisation of `u`. Source of the construction: `Bounded/Lemma26.lean`. -/
def uReg (u : ℂ × ℂ → ℝ) (n : ℕ) (z : ℂ × ℂ) : ℝ :=
  smth (eps n) ((bidisc : Set (ℂ × ℂ)).indicator u) (dil n • z)

variable {u : ℂ × ℂ → ℝ} {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)}
  {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

lemma contDiff_uReg (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) (n : ℕ) :
    ContDiff ℝ ∞ (uReg u n) :=
  (contDiff_smth (eps_pos n) ((integrable_indicator_iff measurableSet_bidisc).2 hi)).comp
    (contDiff_id.const_smul (dil n))

lemma contDiff_ofReal_uReg (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) (n : ℕ) :
    ContDiff ℝ ∞ fun z ↦ (uReg u n z : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_uReg hi n)

/-- Andersson's formula for the regularisation. -/
lemma uReg_formula (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) (n : ℕ) {z : ℂ × ℂ}
    (hz : z ∈ (bidisc : Set (ℂ × ℂ))) :
    (uReg u n z : ℂ) = pluriharmonicPart (fun ζ ↦ (uReg u n ζ : ℂ)) z
      + anderssonSolution (fun ζ ↦ (uReg u n ζ : ℂ)) z :=
  theorem1_4 one_lt_two ((contDiff_ofReal_uReg hi n).of_le
    (WithTop.coe_le_coe.2 le_top)).contDiffOn hz

lemma continuousOn_dz_dzbar_uReg (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) (n : ℕ)
    (j k : Fin 2) : ContinuousOn (dz j (dzbar k fun ζ ↦ (uReg u n ζ : ℂ))) cbidisc := by
  have h : ContDiffOn ℝ 2 (fun ζ ↦ (uReg u n ζ : ℂ)) (ball 0 2) :=
    ((contDiff_ofReal_uReg hi n).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
  exact (continuousOn_dz_dz one_lt_two (contDiffOn_dz h k).2 j).1

/-- The regularisation as an integral of `u`. -/
lemma uReg_eq_integral (n : ℕ) (z : ℂ × ℂ) :
    (uReg u n z : ℂ) = ∫ t, (bump (eps n) (t - dil n • z) : ℂ) * (u t : ℂ)
      ∂(volume.restrict (bidisc : Set (ℂ × ℂ))) := by
  rw [uReg, smth, ← integral_complex_ofReal, ← integral_indicator measurableSet_bidisc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ (bidisc : Set (ℂ × ℂ))
  · simp only [indicator_of_mem ht]
    push_cast
    ring
  · simp [indicator_of_notMem ht]

/-- The coefficients of the current of the regularisation. -/
lemma dz_dzbar_uReg (hu : IsSolution Θ u) (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ)))
    (hH : IsDensity Θ σ H) (n : ℕ) (j k : Fin 2) {z : ℂ × ℂ}
    (hz : z ∈ (bidisc : Set (ℂ × ℂ))) :
    dz j (dzbar k fun ζ ↦ (uReg u n ζ : ℂ)) z
      = (dil n : ℂ) ^ 2 * ∫ t, (bump (eps n) (t - dil n • z) : ℂ) * H j k t ∂σ := by
  have hz1 : ‖z‖ < 1 := by
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨mem_ball_zero_iff.1 hz.1, mem_ball_zero_iff.1 hz.2⟩
  have hsm : ‖dil n • z‖ + eps n < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (dil_pos n).le]
    have := mul_lt_mul_of_pos_left hz1 (dil_pos n)
    have := dil_add n
    have := eps_pos n
    linarith
  have hF := (integrable_indicator_iff measurableSet_bidisc).2 hi
  have e : leviCoeff (uReg u n) j k z
      = (dil n : ℂ) ^ 2 * Θ.coeff j k (bumpTest (eps_pos n) (dil n • z) hsm) := by
    have e' : uReg u n = fun z ↦ smth (eps n) ((bidisc : Set (ℂ × ℂ)).indicator u) (dil n • z) :=
      rfl
    rw [e', leviCoeff_comp_smul ((contDiff_smth (eps_pos n) hF).of_le
      (WithTop.coe_le_coe.2 le_top)), leviCoeff_smth_eq_coeff hu hi (eps_pos n)]
  change leviCoeff (uReg u n) j k z = _
  rw [e, hH.coeff_eq]
  rfl

/-- The limit of the integrals against the regularisations of `u`. -/
lemma tendsto_integral_mul_uReg (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) {g : ℂ × ℂ → ℂ}
    {C : ℝ} (hgc : ContinuousOn g (bidisc : Set (ℂ × ℂ))) (hC : 0 ≤ C)
    (hg : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), ‖g z‖ ≤ C * weight 0 0 z) :
    Tendsto (fun n ↦ ∫ z in (bidisc : Set (ℂ × ℂ)), g z * (uReg u n z : ℂ)) atTop
      (𝓝 (∫ z in (bidisc : Set (ℂ × ℂ)), g z * (u z : ℂ))) := by
  have hν : (volume.restrict (bidisc : Set (ℂ × ℂ))) (bidisc : Set (ℂ × ℂ))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_bidisc.compl, compl_inter_self, measure_empty]
  have hF : Integrable (fun t ↦ (u t : ℂ)) (volume.restrict (bidisc : Set (ℂ × ℂ))) := hi.ofReal
  have hFi : Integrable (fun t ↦ weight 0 0 t * ‖(u t : ℂ)‖)
      (volume.restrict (bidisc : Set (ℂ × ℂ))) := by
    simpa [weight] using hF.norm
  refine (tendsto_integral_testReg hν hF.aestronglyMeasurable hFi hgc hC hg).congr fun n ↦ ?_
  simp only [uReg_eq_integral]
  exact (integral_mul_reg hν hF.aestronglyMeasurable hFi hgc hC hg n).symm

/-- The limit of the integrals against the currents of the regularisations. -/
lemma tendsto_integral_mul_theta [SFinite σ] (hu : IsSolution Θ u)
    (hi : IntegrableOn u (bidisc : Set (ℂ × ℂ))) (hH : IsDensity Θ σ H) {j k : Fin 2}
    {a b : ℕ} (hFi : Integrable (fun t ↦ weight a b t * ‖H j k t‖) σ) {g : ℂ × ℂ → ℂ} {C : ℝ}
    (hgc : ContinuousOn g (bidisc : Set (ℂ × ℂ))) (hC : 0 ≤ C)
    (hg : ∀ z ∈ (bidisc : Set (ℂ × ℂ)), ‖g z‖ ≤ C * weight a b z) :
    Tendsto (fun n ↦ ∫ z in (bidisc : Set (ℂ × ℂ)),
        g z * dz j (dzbar k fun ζ ↦ (uReg u n ζ : ℂ)) z) atTop
      (𝓝 (∫ z, g z * H j k z ∂σ)) := by
  have hF : AEStronglyMeasurable (H j k) σ := (hH.measurable j k).aestronglyMeasurable
  have h := tendsto_integral_testReg hH.measure_compl hF hFi hgc hC hg
  have hl : Tendsto (fun n ↦ (dil n : ℂ) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto dil atTop (𝓝 1) := by
      change Tendsto (fun n ↦ 1 - 2 * eps n) atTop (𝓝 1)
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_eps.const_mul 2)
      rwa [mul_zero, sub_zero] at h
    have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).pow 2
    rwa [Complex.ofReal_one, one_pow] at h2
  have h' := hl.mul h
  rw [one_mul] at h'
  refine h'.congr fun n ↦ ?_
  rw [← integral_mul_reg hH.measure_compl hF hFi hgc hC hg n, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_bidisc fun z hz ↦ ?_
  simp only [dz_dzbar_uReg hu hi hH n j k hz]
  ring

end Tesi.Andersson
