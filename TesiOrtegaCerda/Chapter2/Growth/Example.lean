/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TesiOrtegaCerda.Chapter2.Growth.Graph
public import ZeroSetsBidisk.Operators.ForelliRudin
public import ZeroSetsBidisk.Currents
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# The example of chapter 2, §3: the current of a graph

For `g : D → D` holomorphic the current of the graph of `g` satisfies the conditions of
Proposition 3.2, and the mass of `θ₁₂` is `(π / 2) ∫ |g'|`.

## Implementation notes, Part E

* The passage from the coefficients `θ_jk` of Lemma 3.3 to the total variations `|θ_jk| = |H_jk| σ`
  compares `σ` and the image of the area of the disc under `w ↦ (w, g w)`: both are densities with
  respect to their sum, and the densities agree almost everywhere because their integrals against
  test functions do.
* CORRECTION: the thesis writes the conditions with `α = 0`, while Proposition 3.2 asks `α > 0`;
  they hold for every `α ≥ 0`. The thesis omits the condition on `θ₂₂`, which is the trivial one,
  and the factor `(1 - |λ|²) / |1 - λ̄ z₁|²` in the first integral of p. 93.
* NOTEBOOK: the critical Forelli–Rudin estimate `∫_D |1 - w̄ z|⁻² ≤ C log (e / ρ(z))` is a private
  copy of the lemma of `Theorem34.lean` (Part D), which cannot be imported while it depends on the
  statement scaffold.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ComplexConjugate Distributions Real

namespace Tesi.Growth

variable {Θ : ZB.ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}
  {g : ℂ → ℂ}

/-- The total variation of `θ_jk` for the current of the graph of `g`. -/
private lemma lintegral_enorm_coeff (hg : DifferentiableOn ℂ g ZB.disc)
    (hgd : MapsTo g ZB.disc ZB.disc) (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖z.2 - g z.1‖)
    (hH : ZB.IsDensity Θ σ H) (j k : Fin 2) {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, F ζ * ‖H j k ζ‖ₑ ∂σ = ENNReal.ofReal (π / 2) *
      ∫⁻ w in ZB.disc, F (w, g w) * (‖graphNormal g j w‖ₑ * ‖graphNormal g k w‖ₑ) := by
  classical
  have hdisc : IsOpen ZB.disc := isOpen_ball
  have hbidisc : IsOpen (ZB.bidisc : Set (ℂ × ℂ)) := ZB.bidisc.isOpen
  -- the parametrization of the graph
  set G : ℂ → ℂ := ZB.disc.piecewise g fun _ ↦ 0
  have hGm : Measurable G :=
    hg.continuousOn.measurable_piecewise continuousOn_const hdisc.measurableSet
  have hGg : ∀ w ∈ ZB.disc, G w = g w := fun w hw ↦ piecewise_eq_of_mem _ _ _ hw
  set γ : ℂ → ℂ × ℂ := fun w ↦ (w, G w) with hγ
  have hγm : Measurable γ := measurable_id.prodMk hGm
  set ν : Measure (ℂ × ℂ) := (volume.restrict ZB.disc).map γ with hν
  have : IsFiniteMeasure (volume.restrict ZB.disc) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : SigmaFinite σ := hH.sigmaFinite
  have hν0 : ν (ZB.bidisc : Set (ℂ × ℂ))ᶜ = 0 := by
    rw [hν, Measure.map_apply hγm hbidisc.measurableSet.compl,
      Measure.restrict_apply (hγm hbidisc.measurableSet.compl), measure_eq_zero_iff_ae_notMem]
    refine ae_of_all _ fun w hw ↦ hw.1 ⟨hw.2, ?_⟩
    change G w ∈ ZB.disc
    rw [hGg w hw.2]
    exact hgd hw.2
  set μ := σ + ν with hμ
  have hσμ : σ ≤ μ := Measure.le_add_right le_rfl
  have hνμ : ν ≤ μ := Measure.le_add_left le_rfl
  set a := σ.rnDeriv μ
  set b := ν.rnDeriv μ
  have ham : Measurable a := Measure.measurable_rnDeriv _ _
  have hbm : Measurable b := Measure.measurable_rnDeriv _ _
  have ha1 : ∀ᵐ z ∂μ, a z ≤ 1 := Measure.rnDeriv_le_one_of_le hσμ
  have hb1 : ∀ᵐ z ∂μ, b z ≤ 1 := Measure.rnDeriv_le_one_of_le hνμ
  have hreal : ∀ c : ℝ≥0∞, c ≤ 1 → ‖(c.toReal : ℂ)‖ ≤ 1 := by
    intro c hc
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hc)
  -- the coefficients of the normal
  set V : ℂ × ℂ → ℂ := fun z ↦ graphNormal g j z.1 * conj (graphNormal g k z.1) with hV
  have hnm : ∀ i, Measurable (graphNormal g i) := by
    intro i
    unfold graphNormal
    split
    exacts [measurable_deriv g, measurable_const]
  have hVm : Measurable V := ((hnm j).comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp ((hnm k).comp measurable_fst))
  have hnc : ∀ i, ContinuousOn (graphNormal g i) ZB.disc := by
    intro i
    unfold graphNormal
    split
    exacts [(hg.deriv hdisc).continuousOn, continuousOn_const]
  have hVc : ContinuousOn V (ZB.bidisc : Set (ℂ × ℂ)) := by
    have h1 : MapsTo Prod.fst (ZB.bidisc : Set (ℂ × ℂ)) ZB.disc := fun z hz ↦ hz.1
    exact ((hnc j).comp continuousOn_fst h1).mul
      (Complex.continuous_conj.comp_continuousOn ((hnc k).comp continuousOn_fst h1))
  set f : ℂ × ℂ → ℂ := fun z ↦
    ((a z).toReal : ℂ) * H j k z - (π / 2 : ℝ) * (((b z).toReal : ℂ) * V z) with hf
  have hfm : Measurable f :=
    ((Complex.measurable_ofReal.comp ham.ennreal_toReal).mul (hH.measurable j k)).sub
      (measurable_const.mul
        ((Complex.measurable_ofReal.comp hbm.ennreal_toReal).mul hVm))
  have hμK : ∀ K ⊆ (ZB.bidisc : Set (ℂ × ℂ)), IsCompact K → μ K < ⊤ := by
    intro K hK hKc
    have : IsFiniteMeasure ν := by rw [hν]; infer_instance
    rw [hμ, add_apply]
    exact ENNReal.add_lt_top.2 ⟨hH.lt_top K hK hKc, measure_lt_top _ _⟩
  have hfi : LocallyIntegrableOn f ZB.bidisc μ := by
    rw [locallyIntegrableOn_iff hbidisc.isLocallyClosed]
    intro K hK hKc
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hVc.mono hK)
    refine Measure.integrableOn_of_bounded (M := 1 + π / 2 * max M 0) (hμK K hK hKc).ne
      hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet, ae_restrict_of_ae ha1,
      ae_restrict_of_ae hb1] with z hz haz hbz
    have h1 : ‖((a z).toReal : ℂ) * H j k z‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul (hreal _ haz) (hH.norm_le_one j k z) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have h2 : ‖((b z).toReal : ℂ) * V z‖ ≤ max M 0 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hreal _ hbz)).trans
        ((hM z hz).trans (le_max_left _ _))
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hf0 := hbidisc.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfi fun t ht htc hts ↦ by
    let φ : 𝓓(ZB.bidisc, ℂ) := ZB.ofRealTest ⟨t, ht, htc, hts⟩
    have hφ : ∀ z, φ z = t z := fun z ↦ by simp [φ, ZB.ofRealTest_apply]
    have h1 : Integrable (fun z ↦ φ z * H j k z) σ := hH.integrable_testFunction φ j k
    have h2 : Integrable (fun z ↦ φ z * V z) ν := by
      have : IsFiniteMeasure ν := by rw [hν]; infer_instance
      obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
        (φ.continuous.continuousOn.mul (hVc.mono φ.tsupport_subset))
      refine Integrable.of_bound (φ.continuous.measurable.mul hVm).aestronglyMeasurable
        (max M 0) (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ tsupport φ
      · exact (hM z hz).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, norm_zero]
        exact le_max_right _ _
    have h1' := (integrable_rnDeriv_smul_iff (Measure.absolutelyContinuous_of_le hσμ)).2 h1
    have h2' := (integrable_rnDeriv_smul_iff (Measure.absolutelyContinuous_of_le hνμ)).2 h2
    have e : ∀ z, t z • f z = (a z).toReal • (φ z * H j k z) -
        (π / 2 : ℝ) * ((b z).toReal • (φ z * V z)) := by
      intro z
      simp only [hf, Complex.real_smul, hφ]
      ring
    simp only [e]
    rw [integral_sub h1' (h2'.const_mul _), integral_const_mul,
      integral_rnDeriv_smul (Measure.absolutelyContinuous_of_le hσμ),
      integral_rnDeriv_smul (Measure.absolutelyContinuous_of_le hνμ), ← hH.coeff_eq,
      lemma3_3 hg hΘ, sub_eq_zero, hν,
      integral_map (f := fun z ↦ φ z * V z) hγm.aemeasurable
        (φ.continuous.measurable.mul hVm).aestronglyMeasurable]
    congr 1
    refine setIntegral_congr_fun hdisc.measurableSet fun w hw ↦ ?_
    simp only [hγ, hV, hGg w hw]
  have hμ0 : ∀ᵐ z ∂μ, z ∈ (ZB.bidisc : Set (ℂ × ℂ)) := by
    refine ae_iff.2 ?_
    change μ (ZB.bidisc : Set (ℂ × ℂ))ᶜ = 0
    rw [hμ, add_apply, hH.measure_compl, hν0, add_zero]
  have key : ∀ᵐ z ∂μ, a z * ‖H j k z‖ₑ = ENNReal.ofReal (π / 2) * (b z * ‖V z‖ₑ) := by
    filter_upwards [hf0, hμ0, ha1, hb1] with z hz hzb haz hbz
    have h1 : ∀ c : ℝ≥0∞, c ≤ 1 → ‖(c.toReal : ℂ)‖ₑ = c := by
      intro c hc
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hc)]
    have h2 := congrArg (‖·‖ₑ) (sub_eq_zero.1 (hz hzb))
    have h3 : ‖((π / 2 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (π / 2) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simpa only [eNorm_mul, h1 _ haz, h1 _ hbz, h3] using h2
  have hHm : Measurable fun z ↦ F z * ‖H j k z‖ₑ := hF.mul (hH.measurable j k).eNorm
  have hVm' : Measurable fun z ↦ F z * ‖V z‖ₑ := hF.mul hVm.eNorm
  calc ∫⁻ ζ, F ζ * ‖H j k ζ‖ₑ ∂σ
      = ∫⁻ z, a z * (F z * ‖H j k z‖ₑ) ∂μ :=
        (lintegral_rnDeriv_mul (Measure.absolutelyContinuous_of_le hσμ) hHm.aemeasurable).symm
    _ = ∫⁻ z, ENNReal.ofReal (π / 2) * (b z * (F z * ‖V z‖ₑ)) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [key] with z hz
        rw [mul_left_comm, hz]
        ring
    _ = ENNReal.ofReal (π / 2) * ∫⁻ z, F z * ‖V z‖ₑ ∂ν := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_rnDeriv_mul (Measure.absolutelyContinuous_of_le hνμ) hVm'.aemeasurable]
    _ = _ := by
        rw [hν, lintegral_map hVm' hγm]
        congr 1
        refine setLIntegral_congr_fun hdisc.measurableSet fun w hw ↦ ?_
        simp only [hγ, hV, hGg w hw, eNorm_mul, RCLike.eNorm_conj]

/-- **The mass of `θ₁₂` in the example of §3**: `∫ |θ₁₂| = (π / 2) ∫ |g'|`. It is infinite for the
function of `exists_not_integrable_deriv`. -/
theorem example3_mixed_eq {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g ZB.disc)
    (hgd : MapsTo g ZB.disc ZB.disc) (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖z.2 - g z.1‖)
    (hH : ZB.IsDensity Θ σ H) :
    ∫⁻ ζ, ‖H 0 1 ζ‖ₑ ∂σ = ENNReal.ofReal (Real.pi / 2) * ∫⁻ w in ZB.disc, ‖deriv g w‖ₑ := by
  have h := lintegral_enorm_coeff hg hgd hΘ hH 0 1 (F := fun _ ↦ 1) measurable_const
  simpa [graphNormal] using h

private lemma rho_le_two_mul {u z : ℂ} (hu : u ∈ ZB.disc) (hz : z ∈ ZB.disc) :
    0 < ZB.rho u ∧ ZB.rho u ≤ 1 ∧ ZB.rho u ≤ 2 * ‖1 - conj u * z‖ := by
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hu0 := norm_nonneg u
  have h : 1 - ‖u‖ ≤ ‖1 - conj u * z‖ := by
    have h1 := norm_sub_norm_le 1 (conj u * z)
    rw [norm_one, norm_mul, RCLike.norm_conj] at h1
    nlinarith [norm_nonneg z]
  unfold ZB.rho
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith [sq_nonneg (1 - ‖u‖)]

/- The critical case of the Forelli–Rudin estimate. The proof is that of
`Tesi.Growth.lintegral_disc_inv_sq_le` of `Theorem34.lean`, copied while that file imports the
statement scaffold. -/
private lemma disc_inv_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ZB.disc,
    ∫⁻ w in ZB.disc, ENNReal.ofReal ((‖1 - conj w * z‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (C * Real.log (Real.exp 1 / ZB.rho z)) := by
  refine ⟨8 * (8 * π) ^ 2, by positivity, fun z hz ↦ ?_⟩
  have hρ := (rho_le_two_mul hz hz).1
  rw [ZB.lintegral_disc_rotate (fun _ n ↦ ENNReal.ofReal ((n ^ 2)⁻¹))]
  set r : ℝ := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := mem_ball_zero_iff.1 hz
  set d : ℝ := 1 - r with hd
  have hd0 : 0 < d := by linarith
  set A : ℝ := (8 * π) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set G : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal A * ENNReal.ofReal ((d + (1 - p.1) + |p.2|) ^ (-2 : ℝ))
  have hG : Measurable G := by fun_prop
  -- polar coordinates
  have h1 : ∫⁻ w in ZB.disc, ENNReal.ofReal ((‖1 - conj w * (r : ℂ)‖ ^ 2)⁻¹) ≤
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), G p := by
    have hD : MeasurableSet ZB.disc := measurableSet_ball
    calc _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
          ZB.disc.indicator (fun w ↦ ENNReal.ofReal ((‖1 - conj w * (r : ℂ)‖ ^ 2)⁻¹))
            (Complex.polarCoord.symm p) := by
          rw [Complex.lintegral_comp_polarCoord_symm, lintegral_indicator hD]
      _ ≤ ∫⁻ p in polarCoord.target, (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator G p := by
          refine setLIntegral_mono' polarCoord.open_target.measurableSet fun p hp ↦ ?_
          rw [polarCoord_target] at hp
          have hp0 : 0 < p.1 := hp.1
          have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hp0]
          by_cases hp1 : p.1 < 1
          · have hm : Complex.polarCoord.symm p ∈ ZB.disc := by
              rw [ZB.disc, mem_ball_zero_iff, hnorm]; exact hp1
            have hθ : |p.2| ≤ π := abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩
            have hi : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨⟨hp0, hp1⟩, mem_univ _⟩
            have key := ZB.add_abs_le_norm_one_sub hp0.le hp1.le hr0 hr1.le hθ
            rw [indicator_of_mem hm, indicator_of_mem hi, smul_eq_mul,
              ← ENNReal.ofReal_mul hp0.le]
            simp only [G]
            rw [← ENNReal.ofReal_mul hA0, Complex.polarCoord_symm_apply]
            refine ENNReal.ofReal_le_ofReal ?_
            set N := ‖1 - conj ((p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)) * (r : ℂ)‖
            set S := d + (1 - p.1) + |p.2|
            have hS0 : 0 < S := by
              have := abs_nonneg p.2
              linarith
            have key' : S ≤ 8 * π * N := key
            have hN : 0 < N := pos_of_mul_pos_right (hS0.trans_le key') (by positivity)
            rw [Real.rpow_neg hS0.le, Real.rpow_two]
            refine (mul_le_of_le_one_left (by positivity) hp1.le).trans ?_
            rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
              one_mul, hA, ← mul_pow]
            exact pow_le_pow_left₀ hS0.le key' 2
          · have hm : Complex.polarCoord.symm p ∉ ZB.disc := by
              rw [ZB.disc, mem_ball_zero_iff, hnorm]; exact hp1
            rw [indicator_of_notMem hm, smul_zero]
            exact zero_le
      _ ≤ ∫⁻ p, (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator G p := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ) _
  -- the integral in the angle
  have h2 : ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), G p ≤
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * A * (d + (1 - s))⁻¹) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hG.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have hds : 0 < d + (1 - s) := by linarith [hs.2]
    simp only [G]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (ZB.lintegral_abs_rpow_le one_lt_two hds) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hA0, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    congr 1
    ring
  -- the integral in the radius
  have h3 : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * A * (d + (1 - s))⁻¹) =
      ENNReal.ofReal (4 * A * Real.log ((d + 1) / d)) := by
    have hc : ContinuousOn (fun s : ℝ ↦ 4 * A * (d + (1 - s))⁻¹) (Icc 0 1) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ ?_)
      have := hs.2
      exact ne_of_gt (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul]
      have e : (fun s : ℝ ↦ (d + (1 - s))⁻¹) = fun s ↦ (fun t ↦ t⁻¹) ((d + 1) - s) := by
        funext s
        dsimp only
        ring_nf
      rw [e, intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t⁻¹), sub_zero,
        add_sub_cancel_right, integral_inv_of_pos hd0 (by linarith)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have : 0 < d + (1 - s) := by linarith [hs.2]
      positivity
  refine h1.trans (h2.trans (h3.le.trans (ENNReal.ofReal_le_ofReal ?_)))
  have hlog : Real.log ((d + 1) / d) ≤ 2 * Real.log (Real.exp 1 / ZB.rho z) := by
    have hρd : ZB.rho z ≤ 2 * d := by
      rw [ZB.rho, ← hr, hd]; nlinarith
    have h4 : (d + 1) / d ≤ 4 / ZB.rho z := by
      rw [div_le_div_iff₀ hd0 hρ]
      nlinarith [mul_le_mul_of_nonneg_left (show d + 1 ≤ 2 by linarith) hρ.le]
    have h5 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have h6 := Real.log_nonpos hρ.le (rho_le_two_mul hz hz).2.1
    refine (Real.log_le_log (by positivity) h4).trans ?_
    rw [Real.log_div four_ne_zero hρ.ne', Real.log_div (Real.exp_pos _).ne' hρ.ne', Real.log_exp]
    linarith
  calc 4 * A * Real.log ((d + 1) / d) ≤ 4 * A * (2 * Real.log (Real.exp 1 / ZB.rho z)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 8 * (8 * π) ^ 2 * Real.log (Real.exp 1 / ZB.rho z) := by rw [hA]; ring

private lemma rpow_add_two {d : ℝ} (hd : 0 < d) (α : ℝ) : d ^ (α + 2) = d ^ α * d ^ 2 := by
  rw [Real.rpow_add hd, Real.rpow_two]

private lemma rpow_add_one' {d : ℝ} (hd : 0 < d) (α : ℝ) : d ^ (α + 1) = d ^ α * d := by
  rw [Real.rpow_add hd, Real.rpow_one]

private lemma rpow_le_two_mul {r d β : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (h : r ≤ 2 * d)
    (hβ : 0 ≤ β) : r ^ β ≤ 2 ^ β * d ^ β := by
  rw [← Real.mul_rpow zero_le_two hd]
  exact Real.rpow_le_rpow hr h hβ

private lemma mixed_ineq {α r₁ r₂ d₁ d₂ p : ℝ} (hα : 0 ≤ α) (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (e₁ : 0 < d₁) (e₂ : 0 < d₂) (b₁ : r₁ ≤ 2 * d₁) (b₂ : r₂ ≤ 2 * d₂)
    (hp : p * r₁ ≤ r₂) :
    r₁ ^ (α + 1) / d₁ ^ (α + 2) * (r₂ ^ (α + 1) / d₂ ^ (α + 2)) * p ≤
      2 ^ α * 2 ^ (α + 2) / d₁ ^ 2 := by
  have a1 := rpow_le_two_mul h₁.le e₁.le b₁ hα
  have a2 := rpow_le_two_mul h₂.le e₂.le b₂ (show 0 ≤ α + 2 by linarith)
  have hnum : r₁ ^ (α + 1) * r₂ ^ (α + 1) * p ≤
      (2 ^ α * d₁ ^ α) * (2 ^ (α + 2) * d₂ ^ (α + 2)) := by
    refine le_trans ?_ (mul_le_mul a1 a2 (by positivity) (by positivity))
    rw [rpow_add_one' h₁, rpow_add_two h₂, rpow_add_one' h₂]
    have : 0 ≤ r₁ ^ α * r₂ ^ α * r₂ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hp this]
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq ?_
  rw [rpow_add_two e₁]
  ring

private lemma left_ineq {α r₁ r₂ d p : ℝ} (hα : 0 ≤ α) (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₂' : r₂ ≤ 1)
    (e : 0 < d) (b : r₁ ≤ 2 * d) (hp0 : 0 ≤ p) (hp : p * r₁ ≤ r₂) :
    r₁ ^ (α + 2) / d ^ (α + 2) * r₂ ^ α * (p * p) ≤ 2 ^ α / d ^ 2 := by
  have a1 := rpow_le_two_mul h₁.le e.le b hα
  have a2 : r₂ ^ α ≤ 1 := Real.rpow_le_one h₂.le h₂' hα
  have a3 : (p * r₁) * (p * r₁) ≤ 1 :=
    (mul_le_mul (hp.trans h₂') (hp.trans h₂') (mul_nonneg hp0 h₁.le) zero_le_one).trans_eq
      (one_mul 1)
  have hnum : r₁ ^ (α + 2) * r₂ ^ α * (p * p) ≤ 2 ^ α * d ^ α := by
    calc r₁ ^ (α + 2) * r₂ ^ α * (p * p) = r₁ ^ α * r₂ ^ α * ((p * r₁) * (p * r₁)) := by
          rw [rpow_add_two h₁]; ring
      _ ≤ (2 ^ α * d ^ α) * 1 * 1 := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq ?_
  rw [rpow_add_two e]
  ring

private lemma right_ineq {α r₁ r₂ d : ℝ} (hα : 0 ≤ α) (h₁ : 0 < r₁) (h₁' : r₁ ≤ 1) (h₂ : 0 < r₂)
    (e : 0 < d) (b : r₂ ≤ 2 * d) : r₂ ^ (α + 2) / d ^ (α + 2) * r₁ ^ α ≤ 2 ^ (α + 2) := by
  have a1 := rpow_le_two_mul h₂.le e.le b (show 0 ≤ α + 2 by linarith)
  have a2 : r₁ ^ α ≤ 1 := Real.rpow_le_one h₁.le h₁' hα
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (mul_le_mul a1 a2 (by positivity) (by positivity)).trans_eq (mul_one _)

/-- **The example of §3**, for every `g : D → D`: the current of the graph satisfies the conditions
of Proposition 3.2. -/
theorem example3_graph {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g ZB.disc)
    (hgd : MapsTo g ZB.disc ZB.disc) (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖z.2 - g z.1‖)
    (hH : ZB.IsDensity Θ σ H) {α : ℝ} (hα : 0 ≤ α) : ∃ C, KernelCondition α σ H C := by
  obtain ⟨C₀, _, h₀⟩ := disc_inv_sq_le
  have hdisc : IsOpen ZB.disc := isOpen_ball
  -- Schwarz–Pick
  have hSP : ∀ w ∈ ZB.disc, ‖deriv g w‖ * ZB.rho w ≤ ZB.rho (g w) := by
    intro w hw
    have h := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg hgd hw
    have h1 := (rho_le_two_mul hw hw).1
    have h2 := (rho_le_two_mul (hgd hw) (hgd hw)).1
    unfold ZB.rho at h1 h2 ⊢
    rw [div_le_div_iff₀ h2 h1, one_mul] at h
    exact h
  have hden : ∀ u ∈ ZB.disc, ∀ z ∈ ZB.disc, 0 < ‖1 - conj u * z‖ := by
    intro u hu z hz
    have h := rho_le_two_mul hu hz
    linarith [h.1, h.2.2]
  have hlog : ∀ z ∈ ZB.disc, 1 ≤ Real.log (Real.exp 1 / ZB.rho z) := by
    intro z hz
    have h := rho_le_two_mul hz hz
    rw [Real.log_div (Real.exp_ne_zero 1) h.1.ne', Real.log_exp]
    linarith [Real.log_nonpos h.1.le h.2.1]
  have hrm : Measurable ZB.rho := by
    unfold ZB.rho
    fun_prop
  -- the integrals bounded by the Forelli–Rudin integral
  have hFR : ∀ (I : ℂ → ℝ≥0∞) (M : ℝ), 0 ≤ M → ∀ z ∈ ZB.disc,
      (∀ w ∈ ZB.disc, I w ≤ ENNReal.ofReal (M / ‖1 - conj w * z‖ ^ 2)) →
      ENNReal.ofReal (π / 2) * ∫⁻ w in ZB.disc, I w ≤
        ENNReal.ofReal (π / 2 * M * C₀ * Real.log (Real.exp 1 / ZB.rho z)) := by
    intro I M hM z hz hI
    have h1 : ∫⁻ w in ZB.disc, I w ≤
        ENNReal.ofReal M * ENNReal.ofReal (C₀ * Real.log (Real.exp 1 / ZB.rho z)) := by
      refine (setLIntegral_mono' hdisc.measurableSet hI).trans ?_
      simp only [div_eq_mul_inv, ENNReal.ofReal_mul hM]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (h₀ z hz) _
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  set M₁ : ℝ := π / 2 * (2 ^ α * 2 ^ (α + 2)) * C₀
  set M₂ : ℝ := π / 2 * 2 ^ α * C₀
  set M₃ : ℝ := π / 2 * 2 ^ (α + 2) * (volume ZB.disc).toReal with hM₃
  refine ⟨max M₁ (max M₂ M₃), ?_, ?_, ?_⟩
  · intro z hz _
    have hz1 : z.1 ∈ ZB.disc := hz.1
    have hz2 : z.2 ∈ ZB.disc := hz.2
    have hF : Measurable fun ζ : ℂ × ℂ ↦
        ENNReal.ofReal (ZB.rho ζ.1 ^ (α + 1) / ‖1 - conj ζ.1 * z.1‖ ^ (α + 2) *
          (ZB.rho ζ.2 ^ (α + 1) / ‖1 - conj ζ.2 * z.2‖ ^ (α + 2))) := by
      have := Complex.continuous_conj.measurable
      fun_prop
    rw [mixedIntegral, lintegral_enorm_coeff hg hgd hΘ hH 0 1 hF]
    refine (hFR _ (2 ^ α * 2 ^ (α + 2)) (by positivity) z.1 hz1 fun w hw ↦ ?_).trans ?_
    · have a := rho_le_two_mul hw hz1
      have b := rho_le_two_mul (hgd hw) hz2
      simp only [graphNormal, ↓reduceIte, one_ne_zero, eNorm_neg, eNorm_one, mul_one]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mixed_ineq hα a.1 b.1 (hden w hw _ hz1)
        (hden _ (hgd hw) _ hz2) a.2.2 b.2.2 (hSP w hw))
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact zero_le_one.trans (hlog _ hz1)
  · intro z hz
    have hF : Measurable fun ζ : ℂ × ℂ ↦
        ENNReal.ofReal (ZB.rho ζ.1 ^ (α + 2) / ‖1 - conj ζ.1 * z‖ ^ (α + 2) *
          ZB.rho ζ.2 ^ α) := by
      have := Complex.continuous_conj.measurable
      fun_prop
    rw [leftIntegral, lintegral_enorm_coeff hg hgd hΘ hH 0 0 hF]
    refine (hFR _ (2 ^ α) (by positivity) z hz fun w hw ↦ ?_).trans ?_
    · have a := rho_le_two_mul hw hz
      have b := rho_le_two_mul (hgd hw) (hgd hw)
      simp only [graphNormal, ↓reduceIte]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul' (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (left_ineq hα a.1 b.1 b.2.1 (hden w hw _ hz) a.2.2
        (norm_nonneg _) (hSP w hw))
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) ?_)
      exact zero_le_one.trans (hlog _ hz)
  · intro z hz
    have hF : Measurable fun ζ : ℂ × ℂ ↦
        ENNReal.ofReal (ZB.rho ζ.2 ^ (α + 2) / ‖1 - conj ζ.2 * z‖ ^ (α + 2) *
          ZB.rho ζ.1 ^ α) := by
      have := Complex.continuous_conj.measurable
      fun_prop
    rw [rightIntegral, lintegral_enorm_coeff hg hgd hΘ hH 1 1 hF]
    have h1 : ∀ w ∈ ZB.disc,
        ENNReal.ofReal (ZB.rho (g w) ^ (α + 2) / ‖1 - conj (g w) * z‖ ^ (α + 2) *
          ZB.rho w ^ α) * (‖graphNormal g 1 w‖ₑ * ‖graphNormal g 1 w‖ₑ) ≤
          ENNReal.ofReal (2 ^ (α + 2)) := by
      intro w hw
      have a := rho_le_two_mul hw hw
      have b := rho_le_two_mul (hgd hw) hz
      simp only [graphNormal, one_ne_zero, ↓reduceIte, eNorm_neg, eNorm_one, mul_one]
      exact ENNReal.ofReal_le_ofReal
        (right_ineq hα a.1 a.2.1 b.1 (hden _ (hgd hw) _ hz) b.2.2)
    have hvol : volume ZB.disc ≠ ∞ := measure_ball_lt_top.ne
    refine (mul_le_mul_right (setLIntegral_mono' hdisc.measurableSet h1) _).trans ?_
    rw [setLIntegral_const]
    conv_lhs => rw [← ENNReal.ofReal_toReal hvol]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc, ← hM₃]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM₃0 : 0 ≤ M₃ := by positivity
    calc M₃ = M₃ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (hlog _ hz) zero_le_one
          (hM₃0.trans ((le_max_right _ _).trans (le_max_right _ _)))

end Tesi.Growth
