/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import TauCeti.MeasureTheory.Integral.RieszThorin.Bochner
import TesiOrtegaCerda.Chapter3.Interpolation.Prop44Bounded

/-!
# Proposition 4.4: `L^p` estimates for `∂̄u = f`, `2 ≤ p < ∞`

The canonical solution operator, conjugated with the weights, is bounded from `L²` to `L²` by
Hörmander's theorem and from `L^∞` to `L^∞` by Theorem F; Riesz-Thorin gives `L^p`, for data with
support in a disc with a constant independent of the disc, and a limit gives the general case.

## Implementation notes

* CORRECTION: the signs of the exponents of the weights are missing in the thesis.
* CLARIFICATION: `ψ̃` takes the supremum over the radius `1`; the thesis uses the unspecified radius
  `ε₀/2` of Theorem 4.2. A larger radius gives a weaker conclusion. The thesis has `Δψ > δ` and `ψ`
  subharmonic; here `δ ≤ Δψ` and `ψ ∈ C²`.
-/

open MeasureTheory Metric Set Filter Topology BOC Complex
open scoped ENNReal NNReal

noncomputable section

namespace Tesi.Interpolation

variable {ψ : ℂ → ℝ}

/-! ### The regularized weight `ψ̃` -/

private lemma bddAbove_ball (hψ : Continuous ψ) (z : ℂ) :
    BddAbove (range fun ζ : ball z (1 : ℝ) ↦ ψ ζ) := by
  refine ((isCompact_closedBall z 1).bddAbove_image hψ.continuousOn).mono ?_
  rintro _ ⟨ζ, rfl⟩
  exact mem_image_of_mem ψ (ball_subset_closedBall ζ.property)

private lemma le_supBall (hψ : Continuous ψ) {z ζ : ℂ} (h : ζ ∈ ball z (1 : ℝ)) :
    ψ ζ ≤ supBall ψ 1 z :=
  le_ciSup (bddAbove_ball hψ z) (⟨ζ, h⟩ : ball z (1 : ℝ))

private lemma measurable_supBall (hψ : Continuous ψ) : Measurable (supBall ψ 1) := by
  refine LowerSemicontinuous.measurable fun z a ha ↦ ?_
  have : Nonempty (ball z (1 : ℝ)) := ⟨⟨z, mem_ball_self one_pos⟩⟩
  obtain ⟨⟨ζ, hζ⟩, h⟩ := exists_lt_of_lt_ciSup ha
  have h' : ∀ᶠ z' in 𝓝 z, ζ ∈ ball z' (1 : ℝ) := by
    have : ∀ᶠ z' in 𝓝 z, z' ∈ ball ζ (1 : ℝ) := isOpen_ball.mem_nhds (mem_ball_comm.1 hζ)
    filter_upwards [this] with z' hz' using mem_ball_comm.1 hz'
  filter_upwards [h'] with z' hz'
  exact h.trans_le (le_supBall hψ hz')

/-- The factor `e^{-ψ̃/2}`. -/
private def expt (ψ : ℂ → ℝ) (z : ℂ) : ℂ := (Real.exp (-supBall ψ 1 z / 2) : ℂ)

private lemma norm_expt (z : ℂ) : ‖expt ψ z‖ = Real.exp (-supBall ψ 1 z / 2) := by
  rw [expt, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma norm_expw (z : ℂ) : ‖expw ψ z‖ = Real.exp (-ψ z / 2) := by
  rw [expw, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma measurable_expt (hψ : Continuous ψ) : Measurable (expt ψ) :=
  Complex.measurable_ofReal.comp ((measurable_supBall hψ).neg.div_const 2).exp

private lemma norm_expt_mul_le (hψ : Continuous ψ) (u : ℂ → ℂ) (z : ℂ) :
    ‖expt ψ z * u z‖ ≤ ‖expw ψ z * u z‖ := by
  rw [norm_mul, norm_mul, norm_expt, norm_expw]
  gcongr
  exact le_supBall hψ (mem_ball_self one_pos)

/-! ### The data -/

/-- The datum `e^{ψ/2} F`. -/
private def datum (ψ : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := (Real.exp (ψ z / 2) : ℂ) * F z

private lemma expw_mul_datum (F : ℂ → ℂ) (z : ℂ) : expw ψ z * datum ψ F z = F z := by
  rw [expw, datum, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show -ψ z / 2 + ψ z / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]

private lemma norm_datum_mul_exp (F : ℂ → ℂ) (z : ℂ) :
    ‖datum ψ F z‖ * Real.exp (-ψ z / 2) = ‖F z‖ := by
  rw [mul_comm, ← norm_expw z, ← norm_mul, expw_mul_datum]

private lemma aesm_datum (hψ : Continuous ψ) {F : ℂ → ℂ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (datum ψ F) volume :=
  (Complex.continuous_ofReal.comp (hψ.div_const 2).rexp).aestronglyMeasurable.mul hF

private lemma wsq_datum_lt_top {F : ℂ → ℂ} (hF : MemLp F 2 volume) :
    wsq ψ (datum ψ F) < ∞ := by
  refine wsq_lt_top_of_memLp ?_
  simpa only [expw_mul_datum] using hF

/-- The canonical solution for the datum `e^{ψ/2} F` (junk if there is none). -/
private def canSol (ψ : ℂ → ℝ) (F : ℂ → ℂ) : ℂ → ℂ :=
  Classical.epsilon fun u ↦ IsCanonicalSol univ ψ u (datum ψ F)

private lemma canSol_spec (hψ : ContDiff ℝ 2 ψ) {δ : ℝ} (hδ : 0 < δ) (hlap : ∀ z, δ ≤ lap ψ z)
    {F : ℂ → ℂ} (hF : MemLp F 2 volume) : IsCanonicalSol univ ψ (canSol ψ F) (datum ψ F) := by
  obtain ⟨u, hu, -⟩ := exists_canonical hψ hδ hlap
    (aesm_datum hψ.continuous hF.aestronglyMeasurable) (wsq_datum_lt_top hF)
  exact Classical.epsilon_spec
    (p := fun u ↦ IsCanonicalSol univ ψ u (datum ψ F)) ⟨u, hu⟩

/-! ### The operators on a disc -/

section Disc

variable (ψ) (R : ℝ)

/-- The extension by zero from the disc `D(0, R)`. -/
private def ext0 (F : ℂ → ℂ) : ℂ → ℂ := (ball (0 : ℂ) R).indicator F

/-- The conjugated solution operator `F ↦ e^{-ψ̃/2} T(e^{ψ/2} 1_D F)`. -/
private def vOp (F : ℂ → ℂ) (z : ℂ) : ℂ := expt ψ z * canSol ψ (ext0 R F) z

private abbrev μD : Measure ℂ := volume.restrict (ball (0 : ℂ) R)

instance : IsFiniteMeasure (μD R) := ⟨by
  rw [μD, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

variable {ψ R}

private lemma memLp_ext0 {F : ℂ → ℂ} (hF : MemLp F 2 (μD R)) : MemLp (ext0 R F) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hF

private lemma ext0_congr {F G : ℂ → ℂ} (h : F =ᵐ[μD R] G) : ext0 R F =ᵐ[volume] ext0 R G :=
  (ae_eq_restrict_iff_indicator_ae_eq measurableSet_ball).1 h

variable (hψ : ContDiff ℝ 2 ψ) {δ : ℝ} (hδ : 0 < δ) (hlap : ∀ z, δ ≤ lap ψ z)
include hψ hδ hlap

private lemma vOp_congr {F G : ℂ → ℂ} (hF : MemLp F 2 (μD R)) (hG : MemLp G 2 (μD R))
    (h : F =ᵐ[μD R] G) : vOp ψ R F =ᵐ[volume] vOp ψ R G := by
  have h1 := IsCanonical.unique hψ.continuous (canSol_spec hψ hδ hlap (memLp_ext0 hF))
    (canSol_spec hψ hδ hlap (memLp_ext0 hG)) (by
      filter_upwards [ext0_congr h] with z hz
      simp only [datum, hz])
  filter_upwards [h1] with z hz
  simp only [vOp, hz]

private lemma vOp_add {F G H : ℂ → ℂ} (hF : MemLp F 2 (μD R)) (hG : MemLp G 2 (μD R))
    (hH : MemLp H 2 (μD R)) (h : H =ᵐ[μD R] F + G) :
    vOp ψ R H =ᵐ[volume] vOp ψ R F + vOp ψ R G := by
  have h1 := IsCanonical.unique hψ.continuous (canSol_spec hψ hδ hlap (memLp_ext0 hH))
    (IsCanonical.add hψ.continuous (canSol_spec hψ hδ hlap (memLp_ext0 hF))
      (canSol_spec hψ hδ hlap (memLp_ext0 hG))) (by
      have h2 := ext0_congr h
      filter_upwards [h2] with z hz
      have h3 : ext0 R H z = ext0 R F z + ext0 R G z := by
        rw [hz]
        by_cases hzR : z ∈ ball (0 : ℂ) R <;> simp [ext0, hzR]
      simp only [datum, h3, mul_add])
  filter_upwards [h1] with z hz
  simp only [vOp, Pi.add_apply, hz, mul_add]

private lemma vOp_smul (c : ℂ) {F H : ℂ → ℂ} (hF : MemLp F 2 (μD R)) (hH : MemLp H 2 (μD R))
    (h : H =ᵐ[μD R] c • F) : vOp ψ R H =ᵐ[volume] c • vOp ψ R F := by
  have h1 := IsCanonical.unique hψ.continuous (canSol_spec hψ hδ hlap (memLp_ext0 hH))
    (IsCanonical.const_mul c (canSol_spec hψ hδ hlap (memLp_ext0 hF))) (by
      filter_upwards [ext0_congr h] with z hz
      have h3 : ext0 R H z = c * ext0 R F z := by
        rw [hz]
        by_cases hzR : z ∈ ball (0 : ℂ) R <;> simp [ext0, hzR]
      simp only [datum, h3]
      ring)
  filter_upwards [h1] with z hz
  simp only [vOp, Pi.smul_apply, smul_eq_mul, hz]
  ring

private lemma aesm_vOp {F : ℂ → ℂ} (hF : MemLp F 2 (μD R)) :
    AEStronglyMeasurable (vOp ψ R F) volume :=
  (measurable_expt hψ.continuous).aestronglyMeasurable.mul
    (IsCanonical.aesm (canSol_spec hψ hδ hlap (memLp_ext0 hF)))

/-- The solution operator as a bounded operator from `L^q(D)` to `L^q(ℂ)`. -/
private lemma exists_clm (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (h2 : ∀ F : Lp ℂ q (μD R), MemLp F 2 (μD R)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ F : Lp ℂ q (μD R),
      eLpNorm (vOp ψ R F) q volume ≤ ENNReal.ofReal M * eLpNorm F q (μD R)) :
    ∃ T : Lp ℂ q (μD R) →L[ℂ] Lp ℂ q (volume : Measure ℂ),
      (∀ F : Lp ℂ q (μD R), T F =ᵐ[volume] vOp ψ R F) ∧ ∀ F, ‖T F‖ ≤ M * ‖F‖ := by
  have hm : ∀ F : Lp ℂ q (μD R), MemLp (vOp ψ R F) q volume := fun F ↦
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <|
      (hb F).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp F).eLpNorm_lt_top)
  let T : Lp ℂ q (μD R) →ₗ[ℂ] Lp ℂ q (volume : Measure ℂ) :=
    { toFun := fun F ↦ (hm F).toLp _
      map_add' := fun F G ↦ by
        rw [← MemLp.toLp_add (hm F) (hm G)]
        exact MemLp.toLp_congr _ _
          (vOp_add hψ hδ hlap (h2 F) (h2 G) (h2 (F + G)) (Lp.coeFn_add F G))
      map_smul' := fun c F ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (hm F)]
        exact MemLp.toLp_congr _ _
          (vOp_smul hψ hδ hlap c (h2 F) (h2 (c • F)) (Lp.coeFn_smul c F)) }
  have hbound : ∀ F, ‖T F‖ ≤ M * ‖F‖ := fun F ↦ by
    change ‖(hm F).toLp _‖ ≤ M * ‖F‖
    rw [Lp.norm_toLp, Lp.norm_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top F)) (hb F)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
  exact ⟨T.mkContinuous M hbound, fun F ↦ (hm F).coeFn_toLp, hbound⟩

/-- The `L²` estimate, from Hörmander's theorem. -/
private lemma eLpNorm_vOp_two {F : ℂ → ℂ} (hF : MemLp F 2 (μD R)) :
    eLpNorm (vOp ψ R F) 2 volume ≤ ENNReal.ofReal (Real.sqrt δ⁻¹) * eLpNorm F 2 (μD R) := by
  have hF' := memLp_ext0 hF
  have hsol := canSol_spec hψ hδ hlap hF'
  have h1 := wsq_le_of_canonical hψ hδ hlap
    (aesm_datum hψ.continuous hF'.aestronglyMeasurable) (wsq_datum_lt_top hF') hsol
  have h2 : ∀ h : ℂ → ℂ, AEStronglyMeasurable h volume →
      eLpNorm h 2 volume = (∫⁻ z, ‖h z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun h hh ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh,
      ENNReal.toReal_ofNat]
  have h3 : eLpNorm F 2 (μD R) = eLpNorm (ext0 R F) 2 volume :=
    (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet).symm
  rw [wsq_eq, wsq_eq] at h1
  simp only [expw_mul_datum] at h1
  have hw := (IsCanonical.memLp hψ.continuous hsol).aestronglyMeasurable
  refine (eLpNorm_mono (aesm_vOp hψ hδ hlap hF)
    (norm_expt_mul_le hψ.continuous (canSol ψ (ext0 R F)))).trans ?_
  rw [h3, h2 _ hw, h2 _ hF'.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hδ.le) (by norm_num)]

/-- The `L^∞` estimate, from Theorem F. -/
private lemma eLpNorm_vOp_top {C : ℝ} (hC : 0 ≤ C)
    (hsup : ∀ (f u : ℂ → ℂ) (R B : ℝ), 0 ≤ B →
      AEStronglyMeasurable f volume → (∀ z, R ≤ ‖z‖ → f z = 0) →
      (∀ᵐ z, ‖f z‖ * Real.exp (-ψ z / 2) ≤ B) → IsCanonicalSol univ ψ u f →
      ∀ᵐ z, ‖u z‖ * Real.exp (-supBall ψ 1 z / 2) ≤ C * B)
    {F : ℂ → ℂ} (hF : MemLp F ∞ (μD R)) :
    eLpNorm (vOp ψ R F) ∞ volume ≤ ENNReal.ofReal C * eLpNorm F ∞ (μD R) := by
  have hF2 : MemLp F 2 (μD R) := hF.mono_exponent le_top
  have hF' := memLp_ext0 hF2
  set B := (eLpNorm F ∞ (μD R)).toReal
  have hB : ENNReal.ofReal B = eLpNorm F ∞ (μD R) := ENNReal.ofReal_toReal hF.eLpNorm_lt_top.ne
  have hFB : ∀ᵐ z ∂(μD R), ‖F z‖ ≤ B := by
    have := ae_le_eLpNormEssSup (f := F) (μ := μD R)
    rw [← eLpNorm_exponent_top hF.aestronglyMeasurable, ← hB] at this
    filter_upwards [this] with z hz
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hz
  have hd : ∀ᵐ z, ‖datum ψ (ext0 R F) z‖ * Real.exp (-ψ z / 2) ≤ B := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hFB] with z hz
    rw [norm_datum_mul_exp]
    by_cases hzR : z ∈ ball (0 : ℂ) R
    · rw [ext0, indicator_of_mem hzR]; exact hz hzR
    · rw [ext0, indicator_of_notMem hzR, norm_zero]; exact ENNReal.toReal_nonneg
  have h := hsup (datum ψ (ext0 R F)) (canSol ψ (ext0 R F)) R B ENNReal.toReal_nonneg
    (aesm_datum hψ.continuous hF'.aestronglyMeasurable)
    (fun z hz ↦ by
      have : z ∉ ball (0 : ℂ) R := by rwa [mem_ball_zero_iff, not_lt]
      simp [datum, ext0, this]) hd (canSol_spec hψ hδ hlap hF')
  rw [eLpNorm_exponent_top (aesm_vOp hψ hδ hlap hF2), ← hB, ← ENNReal.ofReal_mul hC]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [h] with z hz
  rwa [vOp, norm_mul, norm_expt, mul_comm]

end Disc

/-! ### The estimate for bounded data with compact support -/

/-- The `L^p` estimate for data with support in a disc, by Riesz-Thorin. -/
private lemma eLpNorm_bounded {δ : ℝ} (hδ : 0 < δ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → (∀ z, δ ≤ lap ψ z) →
      ∀ (R : ℝ) (F : ℂ → ℂ), MemLp F ∞ (μD R) →
        eLpNorm (vOp ψ R F) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal M * eLpNorm F (ENNReal.ofReal p) (μD R) := by
  obtain ⟨C, hC, hsup⟩ := exists_sup_estimate hδ
  set M₀ := Real.sqrt δ⁻¹
  have hM₀ : 0 ≤ M₀ := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hp with rfl | hp2
  · refine ⟨M₀, hM₀, fun ψ hψ hlap R F hF ↦ ?_⟩
    rw [ENNReal.ofReal_ofNat]
    exact eLpNorm_vOp_two hψ hδ hlap (hF.mono_exponent le_top)
  have hp0 : 0 < p := by linarith
  set θ : ℝ := 1 - 2 / p with hθdef
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := by
    have h1 : 2 / p < 1 := (div_lt_one hp0).2 hp2
    have h2 : 0 < 2 / p := by positivity
    exact ⟨by rw [hθdef]; linarith, by rw [hθdef]; linarith⟩
  refine ⟨M₀ ^ (1 - θ) * C ^ θ, by positivity, fun ψ hψ hlap R F hF ↦ ?_⟩
  set q := ENNReal.ofReal p with hq
  have h2q : (2 : ℝ≥0∞) ≤ q := by
    rw [hq, ← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ q) := ⟨one_le_two.trans h2q⟩
  have hinv : q⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, hq, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (by linarith [hθ.2])]
    congr 1
    rw [hθdef]; field_simp; ring
  obtain ⟨T₀, hT₀, hb₀⟩ := exists_clm (R := R) hψ hδ hlap 2 (fun F ↦ Lp.memLp F) hM₀
    (fun F ↦ eLpNorm_vOp_two hψ hδ hlap (Lp.memLp F))
  obtain ⟨T₁, hT₁, hb₁⟩ := exists_clm (R := R) hψ hδ hlap ∞
    (fun F ↦ (Lp.memLp F).mono_exponent le_top) hC
    (fun F ↦ eLpNorm_vOp_top hψ hδ hlap hC (hsup ψ hψ hlap) (Lp.memLp F))
  have hcomp : ∀ (f₀ : Lp ℂ 2 (μD R)) (f₁ : Lp ℂ ∞ (μD R)), f₀ =ᵐ[μD R] f₁ →
      T₀ f₀ =ᵐ[volume] T₁ f₁ := fun f₀ f₁ h ↦
    (hT₀ f₀).trans <| (vOp_congr hψ hδ hlap (Lp.memLp f₀)
      ((Lp.memLp f₁).mono_exponent le_top) h).trans (hT₁ f₁).symm
  have hFq : MemLp F q (μD R) := hF.mono_exponent le_top
  have hF2 : MemLp F 2 (μD R) := hF.mono_exponent le_top
  set Fq : Lp ℂ q (μD R) := hFq.toLp F
  set F₀ : Lp ℂ 2 (μD R) := hF2.toLp F
  have hae : Fq =ᵐ[μD R] F₀ := hFq.coeFn_toLp.trans hF2.coeFn_toLp.symm
  have hT := ContinuousLinearMap.coeFn_rieszThorin_of_ae_eq_fst T₀ T₁ hcomp hθ hinv hinv
    (Or.inr inferInstance) hae
  have hn := ContinuousLinearMap.norm_rieszThorin_apply_le T₀ T₁ hcomp hθ hinv hinv
    (Or.inr inferInstance) hM₀ hC hb₀ hb₁ Fq
  have hV : vOp ψ R F =ᵐ[volume] ContinuousLinearMap.rieszThorin T₀ T₁ hcomp hθ hinv hinv
      (Or.inr inferInstance) Fq :=
    (vOp_congr hψ hδ hlap hF2 (Lp.memLp F₀) hF2.coeFn_toLp.symm).trans
      ((hT₀ F₀).symm.trans hT.symm)
  rw [eLpNorm_congr_ae hV, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def,
    ← ENNReal.ofReal_toReal hFq.eLpNorm_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
    ← Lp.norm_toLp F hFq]
  exact ENNReal.ofReal_le_ofReal hn

/-! ### The limit -/

/-- Weighted limits: if `G n → G` in `L^p` and `w` is bounded on compact sets, then
`∫ w G n φ → ∫ w G φ` and `w G` is locally integrable. -/
private lemma locallyIntegrable_weight {p : ℝ≥0∞} (hp : 1 ≤ p) {w G : ℂ → ℂ}
    (hw : AEStronglyMeasurable w volume) (hwb : ∀ K : Set ℂ, IsCompact K → ∃ B, ∀ z ∈ K, ‖w z‖ ≤ B)
    (hG : MemLp G p volume) : LocallyIntegrable fun z ↦ w z * G z := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨B, hB⟩ := hwb K hK
  have hGK : IntegrableOn G K := (hG.locallyIntegrable hp).integrableOn_isCompact hK
  exact Integrable.bdd_mul (c := B) hGK hw.restrict
    (ae_restrict_of_forall_mem hK.measurableSet hB)

private lemma tendsto_integral_weight {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℂ → ℂ}
    (hw : AEStronglyMeasurable w volume) (hwb : ∀ K : Set ℂ, IsCompact K → ∃ B, ∀ z ∈ K, ‖w z‖ ≤ B)
    {G : ℕ → ℂ → ℂ} {G' : ℂ → ℂ} (hG : ∀ n, MemLp (G n) p volume) (hG' : MemLp G' p volume)
    (h : Tendsto (fun n ↦ eLpNorm (G n - G') p volume) atTop (𝓝 0))
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n ↦ ∫ z, w z * G n z * φ z) atTop (𝓝 (∫ z, w z * G' z * φ z)) := by
  have hp : 1 ≤ p := Fact.out
  have hi : ∀ H : ℂ → ℂ, MemLp H p volume → Integrable fun z ↦ w z * H z * φ z := fun H hH ↦
    (locallyIntegrable_weight hp hw hwb hH).integrable_smul_right_of_hasCompactSupport hφ hc
  set K := tsupport φ
  have hK : IsCompact K := hc
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hwb K hK
  obtain ⟨B', hB'⟩ := hc.exists_bound_of_continuous hφ
  refine tendsto_integral_of_L1' _ (.of_forall fun n ↦ hi _ (hG n)) ?_
  set c : ℝ≥0∞ := ENNReal.ofReal (max B 0 * max B' 0)
  set e : ℝ≥0∞ := volume.restrict K univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have he : e ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rcases eq_or_ne p ∞ with hpt | hpt
    · simp [hpt]
    have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    rw [ENNReal.toReal_one, div_one, sub_nonneg, div_le_one (by linarith)]
    exact h1
  have hbound : ∀ n, eLpNorm ((fun z ↦ w z * G n z * φ z) - fun z ↦ w z * G' z * φ z) 1 volume ≤
      c * (eLpNorm (G n - G') p volume * e) := by
    intro n
    have hm := (hG n).aestronglyMeasurable.sub hG'.aestronglyMeasurable
    have h0 : ((fun z ↦ w z * G n z * φ z) - fun z ↦ w z * G' z * φ z) =
        K.indicator (fun z ↦ w z * (G n - G') z * φ z) := by
      funext z
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz]; simp only [Pi.sub_apply]; ring
      · rw [indicator_of_notMem hz]
        simp [image_eq_zero_of_notMem_tsupport hz]
    rw [h0, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
    have h1 : eLpNorm (fun z ↦ w z * (G n - G') z * φ z) 1 (volume.restrict K) ≤
        c * eLpNorm (G n - G') 1 (volume.restrict K) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hw.mul hm).mul hφ.aestronglyMeasurable).restrict ?_ 1
      refine ae_restrict_of_forall_mem hK.measurableSet fun z hz ↦ ?_
      simp only [Pi.mul_apply]
      rw [norm_mul, norm_mul, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul ((hB z hz).trans (le_max_left _ _)) ((hB' z).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    refine h1.trans (mul_le_mul_right ?_ _)
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm.restrict).trans ?_
    exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  have hlim : Tendsto (fun n ↦ c * (eLpNorm (G n - G') p volume * e)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h (Or.inr he))
      (a := c) (Or.inr ENNReal.ofReal_ne_top)
    simpa using h1
  have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) hbound
  refine h2.congr fun n ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm
    (((hi _ (hG n)).sub (hi _ hG')).aestronglyMeasurable)]

/-- The truncations of `F` in modulus and support converge to `F` in `L^p`. -/
private lemma tendsto_trunc {p : ℝ} (hp0 : 0 < p) {F : ℂ → ℂ} (hFm : StronglyMeasurable F)
    (hfin : ∫⁻ z, ‖F z‖ₑ ^ p < ∞) :
    Tendsto (fun n : ℕ ↦ eLpNorm ((ball (0 : ℂ) (n + 1) ∩ {z | ‖F z‖ ≤ n}).indicator F - F)
      (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  set q := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqr : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hnorm : ∀ H : ℂ → ℂ, AEStronglyMeasurable H volume →
      eLpNorm H q volume = (∫⁻ z, ‖H z‖ₑ ^ p) ^ (1 / p) := fun H hH ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hH, hqr]
  set S : ℕ → Set ℂ := fun n ↦ ball 0 (n + 1) ∩ {z | ‖F z‖ ≤ n}
  have hS : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_ball.inter (measurableSet_le hFm.norm.measurable measurable_const)
  set Fn : ℕ → ℂ → ℂ := fun n ↦ (S n).indicator F
  have hFnm : ∀ n, AEStronglyMeasurable (Fn n) volume := fun n ↦
    (hFm.indicator (hS n)).aestronglyMeasurable
  have h1 : Tendsto (fun n ↦ ∫⁻ z, ‖Fn n z - F z‖ₑ ^ p) atTop (𝓝 (∫⁻ _ : ℂ, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun z ↦ ‖F z‖ₑ ^ p)
      (fun n ↦ ((hFnm n).sub hFm.aestronglyMeasurable).eNorm.pow_const _)
      (fun n ↦ .of_forall fun z ↦ ENNReal.rpow_le_rpow ?_ hp0.le) hfin.ne
      (.of_forall fun z ↦ ?_)
    · by_cases hz : z ∈ S n <;> simp [Fn, hz]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (max ‖z‖ ‖F z‖)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hz : z ∈ S n := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff]
          linarith [le_max_left ‖z‖ ‖F z‖]
        · exact (le_max_right ‖z‖ ‖F z‖).trans (hN.trans hn')
      simp [Fn, hz, ENNReal.zero_rpow_of_pos hp0]
  rw [lintegral_zero] at h1
  have h2 := h1.ennrpow_const (1 / p)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  exact h2.congr fun n ↦ (hnorm _ ((hFnm n).sub hFm.aestronglyMeasurable)).symm

/-- The estimate for the canonical solution with a bounded datum supported in a disc. -/
private lemma eLpNorm_canonical_le {δ : ℝ} (hδ : 0 < δ) (hψ : ContDiff ℝ 2 ψ)
    (hlap : ∀ z, δ ≤ lap ψ z) {q : ℝ≥0∞} {M : ℝ}
    (hest : ∀ (R : ℝ) (F : ℂ → ℂ), MemLp F ∞ (μD R) →
      eLpNorm (vOp ψ R F) q volume ≤ ENNReal.ofReal M * eLpNorm F q (μD R))
    (R B : ℝ) (G w : ℂ → ℂ) (hGm : AEStronglyMeasurable G volume) (hGb : ∀ z, ‖G z‖ ≤ B)
    (hG0 : ∀ z, z ∉ ball (0 : ℂ) R → G z = 0) (hG2 : MemLp G 2 volume)
    (hw : IsCanonicalSol univ ψ w (datum ψ G)) :
    eLpNorm (fun z ↦ expt ψ z * w z) q volume ≤ ENNReal.ofReal M * eLpNorm G q volume := by
  have hG : MemLp G ∞ (μD R) := MemLp.of_bound hGm.restrict B (.of_forall hGb)
  have hext : ext0 R G = G := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) R
    · exact indicator_of_mem hz _
    · rw [ext0, indicator_of_notMem hz, hG0 z hz]
  have h1 := hest R G hG
  have h2 : vOp ψ R G =ᵐ[volume] fun z ↦ expt ψ z * w z := by
    have := IsCanonical.unique hψ.continuous (canSol_spec hψ hδ hlap hG2) hw .rfl
    filter_upwards [this] with z hz
    rw [vOp, hext, hz]
  rw [eLpNorm_congr_ae h2] at h1
  refine h1.trans (mul_le_mul_right ?_ _)
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- The limit of the canonical solutions is a weak solution. -/
private lemma isWeakDbarSol_of_limit (hψc : Continuous ψ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f F L : ℂ → ℂ} {Fn v : ℕ → ℂ → ℂ} (hfF : f =ᵐ[volume] datum ψ F) (hFp : MemLp F q volume)
    (hFnq : ∀ n, MemLp (Fn n) q volume)
    (htr : Tendsto (fun n ↦ eLpNorm (Fn n - F) q volume) atTop (𝓝 0))
    (hVq : ∀ n, MemLp (fun z ↦ expt ψ z * v n z) q volume) (hLm : MemLp L q volume)
    (hVL : Tendsto (fun n ↦ eLpNorm ((fun z ↦ expt ψ z * v n z) - L) q volume) atTop (𝓝 0))
    (hv : ∀ n, IsCanonicalSol univ ψ (v n) (datum ψ (Fn n))) :
    IsWeakDbarSol univ (fun z ↦ (Real.exp (supBall ψ 1 z / 2) : ℂ) * L z) f := by
  set wt : ℂ → ℂ := fun z ↦ (Real.exp (supBall ψ 1 z / 2) : ℂ)
  set wd : ℂ → ℂ := fun z ↦ (Real.exp (ψ z / 2) : ℂ)
  have hwtm : AEStronglyMeasurable wt volume :=
    (Complex.measurable_ofReal.comp
      ((measurable_supBall hψc).div_const 2).exp).aestronglyMeasurable
  have hwdc : Continuous wd := Complex.continuous_ofReal.comp (hψc.div_const 2).rexp
  have hwtb : ∀ K : Set ℂ, IsCompact K → ∃ B, ∀ z ∈ K, ‖wt z‖ ≤ B := by
    intro K hK
    obtain ⟨c, hc⟩ := (hK.cthickening (r := 1)).bddAbove_image hψc.continuousOn
    refine ⟨Real.exp (c / 2), fun z hz ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have : Nonempty (ball z (1 : ℝ)) := ⟨⟨z, mem_ball_self one_pos⟩⟩
    have h1 : supBall ψ 1 z ≤ c := ciSup_le fun ζ ↦ hc <| mem_image_of_mem ψ <|
      mem_cthickening_of_dist_le _ z 1 K hz (le_of_lt ζ.property)
    linarith
  have hwdb : ∀ K : Set ℂ, IsCompact K → ∃ B, ∀ z ∈ K, ‖wd z‖ ≤ B := fun K hK ↦
    hK.exists_bound_of_continuousOn hwdc.continuousOn
  have hvV : ∀ n z, wt z * (expt ψ z * v n z) = v n z := fun n z ↦ by
    simp only [wt, expt]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show supBall ψ 1 z / 2 + -supBall ψ 1 z / 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hu_loc : LocallyIntegrable (fun z ↦ wt z * L z) :=
    locallyIntegrable_weight Fact.out hwtm hwtb hLm
  have hf_loc : LocallyIntegrable f :=
    (locallyIntegrable_weight Fact.out hwdc.aestronglyMeasurable hwdb hFp).congr hfF.symm
  refine ⟨locallyIntegrableOn_univ.2 hu_loc, locallyIntegrableOn_univ.2 hf_loc,
    fun α hα hc _ ↦ ?_⟩
  have hd : Continuous (dbar α) := by
    have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have h := (hα.of_le h1).continuous_fderiv one_ne_zero
    exact continuous_const.mul ((h.clm_apply continuous_const).add
      (continuous_const.mul (h.clm_apply continuous_const)))
  have hdc : HasCompactSupport (dbar α) := by
    refine HasCompactSupport.intro (hc.fderiv ℝ) fun z hz ↦ ?_
    simp [dbar, image_eq_zero_of_notMem_tsupport hz]
  have l1 := tendsto_integral_weight hwtm hwtb hVq hLm hVL hd hdc
  have l2 := tendsto_integral_weight hwdc.aestronglyMeasurable hwdb hFnq hFp htr hα.continuous hc
  have e : ∀ n, ∫ z, wt z * (expt ψ z * v n z) * dbar α z = -∫ z, wd z * Fn n z * α z := fun n ↦ by
    have h := (hv n).1.2.2 α hα hc (subset_univ _)
    simp only [hvV]
    exact h
  have h1 := tendsto_nhds_unique (l1.congr e) l2.neg
  have h2 : ∫ z, wd z * F z * α z = ∫ z, f z * α z := by
    refine integral_congr_ae ?_
    filter_upwards [hfF] with z hz
    rw [hz]
    rfl
  rw [h2] at h1
  exact h1

/-- A sequence bounded in `L^q`, whose differences are controlled by a null sequence, converges
in `L^q` to a function with the same bound. -/
private lemma exists_limit_eLpNorm {q : ℝ≥0∞} [Fact (1 ≤ q)] {V : ℕ → ℂ → ℂ} {a : ℕ → ℝ≥0∞}
    {B : ℝ≥0∞} {M : ℝ} (hB : B ≠ ∞) (hVq : ∀ n, MemLp (V n) q volume)
    (hVb : ∀ n, eLpNorm (V n) q volume ≤ B)
    (hVd : ∀ n m, eLpNorm (V n - V m) q volume ≤ ENNReal.ofReal M * (a n + a m))
    (ha : Tendsto a atTop (𝓝 0)) :
    ∃ L : ℂ → ℂ, MemLp L q volume ∧ Tendsto (fun n ↦ eLpNorm (V n - L) q volume) atTop (𝓝 0) ∧
      eLpNorm L q volume ≤ B := by
  set W : ℕ → Lp ℂ q (volume : Measure ℂ) := fun n ↦ (hVq n).toLp _
  have hcau : CauchySeq W := by
    rw [EMetric.cauchySeq_iff']
    intro ε hε
    have h0 : Tendsto (fun n ↦ ENNReal.ofReal M * (a n + a n)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ha.add ha) (a := ENNReal.ofReal M)
        (Or.inr ENNReal.ofReal_ne_top)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually_lt_const hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Lp.edist_toLp_toLp]
    refine (hVd n N).trans_lt ?_
    have h1 := hN n hn
    have h2 := hN N le_rfl
    rw [← two_mul, ← mul_assoc, mul_comm _ (2 : ℝ≥0∞), mul_assoc] at h1 h2
    have h3 := ENNReal.add_lt_add h1 h2
    rw [← two_mul ε, ← mul_add] at h3
    have h4 := (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h3
    rwa [mul_add]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, Lp.memLp L, ?_, ?_⟩
  · have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' W L).1 hL
    refine h1.congr fun n ↦ eLpNorm_congr_ae ?_
    exact (hVq n).coeFn_toLp.sub .rfl
  · have h2 : ‖L‖ ≤ B.toReal := by
      refine le_of_tendsto' hL.norm fun n ↦ ?_
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono hB (hVb n)
    rw [Lp.norm_def] at h2
    exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top L) hB).1 h2

/-- The datum `f` is recovered from any representative `F` of `e^{-ψ/2} f`. -/
private lemma ae_eq_datum {f F : ℂ → ℂ} (hF : (fun z ↦ expw ψ z * f z) =ᵐ[volume] F) :
    f =ᵐ[volume] datum ψ F := by
  filter_upwards [hF] with z hz
  have h1 : datum ψ (fun z ↦ expw ψ z * f z) z = f z := by
    rw [datum, expw, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show ψ z / 2 + -ψ z / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [← h1, datum, datum, hz]

/-- A bounded function which vanishes outside a disc is in `L²`. -/
private lemma memLp_two_of_bound_ball {G : ℂ → ℂ} (hG : AEStronglyMeasurable G volume) {R B : ℝ}
    (hB : ∀ z, ‖G z‖ ≤ B) (hG0 : ∀ z, z ∉ ball (0 : ℂ) R → G z = 0) :
    MemLp G 2 volume := by
  have h1 : MemLp ((ball (0 : ℂ) R).indicator fun _ ↦ B) 2 volume :=
    memLp_indicator_const 2 (measurableSet_ball (x := (0 : ℂ)) (ε := R)).nullMeasurableSet _
      (Or.inr measure_ball_lt_top.ne)
  refine h1.of_le hG (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ ball (0 : ℂ) R
  · rw [indicator_of_mem hz, Real.norm_of_nonneg ((norm_nonneg _).trans (hB z))]; exact hB z
  · simp [hG0 z hz]

/-- The `L^p` norm estimate for `e^{-ψ̃/2} u`, written with integrals. -/
private lemma lintegral_supBall_le_of_eLpNorm_le {p M : ℝ} (hp0 : 0 < p) (hM : 0 ≤ M)
    {u F L : ℂ → ℂ} (huL : ∀ z, expt ψ z * u z = L z)
    (hL : AEStronglyMeasurable L volume) (hF : AEStronglyMeasurable F volume)
    (h : eLpNorm L (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal M * eLpNorm F (ENNReal.ofReal p) volume) :
    ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ p * Real.exp (-(p / 2) * supBall ψ 1 z)) ≤
      ENNReal.ofReal (M ^ p) * ∫⁻ z, ‖F z‖ₑ ^ p := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hnorm : ∀ H : ℂ → ℂ, AEStronglyMeasurable H volume →
      eLpNorm H (ENNReal.ofReal p) volume = (∫⁻ z, ‖H z‖ₑ ^ p) ^ (1 / p) := fun H hH ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hH,
      ENNReal.toReal_ofReal hp0.le]
  have h1 : ∀ z, ENNReal.ofReal (‖u z‖ ^ p * Real.exp (-(p / 2) * supBall ψ 1 z)) =
      ‖L z‖ₑ ^ p := fun z ↦ by
    have := ofReal_rpow_mul_exp (ψ := supBall ψ 1) hp0.le u z
    rw [this]
    congr 2
    exact huL z
  simp only [h1]
  rw [hnorm L hL, hnorm F hF] at h
  have h2 := ENNReal.rpow_le_rpow h hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hM hp0.le] at h2

variable {p : ℝ} in
/-- **Proposition 4.4.** If `Δψ ≥ δ > 0` and `2 ≤ p < ∞`, then `∂̄u = f` has a solution with
`∫ |u|^p e^{-p ψ̃ / 2} ≤ C ∫ |f|^p e^{-p ψ / 2}`, where `ψ̃(z) = sup_{|ζ - z| < 1} ψ(ζ)` and the
constant `C` depends only on `δ` and `p`. -/
theorem proposition4_4 (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ ψ : ℂ → ℝ,
    ContDiff ℝ 2 ψ → (∀ z, δ ≤ BOC.lap ψ z) → ∀ f : ℂ → ℂ, AEStronglyMeasurable f →
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * ψ z)) < ∞ →
      ∃ u : ℂ → ℂ, BOC.IsWeakDbarSol univ u f ∧
        ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ p * Real.exp (-(p / 2) * BOC.supBall ψ 1 z)) ≤
          ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * ψ z)) := by
  obtain ⟨M, hM, hest⟩ := eLpNorm_bounded hδ hp
  have hp0 : 0 < p := by linarith
  refine ⟨M ^ p, fun ψ hψ hlap f hf hfin ↦ ?_⟩
  have hψc := hψ.continuous
  set q := ENNReal.ofReal p with hq
  have h2q : (2 : ℝ≥0∞) ≤ q := by
    rw [hq, ← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ q) := ⟨one_le_two.trans h2q⟩
  have hq0 : q ≠ 0 := (zero_lt_two.trans_le h2q).ne'
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  -- the weighted datum
  have hwf : AEStronglyMeasurable (fun z ↦ expw ψ z * f z) volume :=
    (continuous_expw hψc).aestronglyMeasurable.mul hf
  set F := hwf.mk _ with hFdef
  have hFm : StronglyMeasurable F := hwf.stronglyMeasurable_mk
  have hFae : (fun z ↦ expw ψ z * f z) =ᵐ[volume] F := hwf.ae_eq_mk
  have hfF : f =ᵐ[volume] datum ψ F := ae_eq_datum hFae
  have hRHS : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-(p / 2) * ψ z)) =
      ∫⁻ z, ‖F z‖ₑ ^ p := by
    refine lintegral_congr_ae ?_
    filter_upwards [hFae] with z hz
    rw [ofReal_rpow_mul_exp hp0.le, hz]
  rw [hRHS] at hfin ⊢
  have hFp : MemLp F q volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero hq0).2
      ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hqt hFm.aestronglyMeasurable).2 ?_)
    rwa [ENNReal.toReal_ofReal hp0.le]
  -- the truncations
  set S : ℕ → Set ℂ := fun n ↦ ball 0 (n + 1) ∩ {z | ‖F z‖ ≤ n}
  have hS : ∀ n, MeasurableSet (S n) := fun n ↦
    measurableSet_ball.inter (measurableSet_le hFm.norm.measurable measurable_const)
  set Fn : ℕ → ℂ → ℂ := fun n ↦ (S n).indicator F
  have hFnm : ∀ n, AEStronglyMeasurable (Fn n) volume := fun n ↦
    (hFm.indicator (hS n)).aestronglyMeasurable
  have hFnb : ∀ n z, ‖Fn n z‖ ≤ n := fun n z ↦ by
    by_cases hz : z ∈ S n
    · simp only [Fn, indicator_of_mem hz]; exact hz.2
    · simp [Fn, indicator_of_notMem hz]
  have hFnq : ∀ n, MemLp (Fn n) q volume := fun n ↦ hFp.indicator (hS n).nullMeasurableSet
  have htr : Tendsto (fun n ↦ eLpNorm (Fn n - F) q volume) atTop (𝓝 0) :=
    tendsto_trunc hp0 hFm hfin
  -- the solutions
  have hFn2 : ∀ n, MemLp (Fn n) 2 volume := fun n ↦
    memLp_two_of_bound_ball (hFnm n) (hFnb n) (R := n + 1) fun z hz ↦
      indicator_of_notMem (s := S n) (fun h : z ∈ S n ↦ hz h.1) F
  set v : ℕ → ℂ → ℂ := fun n ↦ canSol ψ (Fn n)
  have hv : ∀ n, IsCanonicalSol univ ψ (v n) (datum ψ (Fn n)) := fun n ↦
    canSol_spec hψ hδ hlap (hFn2 n)
  set V : ℕ → ℂ → ℂ := fun n z ↦ expt ψ z * v n z
  -- the estimate for a canonical solution with bounded datum in a disc
  have hkey := eLpNorm_canonical_le hδ hψ hlap (q := q) (M := M) (hest ψ hψ hlap)
  have hsupp : ∀ n m : ℕ, n ≤ m → ∀ z, z ∉ ball (0 : ℂ) (m + 1) → Fn n z = 0 := by
    intro n m hnm z hz
    refine indicator_of_notMem (s := S n) (fun h : z ∈ S n ↦ hz (ball_subset_ball ?_ h.1)) F
    exact_mod_cast Nat.add_le_add_right hnm 1
  have hVb : ∀ n, eLpNorm (V n) q volume ≤ ENNReal.ofReal M * eLpNorm F q volume := fun n ↦
    (hkey _ _ _ _ (hFnm n) (hFnb n) (hsupp n n le_rfl) (hFn2 n) (hv n)).trans
      (mul_le_mul_right (eLpNorm_indicator_le F (hS n).nullMeasurableSet) _)
  have hVq : ∀ n, MemLp (V n) q volume := fun n ↦ (memLp_iff_eLpNorm_of_ne_zero hq0).2 <|
    (hVb n).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFp.eLpNorm_lt_top)
  have hVd : ∀ n m, eLpNorm (V n - V m) q volume ≤
      ENNReal.ofReal M * (eLpNorm (Fn n - F) q volume + eLpNorm (Fn m - F) q volume) := by
    intro n m
    have hsol := IsCanonical.sub hψc (hv n) (hv m)
    have hd : (fun z ↦ datum ψ (Fn n) z - datum ψ (Fn m) z) = datum ψ (Fn n - Fn m) := by
      funext z; simp only [datum, Pi.sub_apply, mul_sub]
    rw [hd] at hsol
    have h1 := hkey (max n m + 1 : ℕ) (n + m) (Fn n - Fn m) _ ((hFnm n).sub (hFnm m))
      (fun z ↦ (norm_sub_le _ _).trans (add_le_add (hFnb n z) (hFnb m z)))
      (fun z hz ↦ by
        rw [Nat.cast_add_one] at hz
        rw [Pi.sub_apply, hsupp n _ (le_max_left n m) z hz,
          hsupp m _ (le_max_right n m) z hz, sub_zero])
      ((hFn2 n).sub (hFn2 m)) hsol
    have h2 : (fun z ↦ expt ψ z * (v n z - v m z)) = V n - V m := by
      funext z; simp only [V, Pi.sub_apply, mul_sub]
    rw [h2] at h1
    refine h1.trans (mul_le_mul_right ?_ _)
    have h3 : Fn n - Fn m = (Fn n - F) - (Fn m - F) := by abel
    rw [h3]
    exact eLpNorm_sub_le Fact.out
  -- the limit
  obtain ⟨L, hLm, hVL, hLb⟩ := exists_limit_eLpNorm
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFp.eLpNorm_lt_top.ne) hVq hVb hVd htr
  set u : ℂ → ℂ := fun z ↦ (Real.exp (supBall ψ 1 z / 2) : ℂ) * L z with hudef
  have huL : ∀ z, expt ψ z * u z = L z := fun z ↦ by
    rw [hudef, expt, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -supBall ψ 1 z / 2 + supBall ψ 1 z / 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  exact ⟨u, isWeakDbarSol_of_limit hψc hfF hFp hFnq htr hVq hLm hVL hv,
    lintegral_supBall_le_of_eLpNorm_le hp0 hM huL hLm.aestronglyMeasurable
      hFm.aestronglyMeasurable hLb⟩

end Tesi.Interpolation
