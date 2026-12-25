/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Uniform.Defs4
import BerndtssonOrtegaCerda.Calculus.Wirtinger
import BerndtssonOrtegaCerda.Calculus.Polar
import BerndtssonOrtegaCerda.Complex.LocalEstimates
import BerndtssonOrtegaCerda.Complex.Weyl
import BerndtssonOrtegaCerda.Dbar.Duality

/-!
# M20 (infrastructure) — canonical solutions, removability, twisting, normal families

See `blueprint/M20_Uniform.md`, §2.
-/

open MeasureTheory Metric Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

/-! ### Auxiliary lemmas for weak solutions -/

/-- A weak solution can be changed on a null subset of the open set `Ω`. -/
theorem c4_isWeakDbarSol_congr_ae {Ω : Set ℂ} (hΩ : IsOpen Ω) {u v g : ℂ → ℂ}
    (h : IsWeakDbarSol Ω u g) (huv : u =ᵐ[volume.restrict Ω] v) : IsWeakDbarSol Ω v g := by
  refine ⟨h.1.congr huv, h.2.1, fun α hα hc hs ↦ ?_⟩
  rw [← h.2.2 α hα hc hs]
  refine integral_congr_ae ?_
  have h' : ∀ᵐ z, z ∈ Ω → u z = v z := (ae_restrict_iff' hΩ.measurableSet).1 huv
  filter_upwards [h'] with z hz
  by_cases hzΩ : z ∈ Ω
  · rw [hz hzΩ]
  · have : dbar α z = 0 := dbar_eq_zero_of_notMem_tsupport (fun h ↦ hzΩ (hs h))
    simp [this]

/-- **Gluing** weak solutions on two open sets (via a smooth cut-off). -/
theorem c4_isWeakDbarSol_union {V W : Set ℂ} (hV : IsOpen V) (hW : IsOpen W) {u g : ℂ → ℂ}
    (hu : LocallyIntegrableOn u (V ∪ W)) (hg : LocallyIntegrableOn g (V ∪ W))
    (h₁ : IsWeakDbarSol V u g) (h₂ : IsWeakDbarSol W u g) : IsWeakDbarSol (V ∪ W) u g := by
  refine ⟨hu, hg, fun α hα hc hs ↦ ?_⟩
  have hK : IsCompact (tsupport α) := hc
  have hC : IsCompact (tsupport α \ W) := hK.diff hW
  have hCV : tsupport α \ W ⊆ V := fun z hz ↦ (hs hz.1).resolve_right hz.2
  obtain ⟨O, hOo, hCO, hOV⟩ := normal_exists_closure_subset hC.isClosed hV hCV
  obtain ⟨O', hO'o, hCO', hO'O⟩ := normal_exists_closure_subset hC.isClosed hOo hCO
  have hdisj : Disjoint Oᶜ (closure O') := disjoint_compl_left_iff_subset.mpr hO'O
  obtain ⟨χ, hχs, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) hOo.isClosed_compl isClosed_closure hdisj
  set χc : ℂ → ℂ := fun z ↦ (χ z : ℂ)
  have hχcs : ContDiff ℝ (⊤ : ℕ∞) χc := ofRealCLM.contDiff.comp hχs
  set α₁ : ℂ → ℂ := fun z ↦ χc z * α z
  set α₂ : ℂ → ℂ := fun z ↦ (1 - χc z) * α z
  have hα₁ : ContDiff ℝ (⊤ : ℕ∞) α₁ := hχcs.mul hα
  have hα₂ : ContDiff ℝ (⊤ : ℕ∞) α₂ := (contDiff_const.sub hχcs).mul hα
  have hα₁c : HasCompactSupport α₁ := hc.mul_left
  have hα₂c : HasCompactSupport α₂ := hc.mul_left
  have hs₁ : tsupport α₁ ⊆ V := by
    refine (tsupport_mul_subset_left (f := χc) (g := α)).trans ((closure_mono ?_).trans hOV)
    intro z hz
    by_contra hzO
    apply hz
    simp [χc, (hχ0 z).1 hzO]
  have hs₂ : tsupport α₂ ⊆ W := by
    have hsub : Function.support α₂ ⊆ tsupport α ∩ O'ᶜ := by
      intro z hz
      refine ⟨subset_tsupport _ (fun h ↦ hz (by simp [α₂, h])), fun hzO' ↦ hz ?_⟩
      have : χ z = 1 := (hχ1 z).1 (subset_closure hzO')
      simp [α₂, χc, this]
    refine (closure_minimal hsub ((isClosed_tsupport _).inter hO'o.isClosed_compl)).trans ?_
    rintro z ⟨hzK, hzO'⟩
    by_contra hzW
    exact hzO' (hCO' ⟨hzK, hzW⟩)
  have hsum : ∀ z, α₁ z + α₂ z = α z := fun z ↦ by simp only [α₁, α₂]; ring
  have hdsum : ∀ z, dbar α z = dbar α₁ z + dbar α₂ z := by
    intro z
    have e : α = fun w ↦ α₁ w + α₂ w := funext fun w ↦ (hsum w).symm
    rw [e, dbar_add ((contDiff_one_of_top hα₁).differentiable one_ne_zero z)
      ((contDiff_one_of_top hα₂).differentiable one_ne_zero z)]
  have i₁ := integrable_mul_dbar_of_locallyIntegrableOn h₁.1 (contDiff_one_of_top hα₁) hα₁c hs₁
  have i₂ := integrable_mul_dbar_of_locallyIntegrableOn h₂.1 (contDiff_one_of_top hα₂) hα₂c hs₂
  have j₁ := integrable_mul_of_locallyIntegrableOn h₁.2.1 hα₁.continuous hα₁c hs₁
  have j₂ := integrable_mul_of_locallyIntegrableOn h₂.2.1 hα₂.continuous hα₂c hs₂
  calc ∫ z, u z * dbar α z = ∫ z, (u z * dbar α₁ z + u z * dbar α₂ z) := by
        congr 1; ext z; rw [hdsum]; ring
    _ = (∫ z, u z * dbar α₁ z) + ∫ z, u z * dbar α₂ z := integral_add i₁ i₂
    _ = -((∫ z, g z * α₁ z) + ∫ z, g z * α₂ z) := by
        rw [h₁.2.2 α₁ hα₁ hα₁c hs₁, h₂.2.2 α₂ hα₂ hα₂c hs₂]; ring
    _ = -∫ z, g z * α z := by
        rw [← integral_add j₁ j₂]
        congr 2; ext z; rw [← hsum z]; ring


/-! ### The weighted space `L²(Ω, e^{-ψ})` -/

/-- The measure `e^{-ψ} dm` on `Ω`. -/
def c4Wmeas (Ω : Set ℂ) (ψ : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict Ω).withDensity (fun z ↦ ((Real.exp (-ψ z)).toNNReal : ℝ≥0∞))

theorem c4_measurable_dens {ψ : ℂ → ℝ} (hψ : Measurable ψ) :
    Measurable (fun z ↦ (Real.exp (-ψ z)).toNNReal) :=
  (Real.measurable_exp.comp hψ.neg).real_toNNReal

theorem c4_lintegral_wmeas {Ω : Set ℂ} {ψ : ℂ → ℝ} (hψ : Measurable ψ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂(c4Wmeas Ω ψ) = ∫⁻ z in Ω, ENNReal.ofReal (Real.exp (-ψ z)) * g z := by
  rw [c4Wmeas, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (c4_measurable_dens hψ).coe_nnreal_ennreal (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
  rfl

theorem c4_lintegral_sq_wmeas {Ω : Set ℂ} {ψ : ℂ → ℝ} (hψ : Measurable ψ) (F : ℂ → ℂ) :
    ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂(c4Wmeas Ω ψ) =
      ∫⁻ z in Ω, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-ψ z)) := by
  rw [c4_lintegral_wmeas hψ]
  congr 1; ext z
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

theorem c4_wmeas_ac {Ω : Set ℂ} {ψ : ℂ → ℝ} : c4Wmeas Ω ψ ≪ volume.restrict Ω :=
  withDensity_absolutelyContinuous _ _

theorem c4_ac_wmeas {Ω : Set ℂ} {ψ : ℂ → ℝ} (hψ : Measurable ψ) :
    volume.restrict Ω ≪ c4Wmeas Ω ψ :=
  withDensity_absolutelyContinuous' (c4_measurable_dens hψ).coe_nnreal_ennreal.aemeasurable
    (ae_of_all _ fun z ↦ by simp [Real.exp_pos])

theorem c4_memLp {Ω : Set ℂ} {ψ : ℂ → ℝ} (hψ : Measurable ψ) {F : ℂ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict Ω))
    (hfin : (∫⁻ z in Ω, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-ψ z))) < ∞) :
    MemLp F 2 (c4Wmeas Ω ψ) := by
  have hF' : AEStronglyMeasurable F (c4Wmeas Ω ψ) := hF.mono_ac c4_wmeas_ac
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hF',
    ENNReal.toReal_ofNat, c4_lintegral_sq_wmeas hψ]
  exact hfin

theorem c4_lintegral_Lp_lt_top {Ω : Set ℂ} {ψ : ℂ → ℝ} (hψ : Measurable ψ)
    (F : Lp ℂ 2 (c4Wmeas Ω ψ)) :
    (∫⁻ z in Ω, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-ψ z))) < ∞ := by
  rw [← c4_lintegral_sq_wmeas hψ]
  have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (μ := c4Wmeas Ω ψ) two_ne_zero
    ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable F)).1 (Lp.eLpNorm_lt_top F)
  rwa [ENNReal.toReal_ofNat] at this

theorem c4_ofReal_norm_sq {Ω : Set ℂ} {ψ : ℂ → ℝ} (hψ : Measurable ψ)
    (F : Lp ℂ 2 (c4Wmeas Ω ψ)) {f : ℂ → ℂ} (hf : F =ᵐ[c4Wmeas Ω ψ] f) :
    ENNReal.ofReal (‖F‖ ^ 2) = ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-ψ z)) := by
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top F).ne, ← c4_lintegral_sq_wmeas hψ]
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := c4Wmeas Ω ψ) (f := (F : ℂ → ℂ))
    (p := 2) two_ne_zero (Lp.aestronglyMeasurable F)
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, h]
  refine lintegral_congr_ae ?_
  filter_upwards [hf] with z hz
  rw [hz]

/-- Local integrability from a weighted `L²` bound when `e^{-ψ}` is bounded below on compacts. -/
theorem c4_locallyIntegrableOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ}
    (hloc : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ z ∈ K, c ≤ Real.exp (-ψ z)) {F : ℂ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict Ω))
    (hfin : (∫⁻ z in Ω, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-ψ z))) < ∞) :
    LocallyIntegrableOn F Ω := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro k hkΩ hk
  obtain ⟨c, hc, hck⟩ := hloc k hkΩ hk
  have : IsFiniteMeasure (volume.restrict k) := isFiniteMeasure_restrict.2 hk.measure_lt_top.ne
  have hfk : AEStronglyMeasurable F (volume.restrict k) := hF.mono_set hkΩ
  have h2 : MemLp F 2 (volume.restrict k) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hfk]
    calc ∫⁻ z in k, ‖F z‖ₑ ^ (2 : ℝ≥0∞).toReal
        ≤ ∫⁻ z in k, ENNReal.ofReal c⁻¹ * ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-ψ z)) := by
          refine setLIntegral_mono' hk.measurableSet fun z hz ↦ ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ← ofReal_norm,
            ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_two]
          have hcz := hck z hz
          calc ‖F z‖ ^ 2 = c⁻¹ * (‖F z‖ ^ 2 * c) := by field_simp
            _ ≤ c⁻¹ * (‖F z‖ ^ 2 * Real.exp (-ψ z)) := by gcongr
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ z in k, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-ψ z)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-ψ z)) := by
          gcongr
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  exact memLp_one_iff_integrable.1 (h2.mono_exponent (by norm_num))

/-- The `L²(e^{-ψ})` inner product in terms of representatives. -/
theorem c4_inner_eq {Ω : Set ℂ} {ψ : ℂ → ℝ} (hψ : Measurable ψ)
    (F₁ F₂ : Lp ℂ 2 (c4Wmeas Ω ψ)) {f₁ f₂ : ℂ → ℂ} (h₁ : F₁ =ᵐ[c4Wmeas Ω ψ] f₁)
    (h₂ : F₂ =ᵐ[c4Wmeas Ω ψ] f₂) :
    inner ℂ F₁ F₂ = ∫ z in Ω, f₂ z * conj (f₁ z) * ((Real.exp (-ψ z) : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  have e : ∫ z, inner ℂ (F₁ z) (F₂ z) ∂(c4Wmeas Ω ψ) =
      ∫ z, conj (f₁ z) * f₂ z ∂(c4Wmeas Ω ψ) := by
    refine integral_congr_ae ?_
    filter_upwards [h₁, h₂] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply']
  rw [e, c4Wmeas, integral_withDensity_eq_integral_smul (c4_measurable_dens hψ)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.real_smul]
  ring

/-- Two functions that agree a.e. on `Ω` have the same pairing with `∂̄γ`, `γ` a test function. -/
theorem c4_integral_mul_dbar_congr {Ω : Set ℂ} (hΩ : IsOpen Ω) {u v γ : ℂ → ℂ}
    (huv : u =ᵐ[volume.restrict Ω] v) (hs : tsupport γ ⊆ Ω) :
    ∫ z, u z * dbar γ z = ∫ z, v z * dbar γ z := by
  refine integral_congr_ae ?_
  have h' : ∀ᵐ z, z ∈ Ω → u z = v z := (ae_restrict_iff' hΩ.measurableSet).1 huv
  filter_upwards [h'] with z hz
  by_cases hzΩ : z ∈ Ω
  · rw [hz hzΩ]
  · have : dbar γ z = 0 := dbar_eq_zero_of_notMem_tsupport (fun h ↦ hzΩ (hs h))
    simp [this]

/-- The vector representing `F ↦ ∫ F ∂̄γ` in `L²(e^{-ψ})`. -/
def c4Gfun (ψ : ℂ → ℝ) (γ : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (dbar γ z) * ((Real.exp (ψ z) : ℝ) : ℂ)

theorem c4_memLp_gfun {Ω : Set ℂ} {ψ : ℂ → ℝ} (hψ : Measurable ψ)
    (hloc : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ z ∈ K, c ≤ Real.exp (-ψ z)) {γ : ℂ → ℂ}
    (hγ : γ ∈ testFunctions Ω) : MemLp (c4Gfun ψ γ) 2 (c4Wmeas Ω ψ) := by
  obtain ⟨hγd, hγc, hγs⟩ := hγ
  have hd : Continuous (dbar γ) := (contDiff_dbar (contDiff_two_of_contDiff_top hγd)).continuous
  refine c4_memLp hψ ?_ ?_
  · exact ((continuous_conj.comp hd).measurable.mul
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp hψ))).aestronglyMeasurable
  obtain ⟨c, hc, hcK⟩ := hloc _ hγs hγc
  obtain ⟨B, hB⟩ := hd.bounded_above_of_compact_support (hasCompactSupport_dbar hγc)
  have hK : IsCompact (tsupport γ) := hγc
  calc (∫⁻ z in Ω, ENNReal.ofReal (‖c4Gfun ψ γ z‖ ^ 2 * Real.exp (-ψ z)))
      ≤ ∫⁻ z in Ω, (tsupport γ).indicator (fun _ ↦ ENNReal.ofReal (B ^ 2 / c)) z := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ tsupport γ
        · rw [indicator_of_mem hz]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcz := hcK z hz
          have hn : ‖c4Gfun ψ γ z‖ = ‖dbar γ z‖ * Real.exp (ψ z) := by
            rw [c4Gfun, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
          have he : Real.exp (ψ z) * Real.exp (-ψ z) = 1 := by
            rw [← Real.exp_add]; simp
          have hBz : ‖dbar γ z‖ ≤ B := hB z
          have hez : Real.exp (ψ z) ≤ 1 / c := by
            rw [le_div_iff₀ hc]
            calc Real.exp (ψ z) * c ≤ Real.exp (ψ z) * Real.exp (-ψ z) := by gcongr
              _ = 1 := he
          rw [hn]
          calc (‖dbar γ z‖ * Real.exp (ψ z)) ^ 2 * Real.exp (-ψ z)
              = ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) * (Real.exp (ψ z) * Real.exp (-ψ z)) := by ring
            _ = ‖dbar γ z‖ ^ 2 * Real.exp (ψ z) := by rw [he, mul_one]
            _ ≤ B ^ 2 * (1 / c) := by gcongr
            _ = B ^ 2 / c := by ring
        · rw [indicator_of_notMem hz]
          simp [c4Gfun, dbar_eq_zero_of_notMem_tsupport hz]
    _ ≤ ∫⁻ z, (tsupport γ).indicator (fun _ ↦ ENNReal.ofReal (B ^ 2 / c)) z :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (B ^ 2 / c) * volume (tsupport γ) :=
        lintegral_indicator_const hK.measurableSet _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- **Existence of the canonical solution.** Any solution in `L²(Ω, e^{-ψ})` can be projected onto
the orthogonal complement of the holomorphic `L²` functions; the result is the canonical solution,
with smaller norm.  (`e^{-ψ}` bounded below on compact subsets of `Ω` makes
`L²(Ω, e^{-ψ}) ⊆ L²_loc`, so that the holomorphic subspace is closed.) -/
theorem exists_canonicalSol {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} (hψ : Measurable ψ)
    (hloc : ∀ K ⊆ Ω, IsCompact K → ∃ c > 0, ∀ z ∈ K, c ≤ Real.exp (-ψ z))
    {U f : ℂ → ℂ} (hU : IsWeakDbarSol Ω U f) (hUm : AEStronglyMeasurable U (volume.restrict Ω))
    (hfin : (∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z))) < ∞) :
    ∃ u : ℂ → ℂ, IsCanonicalSol Ω ψ u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z))) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by
  classical
  set μ := c4Wmeas Ω ψ
  -- the vectors `G γ ∈ L²(e^{-ψ})` representing `F ↦ ∫ F ∂̄γ`
  obtain ⟨G, hG⟩ : ∃ G : testFunctions Ω → Lp ℂ 2 μ, ∀ γ (F : Lp ℂ 2 μ) (f : ℂ → ℂ),
      F =ᵐ[μ] f → inner ℂ (G γ) F = ∫ z, f z * dbar γ z := by
    refine ⟨fun γ ↦ (c4_memLp_gfun hψ hloc γ.2).toLp _, fun γ F f hF ↦ ?_⟩
    rw [c4_inner_eq hψ _ F (MemLp.coeFn_toLp _) hF]
    obtain ⟨-, -, hγs⟩ := γ.2
    calc (∫ z in Ω, f z * conj (c4Gfun ψ γ z) * ((Real.exp (-ψ z) : ℝ) : ℂ))
        = ∫ z in Ω, f z * dbar γ z := by
          refine setIntegral_congr_fun hΩ.measurableSet (fun z _ ↦ ?_)
          have he : ((Real.exp (ψ z) : ℝ) : ℂ) * ((Real.exp (-ψ z) : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
          simp only [c4Gfun, map_mul, Complex.conj_conj, Complex.conj_ofReal]
          linear_combination (f z * dbar (γ : ℂ → ℂ) z) * he
      _ = ∫ z, f z * dbar γ z := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
          rw [dbar_eq_zero_of_notMem_tsupport (fun h ↦ hz (hγs h)), mul_zero])
  -- the closed subspace `A` of (classes of) weakly holomorphic functions
  set K : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ (Set.range G)
  set A : Submodule ℂ (Lp ℂ 2 μ) := Kᗮ
  have : CompleteSpace A := (Submodule.isClosed_orthogonal K).completeSpace_coe
  have hmemA : ∀ F : Lp ℂ 2 μ, (∀ γ, inner ℂ (G γ) F = 0) → F ∈ A := by
    intro F hF
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact hF γ
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hAmem : ∀ F ∈ A, ∀ γ, inner ℂ (G γ) F = 0 := fun F hF γ ↦
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (f := G) γ)) hF
  -- project `U` onto `A`
  have hUL : MemLp U 2 μ := c4_memLp hψ hUm hfin
  set UL : Lp ℂ 2 μ := hUL.toLp U
  set w : Lp ℂ 2 μ := A.starProjection UL
  have hwA : w ∈ A := A.starProjection_apply_mem UL
  have huA : UL - w ∈ Aᗮ := A.sub_starProjection_mem_orthogonal UL
  have hULae : (UL : ℂ → ℂ) =ᵐ[μ] U := MemLp.coeFn_toLp hUL
  set u : ℂ → ℂ := fun z ↦ U z - w z
  have huae : ((UL - w : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] u := by
    filter_upwards [Lp.coeFn_sub UL w, hULae] with z h1 h2
    rw [h1, Pi.sub_apply, h2]
  -- `w` solves `∂̄w = 0` weakly
  have hwm : AEStronglyMeasurable (w : ℂ → ℂ) (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable w).mono_ac (c4_ac_wmeas hψ)
  have hwsol : IsWeakDbarSol Ω (w : ℂ → ℂ) 0 := by
    refine ⟨c4_locallyIntegrableOn hΩ hloc hwm (c4_lintegral_Lp_lt_top hψ w),
      locallyIntegrableOn_zero, fun α hα hc hs ↦ ?_⟩
    let γ : testFunctions Ω := ⟨α, (mem_testFunctions (α := α)).2 ⟨hα, hc, hs⟩⟩
    have h1 := hG γ w w (ae_eq_refl _)
    rw [hAmem w hwA] at h1
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
    exact h1.symm
  -- `‖U - w‖ ≤ ‖U‖`
  have hnorm : ‖UL - w‖ ≤ ‖UL‖ := by
    have h0 : inner ℂ w (UL - w) = 0 := Submodule.inner_right_of_mem_orthogonal hwA huA
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (UL - w) h0
    rw [add_sub_cancel] at h
    nlinarith [norm_nonneg (UL - w), norm_nonneg UL, norm_nonneg w, mul_self_nonneg ‖w‖]
  have hle : (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z))) ≤
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-ψ z)) := by
    rw [← c4_ofReal_norm_sq hψ _ huae, ← c4_ofReal_norm_sq hψ _ hULae]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  refine ⟨u, ⟨?_, hUm.sub hwm, hle.trans_lt hfin, ?_⟩, hle⟩
  · have h1 := hU.sub hwsol
    rw [sub_zero] at h1
    exact h1
  · intro H hH hHfin
    have hHm : AEStronglyMeasurable H (volume.restrict Ω) :=
      hH.continuousOn.aestronglyMeasurable hΩ.measurableSet
    have hHL := c4_memLp hψ hHm hHfin
    have hHA : hHL.toLp H ∈ A := by
      refine hmemA _ fun γ ↦ ?_
      rw [hG γ _ H (MemLp.coeFn_toLp hHL)]
      obtain ⟨hγd, hγc, hγs⟩ := γ.2
      have h1 := isWeakDbarSol_of_contDiffOn hΩ ((hH.contDiffOn (n := 1) hΩ).restrict_scalars ℝ)
      have h2 := (h1.congr hΩ (g' := fun _ ↦ 0) (fun z hz ↦
        dbar_eq_zero_of_differentiableAt (hH.differentiableAt (hΩ.mem_nhds hz)))).2.2 γ hγd hγc hγs
      rw [h2]; simp
    have h0 := Submodule.inner_right_of_mem_orthogonal hHA huA
    rw [c4_inner_eq hψ _ _ (MemLp.coeFn_toLp hHL) huae] at h0
    exact h0

/-- **Removability of finitely many points for the weak `∂̄`-equation** when the right-hand side
vanishes near them and the solution is `L²` against `|z - s|^{-2}` there. -/
theorem IsWeakDbarSol.of_diff_finset {Ω : Set ℂ} (hΩ : IsOpen Ω) {S : Finset ℂ} {U f : ℂ → ℂ}
    (h : IsWeakDbarSol (Ω \ ↑S) U f) (hU : LocallyIntegrableOn U Ω)
    (hf : LocallyIntegrableOn f Ω)
    (hS : ∀ s ∈ S, s ∈ Ω → ∃ r > 0, (∀ z ∈ Metric.ball s r, f z = 0) ∧
      (∫⁻ z in Metric.ball s r, ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - s‖ ^ 2)) < ∞) :
    IsWeakDbarSol Ω U f := by
  classical
  -- local step: `U` solves the equation on a small disc around each `s ∈ S ∩ Ω`
  have hloc : ∀ s ∈ S, s ∈ Ω → ∃ ρ > 0, ball s ρ ⊆ Ω ∧ IsWeakDbarSol (ball s ρ) U f := by
    intro s hsS hsΩ
    obtain ⟨r, hr, hf0, hint⟩ := hS s hsS hsΩ
    have hO : IsOpen (Ω ∩ (↑(S.erase s) : Set ℂ)ᶜ ∩ ball s r) :=
      (hΩ.inter (S.erase s).finite_toSet.isClosed.isOpen_compl).inter isOpen_ball
    have hsO : s ∈ Ω ∩ (↑(S.erase s) : Set ℂ)ᶜ ∩ ball s r :=
      ⟨⟨hsΩ, by simp⟩, mem_ball_self hr⟩
    obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO s hsO
    refine ⟨ρ, hρ, fun z hz ↦ (hρO hz).1.1, ?_⟩
    have hρr : ball s ρ ⊆ ball s r := fun z hz ↦ (hρO hz).2
    have hpunct : ball s ρ \ {s} ⊆ Ω \ ↑S := by
      rintro z ⟨hz, hzs⟩
      refine ⟨(hρO hz).1.1, fun hzS ↦ (hρO hz).1.2 ?_⟩
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_singleton_iff]
      exact ⟨hzS, hzs⟩
    have hopen : IsOpen (ball s ρ \ {s}) := isOpen_ball.sdiff isClosed_singleton
    have h0 : IsWeakDbarSol (ball s ρ \ {s}) U 0 :=
      (h.mono hpunct).congr hopen (fun z hz ↦ hf0 z (hρr hz.1))
    obtain ⟨H, hH, hae⟩ := h0.exists_holomorphic hopen
    have hset : volume.restrict (ball s ρ \ {s}) = volume.restrict (ball s ρ) :=
      Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton s))
    have hae' : ∀ᵐ z ∂(volume.restrict (ball s ρ)), U z = H z := by rwa [← hset]
    have hHint : (∫⁻ z in ball s ρ, ENNReal.ofReal (‖H z‖ ^ 2 / ‖z - s‖ ^ 2)) < ∞ := by
      calc (∫⁻ z in ball s ρ, ENNReal.ofReal (‖H z‖ ^ 2 / ‖z - s‖ ^ 2))
          = ∫⁻ z in ball s ρ, ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - s‖ ^ 2) :=
            lintegral_congr_ae (by filter_upwards [hae'] with z hz; rw [hz])
        _ ≤ ∫⁻ z in ball s r, ENNReal.ofReal (‖U z‖ ^ 2 / ‖z - s‖ ^ 2) := lintegral_mono_set hρr
        _ < ∞ := hint
    obtain ⟨H', hH'd, -, hH'eq⟩ := removable_of_lintegral_div_normSq hρ hH hHint
    have hae'' : H' =ᵐ[volume.restrict (ball s ρ)] U := by
      rw [← hset]
      filter_upwards [hae, ae_restrict_mem hopen.measurableSet] with z hz hzm
      rw [hz, hH'eq z hzm]
    have hH'sol : IsWeakDbarSol (ball s ρ) H' f := by
      have h1 := isWeakDbarSol_of_contDiffOn isOpen_ball
        ((hH'd.contDiffOn (n := 1) isOpen_ball).restrict_scalars ℝ)
      refine h1.congr isOpen_ball (fun z hz ↦ ?_)
      rw [dbar_eq_zero_of_differentiableAt (hH'd.differentiableAt (isOpen_ball.mem_nhds hz)),
        hf0 z (hρr hz)]
    exact c4_isWeakDbarSol_congr_ae isOpen_ball hH'sol hae''
  choose! ρ hρ hρΩ hρsol using hloc
  -- gluing, one point at a time
  have hopen : ∀ T : Finset ℂ, IsOpen (Ω \ (↑S \ ↑T)) := fun T ↦
    hΩ.sdiff (S.finite_toSet.sdiff).isClosed
  have key : ∀ T : Finset ℂ, IsWeakDbarSol (Ω \ (↑S \ ↑T)) U f := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using h
    | insert s T _ ih =>
      by_cases hs : s ∈ S ∧ s ∈ Ω
      · have hsub : Ω \ (↑S \ ↑(insert s T)) ⊆ (Ω \ (↑S \ ↑T)) ∪ ball s (ρ s) := by
          rintro z ⟨hzΩ, hz⟩
          by_cases hzs : z = s
          · subst hzs; exact Or.inr (mem_ball_self (hρ z hs.1 hs.2))
          · refine Or.inl ⟨hzΩ, fun ⟨hzS, hzT⟩ ↦ hz ⟨hzS, ?_⟩⟩
            simp only [Finset.coe_insert, mem_insert_iff, not_or]
            exact ⟨hzs, hzT⟩
        have hUn : (Ω \ (↑S \ ↑T)) ∪ ball s (ρ s) ⊆ Ω :=
          union_subset sdiff_subset (hρΩ s hs.1 hs.2)
        exact (c4_isWeakDbarSol_union (hopen T) isOpen_ball (hU.mono_set hUn) (hf.mono_set hUn)
          ih (hρsol s hs.1 hs.2)).mono hsub
      · refine ih.mono ?_
        rintro z ⟨hzΩ, hz⟩
        refine ⟨hzΩ, fun ⟨hzS, hzT⟩ ↦ hz ⟨hzS, ?_⟩⟩
        simp only [Finset.coe_insert, mem_insert_iff]
        by_cases hzs : z = s
        · exact absurd ⟨hzs ▸ hzS, hzs ▸ hzΩ⟩ hs
        · exact fun h' ↦ h'.elim hzs hzT
  simpa using key S

/-- **Twisting by `e^{-P}`** (paper, p. 125: "`v = u e^{-H/2}` is the canonical solution …"): if `u`
is the canonical solution of `∂̄u = f` for the weight `ψ` and `P` is holomorphic on `Ω`, then
`u e^{-P}` is the canonical solution of `∂̄v = f e^{-P}` for the weight `ψ - 2 Re P`. -/
theorem IsCanonicalSol.twist {Ω : Set ℂ} (hΩ : IsOpen Ω) {ψ : ℂ → ℝ} {u f P : ℂ → ℂ}
    (h : IsCanonicalSol Ω ψ u f) (hP : DifferentiableOn ℂ P Ω) :
    IsCanonicalSol Ω (fun z ↦ ψ z - 2 * (P z).re) (fun z ↦ u z * Complex.exp (-P z))
      (fun z ↦ f z * Complex.exp (-P z)) := by
  obtain ⟨hsol, hum, hfin, horth⟩ := h
  set E : ℂ → ℂ := fun z ↦ Complex.exp (-P z) with hEdef
  have hEd : DifferentiableOn ℂ E Ω := hP.neg.cexp
  have hEc : ContinuousOn E Ω := hEd.continuousOn
  have hEs : ContDiffOn ℝ (⊤ : ℕ∞) E Ω :=
    (hEd.contDiffOn (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hΩ).restrict_scalars ℝ
  -- the norm identity `|e^{-P}|² e^{-(ψ - 2 Re P)} = e^{-ψ}`
  have hnorm : ∀ z, ‖E z‖ ^ 2 * Real.exp (-(ψ z - 2 * (P z).re)) = Real.exp (-ψ z) := by
    intro z
    rw [hEdef, Complex.norm_exp, Complex.neg_re, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the weak equation
    refine ⟨hsol.1.mul_continuousOn hEc hΩ.isLocallyClosed,
      hsol.2.1.mul_continuousOn hEc hΩ.isLocallyClosed, fun α hα hc hs ↦ ?_⟩
    set β : ℂ → ℂ := fun z ↦ E z * α z with hβdef
    have hβs : tsupport β ⊆ tsupport α := tsupport_mul_subset_right
    have hβ : ContDiff ℝ (⊤ : ℕ∞) β :=
      contDiff_of_contDiffOn_of_tsupport_subset hΩ (hEs.mul hα.contDiffOn) (hβs.trans hs)
    have hβc : HasCompactSupport β := hc.mul_left
    have key := hsol.2.2 β hβ hβc (hβs.trans hs)
    have hdβ : ∀ z, dbar β z = E z * dbar α z := by
      intro z
      by_cases hz : z ∈ Ω
      · have h1 : DifferentiableAt ℂ E z := hEd.differentiableAt (hΩ.mem_nhds hz)
        have h2 : DifferentiableAt ℝ α z :=
          (hα.differentiable (by simp)) z
        rw [hβdef, dbar_mul (h1.restrictScalars ℝ) h2, dbar_eq_zero_of_differentiableAt h1]
        ring
      · have hzα : z ∉ tsupport α := fun h' ↦ hz (hs h')
        rw [dbar_eq_zero_of_notMem_tsupport hzα,
          dbar_eq_zero_of_notMem_tsupport (fun h' ↦ hzα (hβs h'))]
        ring
    calc ∫ z, u z * E z * dbar α z = ∫ z, u z * dbar β z := by
          congr 1; ext z; rw [hdβ]; ring
      _ = -∫ z, f z * β z := key
      _ = -∫ z, f z * E z * α z := by
          congr 2; ext z; simp only [hβdef]; ring
  · exact hum.mul (hEc.aestronglyMeasurable hΩ.measurableSet)
  · calc (∫⁻ z in Ω, ENNReal.ofReal (‖u z * E z‖ ^ 2 * Real.exp (-(ψ z - 2 * (P z).re))))
        = ∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-ψ z)) := by
          congr 1; ext z; rw [norm_mul, mul_pow, mul_assoc, hnorm]
      _ < ∞ := hfin
  · intro H hH hHfin
    set H' : ℂ → ℂ := fun z ↦ H z * Complex.exp (P z) with hH'def
    have hH'd : DifferentiableOn ℂ H' Ω := hH.mul hP.cexp
    have hH'fin : (∫⁻ z in Ω, ENNReal.ofReal (‖H' z‖ ^ 2 * Real.exp (-ψ z))) < ∞ := by
      calc (∫⁻ z in Ω, ENNReal.ofReal (‖H' z‖ ^ 2 * Real.exp (-ψ z)))
          = ∫⁻ z in Ω, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-(ψ z - 2 * (P z).re))) := by
            congr 1; ext z
            rw [hH'def, norm_mul, Complex.norm_exp, mul_pow, mul_assoc, ← Real.exp_natCast_mul,
              ← Real.exp_add]
            congr 3; push_cast; ring
        _ < ∞ := hHfin
    have h0 := horth H' hH'd hH'fin
    rw [← h0]
    congr 1; ext z
    simp only [hH'def, map_mul, ← Complex.exp_conj, Complex.ofReal_exp]
    have : Complex.exp (-P z) * Complex.exp (((-(ψ z - 2 * (P z).re) : ℝ) : ℂ)) =
        Complex.exp (conj (P z)) * Complex.exp (((-ψ z : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp; ring
      · simp
    linear_combination (u z * conj (H z)) * this

/-- **Normal families** (Montel): a family of holomorphic functions on `U` bounded by a continuous
function has, along any non-trivial filter, a holomorphic cluster point (pointwise), with the same
bound. -/
theorem exists_holomorphic_clusterPt {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ}
    (hU : IsOpen U) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U) {M : ℂ → ℝ}
    (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ (∀ z ∈ U, ‖H z‖ ≤ M z) ∧
      ∀ z ∈ U, ∀ ε > 0, ∃ᶠ i in l, ‖F i z - H z‖ < ε := by
  classical
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le l
  -- pointwise limits along the ultrafilter
  have hlim : ∀ z ∈ U, ∃ x : ℂ, ‖x‖ ≤ M z ∧ Tendsto (fun i ↦ F i z) (𝒰 : Filter ι) (𝓝 x) := by
    intro z hz
    obtain ⟨x, hx, hle⟩ := (isCompact_closedBall (0 : ℂ) (M z)).ultrafilter_le_nhds'
      (Ultrafilter.map (fun i ↦ F i z) 𝒰)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i ↦ by
        simpa [mem_closedBall_zero_iff] using hFM i z hz))
    exact ⟨x, by simpa [mem_closedBall_zero_iff] using hx, hle⟩
  choose! H hHM hHt using hlim
  refine ⟨H, ?_, hHM, ?_⟩
  · -- `F i → H` locally uniformly along `𝒰`, hence `H` is holomorphic
    refine TendstoLocallyUniformlyOn.differentiableOn (φ := (𝒰 : Filter ι)) ?_
      (Filter.Eventually.of_forall hF) hU
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
    set r := R / 3 with hrdef
    have hr : 0 < r := by positivity
    have hcl : closedBall x (2 * r) ⊆ U :=
      (closedBall_subset_ball (by rw [hrdef]; linarith)).trans hRU
    have hbr : ball x r ⊆ U := (ball_subset_ball (by rw [hrdef]; linarith)).trans hRU
    obtain ⟨C, hC⟩ := (isCompact_closedBall x (2 * r)).exists_bound_of_continuousOn (hM.mono hcl)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (mem_closedBall_self (by positivity)))
    -- Cauchy estimate for the derivatives on `ball x r`
    have hderiv : ∀ i, ∀ y ∈ ball x r, ‖deriv (F i) y‖ ≤ C / r := by
      intro i y hy
      have hsub : closedBall y r ⊆ closedBall x (2 * r) := by
        intro w hw
        rw [mem_closedBall] at hw ⊢
        rw [mem_ball] at hy
        linarith [dist_triangle w y x]
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        ((hF i).diffContOnCl_ball (hsub.trans hcl)) (fun w hw ↦ ?_)
      have hw' : w ∈ closedBall x (2 * r) := hsub (sphere_subset_closedBall hw)
      have h1 := hC w hw'
      rw [Real.norm_eq_abs] at h1
      exact (hFM i w (hcl hw')).trans ((le_abs_self _).trans h1)
    -- uniform Lipschitz bounds on `ball x r`
    have hlipF : ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r, ‖F i y - F i y'‖ ≤ C / r * ‖y - y'‖ := by
      intro i y hy y' hy'
      exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hF i).differentiableAt (hU.mem_nhds (hbr hz))) (hderiv i) hy' hy
    have hlipH : ∀ y ∈ ball x r, ∀ y' ∈ ball x r, ‖H y - H y'‖ ≤ C / r * ‖y - y'‖ := by
      intro y hy y' hy'
      have ht := ((hHt y (hbr hy)).sub (hHt y' (hbr hy'))).norm
      exact le_of_tendsto ht (Filter.Eventually.of_forall fun i ↦ hlipF i y hy y' hy')
    -- a finite `δ`-net of `closedBall x (r / 2)`
    set δ := ε * r / (3 * (C + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hCδ : C / r * δ ≤ ε / 3 := by
      have e : C / r * δ = ε / 3 * (C / (C + 1)) := by
        rw [hδdef]; field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    obtain ⟨T, hTs, hTf, hcover⟩ := finite_cover_balls_of_compact (isCompact_closedBall x (r / 2))
      hδ
    have hTr : ∀ y ∈ T, y ∈ ball x r := fun y hy ↦
      closedBall_subset_ball (by linarith) (hTs hy)
    have hev : ∀ᶠ i in (𝒰 : Filter ι), ∀ y ∈ T, dist (H y) (F i y) < ε / 3 := by
      rw [hTf.eventually_all]
      intro y hy
      filter_upwards [Metric.tendsto_nhds.1 (hHt y (hbr (hTr y hy))) (ε / 3) (by positivity)]
        with i hi
      rwa [dist_comm]
    refine ⟨ball x (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), ?_⟩
    filter_upwards [hev] with i hi y hy
    obtain ⟨y₀, hy₀T, hyy₀⟩ : ∃ y₀ ∈ T, y ∈ ball y₀ δ := by
      simpa using hcover (ball_subset_closedBall hy)
    have hyr : y ∈ ball x r := ball_subset_ball (by linarith) hy
    have hy₀r := hTr y₀ hy₀T
    have hd : ‖y - y₀‖ < δ := by rw [← dist_eq_norm]; exact hyy₀
    have hd' : ‖y₀ - y‖ < δ := by rw [norm_sub_rev]; exact hd
    have e1 : dist (H y) (H y₀) ≤ ε / 3 := by
      rw [dist_eq_norm]
      calc ‖H y - H y₀‖ ≤ C / r * ‖y - y₀‖ := hlipH y hyr y₀ hy₀r
        _ ≤ C / r * δ := by gcongr
        _ ≤ ε / 3 := hCδ
    have e3 : dist (F i y₀) (F i y) ≤ ε / 3 := by
      rw [dist_eq_norm]
      calc ‖F i y₀ - F i y‖ ≤ C / r * ‖y₀ - y‖ := hlipF i y₀ hy₀r y hyr
        _ ≤ C / r * δ := by gcongr
        _ ≤ ε / 3 := hCδ
    have e2 := hi y₀ hy₀T
    calc dist (H y) (F i y) ≤ dist (H y) (H y₀) + dist (H y₀) (F i y₀) + dist (F i y₀) (F i y) :=
          dist_triangle4 _ _ _ _
      _ < ε := by linarith
  · -- a limit along `𝒰 ≤ l` is a cluster value along `l`
    intro z hz ε hε
    have h1 : ∀ᶠ i in (𝒰 : Filter ι), ‖F i z - H z‖ < ε := by
      filter_upwards [Metric.tendsto_nhds.1 (hHt z hz) ε hε] with i hi
      rwa [dist_eq_norm] at hi
    exact h1.frequently.filter_mono h𝒰

end BOC
