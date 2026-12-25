/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import BerndtssonOrtegaCerda.Defs
import BerndtssonOrtegaCerda.Calculus.Wirtinger

/-!
# M08 — Hilbert-space duality: from an a-priori inequality to a weak solution

See `blueprint/M08_Duality.md`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal ComplexConjugate Topology

noncomputable section

namespace BOC

theorem exists_inner_eq_of_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {D : Type*} [AddCommGroup D] [Module ℂ D] (A : D →ₗ[ℂ] H) (ℓ : D →ₗ[ℂ] ℂ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ d, ‖ℓ d‖ ≤ C * ‖A d‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ ∀ d, ℓ d = inner ℂ u (A d) := by
  have hker : LinearMap.ker A ≤ LinearMap.ker ℓ := by
    intro d hd
    rw [LinearMap.mem_ker] at hd ⊢
    have := h d
    rw [hd, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  let f₀ : LinearMap.range A →ₗ[ℂ] ℂ :=
    (LinearMap.ker A).liftQ ℓ hker ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  have hf₀ : ∀ d, f₀ ⟨A d, LinearMap.mem_range_self A d⟩ = ℓ d := by
    intro d
    simp only [f₀, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hbound : ∀ v : LinearMap.range A, ‖f₀ v‖ ≤ C * ‖v‖ := by
    rintro ⟨_, d, rfl⟩
    rw [hf₀]
    exact h d
  let F : StrongDual ℂ (LinearMap.range A) := f₀.mkContinuous C hbound
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range A) F
  refine ⟨(InnerProductSpace.toDual ℂ H).symm g, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hgn]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · intro d
    rw [InnerProductSpace.toDual_symm_apply]
    have := hg ⟨A d, LinearMap.mem_range_self A d⟩
    rw [this]
    simp only [F, LinearMap.mkContinuous_apply, hf₀]

/-- Test functions on `Ω` as a `ℂ`-submodule of `ℂ → ℂ`. -/
def testFunctions (Ω : Set ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {α | ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ω}
  add_mem' := by
    rintro f g ⟨hf, hfc, hfs⟩ ⟨hg, hgc, hgs⟩
    refine ⟨hf.add hg, hfc.add hgc, ?_⟩
    exact (closure_mono (Function.support_add f g)).trans
      (by rw [closure_union]; exact Set.union_subset hfs hgs)
  zero_mem' := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp [tsupport]
  smul_mem' := by
    rintro c f ⟨hf, hfc, hfs⟩
    exact ⟨hf.const_smul c, hfc.mono (Function.support_const_smul_subset c f),
      (closure_mono (Function.support_const_smul_subset c f)).trans hfs⟩

/-! ### General support/regularity helpers (also used in M09) -/

/-- A function continuous on an open set `Ω` whose topological support lies in `Ω` is continuous. -/
theorem continuous_of_continuousOn_of_tsupport_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Zero Y] {Ω : Set X} (hΩ : IsOpen Ω) {f : X → Y}
    (hf : ContinuousOn f Ω) (hs : tsupport f ⊆ Ω) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hf.continuousAt (hΩ.mem_nhds hx)
  · have hx' : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hs h)
    exact continuousAt_const.congr hx'.symm

/-- A function `C^n` on an open set `Ω` whose topological support lies in `Ω` is `C^n`. -/
theorem contDiff_of_contDiffOn_of_tsupport_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {Ω : Set E}
    (hΩ : IsOpen Ω) {f : E → F} (hf : ContDiffOn ℝ n f Ω) (hs : tsupport f ⊆ Ω) :
    ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hf.contDiffAt (hΩ.mem_nhds hx)
  · have hx' : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hs h)
    exact contDiffAt_const.congr_of_eventuallyEq hx'

theorem dbar_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) :
    dbar f z = 0 := by
  rw [dbar_congr (notMem_tsupport_iff_eventuallyEq.1 hz)]
  simp [dbar]

theorem dz_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) :
    dz f z = 0 := by
  rw [dz_congr (notMem_tsupport_iff_eventuallyEq.1 hz)]
  simp [dz]

theorem tsupport_dbar_subset_tsupport (f : ℂ → ℂ) : tsupport (dbar f) ⊆ tsupport f :=
  closure_minimal (fun _ hz ↦ by_contra fun h ↦ hz (dbar_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport f)

theorem tsupport_dz_subset_tsupport (f : ℂ → ℂ) : tsupport (dz f) ⊆ tsupport f :=
  closure_minimal (fun _ hz ↦ by_contra fun h ↦ hz (dz_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport f)

theorem contDiff_two_of_contDiff_top {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ 2 f :=
  hf.of_le (WithTop.coe_le_coe.2 le_top)

/-- Local integrability from a weighted `L²` bound with a weight that is continuous and positive
on the open set `Ω`. -/
theorem locallyIntegrableOn_of_lintegral_lt_top {Ω : Set ℂ} (hΩ : IsOpen Ω) {v : ℂ → ℝ}
    (hv : ContinuousOn v Ω) (hv0 : ∀ z ∈ Ω, 0 < v z) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hfin : ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2 * v z) < ∞) : LocallyIntegrableOn f Ω := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro k hkΩ hk
  rcases k.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  obtain ⟨z₀, hz₀, hmin⟩ := hk.exists_isMinOn hne (hv.mono hkΩ)
  have hm : 0 < v z₀ := hv0 z₀ (hkΩ hz₀)
  have : IsFiniteMeasure (volume.restrict k) := isFiniteMeasure_restrict.2 hk.measure_lt_top.ne
  have hfk : AEStronglyMeasurable f (volume.restrict k) := hf.mono_set hkΩ
  have h2 : MemLp f 2 (volume.restrict k) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hfk]
    calc ∫⁻ z in k, ‖f z‖ₑ ^ (2 : ℝ≥0∞).toReal
        ≤ ∫⁻ z in k, ENNReal.ofReal (v z₀)⁻¹ * ENNReal.ofReal (‖f z‖ ^ 2 * v z) := by
          refine setLIntegral_mono' hk.measurableSet fun z hz ↦ ?_
          have hvz : v z₀ ≤ v z := hmin hz
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm.le), ← ofReal_norm,
            ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_two, ← mul_assoc, mul_comm _ (‖f z‖ ^ 2), mul_assoc]
          calc ‖f z‖ ^ 2 = ‖f z‖ ^ 2 * ((v z₀)⁻¹ * v z₀) := by field_simp
            _ ≤ ‖f z‖ ^ 2 * ((v z₀)⁻¹ * v z) := by gcongr
      _ = ENNReal.ofReal (v z₀)⁻¹ * ∫⁻ z in k, ENNReal.ofReal (‖f z‖ ^ 2 * v z) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (v z₀)⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2 * v z) := by
          gcongr
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  exact memLp_one_iff_integrable.1 (h2.mono_exponent (by norm_num))

/-! ### The operator `γ ↦ w^{-1/2} ∂̄γ` and the functional `γ ↦ -∫ g γ` -/

theorem mem_testFunctions {Ω : Set ℂ} {α : ℂ → ℂ} :
    α ∈ testFunctions Ω ↔ ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ω :=
  Iff.rfl

/-- The factor `w^{-1/2}`, as a complex number. -/
def wfac (w : ℂ → ℝ) (z : ℂ) : ℂ := ((Real.sqrt (w z))⁻¹ : ℝ)

theorem continuousOn_wfac {Ω : Set ℂ} {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (hw0 : ∀ z ∈ Ω, 0 < w z) : ContinuousOn (wfac w) Ω :=
  Complex.continuous_ofReal.comp_continuousOn
    (hw.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hw0 z hz)).ne')

theorem norm_wfac_mul_sq {w : ℂ → ℝ} {z : ℂ} (hz : 0 < w z) (v : ℂ) :
    ‖wfac w z * v‖ ^ 2 = ‖v‖ ^ 2 / w z := by
  rw [norm_mul, mul_pow, wfac, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hz.le]
  field_simp

theorem memLp_wfac_dbar {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (hw0 : ∀ z ∈ Ω, 0 < w z) {γ : ℂ → ℂ} (hγ : γ ∈ testFunctions Ω) :
    MemLp (fun z ↦ wfac w z * dbar γ z) 2 (volume.restrict Ω) := by
  obtain ⟨hγd, hc, hs⟩ := hγ
  have hd : Continuous (dbar γ) := (contDiff_dbar (contDiff_two_of_contDiff_top hγd)).continuous
  exact (continuous_mul_of_tsupport_subset hΩ (continuousOn_wfac hw hw0) hd
    ((tsupport_dbar_subset_tsupport γ).trans hs)).memLp_of_hasCompactSupport
    ((hasCompactSupport_dbar hc).mul_left)

/-- The operator `A γ = w^{-1/2} ∂̄γ` from test functions on `Ω` to `L²(Ω)`. -/
def dbarOp {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (hw0 : ∀ z ∈ Ω, 0 < w z) : testFunctions Ω →ₗ[ℂ] Lp ℂ 2 (volume.restrict Ω) where
  toFun γ := (memLp_wfac_dbar hΩ hw hw0 γ.2).toLp _
  map_add' γ₁ γ₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
    have h₁ : DifferentiableAt ℝ (γ₁ : ℂ → ℂ) z :=
      (contDiff_two_of_contDiff_top γ₁.2.1).differentiable two_ne_zero z
    have h₂ : DifferentiableAt ℝ (γ₂ : ℂ → ℂ) z :=
      (contDiff_two_of_contDiff_top γ₂.2.1).differentiable two_ne_zero z
    change wfac w z * dbar (fun x ↦ (γ₁ : ℂ → ℂ) x + (γ₂ : ℂ → ℂ) x) z = _
    rw [dbar_add h₁ h₂]
    simp only [Pi.add_apply]
    ring
  map_smul' c γ := by
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
    have h₁ : DifferentiableAt ℝ (γ : ℂ → ℂ) z :=
      (contDiff_two_of_contDiff_top γ.2.1).differentiable two_ne_zero z
    change wfac w z * dbar (fun x ↦ c * (γ : ℂ → ℂ) x) z = _
    rw [dbar_const_mul c h₁]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem dbarOp_apply {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (hw0 : ∀ z ∈ Ω, 0 < w z) (γ : testFunctions Ω) :
    dbarOp hΩ hw hw0 γ = (memLp_wfac_dbar hΩ hw hw0 γ.2).toLp _ :=
  rfl

theorem enorm_dbarOp {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (hw0 : ∀ z ∈ Ω, 0 < w z) (γ : testFunctions Ω) :
    ‖dbarOp hΩ hw hw0 γ‖ₑ =
      (∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / w z)) ^ (1 / 2 : ℝ) := by
  have hm := memLp_wfac_dbar hΩ hw hw0 γ.2
  rw [Lp.eNorm_def, dbarOp_apply, eLpNorm_congr_ae (MemLp.coeFn_toLp hm),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  congr 1
  refine setLIntegral_congr_fun hΩ.measurableSet fun z hz ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
    norm_wfac_mul_sq (hw0 z hz)]

/-- The functional `γ ↦ -∫ g γ`. -/
def ellOp {Ω : Set ℂ} (g : ℂ → ℂ)
    (hint : ∀ γ : testFunctions Ω, Integrable fun z ↦ g z * (γ : ℂ → ℂ) z) :
    testFunctions Ω →ₗ[ℂ] ℂ where
  toFun γ := -∫ z, g z * (γ : ℂ → ℂ) z
  map_add' γ₁ γ₂ := by
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    rw [integral_add (hint γ₁) (hint γ₂)]
    ring
  map_smul' c γ := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (fun z ↦ g z * (c * (γ : ℂ → ℂ) z)) = fun z ↦ c * (g z * (γ : ℂ → ℂ) z) by
      ext; ring,
      integral_const_mul]
    ring

/-- Cauchy–Schwarz combined with the a-priori inequality. -/
theorem lintegral_enorm_mul_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {w K : ℂ → ℝ}
    (hK : ContinuousOn K Ω) (hK0 : ∀ z ∈ Ω, 0 < K z)
    (hAP : ∀ γ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ → HasCompactSupport γ → tsupport γ ⊆ Ω →
      ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / K z) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / w z))
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω)) {γ : ℂ → ℂ}
    (hγ : γ ∈ testFunctions Ω) :
    ∫⁻ z, ‖g z * γ z‖ₑ ≤ (∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z)) ^ (1 / 2 : ℝ) *
      (∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / w z)) ^ (1 / 2 : ℝ) := by
  obtain ⟨hγd, hc, hs⟩ := hγ
  have hγc : Continuous γ := hγd.continuous
  have hsupp : Function.support (fun z ↦ ‖g z * γ z‖ₑ) ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    apply hz
    simp [image_eq_zero_of_notMem_tsupport fun h ↦ hzΩ (hs h)]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  set F₁ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖g z‖ * Real.sqrt (K z))
  set F₂ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖γ z‖ / Real.sqrt (K z))
  have hsK : ContinuousOn (fun z ↦ Real.sqrt (K z)) Ω := hK.sqrt
  have hsKm : AEStronglyMeasurable (fun z ↦ Real.sqrt (K z)) (volume.restrict Ω) :=
    hsK.aestronglyMeasurable hΩ.measurableSet
  have hF₁ : AEMeasurable F₁ (volume.restrict Ω) := (hg.norm.mul hsKm).aemeasurable.ennreal_ofReal
  have hF₂ : AEMeasurable F₂ (volume.restrict Ω) :=
    (hγc.norm.measurable.aemeasurable.div hsKm.aemeasurable).ennreal_ofReal
  have heq : ∫⁻ z in Ω, ‖g z * γ z‖ₑ = ∫⁻ z in Ω, (F₁ * F₂) z := by
    refine setLIntegral_congr_fun hΩ.measurableSet fun z hz ↦ ?_
    have hsq : 0 < Real.sqrt (K z) := Real.sqrt_pos.2 (hK0 z hz)
    simp only [F₁, F₂, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, norm_mul]
    congr 1
    field_simp
  have h1 : ∫⁻ z in Ω, F₁ z ^ (2 : ℝ) = ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) := by
    refine setLIntegral_congr_fun hΩ.measurableSet fun z hz ↦ ?_
    simp only [F₁]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow,
      Real.sq_sqrt (hK0 z hz).le]
  have h2 : ∫⁻ z in Ω, F₂ z ^ (2 : ℝ) = ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / K z) := by
    refine setLIntegral_congr_fun hΩ.measurableSet fun z hz ↦ ?_
    simp only [F₂]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, div_pow,
      Real.sq_sqrt (hK0 z hz).le]
  rw [heq]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hF₁ hF₂).trans ?_
  rw [h1, h2]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (hAP γ hγd hc hs) (by norm_num)) _

theorem weighted_dbar_duality {Ω : Set ℂ} (hΩ : IsOpen Ω) {w K : ℂ → ℝ}
    (hw : ContinuousOn w Ω) (hw0 : ∀ z ∈ Ω, 0 < w z)
    (hK : ContinuousOn K Ω) (hK0 : ∀ z ∈ Ω, 0 < K z)
    (hAP : ∀ γ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ → HasCompactSupport γ → tsupport γ ⊆ Ω →
      ∫⁻ z in Ω, ENNReal.ofReal (‖γ z‖ ^ 2 / K z) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖dbar γ z‖ ^ 2 / w z))
    {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hgK : ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) < ∞) :
    ∃ U : ℂ → ℂ,
      ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * w z) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z) ∧
      IsWeakDbarSol Ω U g := by
  set X := ∫⁻ z in Ω, ENNReal.ofReal (‖g z‖ ^ 2 * K z)
  set A := dbarOp hΩ hw hw0
  have hHolder : ∀ γ : testFunctions Ω,
      ∫⁻ z, ‖g z * (γ : ℂ → ℂ) z‖ₑ ≤ X ^ (1 / 2 : ℝ) * ‖A γ‖ₑ := by
    intro γ
    rw [enorm_dbarOp]
    exact lintegral_enorm_mul_le hΩ hK hK0 hAP hg γ.2
  have hXlt : X ^ (1 / 2 : ℝ) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hgK.ne
  have hint : ∀ γ : testFunctions Ω, Integrable fun z ↦ g z * (γ : ℂ → ℂ) z := by
    intro γ
    obtain ⟨hγd, -, hs⟩ := γ.2
    refine ⟨?_, ?_⟩
    · have : (fun z ↦ g z * (γ : ℂ → ℂ) z) = Ω.indicator (fun z ↦ g z * (γ : ℂ → ℂ) z) := by
        ext z
        by_cases hz : z ∈ Ω
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz,
            image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h), mul_zero]
      rw [this, aestronglyMeasurable_indicator_iff hΩ.measurableSet]
      exact hg.mul hγd.continuous.aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_eNorm]
      exact (hHolder γ).trans_lt (ENNReal.mul_lt_top hXlt eNorm_lt_top)
  set ℓ := ellOp g hint
  set C := (X ^ (1 / 2 : ℝ)).toReal
  have hbound : ∀ γ, ‖ℓ γ‖ ≤ C * ‖A γ‖ := by
    intro γ
    rw [← toReal_eNorm (ℓ γ), ← toReal_eNorm (A γ), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hXlt.ne eNorm_ne_top) ?_
    change ‖-∫ z, g z * (γ : ℂ → ℂ) z‖ₑ ≤ _
    rw [eNorm_neg]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (hHolder γ)
  obtain ⟨u, hu, hul⟩ := exists_inner_eq_of_bound A ℓ ENNReal.toReal_nonneg hbound
  set U : ℂ → ℂ := Ω.indicator (fun z ↦ wfac w z * conj (u z)) with hU
  have hUbound : ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * w z) ≤ X := by
    have h1 : ∫⁻ z in Ω, ENNReal.ofReal (‖U z‖ ^ 2 * w z) =
        ∫⁻ z in Ω, ‖u z‖ₑ ^ (2 : ℝ) := by
      refine setLIntegral_congr_fun hΩ.measurableSet fun z hz ↦ ?_
      rw [hU, Set.indicator_of_mem hz, norm_wfac_mul_sq (hw0 z hz), Complex.norm_conj,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
      congr 1
      field_simp [(hw0 z hz).ne']
    have h2 : ∫⁻ z in Ω, ‖u z‖ₑ ^ (2 : ℝ) = ‖u‖ₑ ^ (2 : ℝ) := by
      rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num), Lp.eNorm_def,
        eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u),
        ENNReal.toReal_ofNat]
    have h3 : ‖u‖ₑ ≤ X ^ (1 / 2 : ℝ) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hXlt.ne]
      exact ENNReal.ofReal_le_ofReal hu
    rw [h1, h2]
    calc ‖u‖ₑ ^ (2 : ℝ) ≤ (X ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by gcongr
      _ = X := by rw [← ENNReal.rpow_mul]; norm_num
  have hUm : AEStronglyMeasurable U (volume.restrict Ω) := by
    refine AEStronglyMeasurable.indicator ?_ hΩ.measurableSet
    exact ((continuousOn_wfac hw hw0).aestronglyMeasurable hΩ.measurableSet).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  refine ⟨U, hUbound, ?_, ?_, ?_⟩
  · exact locallyIntegrableOn_of_lintegral_lt_top hΩ hw hw0 hUm (hUbound.trans_lt hgK)
  · exact locallyIntegrableOn_of_lintegral_lt_top hΩ hK hK0 hg hgK
  · intro α hα hc hs
    set a : testFunctions Ω := ⟨α, hα, hc, hs⟩
    have hfun : (fun z ↦ U z * dbar α z) =
        Ω.indicator (fun z ↦ wfac w z * conj (u z) * dbar α z) :=
      funext fun z ↦ (Set.indicator_mul_left _ _ _).symm
    calc ∫ z, U z * dbar α z = ∫ z in Ω, wfac w z * conj (u z) * dbar α z := by
          rw [hfun, integral_indicator hΩ.measurableSet]
      _ = ∫ z in Ω, inner ℂ (u z) ((A a : ℂ → ℂ) z) := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_wfac_dbar hΩ hw hw0 a.2)] with z hz
          rw [RCLike.inner_apply]
          change _ = ((memLp_wfac_dbar hΩ hw hw0 a.2).toLp _ : ℂ → ℂ) z * _
          rw [hz]
          ring
      _ = inner ℂ u (A a) := (L2.inner_def _ _).symm
      _ = ℓ a := (hul a).symm
      _ = -∫ z, g z * α z := rfl

end BOC
