/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BrunaOrtegaCerda.Kernel

/-!
# Theorem 3.3 and the solution operators in `L¹` (M08)

See `blueprint/M08_Kernel.md` §5–§7 (paper pp. 577–578).

* `theorem3_3`: `|Φ(x)| ≤ C δ(x)² ‖ΔΦ‖_∞` for test functions `Φ` on a bounded `C²` domain, from
  `Φ(x) = ∫ k(x, y) ΔΦ(y) dy` and `∫_Ω |k(x, y)| dy ≲ δ(x)²`.
* The **solution operators** `solFun f (y) = ∫_Ω k(x, y) f(x) dx` and
  `solMeasure μ (y) = ∫_Ω k(x, y) dμ(x)`, which replace the duality argument of p. 577–578
  (Hahn–Banach, Riesz, "σ must be absolutely continuous"): `∫ (S f) ΔΦ = ∫_Ω f Φ` and
  `Δ (S μ) = μ` weakly, by Fubini and the representation formula, with
  `‖S f‖_{L¹(Ω)} ≲ ‖δ² f‖_{L¹(Ω)}` and `‖S μ‖_{L¹(Ω)} ≲ ∫ δ² dμ` (Tonelli and
  `∫_Ω |k(x, y)| dy ≲ δ(x)²`).  The `L^p` bound for `S f`, `p > 1`, is in `Theorem34.lean`.
-/

open MeasureTheory Metric Set Filter Module Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

@[expose] public noncomputable section

namespace BrOC

section SigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : Set E}

/-- A measure with `∫ δ² dμ < ∞` is `σ`-finite on `Ω` (`Ω` open, `Ω ≠ univ`): the sets
`{δ > 1/(k+1)}` exhaust `Ω` and have finite measure. -/
theorem sigmaFinite_restrict_of_lintegral_bdist_sq_lt_top (hΩo : IsOpen Ω) (hne : Ω ≠ univ)
    {μ : Measure E} (hμ : ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) :
    SigmaFinite (μ.restrict Ω) := by
  set A : ℕ → Set E := fun k ↦ {x | ((k : ℝ) + 1)⁻¹ < bdist Ω x} with hA
  have hAo : ∀ k, IsOpen (A k) := fun k ↦ isOpen_lt continuous_const (continuous_bdist Ω)
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ (hAo k).measurableSet
  refine Measure.sigmaFinite_of_countable (S := Set.range fun k : ℕ ↦ Ωᶜ ∪ A k)
    (Set.countable_range _) ?_ ?_
  · rintro _ ⟨k, rfl⟩
    have hmeas : MeasurableSet (Ωᶜ ∪ A k) := hΩo.measurableSet.compl.union (hAm k)
    rw [Measure.restrict_apply hmeas]
    have hsub : (Ωᶜ ∪ A k) ∩ Ω ⊆ A k := by
      rintro x ⟨hx | hx, hxΩ⟩
      · exact absurd hxΩ hx
      · exact hx
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc μ (A k) = ∫⁻ _ in A k, 1 ∂μ := (setLIntegral_one _).symm
      _ ≤ ∫⁻ x in A k, ENNReal.ofReal (((k : ℝ) + 1) ^ 2) * ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
          refine setLIntegral_mono' (hAm k) fun x hx ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hx' : ((k : ℝ) + 1)⁻¹ < bdist Ω x := hx
          have h1 : 1 < bdist Ω x * ((k : ℝ) + 1) := by
            rwa [inv_lt_iff_one_lt_mul₀ hk] at hx'
          nlinarith
      _ ≤ ∫⁻ x, ENNReal.ofReal (((k : ℝ) + 1) ^ 2) * ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (((k : ℝ) + 1) ^ 2) * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (bdist_pos hΩo hne hx)
      exact ⟨_, ⟨k, rfl⟩, Or.inr (by simpa [hA] using hk)⟩
    · exact ⟨_, ⟨0, rfl⟩, Or.inl hx⟩

/-- If `δ² f` is a.e. strongly measurable on `Ω` (`Ω` open, `Ω ≠ univ`), so is `f`
(`f = δ⁻² · δ² f` on `Ω`). -/
theorem aestronglyMeasurable_of_bdist_sq_mul (hΩo : IsOpen Ω) (hne : Ω ≠ univ) {ν : Measure E}
    {f : E → ℝ} (hf : AEStronglyMeasurable (fun x ↦ bdist Ω x ^ 2 * f x) (ν.restrict Ω)) :
    AEStronglyMeasurable f (ν.restrict Ω) := by
  have h1 : AEStronglyMeasurable (fun x ↦ (bdist Ω x ^ 2)⁻¹ * (bdist Ω x ^ 2 * f x))
      (ν.restrict Ω) :=
    (((measurable_bdist Ω).pow_const 2).inv.aestronglyMeasurable).mul hf
  refine h1.congr ?_
  refine (ae_restrict_iff' hΩo.measurableSet).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
  have := bdist_pos hΩo hne hx
  simp only
  rw [inv_mul_cancel_left₀ (by positivity)]

end SigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {R₁ : ℝ} {z : E → E}

/-! ## Theorem 3.3 -/

/-- `∫_Ω |k(x, y)| dy ≤ C δ(x)²` for `x ∈ Ω` (p. 578). -/
theorem IsReflection.exists_lintegral_abs_reflKernel_le (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ x ∈ Ω, ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤
      ENNReal.ofReal C * ENNReal.ofReal (bdist Ω x ^ 2) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C_k, hCk0, hCk⟩ := hz.exists_abs_reflKernel_le hn hΩ
  obtain ⟨C₃, hC₃⟩ := lintegral_kerBound_le (E := E)
  refine ⟨C_k * C₃, fun x hx => ?_⟩
  calc ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y|
      ≤ ∫⁻ y in Ω, ENNReal.ofReal C_k * kerBound Ω x y :=
        setLIntegral_mono' hΩ.isOpen.measurableSet fun y hy ↦ hCk x hx y hy
    _ ≤ ∫⁻ y, ENNReal.ofReal C_k * kerBound Ω x y := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C_k * ∫⁻ y, kerBound Ω x y :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C_k * (ENNReal.ofReal C₃ * ENNReal.ofReal (bdist Ω x ^ 2)) := by
        gcongr
        exact hC₃ Ω x (bdist_pos hΩ.isOpen hΩ.ne_univ hx)
    _ = _ := by rw [ENNReal.ofReal_mul hCk0.le, mul_assoc]

/-- `|Φ(x)| ≤ ∫_Ω |k(x, y)| |ΔΦ(y)| dy` (representation formula). -/
theorem IsReflection.ofReal_abs_le_lintegral [Nontrivial E] (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) {x : E} (hx : x ∈ Ω) :
    ENNReal.ofReal |Φ x| ≤ ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖Δ Φ y‖ₑ := by
  have hrep := hz.integral_reflKernel_mul_laplacian hΩ hΦ hx
  have hsupp : Function.support (fun y ↦ ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖Δ Φ y‖ₑ) ⊆
      Ω := by
    intro y hy
    by_contra hyΩ
    apply hy
    have : Δ Φ y = 0 := laplacian_eq_zero_of_notMem_tsupport
      (fun h ↦ hyΩ (hΦ.tsupport_subset h))
    simp [this]
  rw [← Real.eNorm_eq_ofReal_abs, ← hrep, setLIntegral_eq_of_support_subset hsupp]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun y ↦ ?_
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]

/-- **Theorem 3.3** (p. 577). For a bounded `C²` domain there is `C` such that every test function
`Φ` on `Ω` satisfies `|Φ(x)| ≤ C δ(x)² ‖ΔΦ‖_∞` for `x ∈ Ω` (here `‖ΔΦ‖_∞ ≤ M`). -/
theorem theorem3_3 (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω) :
    ∃ C : ℝ, ∀ Φ : E → ℝ, IsTestFunction Ω Φ → ∀ M : ℝ, (∀ y, |Δ Φ y| ≤ M) →
      ∀ x ∈ Ω, |Φ x| ≤ C * bdist Ω x ^ 2 * M := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨R₁, z, hz⟩ := hΩ.exists_isReflection
  obtain ⟨C₀, hC₀⟩ := hz.exists_lintegral_abs_reflKernel_le hn hΩ
  refine ⟨max C₀ 0, fun Φ hΦ M hM x hx ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hrep := hz.integral_reflKernel_mul_laplacian hΩ hΦ hx
  have hsupp : Function.support (fun y ↦ ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖Δ Φ y‖ₑ) ⊆
      Ω := by
    intro y hy
    by_contra hyΩ
    apply hy
    have : Δ Φ y = 0 := laplacian_eq_zero_of_notMem_tsupport
      (fun h ↦ hyΩ (hΦ.tsupport_subset h))
    simp [this]
  have h1 : ENNReal.ofReal |Φ x| ≤ ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| *
      ‖Δ Φ y‖ₑ := by
    rw [← Real.eNorm_eq_ofReal_abs, ← hrep, setLIntegral_eq_of_support_subset hsupp]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun y ↦ ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
  have h2 : ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖Δ Φ y‖ₑ ≤
      ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| * ENNReal.ofReal M := by
    refine lintegral_mono fun y ↦ ?_
    gcongr
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hM y)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h2
  have h3 : ENNReal.ofReal |Φ x| ≤
      ENNReal.ofReal (max C₀ 0 * bdist Ω x ^ 2 * M) := by
    refine h1.trans (h2.trans ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    gcongr
    refine (hC₀ x hx).trans ?_
    gcongr
    exact le_max_left _ _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-! ## The solution operators -/

/-- The solution operator for functions: `S f (y) = ∫_Ω k(x, y) f(x) dx`. -/
def solFun (Ω : Set E) (R₁ : ℝ) (z : E → E) (f : E → ℝ) (y : E) : ℝ :=
  ∫ x in Ω, reflKernel Ω R₁ z x y * f x

/-- The solution operator for measures: `S μ (y) = ∫_Ω k(x, y) dμ(x)`. -/
def solMeasure (Ω : Set E) (R₁ : ℝ) (z : E → E) (μ : Measure E) (y : E) : ℝ :=
  ∫ x in Ω, reflKernel Ω R₁ z x y ∂μ

theorem IsReflection.aestronglyMeasurable_solFun (hz : IsReflection Ω R₁ z) {f : E → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    AEStronglyMeasurable (solFun Ω R₁ z f) (volume.restrict Ω) := by
  have hF : AEStronglyMeasurable (fun p : E × E ↦ reflKernel Ω R₁ z p.2 p.1 * f p.2)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
    have hk : Measurable fun p : E × E ↦ reflKernel Ω R₁ z p.2 p.1 :=
      (measurable_reflKernel hz.measurable).comp measurable_swap
    exact hk.aestronglyMeasurable.mul hf.comp_snd
  exact hF.integral_prod_right'

/-- `S f ∈ L¹(Ω)` with `‖S f‖₁ ≤ C ‖δ² f‖₁` (Tonelli and `∫_Ω |k(x, y)| dy ≲ δ(x)²`). -/
theorem IsReflection.memLp_one_solFun (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ f : E → ℝ, MemLp (fun x ↦ bdist Ω x ^ 2 * f x) 1 (volume.restrict Ω) →
      MemLp (solFun Ω R₁ z f) 1 (volume.restrict Ω) ∧
        eLpNorm (solFun Ω R₁ z f) 1 (volume.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (fun x ↦ bdist Ω x ^ 2 * f x) 1 (volume.restrict Ω) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C₀, hC₀⟩ := hz.exists_lintegral_abs_reflKernel_le hn hΩ
  refine ⟨C₀, fun f hf ↦ ?_⟩
  have hΩm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hfm : AEStronglyMeasurable f (volume.restrict Ω) :=
    aestronglyMeasurable_of_bdist_sq_mul hΩ.isOpen hΩ.ne_univ hf.aestronglyMeasurable
  have hSm := hz.aestronglyMeasurable_solFun hfm
  have hG : AEMeasurable (Function.uncurry fun y x : E ↦
      ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖f x‖ₑ)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
    have hk : Measurable fun p : E × E ↦ reflKernel Ω R₁ z p.2 p.1 :=
      (measurable_reflKernel hz.measurable).comp measurable_swap
    exact (ENNReal.measurable_ofReal.comp hk.abs).aemeasurable.mul hfm.eNorm.comp_snd
  have hbound : ∫⁻ y in Ω, ‖solFun Ω R₁ z f y‖ₑ ≤
      ENNReal.ofReal C₀ * ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ := by
    calc ∫⁻ y in Ω, ‖solFun Ω R₁ z f y‖ₑ
        ≤ ∫⁻ y in Ω, ∫⁻ x in Ω, ‖reflKernel Ω R₁ z x y * f x‖ₑ :=
          lintegral_mono fun y ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y in Ω, ∫⁻ x in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖f x‖ₑ := by
          simp only [eNorm_mul, Real.eNorm_eq_ofReal_abs]
      _ = ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖f x‖ₑ :=
          lintegral_lintegral_swap hG
      _ = ∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y|) * ‖f x‖ₑ := by
          refine lintegral_congr fun x ↦ ?_
          rw [lintegral_mul_const' _ _ (by simp)]
      _ ≤ ∫⁻ x in Ω, (ENNReal.ofReal C₀ * ENNReal.ofReal (bdist Ω x ^ 2)) * ‖f x‖ₑ := by
          refine setLIntegral_mono' hΩm fun x hx ↦ ?_
          gcongr
          exact hC₀ x hx
      _ = ENNReal.ofReal C₀ * ∫⁻ x in Ω, ‖bdist Ω x ^ 2 * f x‖ₑ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x ↦ ?_
          have hnn : |bdist Ω x ^ 2| = bdist Ω x ^ 2 := abs_of_nonneg (by positivity)
          rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (bdist Ω x ^ 2), hnn, mul_assoc]
  have hnorm : eLpNorm (solFun Ω R₁ z f) 1 (volume.restrict Ω) ≤
      ENNReal.ofReal C₀ * eLpNorm (fun x ↦ bdist Ω x ^ 2 * f x) 1 (volume.restrict Ω) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hSm,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact hbound
  have hlt : eLpNorm (solFun Ω R₁ z f) 1 (volume.restrict Ω) < ⊤ :=
    lt_of_le_of_lt hnorm (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hlt, hnorm⟩

/-- `∫ ofReal|k(x, y)| ‖ΔΦ(y)‖ dy ≤ K · M` when `∫_Ω ofReal|k(x, ·)| ≤ K` and `|ΔΦ| ≤ M`
(`ΔΦ = 0` off `Ω`). -/
theorem lintegral_abs_reflKernel_mul_laplacian_le {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ)
    {M : ℝ} (hM : ∀ y, |Δ Φ y| ≤ M) {x : E} {K : ℝ≥0∞}
    (hK : ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| ≤ K) :
    ∫⁻ y, ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖Δ Φ y‖ₑ ≤ K * ENNReal.ofReal M := by
  have hsupp : Function.support (fun y ↦ ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖Δ Φ y‖ₑ) ⊆
      Ω := by
    intro y hy
    by_contra hyΩ
    apply hy
    have : Δ Φ y = 0 := laplacian_eq_zero_of_notMem_tsupport
      (fun h ↦ hyΩ (hΦ.tsupport_subset h))
    simp [this]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  calc ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖Δ Φ y‖ₑ
      ≤ ∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| * ENNReal.ofReal M := by
        refine lintegral_mono fun y ↦ ?_
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hM y)
    _ = (∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y|) * ENNReal.ofReal M :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ K * ENNReal.ofReal M := by gcongr

/-- **Fubini integrability** for the solution operators: for an s-finite `ν` and `g` with
`∫_Ω δ² |g| dν < ∞`, `(y, x) ↦ k(x, y) g(x) ΔΦ(y)` is integrable on `volume × ν|_Ω`. -/
theorem IsReflection.integrable_reflKernel_mul_laplacian (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) {ν : Measure E} [SFinite ν] {g : E → ℝ}
    (hg : AEStronglyMeasurable g (ν.restrict Ω))
    (hgδ : ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖g x‖ₑ ∂ν < ∞) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    Integrable (fun q : E × E ↦ reflKernel Ω R₁ z q.2 q.1 * g q.2 * Δ Φ q.1)
      (volume.prod (ν.restrict Ω)) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C₀, hC₀⟩ := hz.exists_lintegral_abs_reflKernel_le hn hΩ
  have hΩm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hΔc : Continuous (Δ Φ) := (hΦ.laplacian.contDiff (k := 0)).continuous
  obtain ⟨M, hM⟩ := hΔc.bounded_above_of_compact_support hΦ.laplacian.hasCompactSupport
  have hM' : ∀ y, |Δ Φ y| ≤ M := fun y ↦ by simpa using hM y
  have hk : Measurable fun p : E × E ↦ reflKernel Ω R₁ z p.2 p.1 :=
    (measurable_reflKernel hz.measurable).comp measurable_swap
  have hmeas : AEStronglyMeasurable (fun q : E × E ↦ reflKernel Ω R₁ z q.2 q.1 * g q.2 * Δ Φ q.1)
      (volume.prod (ν.restrict Ω)) :=
    (hk.aestronglyMeasurable.mul hg.comp_snd).mul (hΔc.comp continuous_fst).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas.eNorm]
  have hpt : ∀ x ∈ Ω, ∫⁻ y, ‖reflKernel Ω R₁ z x y * g x * Δ Φ y‖ₑ ≤
      ‖g x‖ₑ * (ENNReal.ofReal C₀ * ENNReal.ofReal (bdist Ω x ^ 2) * ENNReal.ofReal M) := by
    intro x hx
    have e : ∀ y, ‖reflKernel Ω R₁ z x y * g x * Δ Φ y‖ₑ =
        ‖g x‖ₑ * (ENNReal.ofReal |reflKernel Ω R₁ z x y| * ‖Δ Φ y‖ₑ) := fun y ↦ by
      rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs (reflKernel Ω R₁ z x y)]
      ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (by simp)]
    gcongr
    exact lintegral_abs_reflKernel_mul_laplacian_le hΦ hM' (hC₀ x hx)
  calc ∫⁻ x, ∫⁻ y, ‖reflKernel Ω R₁ z x y * g x * Δ Φ y‖ₑ ∂volume ∂(ν.restrict Ω)
      ≤ ∫⁻ x in Ω, ‖g x‖ₑ * (ENNReal.ofReal C₀ * ENNReal.ofReal (bdist Ω x ^ 2) *
          ENNReal.ofReal M) ∂ν :=
        lintegral_mono_ae ((ae_restrict_iff' hΩm).2 (Filter.Eventually.of_forall hpt))
    _ = ENNReal.ofReal C₀ * ENNReal.ofReal M *
          ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖g x‖ₑ ∂ν := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top)]
        refine lintegral_congr fun x ↦ ?_
        ring
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ENNReal.ofReal_lt_top) hgδ

/-- **The weak identity for the solution operators** (Fubini and the representation formula):
`∫ (∫_Ω k(x, y) g(x) dν(x)) ΔΦ(y) dy = ∫_Ω g Φ dν`. -/
theorem IsReflection.integral_integral_reflKernel_mul_laplacian (hn : 2 ≤ finrank ℝ E)
    (hΩ : IsC2Domain Ω) (hz : IsReflection Ω R₁ z) {ν : Measure E} [SFinite ν] {g : E → ℝ}
    (hg : AEStronglyMeasurable g (ν.restrict Ω))
    (hgδ : ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖g x‖ₑ ∂ν < ∞) {Φ : E → ℝ}
    (hΦ : IsTestFunction Ω Φ) :
    ∫ y, (∫ x in Ω, reflKernel Ω R₁ z x y * g x ∂ν) * Δ Φ y = ∫ x in Ω, g x * Φ x ∂ν := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  have hint := hz.integrable_reflKernel_mul_laplacian hn hΩ hg hgδ hΦ
  have hswap := integral_integral_swap (μ := (volume : Measure E)) (ν := ν.restrict Ω)
    (f := fun y x ↦ reflKernel Ω R₁ z x y * g x * Δ Φ y) hint
  have hL : ∀ y, ∫ x in Ω, reflKernel Ω R₁ z x y * g x * Δ Φ y ∂ν =
      (∫ x in Ω, reflKernel Ω R₁ z x y * g x ∂ν) * Δ Φ y := fun y ↦ by
    rw [integral_mul_const]
  have hR : ∀ᵐ x ∂(ν.restrict Ω), ∫ y, reflKernel Ω R₁ z x y * g x * Δ Φ y = g x * Φ x := by
    refine (ae_restrict_iff' hΩ.isOpen.measurableSet).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have := hz.integral_reflKernel_mul_laplacian hΩ hΦ hx
    calc ∫ y, reflKernel Ω R₁ z x y * g x * Δ Φ y
        = g x * ∫ y, reflKernel Ω R₁ z x y * Δ Φ y := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          simp only
          ring
      _ = g x * Φ x := by rw [this]
  simp_rw [hL] at hswap
  rw [hswap]
  exact integral_congr_ae hR

/-- **`Δ (S f) = f`** in the sense of distributions on `Ω`: `∫ (S f) ΔΦ = ∫_Ω f Φ` for every test
function `Φ` (Fubini and the representation formula), whenever `δ² f ∈ L¹(Ω)`. -/
theorem IsReflection.integral_solFun_mul_laplacian (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {f : E → ℝ}
    (hf : IntegrableOn (fun x ↦ bdist Ω x ^ 2 * f x) Ω) {Φ : E → ℝ} (hΦ : IsTestFunction Ω Φ) :
    ∫ y, solFun Ω R₁ z f y * Δ Φ y = ∫ x in Ω, f x * Φ x := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  have hfm : AEStronglyMeasurable f (volume.restrict Ω) :=
    aestronglyMeasurable_of_bdist_sq_mul hΩ.isOpen hΩ.ne_univ hf.aestronglyMeasurable
  have hfin : ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖f x‖ₑ < ∞ := by
    have := hf.2
    rw [hasFiniteIntegral_iff_eNorm] at this
    refine lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_) this
    have hnn : |bdist Ω x ^ 2| = bdist Ω x ^ 2 := abs_of_nonneg (by positivity)
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (bdist Ω x ^ 2), hnn]
  exact hz.integral_integral_reflKernel_mul_laplacian hn hΩ hfm hfin hΦ

/-- `S μ ∈ L¹(Ω)` with `‖S μ‖₁ ≤ C ∫ δ² dμ` (p. 577: "`‖u‖₁ ≤ CM`"). -/
theorem IsReflection.integrable_solMeasure (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) :
    ∃ C : ℝ, ∀ μ : Measure E, ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞ →
      Integrable (solMeasure Ω R₁ z μ) (volume.restrict Ω) ∧
        ∫⁻ y in Ω, ‖solMeasure Ω R₁ z μ y‖ₑ ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  obtain ⟨C₀, hC₀⟩ := hz.exists_lintegral_abs_reflKernel_le hn hΩ
  refine ⟨C₀, fun μ hμ ↦ ?_⟩
  have hΩm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have : SigmaFinite (μ.restrict Ω) :=
    sigmaFinite_restrict_of_lintegral_bdist_sq_lt_top hΩ.isOpen hΩ.ne_univ hμ
  have hk : Measurable fun p : E × E ↦ reflKernel Ω R₁ z p.2 p.1 :=
    (measurable_reflKernel hz.measurable).comp measurable_swap
  have hSm : AEStronglyMeasurable (solMeasure Ω R₁ z μ) (volume.restrict Ω) :=
    (hk.aestronglyMeasurable : AEStronglyMeasurable (fun p : E × E ↦ reflKernel Ω R₁ z p.2 p.1)
      ((volume.restrict Ω).prod (μ.restrict Ω))).integral_prod_right'
  have hG : AEMeasurable (Function.uncurry fun y x : E ↦
      ENNReal.ofReal |reflKernel Ω R₁ z x y|)
      ((volume.restrict Ω).prod (μ.restrict Ω)) :=
    (ENNReal.measurable_ofReal.comp hk.abs).aemeasurable
  have hbound : ∫⁻ y in Ω, ‖solMeasure Ω R₁ z μ y‖ₑ ≤
      ENNReal.ofReal C₀ * ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ := by
    calc ∫⁻ y in Ω, ‖solMeasure Ω R₁ z μ y‖ₑ
        ≤ ∫⁻ y in Ω, ∫⁻ x in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y| ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
          simp only [Real.eNorm_eq_ofReal_abs]
      _ = ∫⁻ x in Ω, (∫⁻ y in Ω, ENNReal.ofReal |reflKernel Ω R₁ z x y|) ∂μ :=
          lintegral_lintegral_swap hG
      _ ≤ ∫⁻ x in Ω, ENNReal.ofReal C₀ * ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=
          setLIntegral_mono' hΩm fun x hx ↦ hC₀ x hx
      _ = ENNReal.ofReal C₀ * ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  exact ⟨⟨hSm, hasFiniteIntegral_iff_eNorm.2
    (lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ))⟩, hbound⟩

/-- **`Δ (S μ) = μ`** weakly on `Ω` when `∫ δ² dμ < ∞` (replaces Hahn–Banach and Riesz, p. 578). -/
theorem IsReflection.isWeakLaplacian_solMeasure (hn : 2 ≤ finrank ℝ E) (hΩ : IsC2Domain Ω)
    (hz : IsReflection Ω R₁ z) {μ : Measure E}
    (hμ : ∫⁻ x, ENNReal.ofReal (bdist Ω x ^ 2) ∂μ < ∞) :
    IsWeakLaplacian Ω (solMeasure Ω R₁ z μ) μ := by
  have : Nontrivial E := Module.finrank_pos_iff.1 (by omega : 0 < finrank ℝ E)
  have hΩm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  obtain ⟨C, hC⟩ := hz.integrable_solMeasure hn hΩ
  have hint : IntegrableOn (solMeasure Ω R₁ z μ) Ω := (hC μ hμ).1
  have : SigmaFinite (μ.restrict Ω) :=
    sigmaFinite_restrict_of_lintegral_bdist_sq_lt_top hΩ.isOpen hΩ.ne_univ hμ
  refine ⟨hint.locallyIntegrableOn, fun Φ hΦ ↦ ?_⟩
  have hfin : ∫⁻ x in Ω, ENNReal.ofReal (bdist Ω x ^ 2) * ‖(1 : ℝ)‖ₑ ∂(μ.restrict Ω) < ∞ := by
    simp only [eNorm_one, mul_one]
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (lt_of_le_of_lt
      (setLIntegral_le_lintegral _ _) hμ)
  have h := hz.integral_integral_reflKernel_mul_laplacian hn hΩ (ν := μ.restrict Ω)
    (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const hfin hΦ
  rw [Measure.restrict_restrict hΩm, Set.inter_self] at h
  simp only [mul_one, one_mul] at h
  rw [show (∫ x in Ω, Φ x ∂μ) = ∫ x, Φ x ∂μ from
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hΦ.eq_zero_of_notMem hx] at h
  exact h

end BrOC
