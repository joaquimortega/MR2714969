/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Forms.Smooth
public import TauCeti.Analysis.Complex.Determinant

/-!
# Admissible data and the weak equation `∂̄u = ω` (blueprint M01)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A measurable function, bounded on compact subsets of an open set, is locally integrable. -/
private theorem locallyIntegrableOn_of_bdd {g : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hm : AEStronglyMeasurable g (volume.restrict Ω))
    (hb : ∀ L ⊆ Ω, IsCompact L → ∃ M : ℝ, ∀ z ∈ L, ‖g z‖ ≤ M) : LocallyIntegrableOn g Ω := by
  refine (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun L hL hLc ↦ ?_
  obtain ⟨M, hM⟩ := hb L hL hLc
  exact IntegrableOn.of_bound hLc.measure_lt_top (hm.mono_measure (Measure.restrict_mono hL le_rfl))
    M (ae_restrict_of_forall_mem hLc.measurableSet hM)

namespace Form01

section Algebra
variable {ω η : Form01 X} {a : X → ℂ} {K K' : Set X} {V : Set X}

/-- Coefficients of a sum of forms. -/
@[simp] theorem coeff_add (ω η : Form01 X) (e : OpenPartialHomeomorph X ℂ) (x : X) :
    (ω + η).coeff e x = ω.coeff e x + η.coeff e x := rfl

/-- Coefficients of the product of a function and a form. -/
@[simp] theorem coeff_mulFun (a : X → ℂ) (ω : Form01 X) (e : OpenPartialHomeomorph X ℂ) (x : X) :
    (ω.mulFun a).coeff e x = a x * ω.coeff e x := rfl

/-- The length is subadditive. -/
theorem length_add_le (V : Set X) (ω η : Form01 X) (x : X) :
    (ω + η).length V x ≤ ω.length V x + η.length V x := by
  simp only [length, coeff_add, ← ENNReal.add_div]
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (norm_add_le _ _)) _

/-- The length is multiplied by the modulus of a function. -/
theorem length_mulFun (V : Set X) (a : X → ℂ) (ω : Form01 X) (x : X) :
    (ω.mulFun a).length V x = ENNReal.ofReal ‖a x‖ * ω.length V x := by
  rw [length, length, coeff_mulFun, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), mul_div_assoc]

/-- Admissible data with support in `K` are admissible for a larger set. -/
theorem IsAdm.mono (h : ω.IsAdm K) (hK : K ⊆ K') : ω.IsAdm K' :=
  ⟨fun e he x hx hxK ↦ h.eq_zero e he x hx fun hk ↦ hxK (hK hk), h.meas, h.bdd⟩

/-- The sum of admissible data is admissible. -/
theorem IsAdm.add (h : ω.IsAdm K) (h' : η.IsAdm K) : (ω + η).IsAdm K := by
  refine ⟨fun e he x hx hxK ↦ ?_, fun e he ↦ ?_, fun e he L hL hLc ↦ ?_⟩
  · rw [coeff_add, h.eq_zero e he x hx hxK, h'.eq_zero e he x hx hxK, add_zero]
  · have : e.target.indicator ((ω + η).coeff e ∘ e.symm) = fun z ↦
        e.target.indicator (ω.coeff e ∘ e.symm) z + e.target.indicator (η.coeff e ∘ e.symm) z :=
      e.target.indicator_add (ω.coeff e ∘ e.symm) (η.coeff e ∘ e.symm)
    rw [this]
    exact (h.meas e he).add (h'.meas e he)
  · obtain ⟨M, hM⟩ := h.bdd e he L hL hLc
    obtain ⟨M', hM'⟩ := h'.bdd e he L hL hLc
    exact ⟨M + M', fun x hx ↦ (norm_add_le _ _).trans (add_le_add (hM x hx) (hM' x hx))⟩

/-- Admissible data times a function that is measurable and locally bounded in the charts. -/
theorem IsAdm.mulFun (h : ω.IsAdm K)
    (ham : ∀ e ∈ charts X, Measurable (e.target.indicator (a ∘ e.symm)))
    (hab : ∀ e ∈ charts X, ∀ L ⊆ e.source, IsCompact L → ∃ M : ℝ, ∀ x ∈ L, ‖a x‖ ≤ M) :
    (ω.mulFun a).IsAdm K := by
  refine ⟨fun e he x hx hxK ↦ ?_, fun e he ↦ ?_, fun e he L hL hLc ↦ ?_⟩
  · rw [coeff_mulFun, h.eq_zero e he x hx hxK, mul_zero]
  · have : e.target.indicator ((ω.mulFun a).coeff e ∘ e.symm) = fun z ↦
        e.target.indicator (a ∘ e.symm) z * e.target.indicator (ω.coeff e ∘ e.symm) z := by
      ext z
      by_cases hz : z ∈ e.target <;> simp [hz]
    rw [this]
    exact (ham e he).mul (h.meas e he)
  · obtain ⟨M, hM⟩ := hab e he L hL hLc
    obtain ⟨M', hM'⟩ := h.bdd e he L hL hLc
    refine ⟨M * M', fun x hx ↦ ?_⟩
    rw [coeff_mulFun, norm_mul]
    exact mul_le_mul (hM x hx) (hM' x hx) (norm_nonneg _) ((norm_nonneg _).trans (hM x hx))

/-- A smooth form that vanishes off a set `K` is admissible for `K`. -/
theorem IsSmoothOn.isAdm (h : ω.IsSmoothOn univ)
    (h0 : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ K → ω.coeff e x = 0) : ω.IsAdm K := by
  have hc : ∀ e ∈ charts X, ContinuousOn (ω.coeff e ∘ e.symm) e.target := fun e he ↦ by
    simpa using (h e he).continuousOn
  refine ⟨h0, fun e he ↦ ?_, fun e he L hL hLc ↦ ?_⟩
  · classical
    have := (hc e he).measurable_piecewise (g := fun _ ↦ (0 : ℂ)) continuousOn_const
      e.open_target.measurableSet
    convert this using 1
    ext z
    by_cases hz : z ∈ e.target <;> simp [hz]
  · have hK' := hLc.image_of_continuousOn (e.continuousOn.mono hL)
    obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn
      ((hc e he).mono (image_subset_iff.2 fun x hx ↦ e.map_source (hL hx)))
    refine ⟨M, fun x hx ↦ ?_⟩
    simpa [e.left_inv (hL hx)] using hM _ (mem_image_of_mem e hx)

/-- The length of a form bounds its coefficient in a chart that contains a disc of radius `ρ`. -/
theorem norm_coeff_le_length [IsManifold 𝓘(ℂ) 1 X] (ω : Form01 X)
    {τ : OpenPartialHomeomorph X ℂ} (hτ : τ ∈ charts X) (hV : τ.source ⊆ V) {x : X}
    (hx : x ∈ τ.source) {ρ : ℝ} (hρ : 0 < ρ) (hb : ball (τ x) ρ ⊆ τ.target) :
    ENNReal.ofReal ‖ω.coeff τ x‖ ≤ ENNReal.ofReal (2 / ρ) * ω.length V x := by
  have hm : MapsTo (fun ζ : ℂ ↦ τ x + ρ * ζ) (ball 0 1) τ.target := fun ζ hζ ↦ hb (by
    have h1 : ‖ζ‖ < 1 := by simpa using hζ
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    nlinarith)
  -- the chart disc is a competitor in the definition of the density
  have hκ : hypDensity V τ x ≤ ENNReal.ofReal (2 / ρ) := by
    set f : ℂ → X := fun ζ ↦ τ.symm (τ x + ρ * ζ)
    have hf : IsDisc V f := by
      refine ⟨?_, fun ζ hζ ↦ hV (τ.map_target (hm hζ))⟩
      refine ((contMDiffOn_symm_of_mem_maximalAtlas hτ).mdifferentiableOn one_ne_zero).comp ?_ hm
      have hlin : Differentiable ℂ fun ζ : ℂ ↦ τ x + ρ * ζ := by fun_prop
      exact hlin.mdifferentiable.mdifferentiableOn
    have h0 : f 0 = x := by simp [f, τ.left_inv hx]
    have hd : deriv (τ ∘ f) 0 = ρ := by
      have h : τ ∘ f =ᶠ[𝓝 0] fun ζ ↦ τ x + ρ * ζ := by
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ using τ.right_inv (hm hζ)
      rw [h.deriv_eq]
      simp
    refine iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le h0 (le_of_eq ?_)))
    rw [hd, Complex.norm_real, Real.norm_of_nonneg hρ.le, ENNReal.ofReal_div_of_pos hρ,
      ENNReal.ofReal_ofNat]
  rw [length_eq hτ hx]
  rcases eq_or_ne (hypDensity V τ x) 0 with h0 | h0
  · rcases eq_or_ne (ENNReal.ofReal ‖ω.coeff τ x‖) 0 with hc | hc
    · simp [hc]
    · have h2 : ENNReal.ofReal (2 / ρ) ≠ 0 := by
        simpa using div_pos two_pos hρ
      rw [h0, ENNReal.div_zero hc, ENNReal.mul_top h2]
      exact le_top
  · have htop : hypDensity V τ x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hκ
    conv_lhs => rw [← ENNReal.mul_div_cancel h0 htop (b := ENNReal.ofReal ‖ω.coeff τ x‖)]
    exact mul_le_mul_left hκ _

/-- The coefficient of admissible data is locally integrable in each chart. -/
theorem IsAdm.locallyIntegrableOn (h : ω.IsAdm K) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) : LocallyIntegrableOn (ω.coeff e ∘ e.symm) e.target := by
  refine locallyIntegrableOn_of_bdd e.open_target ?_ fun L hL hLc ↦ ?_
  · refine (h.meas e he).aestronglyMeasurable.restrict.congr ?_
    exact indicator_ae_eq_restrict e.open_target.measurableSet.nullMeasurableSet
  · obtain ⟨M, hM⟩ := h.bdd e he (e.symm '' L)
      (image_subset_iff.2 fun z hz ↦ e.map_target (hL hz))
      (hLc.image_of_continuousOn (e.continuousOn_symm.mono hL))
    exact ⟨M, fun z hz ↦ hM _ (mem_image_of_mem _ hz)⟩

end Algebra

end Form01

/-! ### The weak equation in the plane -/

/-- Glueing: the weak equation holds on a union of open sets if it holds on each of them. -/
theorem isWeakDbarSol_iUnion {ι : Type*} {Ω : ι → Set ℂ} (hΩ : ∀ i, IsOpen (Ω i)) {u g : ℂ → ℂ}
    (hu : ContinuousOn u (⋃ i, Ω i)) (hg : LocallyIntegrableOn g (⋃ i, Ω i))
    (h : ∀ i, IsWeakDbarSol (Ω i) u g) : IsWeakDbarSol (⋃ i, Ω i) u g := by
  have hu' := hu.locallyIntegrableOn (μ := volume) (isOpen_iUnion hΩ).measurableSet
  refine ⟨hu', hg, fun α hα hc hs ↦ ?_⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport α) Ω
    hΩ hs
  have hfin := f.locallyFinite.finite_nonempty_inter_compact hc.isCompact
  set J := hfin.toFinset
  set γ : ι → ℂ → ℂ := fun i z ↦ (f i z : ℂ) * α z with hγ
  have hsum : α = fun z ↦ ∑ i ∈ J, γ i z := by
    ext z
    by_cases hz : z ∈ tsupport α
    · have h1 : ∑ᶠ i, f i z = ∑ i ∈ J, f i z := finsum_eq_sum_of_support_subset _ fun i hi ↦
        hfin.mem_toFinset.2 ⟨z, hi, hz⟩
      simp only [hγ, ← Finset.sum_mul, ← Complex.ofReal_sum, ← h1, f.sum_eq_one hz,
        Complex.ofReal_one, one_mul]
    · simp [hγ, image_eq_zero_of_notMem_tsupport hz]
  have hγs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (γ i) := fun i ↦
    (Complex.ofRealCLM.contDiff.comp (f i).contMDiff.contDiff).mul hα
  have hγc : ∀ i, HasCompactSupport (γ i) := fun i ↦ hc.mul_left
  have hγΩ : ∀ i, tsupport (γ i) ⊆ Ω i := fun i ↦
    (closure_mono (show Function.support (γ i) ⊆ Function.support (f i) from
      fun z hz h0 ↦ hz (by simp [hγ, h0]))).trans (hf i)
  have hγU : ∀ i, tsupport (γ i) ⊆ ⋃ i, Ω i := fun i ↦ (hγΩ i).trans (subset_iUnion Ω i)
  have i1 : ∀ i, Integrable fun z ↦ u z * dbar (γ i) z := fun i ↦
    integrable_mul_of_locallyIntegrableOn hu'
      (continuous_dbar ((hγs i).of_le (by exact_mod_cast le_top)))
      (hasCompactSupport_dbar (hγc i)) ((tsupport_dbar_subset _).trans (hγU i))
  have i2 : ∀ i, Integrable fun z ↦ g z * γ i z := fun i ↦
    integrable_mul_of_locallyIntegrableOn hg (hγs i).continuous (hγc i) (hγU i)
  have hd : ∀ z, dbar α z = ∑ i ∈ J, dbar (γ i) z := fun z ↦ by
    have hγd : ∀ i ∈ J, DifferentiableAt ℝ (γ i) z := fun i _ ↦
      ((hγs i).differentiable (by simp)) z
    conv_lhs => rw [hsum]
    simp only [dbar, fderiv_fun_sum hγd, FunLike.coe_sum, Finset.sum_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hg' : ∀ z, g z * α z = ∑ i ∈ J, g z * γ i z := fun z ↦ by
    rw [← Finset.mul_sum, ← congrFun hsum z]
  simp only [hd, hg', Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ i1 i, integral_finsetSum _ fun i _ ↦ i2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (h i).2.2 _ (hγs i) (hγc i) (hγΩ i)

/-- The Jacobian determinant of a holomorphic map. -/
private theorem abs_det_deriv (c : ℂ) :
    |((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det| = ‖c‖ ^ 2 := by
  rw [ContinuousLinearMap.det_restrictScalars_smulRight_one, abs_of_nonneg (by positivity)]

/-- The change of variables formula for a biholomorphism. -/
private theorem integral_comp_biholomorphic (ψ : OpenPartialHomeomorph ℂ ℂ)
    (hψ : DifferentiableOn ℂ ψ ψ.source) (F : ℂ → ℂ) :
    ∫ z in ψ.target, F z = ∫ w in ψ.source, ‖deriv ψ w‖ ^ 2 • F (ψ w) := by
  rw [← ψ.image_source_eq_target, integral_image_eq_integral_abs_det_fderiv_smul volume
    ψ.open_source.measurableSet (fun w hw ↦
      ((hψ.differentiableAt (ψ.open_source.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt) ψ.injOn]
  refine setIntegral_congr_fun ψ.open_source.measurableSet fun w _ ↦ ?_
  rw [← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton, abs_det_deriv]

/-- A function on an open set, extended by zero, is smooth if it vanishes off a compact part. -/
theorem contDiff_indicator_of_compact {n : WithTop ℕ∞} {a : ℂ → ℂ} {Ω L : Set ℂ}
    (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ n a Ω) (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (h0 : ∀ z ∈ Ω, z ∉ L → a z = 0) :
    ContDiff ℝ n (Ω.indicator a) ∧ tsupport (Ω.indicator a) ⊆ L := by
  have hs : ∀ z ∉ L, Ω.indicator a z = 0 := fun z hz ↦ by
    by_cases h : z ∈ Ω
    · rw [indicator_of_mem h, h0 z h hz]
    · exact indicator_of_notMem h _
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz (hs z h)) hL.isClosed⟩
  by_cases hz : z ∈ L
  · refine ((ha z (hLΩ hz)).contDiffAt (hΩ.mem_nhds (hLΩ hz))).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds (hLΩ hz)] with y hy using indicator_of_mem hy _
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hz] with y hy using hs y hy

/-- The weak equation is invariant under a biholomorphic change of variables, if the new datum is
locally integrable. -/
theorem isWeakDbarSol_comp_of_locallyIntegrableOn (φ : OpenPartialHomeomorph ℂ ℂ)
    (hφ : DifferentiableOn ℂ φ φ.source) (hψ : DifferentiableOn ℂ φ.symm φ.target) {v g : ℂ → ℂ}
    (hv : ContinuousOn v φ.target)
    (hg : LocallyIntegrableOn (fun z ↦ g (φ z) * conj (deriv φ z)) φ.source)
    (h : IsWeakDbarSol φ.target v g) :
    IsWeakDbarSol φ.source (v ∘ φ) (fun z ↦ g (φ z) * conj (deriv φ z)) := by
  have hvφ : ContinuousOn (v ∘ φ) φ.source := hv.comp φ.continuousOn φ.mapsTo
  refine ⟨hvφ.locallyIntegrableOn φ.open_source.measurableSet, hg, fun α hα hc hs ↦ ?_⟩
  set ψ := φ.symm
  set β := φ.target.indicator fun w ↦ α (ψ w) * deriv ψ w
  have hL : IsCompact (φ '' tsupport α) :=
    hc.isCompact.image_of_continuousOn (φ.continuousOn.mono hs)
  have hLt : φ '' tsupport α ⊆ φ.target := image_subset_iff.2 fun z hz ↦ φ.map_source (hs hz)
  have hψ' : DifferentiableOn ℂ (deriv ψ) φ.target := hψ.deriv φ.open_target
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ α (ψ w) * deriv ψ w) φ.target :=
    (hα.comp_contDiffOn ((hψ.contDiffOn φ.open_target).restrict_scalars ℝ)).mul
      ((hψ'.contDiffOn φ.open_target).restrict_scalars ℝ)
  obtain ⟨hβ, hβs⟩ := contDiff_indicator_of_compact φ.open_target ha hL hLt fun w hw hwL ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hwL ⟨ψ w, h', φ.right_inv hw⟩, zero_mul]
  have key := h.2.2 β hβ (hL.of_isClosed_subset (isClosed_tsupport _) hβs) (hβs.trans hLt)
  -- `∂̄β` on the target
  have hdβ : ∀ w ∈ φ.target,
      dbar β w = dbar α (ψ w) * conj (deriv ψ w) * deriv ψ w := fun w hw ↦ by
    have h1 : DifferentiableAt ℂ ψ w := hψ.differentiableAt (φ.open_target.mem_nhds hw)
    have h2 : DifferentiableAt ℂ (deriv ψ) w := hψ'.differentiableAt (φ.open_target.mem_nhds hw)
    have h3 : DifferentiableAt ℝ α (ψ w) := (hα.differentiable (by simp)) _
    have h4 : β =ᶠ[𝓝 w] fun w ↦ α (ψ w) * deriv ψ w := by
      filter_upwards [φ.open_target.mem_nhds hw] with y hy using indicator_of_mem hy _
    have h5 : DifferentiableAt ℝ (fun w ↦ α (ψ w)) w := h3.comp w (h1.restrictScalars ℝ)
    rw [dbar_congr h4, dbar_mul h5 (h2.restrictScalars ℝ), dbar_comp_of_differentiableAt h3 h1,
      dbar_eq_zero_of_differentiableAt h2, mul_zero, add_zero]
  have hφψ : ∀ w ∈ φ.target, deriv φ (ψ w) * deriv ψ w = 1 := fun w hw ↦ by
    have h1 : DifferentiableAt ℂ ψ w := hψ.differentiableAt (φ.open_target.mem_nhds hw)
    have h2 : DifferentiableAt ℂ φ (ψ w) :=
      hφ.differentiableAt (φ.open_source.mem_nhds (φ.map_target hw))
    have h3 : φ ∘ ψ =ᶠ[𝓝 w] id := by
      filter_upwards [φ.open_target.mem_nhds hw] with y hy using φ.right_inv hy
    rw [← deriv_comp w h2 h1, h3.deriv_eq, deriv_id]
  have cv := integral_comp_biholomorphic ψ (by exact hψ)
  have hsource : ψ.source = φ.target := rfl
  have htarget : ψ.target = φ.source := rfl
  rw [hsource, htarget] at cv
  have out : ∀ (s : Set ℂ) (F : ℂ → ℂ), (∀ z ∉ s, F z = 0) → ∫ z, F z = ∫ z in s, F z :=
    fun s F hF ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm
  have e1 : ∫ z, (v ∘ φ) z * dbar α z = ∫ w, v w * dbar β w := by
    rw [out φ.source _ fun z hz ↦ by
        rw [dbar_eq_zero_of_notMem_tsupport fun h' ↦ hz (hs h'), mul_zero],
      out φ.target (fun w ↦ v w * dbar β w) fun w hw ↦ by
        rw [dbar_eq_zero_of_notMem_tsupport fun h' ↦ hw (hLt (hβs h')), mul_zero], cv]
    refine setIntegral_congr_fun φ.open_target.measurableSet fun w hw ↦ ?_
    have h0 : φ (ψ w) = w := φ.right_inv hw
    simp only [Function.comp_apply, hdβ w hw, h0, Complex.real_smul,
      Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  have e2 : ∫ z, g (φ z) * conj (deriv φ z) * α z = ∫ w, g w * β w := by
    rw [out φ.source _ fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hs h'), mul_zero],
      out φ.target (fun w ↦ g w * β w) fun w hw ↦ by
        rw [show β w = 0 from indicator_of_notMem hw _, mul_zero], cv]
    refine setIntegral_congr_fun φ.open_target.measurableSet fun w hw ↦ ?_
    have h1 : conj (deriv φ (ψ w)) * conj (deriv ψ w) = 1 := by
      rw [← map_mul, hφψ w hw, map_one]
    have h2 : β w = α (ψ w) * deriv ψ w := indicator_of_mem hw _
    have h0 : φ (ψ w) = w := φ.right_inv hw
    simp only [h0, h2, Complex.real_smul, Complex.ofReal_pow, ← Complex.mul_conj']
    linear_combination (g w * α (ψ w) * deriv ψ w) * h1
  rw [e1, e2, key]

/-! ### The weak equation on the surface -/

variable {S : Set X} {u v H : X → ℂ} {ω η : Form01 X}

/-- A `C¹` solution of the strong equation is a weak solution. -/
theorem IsDbarSol.isWeakSol (hS : IsOpen S) (h : IsDbarSol S u ω)
    (hu : ∀ e ∈ charts X, ContDiffOn ℝ 1 (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' S)) :
    IsWeakSol S u ω := fun e he ↦ by
  have hΩ : IsOpen (e.target ∩ e.symm ⁻¹' S) := e.isOpen_inter_preimage_symm hS
  refine (isWeakDbarSol_of_contDiffOn hΩ (hu e he)).congr hΩ.measurableSet (eqOn_refl _ _)
    fun z hz ↦ ?_
  have := (h e he (e.symm z) ⟨e.map_target hz.1, hz.2⟩).2
  rwa [e.right_inv hz.1] at this

/-- Weyl's lemma: a continuous weak solution of `∂̄u = 0` is holomorphic. -/
theorem IsWeakSol.mdifferentiableOn [IsManifold 𝓘(ℂ) 1 X] (hS : IsOpen S) (h : IsWeakSol S u 0)
    (hu : ContinuousOn u S) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u S := by
  intro x hx
  set e := chartAt ℂ x
  have he : e ∈ charts X := IsManifold.chart_mem_maximalAtlas x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hΩ : IsOpen (e.target ∩ e.symm ⁻¹' S) := e.isOpen_inter_preimage_symm hS
  have hd : DifferentiableOn ℂ (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' S) :=
    IsWeakDbarSol.differentiableOn (h e he) hΩ
      (hu.comp (e.continuousOn_symm.mono inter_subset_left) fun _ hz ↦ hz.2)
  have hc : DifferentiableAt ℂ (u ∘ e.symm) (e x) :=
    hd.differentiableAt (hΩ.mem_nhds ⟨e.map_source hxs, by simpa [e.left_inv hxs] using hx⟩)
  exact (mdifferentiableAt_of_comp_symm he hxs hc).mdifferentiableWithinAt

/-- Weak solutions add. -/
theorem IsWeakSol.add (h : IsWeakSol S u ω) (h' : IsWeakSol S v η) :
    IsWeakSol S (u + v) (ω + η) := fun e he ↦ IsWeakDbarSol.add (h e he) (h' e he)

/-- A weak solution times a holomorphic function. -/
theorem IsWeakSol.holo_mul (hS : IsOpen S) (hH : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H S)
    (h : IsWeakSol S u ω) : IsWeakSol S (H * u) (ω.mulFun H) := fun e he ↦ by
  have hΩ : IsOpen (e.target ∩ e.symm ⁻¹' S) := e.isOpen_inter_preimage_symm hS
  have hd : DifferentiableOn ℂ (H ∘ e.symm) (e.target ∩ e.symm ⁻¹' S) :=
    fun z hz ↦
      (differentiableAt_comp_symm he hS hH hz.1 hz.2).differentiableWithinAt
  exact IsWeakDbarSol.mul_of_differentiableOn (h e he) hΩ hd

end FRS
